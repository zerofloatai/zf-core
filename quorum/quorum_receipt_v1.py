#!/usr/bin/env python3
"""ZeroFloat Unified Quorum Receipt (in-toto Statement v1) emitter and verifier.

Pure Python 3 standard library only (zero third-party dependencies).

Emits and verifies DSSE / SLSA Build L3 / GitHub Artifact Attestation / OPA / Kyverno
compatible in-toto Statement v1 receipts (`predicateType`:
`https://zerofloat.ai/attestation/quorum-receipt/v1`) across all supported backends:
  - `lean4`      : Lean 4 primary kernel + `zf-verify --arena` + canonical `.zfproof`
  - `rust-kani`  : Rust `cargo kani` (`#[kani::proof]`) + `zf-guard` boundary firewall
  - `rust-verus` : Rust `verus` + `zf-guard` boundary firewall
  - `zf-guard`   : Day-1 spec-pinning & Rust/Lean escape firewall (zero full proofs required)
  - `smt-alethe` : Phase 2 `cvc5` + `alethe-cli` / `Carcara` / `Ethos` quorum (forward-compatible)

Fail-closed discipline:
  - Exit 0: ACCEPT (all required checkers returned 0, axiom audit passed,
            boundary audit passed, and `.zfproof` re-check returned 0 if applicable)
  - Exit 1: REJECT (any checker rejected, banned/unknown axiom, boundary escape,
            spec-pin drift, or tamper)
  - Exit 2: DECLINE (any checker declined / inconclusive or missing prerequisites)
"""

from __future__ import annotations

import argparse
import datetime
import fnmatch
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

IN_TOTO_STATEMENT_V1 = "https://in-toto.io/Statement/v1"
PREDICATE_TYPE_V1 = "https://zerofloat.ai/attestation/quorum-receipt/v1"
SCHEMA_VERSION = "1.0.0"
VALID_BACKENDS = ("lean4", "smt-alethe", "sat-lrat", "rust-kani", "rust-verus", "zf-guard")

ALLOWED_STANDARD_AXIOMS = [
    "propext",
    "Classical.choice",
    "Quot.sound",
]

BANNED_AXIOM_PATTERNS = [
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "*._native.native_decide.ax_*",
]

DEFAULT_SCOPE_NOTE = (
    "Certifies mathematical/functional proof soundness and boundary integrity of the pinned "
    "specifications under the declared axiom/escape policy. Does not replace target-binary "
    "constant-time / LLVM side-channel analysis (e.g., KyberSlash)."
)

ESCAPE_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("lean_sorry", re.compile(r"\bsorry\b")),
    ("lean_admit", re.compile(r"\badmit\b")),
    ("lean_axiom_decl", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+", re.MULTILINE)),
    ("lean_native_decide", re.compile(r"\bnative_decide\b")),
    ("lean_implemented_by", re.compile(r"@\[.*implemented_by")),
    ("rust_unsafe", re.compile(r"\bunsafe\s*(?:\{|fn\b|impl\b|trait\b)")),
    ("rust_ffi_extern", re.compile(r'\bextern\s+"[^"]+"\s*(?:\{|fn\b)')),
    ("rust_ffi_no_mangle", re.compile(r"#\[(?:unsafe\()?no_mangle\)?\]")),
    ("rust_ffi_link", re.compile(r"#\[link\(")),
    ("hax_opaque", re.compile(r"#\[hax_lib::opaque\]")),
    ("verus_external_body", re.compile(r"#\[verifier::external_body\]")),
    ("verus_assume", re.compile(r"\bassume\s*\(")),
    ("kani_assume", re.compile(r"\bkani::assume\s*\(")),
]

EXIT_TO_STATUS = {
    0: "ACCEPT",
    1: "REJECT",
    2: "DECLINE",
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")


def compute_predicate_sha256(predicate: dict[str, Any]) -> str:
    body = {k: v for k, v in predicate.items() if k != "predicate_sha256"}
    return sha256_bytes(canonical_json_bytes(body))


def strip_lean_comments(src: str) -> str:
    out = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def strip_rust_comments(src: str) -> str:
    out = re.sub(r"/\*.*?\*/", "", src, flags=re.DOTALL)
    out = re.sub(r"//[^\n]*", "", out)
    return out


def expand_paths(csv_paths: str) -> list[Path]:
    out: list[Path] = []
    for raw in csv_paths.split(","):
        p_str = raw.strip()
        if not p_str:
            continue
        p = Path(p_str)
        if p.is_dir():
            for ext in ("*.lean", "*.rs"):
                out.extend(sorted(p.rglob(ext)))
        elif p.is_file():
            out.append(p)
        else:
            # Allow simple glob patterns relative to cwd
            matches = sorted(Path(".").glob(p_str))
            out.extend([m for m in matches if m.is_file()])
    seen: set[Path] = set()
    uniq: list[Path] = []
    for p in out:
        rp = p.resolve()
        if rp not in seen:
            seen.add(rp)
            uniq.append(p)
    return uniq


def run_zf_guard_scan(
    source_paths: list[Path],
    pinned_roots: list[str],
    *,
    spec_pin_log: str = "",
    pin_files: list[Path] | None = None,
    expected_spec_pin: str = "",
    allow_escapes: list[str] | None = None,
) -> dict[str, Any]:
    """Scan target Lean/Rust sources for escape hatches and compute/check spec pin digest."""
    allowed_set = set(allow_escapes or [])
    findings: list[str] = []
    waived: list[str] = []

    for sp in source_paths:
        text = sp.read_text(encoding="utf-8", errors="replace")
        if sp.suffix == ".lean":
            cleaned = strip_lean_comments(text)
        elif sp.suffix == ".rs":
            cleaned = strip_rust_comments(text)
        else:
            cleaned = text
        for label, pat in ESCAPE_PATTERNS:
            if pat.search(cleaned):
                entry = f"{sp.name}:{label}"
                if entry in allowed_set or label in allowed_set:
                    waived.append(entry)
                else:
                    findings.append(entry)

    pin_parts: list[str] = []
    if spec_pin_log.strip():
        pin_parts.append(spec_pin_log.strip())
    if pin_files:
        for pf in sorted(pin_files, key=lambda x: str(x)):
            pin_parts.append(f"{pf.as_posix()}:{sha256_file(pf)}")
    if not pin_parts and pinned_roots:
        pin_parts.append("\n".join(sorted(pinned_roots)))

    spec_pin_sha256 = sha256_bytes("\n".join(pin_parts).encode("utf-8")) if pin_parts else ""
    spec_pin_matched = True
    if expected_spec_pin:
        spec_pin_matched = spec_pin_sha256 == expected_spec_pin.strip().lower()

    escape_scan_passed = len(findings) == 0
    pinned_count = len(pinned_roots) + len(pin_files or [])
    passed = escape_scan_passed and spec_pin_matched and (pinned_count > 0)
    return {
        "passed": passed,
        "spec_pin_sha256": spec_pin_sha256,
        "expected_spec_pin_sha256": expected_spec_pin.strip().lower(),
        "spec_pin_matched": spec_pin_matched,
        "pinned_roots_count": pinned_count,
        "escape_scan_passed": escape_scan_passed,
        "escape_findings": sorted(findings),
        "waived_escapes": sorted(waived),
        "scope_note": DEFAULT_SCOPE_NOTE,
    }


def parse_lean_axiom_log(text: str) -> list[str]:
    axioms: set[str] = set()
    for m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", text):
        inner = m.group(1).strip()
        if not inner:
            continue
        for tok in inner.split(","):
            name = tok.strip()
            if name:
                axioms.add(name)
    for token in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        if re.search(rf"\b{re.escape(token)}\b", text):
            axioms.add(token)
    for m in re.finditer(r"[A-Za-z0-9_.]*\._native\.native_decide\.ax_[A-Za-z0-9_]+", text):
        axioms.add(m.group(0))
    return sorted(axioms)


def audit_axioms(
    observed_axioms: list[str],
    allowed_axioms: list[str] | None = None,
    banned_patterns: list[str] | None = None,
) -> dict[str, Any]:
    allowed = list(allowed_axioms if allowed_axioms is not None else ALLOWED_STANDARD_AXIOMS)
    banned = list(banned_patterns if banned_patterns is not None else BANNED_AXIOM_PATTERNS)
    allowed_set = set(allowed)

    observed_sorted = sorted(set(observed_axioms))
    banned_found: list[str] = []
    unknown_found: list[str] = []

    for ax in observed_sorted:
        if any(fnmatch.fnmatchcase(ax, pat) for pat in banned):
            banned_found.append(ax)
        elif ax not in allowed_set:
            unknown_found.append(ax)

    passed = (len(banned_found) == 0) and (len(unknown_found) == 0)
    return {
        "passed": passed,
        "observed_axioms": observed_sorted,
        "banned_patterns": banned,
        "banned_axioms_found": banned_found,
        "unknown_axioms_found": unknown_found,
    }


def run_zf_verify_arena(zf_verify: Path, artifact_path: Path, enable_str_lit: bool = False) -> tuple[int, str]:
    cmd = [str(zf_verify), "--arena"]
    if enable_str_lit:
        cmd.append("--enable-str-lit")
    with artifact_path.open("rb") as f:
        proc = subprocess.run(cmd, stdin=f, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    rc = proc.returncode if proc.returncode in (0, 1, 2) else 2
    stderr_text = proc.stderr.decode("utf-8", errors="replace").strip()
    return rc, stderr_text


def run_zf_verify_meta(zf_verify: Path, artifact_path: Path, enable_str_lit: bool = False) -> tuple[str, str]:
    cmd = [str(zf_verify), "verify", str(artifact_path)]
    if enable_str_lit:
        cmd.append("--enable-str-lit")
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    out = proc.stdout.decode("utf-8", errors="replace").strip()
    for line in reversed(out.splitlines()):
        line = line.strip()
        if line.startswith("{") and line.endswith("}"):
            try:
                parsed = json.loads(line)
                return (
                    str(parsed.get("core_merkle_root", "")),
                    str(parsed.get("decl_digest", "")),
                )
            except json.JSONDecodeError:
                pass
    return ("", "")


def decide_quorum_verdict(
    primary_rc: int,
    indep_rc: int,
    zfproof_rc: int | None,
    axiom_passed: bool,
    boundary_passed: bool,
) -> tuple[str, int]:
    codes = [primary_rc, indep_rc]
    if zfproof_rc is not None:
        codes.append(zfproof_rc)
    if (1 in codes) or (not axiom_passed) or (not boundary_passed):
        return ("REJECT", 1)
    if any(c != 0 for c in codes):
        return ("DECLINE", 2)
    return ("ACCEPT", 0)


def build_statement_v1(
    *,
    backend: str,
    commit_sha: str,
    target_root: str,
    target_roots: list[str],
    toolchain: dict[str, str],
    primary_checker: str,
    primary_rc: int,
    independent_checker: str,
    independent_rc: int,
    ndjson_name: str,
    ndjson_sha256: str,
    raw_bytes: int,
    zfproof_name: str = "",
    zfproof_sha256: str = "",
    zfproof_bytes: int = 0,
    zfproof_recheck_rc: int | None = None,
    core_merkle_root: str = "",
    decl_digest: str = "",
    observed_axioms: list[str] | None = None,
    allowed_axioms: list[str] | None = None,
    banned_patterns: list[str] | None = None,
    boundary_audit: dict[str, Any] | None = None,
    conformance: dict[str, Any] | None = None,
    additional_checkers: list[dict[str, Any]] | None = None,
) -> tuple[dict[str, Any], int]:
    allowed = list(allowed_axioms if allowed_axioms is not None else ALLOWED_STANDARD_AXIOMS)
    axiom_audit = audit_axioms(
        observed_axioms or [], allowed_axioms=allowed, banned_patterns=banned_patterns
    )
    boundary = boundary_audit if boundary_audit is not None else {
        "passed": len(target_roots) > 0,
        "spec_pin_sha256": sha256_bytes("\n".join(sorted(target_roots)).encode("utf-8")) if target_roots else "",
        "expected_spec_pin_sha256": "",
        "spec_pin_matched": True,
        "pinned_roots_count": len(target_roots),
        "escape_scan_passed": True,
        "escape_findings": [],
        "waived_escapes": [],
        "scope_note": DEFAULT_SCOPE_NOTE,
    }

    quorum_status, exit_code = decide_quorum_verdict(
        primary_rc, independent_rc, zfproof_recheck_rc, axiom_audit["passed"], bool(boundary["passed"])
    )

    ratio = round(raw_bytes / zfproof_bytes, 4) if (zfproof_bytes > 0 and raw_bytes > 0) else 0.0

    subjects: list[dict[str, Any]] = [
        {"name": ndjson_name, "digest": {"sha256": ndjson_sha256}},
    ]
    if zfproof_name and zfproof_sha256:
        subjects.append({"name": zfproof_name, "digest": {"sha256": zfproof_sha256}})

    indep_block: dict[str, Any] = {
        "crates": independent_checker,
        "exit_code": independent_rc,
        "status": EXIT_TO_STATUS.get(independent_rc, "DECLINE"),
    }
    if zfproof_recheck_rc is not None:
        indep_block["zfproof_recheck_exit_code"] = zfproof_recheck_rc
        indep_block["zfproof_recheck_status"] = EXIT_TO_STATUS.get(zfproof_recheck_rc, "DECLINE")
    if core_merkle_root:
        indep_block["core_merkle_root"] = core_merkle_root
    if decl_digest:
        indep_block["decl_digest"] = decl_digest

    dual_verdicts: dict[str, Any] = {
        "primary": {
            "crates": primary_checker,
            "exit_code": primary_rc,
            "status": EXIT_TO_STATUS.get(primary_rc, "DECLINE"),
        },
        "independent": indep_block,
    }
    if additional_checkers:
        dual_verdicts["additional_checkers"] = additional_checkers

    predicate: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "backend": backend,
        "commit_sha": commit_sha or "unknown",
        "target_root": target_root,
        "target_roots": target_roots,
        "toolchain": toolchain,
        "quorum_verdict": quorum_status,
        "dual_kernel_verdicts": dual_verdicts,
        "ndjson_sha256": ndjson_sha256,
        "zfproof_sha256": zfproof_sha256,
        "raw_bytes": raw_bytes,
        "zfproof_bytes": zfproof_bytes,
        "compression_ratio": ratio,
        "allowed_axioms": allowed,
        "banned_axiom_audit": axiom_audit,
        "boundary_audit": boundary,
        "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    if conformance is not None:
        predicate["conformance"] = conformance

    predicate["predicate_sha256"] = compute_predicate_sha256(predicate)

    statement = {
        "_type": IN_TOTO_STATEMENT_V1,
        "subject": subjects,
        "predicateType": PREDICATE_TYPE_V1,
        "predicate": predicate,
    }
    return statement, exit_code


def validate_statement_v1(
    stmt: dict[str, Any],
    *,
    ndjson_path: Path | None = None,
    zfproof_path: Path | None = None,
    zf_verify: Path | None = None,
    enable_str_lit: bool = False,
) -> tuple[bool, list[str]]:
    errors: list[str] = []

    if stmt.get("_type") != IN_TOTO_STATEMENT_V1:
        errors.append(f"invalid _type: {stmt.get('_type')!r}")
    if stmt.get("predicateType") != PREDICATE_TYPE_V1:
        errors.append(f"invalid predicateType: {stmt.get('predicateType')!r}")

    subjects = stmt.get("subject")
    if not isinstance(subjects, list) or len(subjects) < 1:
        errors.append("subject must be a non-empty array")

    pred = stmt.get("predicate")
    if not isinstance(pred, dict):
        return False, errors + ["predicate must be an object"]

    if pred.get("schema_version") != SCHEMA_VERSION:
        errors.append(f"unexpected schema_version: {pred.get('schema_version')!r}")
    if pred.get("backend") not in VALID_BACKENDS:
        errors.append(f"unsupported backend: {pred.get('backend')!r}")

    expected_hash = compute_predicate_sha256(pred)
    if pred.get("predicate_sha256") != expected_hash:
        errors.append(
            f"predicate_sha256 mismatch: recorded={pred.get('predicate_sha256')} computed={expected_hash}"
        )

    audit = pred.get("banned_axiom_audit", {})
    re_audit = audit_axioms(
        audit.get("observed_axioms", []),
        allowed_axioms=pred.get("allowed_axioms", ALLOWED_STANDARD_AXIOMS),
        banned_patterns=audit.get("banned_patterns", BANNED_AXIOM_PATTERNS),
    )
    if re_audit["passed"] != audit.get("passed"):
        errors.append("banned_axiom_audit.passed disagrees with re-evaluation")

    boundary = pred.get("boundary_audit", {})
    boundary_passed = bool(boundary.get("passed", False))

    dkv = pred.get("dual_kernel_verdicts", {})
    prim = dkv.get("primary", {})
    indep = dkv.get("independent", {})
    re_status, _ = decide_quorum_verdict(
        int(prim.get("exit_code", 2)),
        int(indep.get("exit_code", 2)),
        indep.get("zfproof_recheck_exit_code"),
        bool(re_audit["passed"]),
        boundary_passed,
    )
    if pred.get("quorum_verdict") != re_status:
        errors.append(
            f"quorum_verdict mismatch: recorded={pred.get('quorum_verdict')} expected={re_status}"
        )

    if ndjson_path is not None:
        actual = sha256_file(ndjson_path)
        if actual != pred.get("ndjson_sha256"):
            errors.append(f"ndjson_sha256 mismatch: recorded={pred.get('ndjson_sha256')} actual={actual}")
        if zf_verify is not None:
            rc, _ = run_zf_verify_arena(zf_verify, ndjson_path, enable_str_lit=enable_str_lit)
            if rc != indep.get("exit_code"):
                errors.append(f"zf-verify replay on NDJSON changed exit code: {indep.get('exit_code')} -> {rc}")

    if zfproof_path is not None:
        actual = sha256_file(zfproof_path)
        if actual != pred.get("zfproof_sha256"):
            errors.append(f"zfproof_sha256 mismatch: recorded={pred.get('zfproof_sha256')} actual={actual}")
        if zf_verify is not None:
            rc, _ = run_zf_verify_arena(zf_verify, zfproof_path, enable_str_lit=enable_str_lit)
            if rc != indep.get("zfproof_recheck_exit_code"):
                errors.append(
                    f"zf-verify replay on .zfproof changed exit code: {indep.get('zfproof_recheck_exit_code')} -> {rc}"
                )

    return (len(errors) == 0), errors


def _write_and_validate(
    stmt: dict[str, Any],
    out_path: Path,
    *,
    ndjson_path: Path | None = None,
    zfproof_path: Path | None = None,
) -> bool:
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(stmt, indent=2) + "\n", encoding="utf-8")
    ok, errs = validate_statement_v1(stmt, ndjson_path=ndjson_path, zfproof_path=zfproof_path)
    if not ok:
        print(f"INTERNAL RECEIPT VALIDATION FAILED: {errs}", file=sys.stderr)
    return ok


def cmd_emit_lean4(args: argparse.Namespace) -> int:
    ndjson_path = Path(args.ndjson)
    zfproof_path = Path(args.zfproof)
    zf_verify = Path(args.zf_verify)
    axiom_log_path = Path(args.lean_axiom_log)

    roots = [r.strip() for r in args.roots.split(",") if r.strip()]
    target_root = roots[0] if roots else args.module

    axiom_text = axiom_log_path.read_text(encoding="utf-8")
    observed_axioms = parse_lean_axiom_log(axiom_text)

    source_paths = expand_paths(args.scan_sources)
    pin_files = expand_paths(args.pin_files)
    allow_escapes = [e.strip() for e in args.allow_escapes.split(",") if e.strip()]
    spec_pin_text = Path(args.spec_pin_log).read_text(encoding="utf-8") if args.spec_pin_log else ""
    boundary_audit = run_zf_guard_scan(
        source_paths,
        roots,
        spec_pin_log=spec_pin_text,
        pin_files=pin_files,
        expected_spec_pin=args.expected_spec_pin,
        allow_escapes=allow_escapes,
    )

    indep_rc, indep_msg = run_zf_verify_arena(zf_verify, ndjson_path, enable_str_lit=args.enable_str_lit)
    zfproof_rc, zfproof_msg = run_zf_verify_arena(zf_verify, zfproof_path, enable_str_lit=args.enable_str_lit)
    core_merkle_root, decl_digest = run_zf_verify_meta(
        zf_verify, ndjson_path, enable_str_lit=args.enable_str_lit
    )

    conformance = None
    if args.conformance_suite:
        conformance = {
            "suite": args.conformance_suite,
            "standard": args.conformance_standard or "",
            "passed": args.conformance_passed,
            "vectors_checked": args.conformance_vectors,
            "vectors_digest_sha256": args.conformance_digest or "",
        }

    stmt, rc = build_statement_v1(
        backend="lean4",
        commit_sha=args.commit_sha,
        target_root=target_root,
        target_roots=roots,
        toolchain={
            "primary": args.lean_toolchain,
            "independent": args.rust_toolchain,
            "exporter": "silicon-export (lean4export v3.1.0 NDJSON)",
        },
        primary_checker="lean4",
        primary_rc=args.lean_exit_code,
        independent_checker="zf-verify --arena",
        independent_rc=indep_rc,
        ndjson_name=ndjson_path.name,
        ndjson_sha256=sha256_file(ndjson_path),
        raw_bytes=ndjson_path.stat().st_size,
        zfproof_name=zfproof_path.name,
        zfproof_sha256=sha256_file(zfproof_path),
        zfproof_bytes=zfproof_path.stat().st_size,
        zfproof_recheck_rc=zfproof_rc,
        core_merkle_root=core_merkle_root,
        decl_digest=decl_digest,
        observed_axioms=observed_axioms,
        boundary_audit=boundary_audit,
        conformance=conformance,
    )

    out_path = Path(args.out)
    if not _write_and_validate(stmt, out_path, ndjson_path=ndjson_path, zfproof_path=zfproof_path):
        return 1

    pred = stmt["predicate"]
    print(
        f"Quorum Receipt v1 ({pred['quorum_verdict']}): {out_path} | "
        f"raw={pred['raw_bytes']}B zfproof={pred['zfproof_bytes']}B "
        f"ratio={pred['compression_ratio']}x | "
        f"ndjson_rc={indep_rc} ({indep_msg}) zfproof_rc={zfproof_rc} ({zfproof_msg}) | "
        f"axioms={pred['banned_axiom_audit']['observed_axioms']} | "
        f"boundary_passed={pred['boundary_audit']['passed']}"
    )
    if indep_rc != 0:
        m = re.search(r"line\s+(\d+):", indep_msg)
        if m:
            ln = int(m.group(1))
            lines = ndjson_path.read_text(encoding="utf-8", errors="replace").splitlines()
            if 1 <= ln <= len(lines):
                raw_line = lines[ln - 1]
                print(f"Failing NDJSON line {ln}: {raw_line[:400]}", file=sys.stderr)
                try:
                    names: dict[int, str] = {0: ""}
                    for l in lines[:ln]:
                        obj = json.loads(l)
                        if "in" in obj:
                            nid = obj["in"]
                            if "str" in obj:
                                pre = names.get(obj["str"]["pre"], "")
                                names[nid] = f"{pre}.{obj['str']['str']}" if pre else obj["str"]["str"]
                            elif "num" in obj:
                                pre = names.get(obj["num"]["pre"], "")
                                names[nid] = f"{pre}.{obj['num']['i']}" if pre else str(obj["num"]["i"])
                    fail_obj = json.loads(raw_line)
                    for k in ("thm", "def", "axiom", "opaque", "inductive", "quot"):
                        if k in fail_obj and isinstance(fail_obj[k], dict) and "name" in fail_obj[k]:
                            print(f"Failing declaration: {k} {names.get(fail_obj[k]['name'], '?')}", file=sys.stderr)
                except Exception:
                    pass
    return rc


def cmd_emit_guard(args: argparse.Namespace) -> int:
    source_paths = expand_paths(args.scan_sources)
    pin_files = expand_paths(args.pin_files)
    if not pin_files:
        pin_files = source_paths
    allow_escapes = [e.strip() for e in args.allow_escapes.split(",") if e.strip()]
    roots = [p.as_posix() for p in pin_files]
    boundary_audit = run_zf_guard_scan(
        source_paths,
        [],
        pin_files=pin_files,
        expected_spec_pin=args.expected_spec_pin,
        allow_escapes=allow_escapes,
    )
    guard_rc = 0 if boundary_audit["passed"] else 1
    manifest_bytes = canonical_json_bytes({
        "pin_files": [{"path": p.as_posix(), "sha256": sha256_file(p)} for p in pin_files],
        "scan_sources": [p.as_posix() for p in source_paths],
    })
    stmt, rc = build_statement_v1(
        backend="zf-guard",
        commit_sha=args.commit_sha,
        target_root=args.target_root or (roots[0] if roots else "zf-guard"),
        target_roots=roots,
        toolchain={
            "primary": "zf-guard 1.0.0 (spec-pin + AST escape firewall)",
            "independent": "zf-guard 1.0.0",
        },
        primary_checker="zf-guard",
        primary_rc=guard_rc,
        independent_checker="zf-guard",
        independent_rc=guard_rc,
        ndjson_name="zf_guard_manifest.json",
        ndjson_sha256=sha256_bytes(manifest_bytes),
        raw_bytes=len(manifest_bytes),
        observed_axioms=[],
        allowed_axioms=[],
        banned_patterns=[p[0] for p in ESCAPE_PATTERNS],
        boundary_audit=boundary_audit,
    )
    out_path = Path(args.out)
    if not _write_and_validate(stmt, out_path):
        return 1
    pred = stmt["predicate"]
    print(
        f"Quorum Receipt v1 ({pred['quorum_verdict']}): {out_path} | backend=zf-guard | "
        f"spec_pin={boundary_audit['spec_pin_sha256'][:16]}... | "
        f"escapes={boundary_audit['escape_findings']} waived={boundary_audit['waived_escapes']}"
    )
    return rc


def cmd_emit_rust_verifier(args: argparse.Namespace, *, backend: str, checker_name: str) -> int:
    log_path = Path(args.verifier_log)
    log_bytes = log_path.read_bytes()
    source_paths = expand_paths(args.scan_sources)
    pin_files = expand_paths(args.pin_files)
    if not pin_files:
        pin_files = source_paths
    allow_escapes = [e.strip() for e in args.allow_escapes.split(",") if e.strip()]
    roots = [r.strip() for r in args.harnesses.split(",") if r.strip()]
    if not roots:
        roots = [p.as_posix() for p in pin_files]

    boundary_audit = run_zf_guard_scan(
        source_paths,
        roots,
        pin_files=pin_files,
        expected_spec_pin=args.expected_spec_pin,
        allow_escapes=allow_escapes,
    )
    prim_rc = args.verifier_exit_code if args.verifier_exit_code in (0, 1, 2) else 1
    guard_rc = 0 if boundary_audit["passed"] else 1

    stmt, rc = build_statement_v1(
        backend=backend,
        commit_sha=args.commit_sha,
        target_root=roots[0] if roots else checker_name,
        target_roots=roots,
        toolchain={
            "primary": args.verifier_toolchain,
            "independent": "zf-guard 1.0.0 (spec-pin + Rust AST escape firewall)",
        },
        primary_checker=checker_name,
        primary_rc=prim_rc,
        independent_checker="zf-guard",
        independent_rc=guard_rc,
        ndjson_name=log_path.name,
        ndjson_sha256=sha256_bytes(log_bytes),
        raw_bytes=len(log_bytes),
        observed_axioms=[],
        allowed_axioms=[],
        banned_patterns=[p[0] for p in ESCAPE_PATTERNS],
        boundary_audit=boundary_audit,
    )
    out_path = Path(args.out)
    if not _write_and_validate(stmt, out_path, ndjson_path=log_path):
        return 1
    pred = stmt["predicate"]
    print(
        f"Quorum Receipt v1 ({pred['quorum_verdict']}): {out_path} | backend={backend} | "
        f"{checker_name}_rc={prim_rc} zf_guard_rc={guard_rc} | "
        f"spec_pin={boundary_audit['spec_pin_sha256'][:16]}... | "
        f"escapes={boundary_audit['escape_findings']}"
    )
    return rc


def cmd_verify(args: argparse.Namespace) -> int:
    receipt_path = Path(args.receipt)
    stmt = json.loads(receipt_path.read_text(encoding="utf-8"))
    ok, errs = validate_statement_v1(
        stmt,
        ndjson_path=Path(args.ndjson) if args.ndjson else None,
        zfproof_path=Path(args.zfproof) if args.zfproof else None,
        zf_verify=Path(args.zf_verify) if args.zf_verify else None,
        enable_str_lit=args.enable_str_lit,
    )
    if not ok:
        for e in errs:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1
    verdict = stmt["predicate"]["quorum_verdict"]
    print(f"OK: {receipt_path} verified ({verdict}, backend={stmt['predicate']['backend']})")
    if verdict == "ACCEPT":
        return 0
    if verdict == "REJECT":
        return 1
    return 2


def run_self_test() -> int:
    dummy_nd = b'{"meta":{"format":"lean4export","version":"3.1.0"}}\n'
    dummy_zf = b"SBIRC\x00v1test"

    # 1. Valid Lean 4 ACCEPT receipt
    stmt, rc = build_statement_v1(
        backend="lean4",
        commit_sha="7182240",
        target_root="ZeroFloat.Demos.MlKemModArith.barrett_reduce_mod_eq",
        target_roots=["ZeroFloat.Demos.MlKemModArith.barrett_reduce_mod_eq"],
        toolchain={"primary": "leanprover/lean4:v4.37.0-rc1", "independent": "rustc 1.85.0"},
        primary_checker="lean4",
        primary_rc=0,
        independent_checker="zf-verify --arena",
        independent_rc=0,
        ndjson_name="mlkem.ndjson",
        ndjson_sha256=sha256_bytes(dummy_nd),
        raw_bytes=len(dummy_nd),
        zfproof_name="mlkem.zfproof",
        zfproof_sha256=sha256_bytes(dummy_zf),
        zfproof_bytes=len(dummy_zf),
        zfproof_recheck_rc=0,
        observed_axioms=["propext", "Quot.sound"],
        conformance={
            "suite": "FIPS-203-ML-KEM-ModArith-Spec",
            "standard": "NIST FIPS 203",
            "passed": True,
            "vectors_checked": 10,
            "vectors_digest_sha256": sha256_bytes(b"vectors"),
        },
    )
    assert rc == 0 and stmt["predicate"]["quorum_verdict"] == "ACCEPT"
    ok, errs = validate_statement_v1(stmt)
    assert ok, errs

    # 2. Banned axiom (sorryAx / native_decide / ofReduceBool) MUST force REJECT
    bad_axioms = parse_lean_axiom_log(
        "'Foo.thm' depends on axioms: [propext, sorryAx, Lean.ofReduceBool, Foo._native.native_decide.ax_1]"
    )
    stmt_bad, rc_bad = build_statement_v1(
        backend="lean4",
        commit_sha="7182240",
        target_root="Foo.thm",
        target_roots=["Foo.thm"],
        toolchain={"primary": "leanprover/lean4:v4.37.0-rc1", "independent": "rustc 1.85.0"},
        primary_checker="lean4",
        primary_rc=0,
        independent_checker="zf-verify --arena",
        independent_rc=0,
        ndjson_name="foo.ndjson",
        ndjson_sha256=sha256_bytes(dummy_nd),
        raw_bytes=len(dummy_nd),
        zfproof_name="foo.zfproof",
        zfproof_sha256=sha256_bytes(dummy_zf),
        zfproof_bytes=len(dummy_zf),
        zfproof_recheck_rc=0,
        observed_axioms=bad_axioms,
    )
    assert rc_bad == 1 and stmt_bad["predicate"]["quorum_verdict"] == "REJECT"

    # 3. zf-guard blocks unsafe, FFI extern "C", hax_lib::opaque, external_body, kani::assume
    with tempfile.TemporaryDirectory() as td:
        bad_rs = Path(td) / "escape.rs"
        bad_rs.write_text(
            '#[hax_lib::opaque]\n#[verifier::external_body]\nextern "C" { fn c_fn(); }\n'
            'fn f() { unsafe { c_fn(); } kani::assume(true); }\n',
            encoding="utf-8",
        )
        ba = run_zf_guard_scan([bad_rs], ["Foo.thm"])
        assert not ba["passed"]
        for expected in ("escape.rs:hax_opaque", "escape.rs:verus_external_body", "escape.rs:rust_ffi_extern", "escape.rs:rust_unsafe", "escape.rs:kani_assume"):
            assert expected in ba["escape_findings"], (expected, ba["escape_findings"])

        # 4. Spec-pin drift MUST fail closed
        clean_rs = Path(td) / "clean.rs"
        clean_rs.write_text("pub fn add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }\n", encoding="utf-8")
        ba_ok = run_zf_guard_scan([clean_rs], [], pin_files=[clean_rs])
        assert ba_ok["passed"] and ba_ok["spec_pin_matched"]
        ba_drift = run_zf_guard_scan([clean_rs], [], pin_files=[clean_rs], expected_spec_pin="0" * 64)
        assert not ba_drift["passed"] and not ba_drift["spec_pin_matched"]

    # 5. DECLINE (exit 2) MUST fail closed as DECLINE
    stmt_dec, rc_dec = build_statement_v1(
        backend="lean4",
        commit_sha="7182240",
        target_root="Bar.thm",
        target_roots=["Bar.thm"],
        toolchain={"primary": "leanprover/lean4:v4.37.0-rc1", "independent": "rustc 1.85.0"},
        primary_checker="lean4",
        primary_rc=0,
        independent_checker="zf-verify --arena",
        independent_rc=2,
        ndjson_name="bar.ndjson",
        ndjson_sha256=sha256_bytes(dummy_nd),
        raw_bytes=len(dummy_nd),
        zfproof_name="bar.zfproof",
        zfproof_sha256=sha256_bytes(dummy_zf),
        zfproof_bytes=len(dummy_zf),
        zfproof_recheck_rc=2,
        observed_axioms=["propext"],
    )
    assert rc_dec == 2 and stmt_dec["predicate"]["quorum_verdict"] == "DECLINE"

    # 6. Tampering predicate_sha256 MUST fail validation
    tampered = json.loads(json.dumps(stmt))
    tampered["predicate"]["raw_bytes"] = 999999
    ok_t, errs_t = validate_statement_v1(tampered)
    assert not ok_t and any("predicate_sha256 mismatch" in e for e in errs_t)

    # 7. Rust Kani receipt validates cleanly
    stmt_kani, rc_kani = build_statement_v1(
        backend="rust-kani",
        commit_sha="7182240",
        target_root="mlkem_barrett_reduce_proof",
        target_roots=["mlkem_barrett_reduce_proof"],
        toolchain={"primary": "kani-verifier 0.61.0", "independent": "zf-guard 1.0.0"},
        primary_checker="kani",
        primary_rc=0,
        independent_checker="zf-guard",
        independent_rc=0,
        ndjson_name="kani.log",
        ndjson_sha256=sha256_bytes(b"VERIFICATION:- SUCCESSFUL\n"),
        raw_bytes=26,
        observed_axioms=[],
        allowed_axioms=[],
    )
    assert rc_kani == 0 and validate_statement_v1(stmt_kani)[0]

    # 8. Rust Verus receipt validates cleanly
    stmt_verus, rc_verus = build_statement_v1(
        backend="rust-verus",
        commit_sha="7182240",
        target_root="mlkem::barrett_reduce",
        target_roots=["mlkem::barrett_reduce"],
        toolchain={"primary": "verus 0.2026", "independent": "zf-guard 1.0.0"},
        primary_checker="verus",
        primary_rc=0,
        independent_checker="zf-guard",
        independent_rc=0,
        ndjson_name="verus.log",
        ndjson_sha256=sha256_bytes(b"verification results:: 12 verified, 0 errors\n"),
        raw_bytes=45,
        observed_axioms=[],
        allowed_axioms=[],
    )
    assert rc_verus == 0 and validate_statement_v1(stmt_verus)[0]

    # 9. Phase 2 SMT Alethe receipt validates cleanly
    stmt_smt, rc_smt = build_statement_v1(
        backend="smt-alethe",
        commit_sha="7182240",
        target_root="verus::ml_kem::barrett_reduce_vc",
        target_roots=["verus::ml_kem::barrett_reduce_vc"],
        toolchain={"primary": "cvc5 1.2.1", "independent": "zerofloat-alethe-cli 0.1.0"},
        primary_checker="cvc5",
        primary_rc=0,
        independent_checker="alethe-cli",
        independent_rc=0,
        ndjson_name="barrett_reduce.alethe",
        ndjson_sha256=sha256_bytes(b"(assume a0 true)\n"),
        raw_bytes=16,
        observed_axioms=[],
        allowed_axioms=[],
        additional_checkers=[{"crates": "carcara", "exit_code": 0, "status": "ACCEPT"}],
    )
    assert rc_smt == 0 and validate_statement_v1(stmt_smt)[0]

    print("quorum_receipt_v1.py --self-test: ALL 9 TESTS PASSED")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="ZeroFloat Unified Quorum Receipt (in-toto Statement v1)")
    ap.add_argument("--self-test", action="store_true", help="Run built-in unit tests")
    sub = ap.add_subparsers(dest="cmd")

    p_emit = sub.add_parser("emit-lean4", help="Emit and verify a Lean 4 Quorum Receipt v1")
    p_emit.add_argument("--module", required=True)
    p_emit.add_argument("--roots", required=True)
    p_emit.add_argument("--ndjson", required=True)
    p_emit.add_argument("--zfproof", required=True)
    p_emit.add_argument("--zf-verify", required=True)
    p_emit.add_argument("--lean-axiom-log", required=True)
    p_emit.add_argument("--spec-pin-log", default="")
    p_emit.add_argument("--scan-sources", default="")
    p_emit.add_argument("--pin-files", default="")
    p_emit.add_argument("--expected-spec-pin", default="")
    p_emit.add_argument("--allow-escapes", default="")
    p_emit.add_argument("--lean-exit-code", type=int, default=0)
    p_emit.add_argument("--commit-sha", default="unknown")
    p_emit.add_argument("--lean-toolchain", default="leanprover/lean4:v4.37.0-rc1")
    p_emit.add_argument("--rust-toolchain", default="rustc 1.85.0")
    p_emit.add_argument("--enable-str-lit", action="store_true")
    p_emit.add_argument("--conformance-suite", default="")
    p_emit.add_argument("--conformance-standard", default="")
    p_emit.add_argument("--conformance-passed", action="store_true")
    p_emit.add_argument("--conformance-vectors", type=int, default=0)
    p_emit.add_argument("--conformance-digest", default="")
    p_emit.add_argument("--out", required=True)

    p_guard = sub.add_parser("emit-guard", help="Day-1 zf-guard spec-pinning & escape firewall receipt")
    p_guard.add_argument("--scan-sources", required=True)
    p_guard.add_argument("--pin-files", default="")
    p_guard.add_argument("--expected-spec-pin", default="")
    p_guard.add_argument("--allow-escapes", default="")
    p_guard.add_argument("--target-root", default="")
    p_guard.add_argument("--commit-sha", default="unknown")
    p_guard.add_argument("--out", required=True)

    for sub_name in ("emit-kani", "emit-verus", "emit-lrat"):
        p_rv = sub.add_parser(sub_name, help=f"Emit {sub_name} in-toto Statement v1 receipt + zf-guard")
        p_rv.add_argument("--verifier-log", required=True)
        p_rv.add_argument("--verifier-exit-code", type=int, default=0)
        p_rv.add_argument("--verifier-toolchain", required=True)
        p_rv.add_argument("--harnesses", default="")
        p_rv.add_argument("--scan-sources", required=True)
        p_rv.add_argument("--pin-files", default="")
        p_rv.add_argument("--expected-spec-pin", default="")
        p_rv.add_argument("--allow-escapes", default="")
        p_rv.add_argument("--commit-sha", default="unknown")
        p_rv.add_argument("--out", required=True)

    p_ver = sub.add_parser("verify", help="Verify a Quorum Receipt v1 JSON")
    p_ver.add_argument("receipt")
    p_ver.add_argument("--ndjson", default="")
    p_ver.add_argument("--zfproof", default="")
    p_ver.add_argument("--zf-verify", default="")
    p_ver.add_argument("--enable-str-lit", action="store_true")

    args = ap.parse_args()
    if args.self_test:
        return run_self_test()
    if args.cmd == "emit-lean4":
        return cmd_emit_lean4(args)
    if args.cmd == "emit-guard":
        return cmd_emit_guard(args)
    if args.cmd == "emit-kani":
        return cmd_emit_rust_verifier(args, backend="rust-kani", checker_name="kani")
    if args.cmd == "emit-verus":
        return cmd_emit_rust_verifier(args, backend="rust-verus", checker_name="verus")
    if args.cmd == "emit-lrat":
        return cmd_emit_rust_verifier(args, backend="sat-lrat", checker_name="zf-verify-lrat")
    if args.cmd == "verify":
        return cmd_verify(args)
    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
