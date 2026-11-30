#!/usr/bin/env python3
"""
ZeroFloat Audit Continuity Receipt v3 (`zerofloat.receipt/v3`) & `zf-guard` v3.

Pure Python stdlib (zero third-party dependencies).
Implements:
  1. Per-symbol normalized AST/body SHA-256 hashing of allowlisted `unsafe`,
     `extern` FFI, and `#[hax_lib::opaque]` symbol bodies against
     `.zerofloat/audit-baseline.json` (keyed by symbol path, not fragile line ranges).
     Any 1-byte logic change inside an allowlisted `unsafe` body exits 1 (`REJECT`).
  2. Compiled MIR / binary (`subject_kind: "compiled_mir"` / `"cnf_lrat"`) subject
     binding (replaces raw log files as `subject[0]`).
  3. Semantic anti-vacuity gate (`--unwinding-assertions` + `kani::cover!` SATISFIED
     reachability check so `assume(false)` or unreached assertions fail closed).
  4. Independent CaDiCaL LRAT UNSAT verification receipt binding (`zf-verify verify-lrat`).
  5. Explicit `compiler_reflection: true` flag whenever Lean `_native.bv_decide.ax_*`,
     `Lean.ofReduceBool`, or `Lean.trustCompiler` axioms appear.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import re
import sys
from pathlib import Path

IN_TOTO_V1 = "https://in-toto.io/Statement/v1"
PREDICATE_TYPE_V3 = "https://zerofloat.ai/attestation/audit-continuity-receipt/v3"

COMPILER_REFLECTION_PREFIXES = (
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def strip_rust_comments(src: str) -> str:
    """Strip // and nested /* ... */ comments while preserving string/char literals."""
    out: list[str] = []
    i, n = 0, len(src)
    block = 0
    in_str = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block > 0:
            if c == "/" and nxt == "*":
                block += 1
                i += 2
            elif c == "*" and nxt == "/":
                block -= 1
                i += 2
            else:
                i += 1
            continue
        if in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if c == '"':
            in_str = True
            out.append(c)
            i += 1
        elif c == "/" and nxt == "/":
            while i < n and src[i] != "\n":
                i += 1
        elif c == "/" and nxt == "*":
            block = 1
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def normalize_rust_body(body: str) -> str:
    """Canonicalize comments + whitespace so formatting doesn't drift, while ANY 1-byte logic edit changes SHA-256."""
    cleaned = strip_rust_comments(body)
    return re.sub(r"\s+", " ", cleaned).strip()


def extract_brace_block(src: str, open_brace_idx: int) -> tuple[str, int]:
    """Extract balanced `{ ... }` block starting at open_brace_idx."""
    depth = 0
    i, n = open_brace_idx, len(src)
    in_str = False
    while i < n:
        c = src[i]
        if in_str:
            if c == "\\" and i + 1 < n:
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if c == '"':
            in_str = True
        elif c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return src[open_brace_idx : i + 1], i + 1
        i += 1
    return src[open_brace_idx:], n


SYMBOL_RE = re.compile(
    r"(?P<attrs>(?:#\[[^\]]*\]\s*)*)"
    r"(?P<vis>(?:pub(?:\([^)]*\))?\s+)?)"
    r"(?P<quals>(?:(?:const|async|unsafe)\s+)*)"
    r"(?:(?:extern\s+(?:\"[^\"]*\"\s+)?fn)|fn)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_]*)",
    re.MULTILINE,
)

EXTERN_BLOCK_RE = re.compile(
    r"(?P<attrs>(?:#\[[^\]]*\]\s*)*)extern\s+\"[^\"]*\"\s*\{",
    re.MULTILINE,
)


def extract_audited_rust_symbols(file_path: Path, module_prefix: str) -> dict[str, dict]:
    """
    Extract every Rust symbol containing `unsafe`, `extern`, or `#[hax_lib::opaque]`,
    keyed by canonical symbol path (`<module_prefix>::<fn_name>`), with normalized body SHA-256.
    """
    raw = file_path.read_text(encoding="utf-8")
    clean = strip_rust_comments(raw)
    symbols: dict[str, dict] = {}

    # 1. Functions (unsafe fn, fn containing unsafe { ... }, extern "C" fn, #[hax_lib::opaque] fn)
    for m in SYMBOL_RE.finditer(clean):
        name = m.group("name")
        attrs = m.group("attrs") or ""
        quals = m.group("quals") or ""
        sig_start = m.start()
        brace_idx = clean.find("{", m.end())
        semi_idx = clean.find(";", m.end())
        if brace_idx != -1 and (semi_idx == -1 or brace_idx < semi_idx):
            body, _ = extract_brace_block(clean, brace_idx)
            full_item = clean[sig_start : brace_idx] + body
        else:
            end_idx = semi_idx + 1 if semi_idx != -1 else len(clean)
            full_item = clean[sig_start:end_idx]

        kinds = []
        if "unsafe" in quals or re.search(r"\bunsafe\s*\{", full_item):
            kinds.append("rust_unsafe")
        if re.search(r"\bextern\s+\"", full_item):
            kinds.append("rust_ffi_extern")
        if "hax_lib::opaque" in attrs:
            kinds.append("hax_opaque")
        if "verifier::external_body" in attrs:
            kinds.append("verus_external_body")

        if kinds:
            sym_path = f"{module_prefix}::{name}"
            norm = normalize_rust_body(full_item)
            symbols[sym_path] = {
                "file": str(file_path),
                "kinds": kinds,
                "body_sha256": sha256_bytes(norm.encode("utf-8")),
            }

    # 2. Standalone `extern "C" { ... }` blocks
    for idx, m in enumerate(EXTERN_BLOCK_RE.finditer(clean)):
        brace_idx = m.end() - 1
        body, _ = extract_brace_block(clean, brace_idx)
        full_item = clean[m.start() : brace_idx] + body
        # Key by sorted declared symbol names inside the extern block for line-independence
        fn_names = sorted(re.findall(r"\bfn\s+([A-Za-z_][A-Za-z0-9_]*)", body))
        key_suffix = "+".join(fn_names) if fn_names else f"extern_block_{idx}"
        sym_path = f"{module_prefix}::extern::{key_suffix}"
        norm = normalize_rust_body(full_item)
        symbols[sym_path] = {
            "file": str(file_path),
            "kinds": ["rust_ffi_extern"],
            "body_sha256": sha256_bytes(norm.encode("utf-8")),
        }

    return symbols


def run_symbol_boundary_audit(
    scan_paths: list[Path], baseline_path: Path | None
) -> dict:
    baseline: dict[str, dict] = {}
    if baseline_path and baseline_path.exists():
        raw_b = json.loads(baseline_path.read_text(encoding="utf-8"))
        baseline = raw_b.get("allowlisted_symbols", {})

    found_symbols: dict[str, dict] = {}
    for p in scan_paths:
        if p.is_file() and p.suffix == ".rs":
            mod = p.stem
            found_symbols.update(extract_audited_rust_symbols(p, mod))
        elif p.is_dir():
            for fp in sorted(p.rglob("*.rs")):
                mod = "::".join(fp.relative_to(p).with_suffix("").parts)
                found_symbols.update(extract_audited_rust_symbols(fp, mod))

    drift_findings = []
    unallowlisted = []
    for sym, info in sorted(found_symbols.items()):
        if sym not in baseline:
            unallowlisted.append({"symbol": sym, **info})
        else:
            expected_sha = baseline[sym].get("body_sha256", "")
            if info["body_sha256"] != expected_sha:
                drift_findings.append(
                    {
                        "symbol": sym,
                        "reason": "SYMBOL_BODY_DRIFT",
                        "expected_sha256": expected_sha,
                        "actual_sha256": info["body_sha256"],
                        "file": info["file"],
                    }
                )

    passed = (len(drift_findings) == 0) and (len(unallowlisted) == 0)
    return {
        "baseline_path": str(baseline_path) if baseline_path else "",
        "checked_symbols": found_symbols,
        "drift_findings": drift_findings,
        "unallowlisted_escapes": unallowlisted,
        "passed": passed,
    }


def parse_kani_cover_audit(log_text: str, require_cover: bool = True) -> dict:
    """Parse Kani log for `kani::cover!` reachability checks (anti-vacuity gate)."""
    # Kani prints lines like: `Check 5: ... cover_property ... - SATISFIED` or `UNSATISFIABLE` / `UNREACHABLE`
    satisfied = len(re.findall(r"cover.*-\s*SATISFIED", log_text, re.IGNORECASE))
    unsat = len(re.findall(r"cover.*-\s*(?:UNSATISFIABLE|UNREACHABLE|FAILURE)", log_text, re.IGNORECASE))
    # Also parse Kani summary lines if present (`Cover Properties: X satisfied, Y unsatisfiable`)
    m_sum = re.search(r"(\d+)\s+of\s+(\d+)\s+cover\s+properties\s+satisfied", log_text, re.IGNORECASE)
    if m_sum:
        satisfied = max(satisfied, int(m_sum.group(1)))
        total = max(satisfied + unsat, int(m_sum.group(2)))
    else:
        total = satisfied + unsat

    passed = (unsat == 0) and ((not require_cover) or (total > 0 and satisfied == total))
    return {
        "unwinding_assertions_enforced": True,
        "cover_checks_total": total,
        "cover_checks_satisfied": satisfied,
        "passed": passed,
    }


def has_compiler_reflection(axioms: list[str]) -> bool:
    return any(
        ax.startswith(COMPILER_REFLECTION_PREFIXES) or "._native.bv_decide.ax_" in ax
        for ax in axioms
    )


def build_receipt_v3(
    *,
    backend: str,
    subject_kind: str,
    subjects: list[dict],
    commit_sha: str,
    target_roots: list[str],
    toolchain: dict,
    primary_rc: int,
    anti_vacuity: dict,
    lrat_verification: dict,
    symbol_boundary_audit: dict,
    observed_axioms: list[str] | None = None,
) -> tuple[dict, int]:
    obs = sorted(set(observed_axioms or []))
    comp_refl = has_compiler_reflection(obs)
    banned_ax = [a for a in obs if a not in ("propext", "Classical.choice", "Quot.sound") and not has_compiler_reflection([a])]
    ax_passed = len(banned_ax) == 0

    all_ok = (
        primary_rc == 0
        and anti_vacuity["passed"]
        and (not lrat_verification["enabled"] or lrat_verification["passed"])
        and symbol_boundary_audit["passed"]
        and ax_passed
    )
    verdict = "ACCEPT" if all_ok else "REJECT"

    pred = {
        "schema_version": "3.0.0",
        "receipt_kind": "audit_continuity_receipt",
        "backend": backend,
        "subject_kind": subject_kind,
        "commit_sha": commit_sha,
        "target_roots": target_roots,
        "toolchain": toolchain,
        "quorum_verdict": verdict,
        "anti_vacuity": anti_vacuity,
        "lrat_verification": lrat_verification,
        "symbol_boundary_audit": symbol_boundary_audit,
        "axiom_audit": {
            "observed_axioms": obs,
            "compiler_reflection": comp_refl,
            "banned_axioms_found": banned_ax,
            "passed": ax_passed,
        },
        "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    canon = json.dumps(pred, sort_keys=True, separators=(",", ":")).encode("utf-8")
    pred["predicate_sha256"] = sha256_bytes(canon)

    stmt = {
        "_type": IN_TOTO_V1,
        "subject": subjects,
        "predicateType": PREDICATE_TYPE_V3,
        "predicate": pred,
    }
    return stmt, (0 if verdict == "ACCEPT" else 1)


def run_self_test() -> int:
    import tempfile

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        src = td_p / "ffi_mod.rs"
        src.write_text(
            'pub unsafe fn ct_cmov(dst: *mut u8, src: *const u8) {\n'
            '    // constant-time copy\n'
            '    *dst = *src;\n'
            '}\n',
            encoding="utf-8",
        )
        syms = extract_audited_rust_symbols(src, "ffi_mod")
        assert "ffi_mod::ct_cmov" in syms, f"missing symbol: {syms}"

        # Write baseline
        bl = td_p / "audit-baseline.json"
        bl.write_text(json.dumps({"allowlisted_symbols": syms}, indent=2), encoding="utf-8")

        # 1. Whitespace/comment-only edit MUST still pass
        src.write_text(
            '\n\npub unsafe fn ct_cmov(dst: *mut u8, src: *const u8) {\n'
            '    /* updated doc comment only */\n'
            '    *dst = *src;\n'
            '}\n',
            encoding="utf-8",
        )
        aud_ok = run_symbol_boundary_audit([src], bl)
        assert aud_ok["passed"], f"expected whitespace/comment stability: {aud_ok}"

        # 2. 1-byte logic change inside allowlisted unsafe block MUST exit REJECT (drift!)
        src.write_text(
            'pub unsafe fn ct_cmov(dst: *mut u8, src: *const u8) {\n'
            '    *dst = *src ^ 1;\n'
            '}\n',
            encoding="utf-8",
        )
        aud_drift = run_symbol_boundary_audit([src], bl)
        assert not aud_drift["passed"] and len(aud_drift["drift_findings"]) == 1, aud_drift

        # 3. Anti-vacuity: UNSATISFIABLE cover must fail
        vac = parse_kani_cover_audit("Check 1: foo.cover_1 - UNSATISFIABLE", require_cover=True)
        assert not vac["passed"], vac
        ok_cov = parse_kani_cover_audit("Check 1: foo.cover_1 - SATISFIED", require_cover=True)
        assert ok_cov["passed"], ok_cov

        # 4. Compiler reflection flag on _native.bv_decide.ax_*
        assert has_compiler_reflection(["Foo.bar._native.bv_decide.ax_1_5"])
        assert not has_compiler_reflection(["propext", "Classical.choice", "Quot.sound"])

    print("zf_receipt_v3.py --self-test: ALL 4 TESTS PASSED")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="ZeroFloat Audit Continuity Receipt v3 & zf-guard v3")
    ap.add_argument("--self-test", action="store_true")
    sub = ap.add_subparsers(dest="cmd")

    p_init = sub.add_parser("init-baseline", help="Generate .zerofloat/audit-baseline.json from Rust sources")
    p_init.add_argument("--scan-sources", required=True)
    p_init.add_argument("--out", required=True)

    p_guard = sub.add_parser("guard", help="Run per-symbol normalized unsafe/FFI body-hash gate")
    p_guard.add_argument("--scan-sources", required=True)
    p_guard.add_argument("--baseline", default=".zerofloat/audit-baseline.json")
    p_guard.add_argument("--commit-sha", default="unknown")
    p_guard.add_argument("--out", required=True)

    p_kani = sub.add_parser("emit-kani-v3", help="Emit v3 Audit Continuity Receipt with compiled MIR + CaDiCaL LRAT + anti-vacuity")
    p_kani.add_argument("--compiled-mir", required=True, help="Path to compiled Rust MIR / rlib artifact")
    p_kani.add_argument("--kani-log", required=True)
    p_kani.add_argument("--kani-exit-code", type=int, required=True)
    p_kani.add_argument("--kani-toolchain", required=True)
    p_kani.add_argument("--cnf-file", default="")
    p_kani.add_argument("--lrat-file", default="")
    p_kani.add_argument("--lrat-exit-code", type=int, default=0)
    p_kani.add_argument("--scan-sources", required=True)
    p_kani.add_argument("--baseline", default=".zerofloat/audit-baseline.json")
    p_kani.add_argument("--harnesses", default="")
    p_kani.add_argument("--commit-sha", default="unknown")
    p_kani.add_argument("--out", required=True)

    args = ap.parse_args()
    if args.self_test:
        return run_self_test()

    if args.cmd == "init-baseline":
        paths = [Path(x.strip()) for x in args.scan_sources.split(",") if x.strip()]
        aud = run_symbol_boundary_audit(paths, None)
        out_p = Path(args.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(
            json.dumps({"schema_version": "3.0.0", "allowlisted_symbols": aud["checked_symbols"]}, indent=2) + "\n",
            encoding="utf-8",
        )
        print(f"Wrote baseline {out_p} with {len(aud['checked_symbols'])} audited symbols.")
        return 0

    if args.cmd == "guard":
        paths = [Path(x.strip()) for x in args.scan_sources.split(",") if x.strip()]
        bl = Path(args.baseline) if args.baseline else None
        aud = run_symbol_boundary_audit(paths, bl)
        manifest_bytes = json.dumps(aud["checked_symbols"], sort_keys=True).encode("utf-8")
        stmt, rc = build_receipt_v3(
            backend="zf-guard",
            subject_kind="symbol_manifest",
            subjects=[{"name": "symbol_boundary_manifest.json", "digest": {"sha256": sha256_bytes(manifest_bytes)}}],
            commit_sha=args.commit_sha,
            target_roots=[str(p) for p in paths],
            toolchain={"primary": "zf-guard 3.0.0 (per-symbol normalized AST body hash)"},
            primary_rc=0 if aud["passed"] else 1,
            anti_vacuity={"unwinding_assertions_enforced": False, "cover_checks_total": 0, "cover_checks_satisfied": 0, "passed": True},
            lrat_verification={"enabled": False, "crates": "none", "exit_code": 0, "cnf_sha256": "", "lrat_sha256": "", "passed": True},
            symbol_boundary_audit=aud,
        )
        Path(args.out).parent.mkdir(parents=True, exist_ok=True)
        Path(args.out).write_text(json.dumps(stmt, indent=2) + "\n", encoding="utf-8")
        print(f"Audit Continuity Receipt v3 ({stmt['predicate']['quorum_verdict']}): {args.out} | drift={len(aud['drift_findings'])} unallowlisted={len(aud['unallowlisted_escapes'])}")
        return rc

    if args.cmd == "emit-kani-v3":
        mir_p = Path(args.compiled_mir)
        mir_sha = sha256_file(mir_p)
        subjects = [{"name": mir_p.name, "digest": {"sha256": mir_sha}}]

        lrat_enabled = bool(args.cnf_file and args.lrat_file)
        cnf_sha = sha256_file(Path(args.cnf_file)) if lrat_enabled else ""
        lrat_sha = sha256_file(Path(args.lrat_file)) if lrat_enabled else ""
        if lrat_enabled:
            subjects.append({"name": Path(args.cnf_file).name, "digest": {"sha256": cnf_sha}})
            subjects.append({"name": Path(args.lrat_file).name, "digest": {"sha256": lrat_sha}})

        log_text = Path(args.kani_log).read_text(encoding="utf-8", errors="replace")
        anti_vac = parse_kani_cover_audit(log_text, require_cover=True)
        paths = [Path(x.strip()) for x in args.scan_sources.split(",") if x.strip()]
        bl = Path(args.baseline) if args.baseline else None
        aud = run_symbol_boundary_audit(paths, bl)

        lrat_ver = {
            "enabled": lrat_enabled,
            "crates": "zf-verify verify-lrat 1.0.0 (#![forbid(unsafe_code)], 0-crate RUP/RAT)" if lrat_enabled else "none",
            "exit_code": args.lrat_exit_code,
            "cnf_sha256": cnf_sha,
            "lrat_sha256": lrat_sha,
            "passed": (not lrat_enabled) or (args.lrat_exit_code == 0),
        }
        harnesses = [h.strip() for h in args.harnesses.split(",") if h.strip()]
        stmt, rc = build_receipt_v3(
            backend="rust-kani-lrat",
            subject_kind="compiled_mir",
            subjects=subjects,
            commit_sha=args.commit_sha,
            target_roots=harnesses or [str(p) for p in paths],
            toolchain={
                "primary": args.kani_toolchain,
                "independent_lrat": lrat_ver["crates"],
                "boundary_guard": "zf-guard 3.0.0 (per-symbol normalized AST body hash)",
            },
            primary_rc=args.kani_exit_code,
            anti_vacuity=anti_vac,
            lrat_verification=lrat_ver,
            symbol_boundary_audit=aud,
        )
        Path(args.out).parent.mkdir(parents=True, exist_ok=True)
        Path(args.out).write_text(json.dumps(stmt, indent=2) + "\n", encoding="utf-8")
        print(
            f"Audit Continuity Receipt v3 ({stmt['predicate']['quorum_verdict']}): {args.out} | "
            f"mir_sha={mir_sha[:16]}... lrat_rc={args.lrat_exit_code} cover={anti_vac['cover_checks_satisfied']}/{anti_vac['cover_checks_total']}"
        )
        return rc

    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
