# ZeroFloat Core (`zf-core`)

**Zero slack between your code and your proof.**

`zf-core` is the Apache-2.0 open-core verification engine behind [ZeroFloat](https://zerofloat.ai). It compiles and checks formal proofs, bounded model checks, SAT/SMT proof certificates, and Lean 4 kernel exports into cryptographically bound **`zerofloat.receipt/v3` Audit Continuity Receipts** — tying every verification claim directly to the compiled artifact (`compiled_mir`), live solver certificate (`lrat`), anti-vacuity coverage (`kani::cover!`), and per-symbol `unsafe` body hashes.

## Quickstart (GitHub Actions)

Drop ZeroFloat into any Rust, C, or Lean 4 repository in 6 lines:

```yaml
- uses: zerofloatai/zf-core@v1
  with:
    backend: kani        # guard | kani | verus | lrat | lean4
    target: demos/mlkem_rust_kani
    receipt-out: mlkem_v3_audit_continuity.intoto.json
    fail-on-drift: true
```

## Architecture & Crates (`#![forbid(unsafe_code)]`)

| Crate / Component | Purpose |
| :--- | :--- |
| **`crates/zf-verify`** (`zf-verify`) | Clean-room, zero-dependency Rust CLI & arena CIC kernel (`--arena`), plus clean-room **LRAT (RUP + RAT)** SAT proof checker (`zf-verify verify-lrat`). |
| **`crates/zf-core`** | Core `no_std`-compatible CIC typechecker & kernel primitives. |
| **`crates/zf-format`** | Compact binary/NDJSON proof certificate encoding (`.zfc`). |
| **`crates/zf-inductive`** | Inductive type & projection checking guards (`Expr.proj` arity, index, and structure-match enforcement). |
| **`crates/zf-mutants`** | Mutation-testing harness for negative-gate verification. |
| **`quorum/zf_receipt_v3.py`** | `zerofloat.receipt/v3` in-toto Audit Continuity Receipt generator & quorum verifier. |
| **`spec/ZEROFLOAT_RECEIPT_v3.schema.json`** | Canonical JSON Schema for `zerofloat.receipt/v3`. |
| **`lean/ZeroFloat/`** | Lean 4 exporter & demo harnesses (`ZeroFloat.Demos.*`). |

## Adversarial Self-Audit & Scorecard

Every release of `zf-verify` is audited against adversarial Lean 4 kernel regression cases (including forged `Expr.proj` payloads from `lean4#14576` & `lean4#16730`), negative-gate mutation/vacuity/drift tests, and real Lean 4.37.0 standard-library exports (up to `Std.HashMap.insert`, 8.99 MB / 2,241 declarations).

- **Full machine-readable scorecard:** [`docs/LEAN_CORE_AUDIT_SCORECARD_v3.json`](docs/LEAN_CORE_AUDIT_SCORECARD_v3.json)
- **Hardening & verification notes:** [`docs/HARDENING_AND_VERIFICATION.md`](docs/HARDENING_AND_VERIFICATION.md)

## Open-Core Boundary & License

- **Apache-2.0 Open Core (`zerofloatai/zf-core`):** All standalone verifiers (`zf-verify`, `zf-core`, `zf-format`, `zf-inductive`, `zf-mutants`), the `zerofloat.receipt/v3` schema & quorum CLI, GitHub Action (`action.yml`), and Lean 4 demos are licensed under **Apache-2.0** (see [`LICENSE`](LICENSE)).
- **Managed Cloud & Enterprise (private):** Multi-repo continuous audit dashboards, hosted quorum signing, SOC2/compliance retention, and managed verification runners are operated separately at [zerofloat.ai](https://zerofloat.ai) and are not part of this repository.
