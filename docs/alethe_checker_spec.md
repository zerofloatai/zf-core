# Phase 2 Specification: Clean-Room Rust `Alethe` SMT Proof-Certificate Checker (`alethe-cli`)

> **Status:** Phase 2 Engineering Specification (Months 6–12)  
> **Unified Receipt Schema:** `in-toto` Statement v1 (`https://zerofloat.ai/attestation/quorum-receipt/v1`, `backend: "smt-alethe"`)  
> **Target Qualification Profile:** `DO-178C` / `DO-333` (Formal Methods Supplement) / `DO-330` `TQL-5` Verification Tool  

---

## 1. Strategic Context & Ecosystem Positioning

Industrial formal-verification toolchains—**Verus** (Rust), **Kani** (Rust), **SPARK / GNATprove** (Ada / avionics), **Frama-C / WP** (C), **F\*** (PQC / HACL\*), and **Dafny**—discharge thousands of verification conditions (VCs) by invoking large C++ SMT solvers (`cvc5`, `Z3`, `Alt-Ergo`, `Bitwuzla`), each totaling ~200k–500k+ LOC with a documented history of soundness bugs.

Qualifying an entire C++ SMT solver under `DO-178C` / `DO-330` is prohibitively expensive. Qualifying a **small, memory-safe, zero-dependency, fail-closed proof-certificate checker** as a `TQL-5` verification tool is orders of magnitude cheaper and eliminates single-solver trust.

### Existing Ecosystem Checkers & Why ZeroFloat Differentiates

| Checker | Language / Ecosystem | Proof Format | Tradeoff Relative to Regulated `TQL-5` CI |
|---|---|---|---|
| **Carcara** | Rust (open-source, full crate tree) | Alethe (`cvc5`, `veriT`) | Broad rule coverage and elaboration, but carries a substantial external crate dependency tree and elaboration surface area that complicates `TQL-5` supply-chain auditing. |
| **Ethos** | C++ (`cvc5` ecosystem) | CPC / Eunoia (`cvc5`) | Authoritative for `cvc5`'s native Cooperation Proof Calculus, but written in C++ (non-memory-safe TCB) and coupled to `cvc5`'s internal calculus. |
| **Z3 Native Proofs** | C++ (`Z3`) | Z3 internal proof terms | **Important constraint:** `Z3` does **not** natively emit clean standard Alethe proofs out of the box. Workloads targeting `Z3` must either dispatch proof-producing runs to `cvc5` (`--produce-proofs --proof-format-mode=alethe`) or pass through a separate untrusted proof-reconstruction / translation step prior to checking. |

### ZeroFloat's Two-Pronged Phase 2 Architecture

ZeroFloat does **not** attempt to re-implement every heuristic elaboration rule in `Carcara` or `Ethos`. Instead, Phase 2 delivers:

1. **Minimal `TQL-5`-Oriented Clean-Room Subset Checker (`alethe-cli`):**
   - `#![forbid(unsafe_code)]`, **zero external crates** (Rust `std` / `core` only), **float-free** (exact arbitrary-precision integer & rational arithmetic over `u64` limbs—reusing `zf-core`'s exact-arithmetic discipline).
   - Verifies a **strict, well-defined core subset of Alethe** (`QF_UF`, `QF_LIA`, `QF_BV`, propositional resolution, and scoped subproofs) with **explicit fail-closed `DECLINE (2)`** on any unsupported rule, `trust` step, or resource budget exhaustion.
   - Minimizes TCB LoC and eliminates third-party crate supply-chain exposure for `DO-178C` / `DO-333` / `DO-330` `TQL-5` qualification packages.
2. **Multi-Checker Quorum Orchestration (`in-toto` Statement v1 / DSSE):**
   - Runs `cvc5` (primary solver) + `alethe-cli` (clean-room TCB) + optional independent ecosystem checkers (`Carcara` and/or `Ethos`) in parallel.
   - Emits the **exact same `in-toto` Statement v1 Quorum Receipt** (`spec/QUORUM_RECEIPT_v1.schema.json`, `backend: "smt-alethe"`) used by Phase 1 Lean 4 CI, enabling uniform SLSA Build L3 / DSSE / GitHub Artifact Attestation archiving across Lean 4, Rust (`Verus`/`Kani`), Ada (`SPARK`), C (`Frama-C`), and `F*`.

---

## 2. Trust Boundary & Fail-Closed Exit Discipline

Identical to `zf-verify --arena`, `alethe-cli` enforces a strict three-valued exit contract:

| Exit Code | Status | Semantics |
|---|---|---|
| `0` | `ACCEPT` | Problem file (`SMT-LIB2`) and Alethe proof certificate parsed cleanly; every `assume` matches a declared problem assertion; every `step` is verified by a supported sound rule with zero `trust` steps; the final step derives the empty clause `(cl)` (`false`) in the root scope. |
| `1` | `REJECT` | Syntactically malformed input, unbound symbol/step reference, sort mismatch, invalid rule application, non-empty final clause, or tampered digest. |
| `2` | `DECLINE` | Valid syntax, but proof uses an unsupported Alethe rule, a `trust` / `hole` step, an unsupported SMT theory (e.g., `QF_FP`, non-linear real arithmetic), or exceeds deterministic step/term/memory budgets. **Never silently promoted to `ACCEPT`.** |

### Explicit Policy on `trust` and `hole` Steps
- By default, **any `trust` or `hole` step returns `DECLINE (2)`** and fails quorum certification.
- Any future opt-in audit mode must record every `trust` step explicitly in `predicate.banned_axiom_audit.unknown_axioms_found`, causing `banned_axiom_audit.passed = false` and blocking `quorum_verdict = "ACCEPT"`.

---

## 3. Input Format & Arena Data Model

`alethe-cli` takes two inputs:
1. **Problem Statement (`.smt2`):** Original SMT-LIB2 benchmark containing `set-logic`, `declare-sort`, `declare-fun` / `declare-const`, `define-fun`, and `assert` commands (ending in `(check-sat)`).
2. **Proof Certificate (`.alethe`):** Alethe proof stream emitted by `cvc5` (`--proof-format-mode=alethe --proof-granularity=dsl-rewrite` or `--proof-alethe-res-pivots`).

### Arena Interning & Memory Safety
- **Zero-recursion S-expression lexer/parser:** Explicit work-stack parser rejecting nesting depth `> max_depth` (default `4096`) with `DECLINE (2)`.
- **Hash-consed Term Arena (`TermId = u32`):** All SMT-LIB2 sorts and terms (including `let`-bindings and Alethe `@pN` term-sharing annotations) are interned into a flat `Vec<TermNode>` with structural sharing (`O(1)` syntactic equality via `TermId` comparison).
- **Deterministic Resource Caps:** Configurable `--max-terms`, `--max-steps`, `--max-clause-len`, and `--max-int-bits` flags; exceeding any cap returns `DECLINE (2)` deterministically.
- **Zero Floating-Point Arithmetic:** All arithmetic checks (`la_generic`, `lia_generic`, `la_totality`, `la_disequality`) use exact big-integer / exact rational (`BigInt`, `BigRat`) arithmetic implemented in pure `#![forbid(unsafe_code)]` Rust.

---

## 4. Scoped Context Stack (`assume`, `step`, `anchor`)

Alethe proofs use lexical subproof scopes introduced by `(anchor :step tN :args (...))`:

1. **Root Scope (`depth = 0`):**
   - `assume` commands MUST match an `(assert φ)` from the `.smt2` problem file (exact `TermId` match after `define-fun` expansion). Any `assume` not present in the problem file is `REJECT (1)`.
2. **Subproof Scope (`anchor`):**
   - Pushes a new frame onto the scope stack containing local variable bindings (`(x Sort)`), variable substitutions (`(:= x t)`), and local assumptions introduced by `assume` inside the subproof.
   - Steps inside the subproof may reference premises from enclosing scopes or earlier steps in the same subproof, never from sibling or closed subproofs.
   - Closing the subproof (`step tN ... :rule subproof` / `bind` / `let` / `onepoint`) pops the frame and discharges local assumptions into the conclusion clause.
3. **Final Soundness Condition:**
   - Proof MUST close all open `anchor` scopes (`depth == 0`) and conclude the empty clause `(cl)` with zero undischarged local assumptions.

---

## 5. Phase 2A Core Rule Subset (Target VCs: `Verus`, `Kani`, `SPARK`, `Frama-C`)

To cover high-assurance Rust/C/Ada verification conditions while keeping the TCB under ~8k–12k LoC, Phase 2A targets four core theories:

| Category | Supported Alethe Rules (Phase 2A) | Verification Method |
|---|---|---|
| **Propositional & Resolution** | `true`, `false`, `not_not`, `and`, `not_and`, `or`, `not_or`, `implies`, `not_implies1`, `not_implies2`, `equiv1`, `equiv2`, `not_equiv1`, `not_equiv2`, `ite1`, `ite2`, `and_pos`, `and_neg`, `or_pos`, `or_neg`, `implies_pos`, `implies_neg`, `resolution`, `th_resolution`, `contraction`, `reordering`, `equiv_simplify`, `and_simplify`, `or_simplify`, `not_simplify` | Linear clause scanning over `TermId` literals; explicit pivot verification (`--proof-alethe-res-pivots`) or unique-pivot resolution. |
| **Equality & Congruence (`QF_UF`)** | `refl`, `symm`, `trans`, `cong`, `eq_reflexive`, `eq_transitive`, `eq_congruent`, `eq_congruent_pred`, `distinct_elim` | Direct `TermId` equality and argument-wise congruence matching. |
| **Linear Integer Arithmetic (`QF_LIA`)** | `la_generic` (Farkas lemma certificates with explicit rational multipliers in `:args`), `la_disequality`, `la_totality`, `la_tautology`, `la_mult_pos`, `la_mult_neg`, `lia_generic` (cutting-plane / Gomory / branch-and-bound leaves), `ac_simp` | Exact `BigInt` / `BigRat` linear combination verification: verify $\sum_i \lambda_i (a_i \cdot x \le b_i)$ yields $0 \le c$ with $c < 0$ (or $0 < 0$). |
| **Bitvectors (`QF_BV`)** | `bv_bitblast` (bit-blasting definitions for `bvadd`, `bvsub`, `bvand`, `bvor`, `bvxor`, `bvnot`, `bvult`, `bvule`, `concat`, `extract`, `zero_extend`, `sign_extend`), `bv_size_reduce`, `bitblast_step` | Exact finite-width Boolean circuit / CNF equivalence checks over `TermId` bit-slices (zero floating-point). |
| **Subproofs & Binding** | `subproof`, `bind`, `sko_ex`, `sko_forall`, `forall_inst` (ground instantiation) | Lexical scope stack discharge + capture-avoiding substitution on `TermId` DAG. |

Any rule outside the verified table (or any `lia_generic` step lacking an explicit Farkas / cutting-plane witness) returns `DECLINE (2)` fail-closed.

---

## 6. Unified `in-toto` Statement v1 Receipt Mapping (`backend: "smt-alethe"`)

`alethe-cli` integrates directly with `quorum/quorum_receipt_v1.py` and `spec/QUORUM_RECEIPT_v1.schema.json`:

```json
{
  "_type": "https://in-toto.io/Statement/v1",
  "subject": [
    { "name": "barrett_reduce_vc.alethe", "digest": { "sha256": "<alethe_sha256>" } }
  ],
  "predicateType": "https://zerofloat.ai/attestation/quorum-receipt/v1",
  "predicate": {
    "schema_version": "1.0.0",
    "backend": "smt-alethe",
    "commit_sha": "<git_sha>",
    "target_root": "verus::ml_kem::barrett_reduce_vc",
    "target_roots": ["verus::ml_kem::barrett_reduce_vc"],
    "toolchain": {
      "primary": "cvc5 1.2.1 (--produce-proofs --proof-format-mode=alethe)",
      "independent": "zerofloat-alethe-cli 0.1.0 (rustc 1.85.0, #![forbid(unsafe_code)], 0 crates)"
    },
    "quorum_verdict": "ACCEPT",
    "dual_kernel_verdicts": {
      "primary": { "checker": "cvc5", "exit_code": 0, "status": "ACCEPT" },
      "independent": { "checker": "alethe-cli", "exit_code": 0, "status": "ACCEPT" },
      "additional_checkers": [
        { "checker": "carcara", "exit_code": 0, "status": "ACCEPT" }
      ]
    },
    "ndjson_sha256": "<alethe_sha256>",
    "sbirc_sha256": "",
    "raw_bytes": 18432,
    "sbirc_bytes": 0,
    "compression_ratio": 0.0,
    "allowed_axioms": [],
    "banned_axiom_audit": {
      "passed": true,
      "observed_axioms": [],
      "banned_patterns": ["trust", "hole"],
      "banned_axioms_found": [],
      "unknown_axioms_found": []
    }
  }
}
```

### DSSE & SLSA Build L3 Integration
Because the receipt is a standard `in-toto` Statement v1 JSON document, CI pipelines can sign it directly with `cosign attest`, `actions/attest-build-provenance`, or an air-gapped HSM DSSE signer without any custom wrapper format.

---

## 7. Phased Implementation Plan & Verification Gate

1. **Milestone 2.1 (Parser + Propositional/UF Core):** Implement zero-dependency S-expression parser, `TermId` arena, scope stack, and `QF_UF` + resolution rules under `crates/alethe-core/` (`#![forbid(unsafe_code)]`, `cargo +1.85.0 clippy -- -D warnings`, Miri clean, Kani panic-freedom harness on parser).
2. **Milestone 2.2 (`QF_LIA` + `QF_BV`):** Add exact `BigInt`/`BigRat` Farkas checker (`la_generic`) and bit-blasting verifier (`QF_BV`), differential-tested against `Carcara` on 1,000+ `cvc5`-emitted Alethe proofs from `Verus`/`Kani`/`SPARK` benchmarks (`0` false accepts).
3. **Milestone 2.3 (Quorum CI & `TQL-5` Traceability):** Wire reusable `.github/workflows/zerofloat-smt-quorum-ci.yml` running `cvc5` → `alethe-cli` (+ optional `Carcara`/`Ethos` quorum) → `in-toto` Statement v1 receipt, accompanied by a requirement-to-test traceability matrix for `DO-330` `TQL-5`.
