# Benchmarks, Verification History & Known Limitations

Detailed benchmark logs, reproducibility notes, and adversarial-audit errata moved out of the top-level [README](../README.md) to keep the front page concise.

---

## 1. Proof-Spine Compression (`tools/sbir-spine/`, `tools/sbir-spine-stream/`)

**Reproducibility caveat for `con-ron` figures:** The `con-ron` logs, input export SHA-256, and `con-ron` commit used in earlier full-corpus runs are not stored in this repository (`aws/run_rh_spine_aws.sh` clones `con-ron` at `HEAD`). Headline statement protection comes from `con-ron --compare` against an independent challenge file; `sbir-spine` itself does not compare statements or axiom sets.

### Full Upstream RH / GRH `lean4export` NDJSON
- **Input:** `1,484,733` declarations (`1,246,110` theorems, `214,241` definitions), `1,065,214,335` expressions, `61.57 GiB` raw (`7.70 GiB` `.zst`), already root-cone pruned.
- **v1 (`rh-full`):** `541,258` decls emitted (`311,022` theorems, `−75.04%`), `1,009,084,797` exprs, `53.9 GiB` raw (`6.74 GiB` `.zst`), `con-ron --jobs=16 --verified --compare` `exit=0` (`918.0 s` check).
- **v2 (`rh-full-v2`):** Added non-pinned `Def` dedup (`214,241 → 196,325`) and post-inline cleanup (`5,403,709` rewrites, `287,753` merged theorems), `999,954,271` exprs (`−6.4%`), `53.4 GiB` raw (`−13.3%`, `6.68 GiB` `.zst`), `con-ron` `exit=0` (`318.3 s` check).
- **v2.1 (`compact_big.rs`):** On the `53,718`-decl `challenge_simplified.ndjson` slice: `53,718 → 10,790` decls (`40,430 → 5,244` theorems), `6,112,233 → 990,084` exprs in `3.50 s`, `con-ron --verified` `exit=0`.
- **v3 (`tools/sbir-spine/`, `21/21` tests):** Added hypothesis-permutation theorem quotienting (Pass 2B), deep normalization (`Eq.rec`/`congrArg`/`Function.comp`/`Prod.fst/snd`/`Proj`, Pass 3B/3C), binder-name-insensitive alpha hash-consing, root-guarded monomorphic inlining (Pass 5C), and `--all-roots`. Full `53,718`-decl slice (`--all-roots`): `7,442,599 → 7,177,175` exprs (`−3.57%`), `405.3 MB → 391.2 MB` (`−3.49%`), `con-ron --verified` `exit=0` on both twins.
- **Out-of-core streaming (`tools/sbir-spine-stream/`, `12/12` tests):** `#![forbid(unsafe_code)]`, zero external crates, lossless 16-byte-aligned `.sbirpack` binary archive (`395.5 MB → 126.1 MB`, `3.14×`, SHA-256 exact roundtrip); `5,000,000`-line scan of `61.57 GiB` `solution.ndjson.zst` at `52,730 lines/s` and **`63.30 MiB` peak compactor RSS**.

---

## 2. Incremental Compilation (`tools/sbir-cas/`, `scripts/silicon_build.py`, `lean/SiliconStrictDeps.lean`)

- **`.sbih` early-cutoff caveat:** `.sbih` is an unelaborated lexical token hash (with `SBIR-EXPORT-v1` transitive closure hashing and `module_name` scoping). It cannot capture all Lean 4 macro-expanded interface changes, and Mathlib/manifest changes do not invalidate the cache. Treat it as a fast-iteration optimization; run a clean rebuild before release.
- **Synthetic 1,000-module / 2,800-edge benchmark (`sbir-cas bench`):** 50 proof-body edits → `50` vs `876` rebuilds (`17.52×`); 50 signature edits → `190` vs `876` (`4.61×`).
- **4-module Lean 4.37 chain (`silicon_build.py`):** Proof-body edit rebuilt 1/4 modules (`3.47×`, `1,262.85 ms`); exported definition edit rebuilt 4/4 (`4,427.04 ms`).
- **`lean/SiliconStrictDeps.lean`:** Measured `70k–84k` loaded constants vs `211–492` referenced (`142.8×–342.7×`, including `~70k` from implicit `import Init`). Cannot detect elaboration-only imports (macros, notations, tactics, `@[simp]`).

---

## 3. Surface `.lean` Source Compression (`scripts/`)

- **Strict kernel-equivalence verifier (`scripts/verify_layer5_strict.py`):** Imports original `.olean`s and compares every public declaration (`ConstantInfo` kind, `levelParams`, `Meta.isDefEq` + structural `Expr` equality on `type`, structural equality on `defnInfo.value`, `@[simp]`/`instance`/`protected` attributes, `public import` preservation, `0` warnings, `{propext, Classical.choice, Quot.sound}` only).
  - **60/60 disjoint `community-rh` modules `STRICT PASS`** (`282` public decls, `0` mismatches): lines `9,586 → 7,040` (`−26.56%`), code lines `8,647 → 6,356` (`−26.49%`), bytes `558,072 → 433,417` (`−22.34%`).
- **Cross-file duplicate-lemma miner (`scripts/mine_duplicate_lemmas.py`):** Scanned `2,159` built-`.olean` RH source files (`559,137` lines, `21,951` theorem/lemma decls) → `66` cross-file structural duplicate clusters (`544` heuristic recoverable lines).
- **Chapter consolidation:** On `14 → 5` merged `community-rh` chapters, stock Lean dropped lines `1,007 → 625`, bytes `63.4 KB → 26.8 KB`, compile time `73.6 s → 23.6 s` (`5/5` `exit=0`).

---

## 4. Known Limitations & Hardening Errata History

Detailed audit logs live in [docs/FORMAL_VERIFICATION_RECEIPTS.md](FORMAL_VERIFICATION_RECEIPTS.md) and [docs/HARDENING_AND_VERIFICATION.md](HARDENING_AND_VERIFICATION.md).

1. **`zf-verify --arena` fragment boundaries:** Supports universe `IMax`, bidirectional CIC `infer_type`/`whnf`/`def_eq` (proof irrelevance, function & structure $\eta$), mutual & nested inductives (including `Lean.Syntax` / `Array Lean.Syntax`), subsingleton index fields, quotients, Merkle-verified `Nat.*` primitives, and opt-in `--enable-str-lit`. Passes `50/54` real Lean 4.37 `Init`/`Std`/`Lean` roots (`0` `REJECT`), failing closed (`exit 2`, `DECLINE`) on step/depth budget exhaustion (`Std.HashMap.insert`, `Std.HashSet.contains`, `String.length`, `Substring.toString`), custom non-standard axioms, or unknown record kinds. See [arena/README.md](../arena/README.md).
2. **Partial checkers (Python & GPU/host C++):** `ref-checker/sbir_ref.py` and `crates/zf-gpu/kernels/sbir_gpu_core.h` validate header/section/Merkle/record structure and check `E_EVAL`/`C_EVAL`/`C_REFL`/`W_NAT_OP`, returning `INCONCLUSIVE` on typing/conversion steps (never silent `ACCEPT`). Live RX 7900 XTX HIP benchmark (`bench/results_rx7900xtx.json`): `10,000` certs in `71.979 ms` (`138,928.8 certs/s`, `2.38×` vs 1T CPU, `0` mismatches, `13/13` quorum receipts).
3. **Formal proofs cover models, not Rust/C99 binaries:** Lean 4.37 (`Init`-only) and Coq 8.18 proofs verify abstract models of the `SBIR` rule set, `EvalVM`, `BigNat`/`CLMUL`/`BitString`/`DyadicCert`, inductive positivity, `SbirWire`, and `LevelNorm` — not extracted code. Kani (`6/6`) verifies `zf-format` (not `zf-core` or `zf-inductive`); CBMC (`14/14`) verifies bounded C99 harnesses (`-DSBIR_BMC_SMALL_BOUNDS`).
4. **2026-11-27 audit errata (all fixed & regression-tested in `zf-mutants`):**
   - **Errata 1 (`RULE_TABLE_v1.md §2a`):** Bound `T_LIT_NAT`/`T_LIT_DYADIC`/`T_LIT_BITSTRING` and `W_NAT_OP` to explicitly declared `DEP_FLAG_BUILTIN` constants with exact types.
   - **Errata 2 (`RULE_TABLE_v1.md §3.5`):** Bound `E_EVAL`/`C_EVAL` `lhs` to equal `rhs` so `C_EVAL` concludes only `rhs ≡ rhs`.
   - **Receipts schema v2:** `sbir_quorum.py verify-receipt` now re-runs available CPU checkers against `receipts/inputs/` and counts `gcc`/`clang` C99 builds as one implementation family (`c99_micro`).
   - **CI hardening (`.github/workflows/ci.yml`):** Pinned Rust 1.85 for tests + `clippy -D warnings`, nightly for Miri, fatal UBSan/ASan, blocking Coq + CBMC + Kani checks.
