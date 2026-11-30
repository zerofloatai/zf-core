/-
  ZeroFloat Phase 1 Real-World Kill-Test Probe: `Std.Tactic.BVDecide` (`bv_decide`)
  Exercises Lean 4.37's bit-blasting SAT tactic (`bv_decide`, backed by CaDiCaL +
  LRAT checking via `Lean.ofReduceBool` / `Lean.trustCompiler`) on PQC/SHA-3-style
  `BitVec 32` and `BitVec 64` identities, so our cloud kill-test can empirically
  record `zf-verify --arena`'s exact rejection signature and transitive footprint.
-/

import Std.Tactic.BVDecide

namespace ZeroFloat.Demos.BvDecideKillTest

/-- SHA-3 / Keccak lane XOR involution on 64-bit words via `bv_decide`. -/
theorem keccak_xor_inv (a b : BitVec 64) : (a ^^^ b) ^^^ b = a := by
  bv_decide

/-- Bitwise mask & shift identity typical of ML-KEM / NTT packing via `bv_decide`. -/
theorem mlkem_coeff_mask_id (x : BitVec 32) : (x &&& 0xFFF#32) &&& 0xFFF#32 = x &&& 0xFFF#32 := by
  bv_decide

end ZeroFloat.Demos.BvDecideKillTest
