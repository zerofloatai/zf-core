/-
  ZeroFloat.Verify
  Top-level entry point for Tier 2 (Mechanized Metatheory & Arithmetic Soundness):
  - `ZeroFloat.Verify.LevelSoundness`
  - `ZeroFloat.Verify.BigNatSoundness`
  - `ZeroFloat.Verify.BigNatOpsSoundness`
  - `ZeroFloat.Verify.SbirSoundness`
  - `ZeroFloat.Verify.ClmulSoundness`
  - `ZeroFloat.Verify.BitStringSoundness`
  - `ZeroFloat.Verify.EvalVMFullSoundness`
  - `ZeroFloat.Primitives.DyadicBall`
  - `ZeroFloat.Verify.DyadicCertSoundness`
  - `ZeroFloat.Verify.SbirWireSoundness`
  - `ZeroFloat.Verify.LevelNormSoundness`
-/

import ZeroFloat.Verify.LevelSoundness
import ZeroFloat.Verify.BigNatSoundness
import ZeroFloat.Verify.BigNatOpsSoundness
import ZeroFloat.Verify.SbirSoundness
import ZeroFloat.Verify.ClmulSoundness
import ZeroFloat.Verify.BitStringSoundness
import ZeroFloat.Verify.EvalVMFullSoundness
import ZeroFloat.Primitives.DyadicBall
import ZeroFloat.Verify.DyadicCertSoundness
import ZeroFloat.Verify.BigNatNumberTheorySoundness
import ZeroFloat.Verify.InductivePositivitySoundness
import ZeroFloat.Verify.SbirWireSoundness
import ZeroFloat.Verify.LevelNormSoundness

#print axioms ZeroFloat.Verify.Level.levelEq_sound
#print axioms ZeroFloat.Verify.Level.imax_zero_right
#print axioms ZeroFloat.Verify.Level.imax_one_left
#print axioms ZeroFloat.Verify.Level.imax_succ_succ
#print axioms ZeroFloat.Verify.Level.imax_imax_zero
#print axioms ZeroFloat.Verify.Level.implies_congr
#print axioms ZeroFloat.Verify.BigNat.toNat_normalize
#print axioms ZeroFloat.Verify.BigNat.canonical_normalize
#print axioms ZeroFloat.Verify.BigNat.toNat_addLimbs
#print axioms ZeroFloat.Verify.BigNat.toNat_mulLimbs
#print axioms ZeroFloat.Verify.BigNat.verifyDivMod_sound
#print axioms ZeroFloat.Verify.BigNat.clmul_zero_left
#print axioms ZeroFloat.Verify.BigNat.clmul_zero_right
#print axioms ZeroFloat.Verify.BigNat.canonical_toNat_inj
#print axioms ZeroFloat.Verify.BigNat.eqLimbs_iff
#print axioms ZeroFloat.Verify.BigNat.cmpLimbs_eq_compare
#print axioms ZeroFloat.Verify.BigNat.toNat_subLimbs
#print axioms ZeroFloat.Verify.BigNat.canonical_subLimbs
#print axioms ZeroFloat.Verify.BigNat.toNat_subTruncLimbs
#print axioms ZeroFloat.Verify.BigNat.canonical_subTruncLimbs
#print axioms ZeroFloat.Verify.BigNat.toNat_shlBits
#print axioms ZeroFloat.Verify.BigNat.canonical_shlBits
#print axioms ZeroFloat.Verify.BigNat.toNat_shrBits
#print axioms ZeroFloat.Verify.BigNat.canonical_shrBits
#print axioms ZeroFloat.Verify.BigNat.toNat_fromDecimalDigits
#print axioms ZeroFloat.Verify.BigNat.canonical_fromDecimalDigits
#print axioms ZeroFloat.Verify.BigNat.toNat_andLimbs
#print axioms ZeroFloat.Verify.BigNat.toNat_orLimbs
#print axioms ZeroFloat.Verify.BigNat.toNat_xorLimbs
#print axioms ZeroFloat.Verify.BigNat.canonical_andLimbs
#print axioms ZeroFloat.Verify.BigNat.canonical_orLimbs
#print axioms ZeroFloat.Verify.BigNat.canonical_xorLimbs
#print axioms ZeroFloat.Verify.checkTrace_sound
#print axioms ZeroFloat.Verify.validTrace_sound
#print axioms ZeroFloat.Verify.consistency
#print axioms ZeroFloat.Verify.checkTrace_consistent
#print axioms ZeroFloat.Verify.sbirCtxOk_nonempty
#print axioms ZeroFloat.Verify.BigNat.clmul_xor_left
#print axioms ZeroFloat.Verify.BigNat.clmul_xor_right
#print axioms ZeroFloat.Verify.BigNat.clmul_one_right
#print axioms ZeroFloat.Verify.BigNat.clmul_testBit
#print axioms ZeroFloat.Verify.BigNat.clmul_comm
#print axioms ZeroFloat.Verify.BigNat.clmul_assoc
#print axioms ZeroFloat.Verify.BigNat.clmul_le_mul
#print axioms ZeroFloat.Verify.BigNat.clmul_lt_two_pow
#print axioms ZeroFloat.Verify.BitString.clmulLoop_mod_eq_clmulAux
#print axioms ZeroFloat.Verify.BitString.clmulMod_comm
#print axioms ZeroFloat.Verify.BitString.clmulMod_xor_left
#print axioms ZeroFloat.Verify.BitString.clmulMod_xor_right
#print axioms ZeroFloat.Verify.BitString.clmulMod_one_right
#print axioms ZeroFloat.Verify.BitString.clmulMod_one_left
#print axioms ZeroFloat.Verify.BitString.clmulMod_assoc
#print axioms ZeroFloat.Verify.EvalVMFull.IntExpr.compile_evalVM
#print axioms ZeroFloat.Verify.EvalVMFull.BvExpr.compile_evalVM
#print axioms ZeroFloat.Verify.EvalVMFull.BoolExpr.compile_evalVM
#print axioms ZeroFloat.Verify.EvalVMFull.BoolExpr.evalVM_sound
#print axioms ZeroFloat.Verify.EvalVMFull.CertGoal.evalVM_compile_sound
#print axioms ZeroFloat.DyadicBall.contains_center
#print axioms ZeroFloat.DyadicBall.strictlyPos_sound
#print axioms ZeroFloat.DyadicBall.strictlyLt_sound
#print axioms ZeroFloat.DyadicBall.certifiedLe_sound
#print axioms ZeroFloat.DyadicBall.neg_sound
#print axioms ZeroFloat.DyadicBall.add_sound
#print axioms ZeroFloat.DyadicBall.sub_sound
#print axioms ZeroFloat.DyadicBall.mul_sound
#print axioms ZeroFloat.DyadicBall.sqr_sound
#print axioms ZeroFloat.DyadicBall.sylvester_2x2_int
#print axioms ZeroFloat.Verify.Dyadic.containsZero_iff
#print axioms ZeroFloat.Verify.Dyadic.containsZero_sound
#print axioms ZeroFloat.Verify.Dyadic.disjoint_sound
#print axioms ZeroFloat.Verify.Dyadic.hull_left_sound
#print axioms ZeroFloat.Verify.Dyadic.hull_right_sound
#print axioms ZeroFloat.Verify.Dyadic.absBall_sound
#print axioms ZeroFloat.Verify.Dyadic.powBall_sound
#print axioms ZeroFloat.Verify.Dyadic.scalePow2_sound
#print axioms ZeroFloat.Verify.Dyadic.enclosedIn_sound
#print axioms ZeroFloat.Verify.Dyadic.widenErr_sound
#print axioms ZeroFloat.Verify.Dyadic.checkDyadicAdd_sound
#print axioms ZeroFloat.Verify.Dyadic.checkDyadicMul_sound
#print axioms ZeroFloat.Verify.Dyadic.checkDyadicSqr_sound
#print axioms ZeroFloat.Verify.Dyadic.checkSylvester2x2_sound

#print axioms ZeroFloat.Verify.BigNat.canonical_addLimbs
#print axioms ZeroFloat.Verify.BigNat.canonical_mulLimbs
#print axioms ZeroFloat.Verify.BigNat.ltLimbs_of_lt
#print axioms ZeroFloat.Verify.BigNat.divModLimbs_spec
#print axioms ZeroFloat.Verify.BigNat.toNat_divModLimbs
#print axioms ZeroFloat.Verify.BigNat.canonical_divModLimbs
#print axioms ZeroFloat.Verify.BigNat.divLimbs_eq_div
#print axioms ZeroFloat.Verify.BigNat.modLimbs_eq_mod
#print axioms ZeroFloat.Verify.BigNat.verifyDivMod_divModLimbs
#print axioms ZeroFloat.Verify.BigNat.toNat_powLimbs
#print axioms ZeroFloat.Verify.BigNat.canonical_powLimbs
#print axioms ZeroFloat.Verify.BigNat.toNat_modPowLimbs
#print axioms ZeroFloat.Verify.BigNat.canonical_modPowLimbs
#print axioms ZeroFloat.Verify.BigNat.toNat_gcdLimbs
#print axioms ZeroFloat.Verify.BigNat.canonical_gcdLimbs
#print axioms ZeroFloat.Verify.InductivePositivity.eval_noRecRef
#print axioms ZeroFloat.Verify.InductivePositivity.strictlyPositive_monotone
#print axioms ZeroFloat.Verify.InductivePositivity.strictlyPositiveGroup_monotone
#print axioms ZeroFloat.Verify.InductivePositivity.lfp_fixed
#print axioms ZeroFloat.Verify.InductivePositivity.strictlyPositiveGroup_lfp_exists
#print axioms ZeroFloat.Verify.InductivePositivity.strictlyPositive_substParam
#print axioms ZeroFloat.Verify.InductivePositivity.substParam_monotone
#print axioms ZeroFloat.Verify.InductivePositivity.strictlyPositive_e_neg_false
#print axioms ZeroFloat.Verify.InductivePositivity.e_neg_not_monotone
#print axioms ZeroFloat.Verify.InductivePositivity.no_fixed_point_neg
#print axioms ZeroFloat.Verify.InductivePositivity.badCont_not_sound
#print axioms ZeroFloat.Verify.InductivePositivity.badCont_app_rejected
#print axioms ZeroFloat.Verify.InductivePositivity.subsingleton_ctor_fields_unique
#print axioms ZeroFloat.Verify.InductivePositivity.acc_ctor_unique
#print axioms ZeroFloat.Verify.InductivePositivity.eq_ctor_unique
#print axioms ZeroFloat.Verify.SbirWire.decodeVarint_encodeVarint
#print axioms ZeroFloat.Verify.SbirWire.encodeVarint_injective
#print axioms ZeroFloat.Verify.SbirWire.decodeVarint_canonical_unique
#print axioms ZeroFloat.Verify.SbirWire.decodeVarint_rejects_overlong
#print axioms ZeroFloat.Verify.SbirWire.decodeVarint_rejects_truncated
#print axioms ZeroFloat.Verify.SbirWire.decodeLE_encodeLE
#print axioms ZeroFloat.Verify.SbirWire.decodeLE_unique
#print axioms ZeroFloat.Verify.SbirWire.encodeLE_injective
#print axioms ZeroFloat.Verify.SbirWire.decodeU16LE_encodeU16LE
#print axioms ZeroFloat.Verify.SbirWire.decodeU32LE_encodeU32LE
#print axioms ZeroFloat.Verify.SbirWire.decodeU64LE_encodeU64LE
#print axioms ZeroFloat.Verify.SbirWire.encodeU16LE_injective
#print axioms ZeroFloat.Verify.SbirWire.encodeU32LE_injective
#print axioms ZeroFloat.Verify.SbirWire.encodeU64LE_injective
#print axioms ZeroFloat.Verify.SbirWire.decodeU16LE_unique
#print axioms ZeroFloat.Verify.SbirWire.decodeU32LE_unique
#print axioms ZeroFloat.Verify.SbirWire.decodeU64LE_unique
#print axioms ZeroFloat.Verify.SbirWire.decodeSection_encodeSection
#print axioms ZeroFloat.Verify.SbirWire.decodeSection_unique
#print axioms ZeroFloat.Verify.SbirWire.decodeSectionsN_encodeBody
#print axioms ZeroFloat.Verify.SbirWire.decodeSectionsN_unique
#print axioms ZeroFloat.Verify.SbirWire.decodeSections_encodeSections
#print axioms ZeroFloat.Verify.SbirWire.decodeSections_unique
#print axioms ZeroFloat.Verify.SbirWire.decodeSections_inj
#print axioms ZeroFloat.Verify.SbirWire.encodeSections_injective
#print axioms ZeroFloat.Verify.Level.eval_mkMax
#print axioms ZeroFloat.Verify.Level.eval_mkImax
#print axioms ZeroFloat.Verify.Level.eval_simplify
#print axioms ZeroFloat.Verify.Level.imax_zero_left_eval
#print axioms ZeroFloat.Verify.Level.imax_succ_right_eval
#print axioms ZeroFloat.Verify.Level.max_zero_right_eval
#print axioms ZeroFloat.Verify.Level.max_zero_left_eval
#print axioms ZeroFloat.Verify.Level.max_self_eval
#print axioms ZeroFloat.Verify.Level.imax_self_eval
#print axioms ZeroFloat.Verify.Level.max_succ_succ_eval
#print axioms ZeroFloat.Verify.Level.imax_succ_succ_max_eval
#print axioms ZeroFloat.Verify.Level.levelLeq_sound
#print axioms ZeroFloat.Verify.Level.levelLeq_refl
#print axioms ZeroFloat.Verify.Level.levelEq_of_levelLeq_antisym
#print axioms ZeroFloat.Verify.Level.levelLeq_succ_of_le
#print axioms ZeroFloat.Verify.Level.le_succ_eval
#print axioms ZeroFloat.Verify.Level.levelLeq_max_left
#print axioms ZeroFloat.Verify.Level.levelLeq_max_right
#print axioms ZeroFloat.Verify.Level.levelLeq_imax_le_max
#print axioms ZeroFloat.Verify.Level.levelLeq_trans
#print axioms ZeroFloat.Verify.Level.eval_levelSubst
#print axioms ZeroFloat.Verify.Level.levelLeq_subst_sound
#print axioms ZeroFloat.Verify.Level.levelEq_subst_sound
