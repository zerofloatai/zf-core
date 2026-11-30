/-
  ZeroFloat.Verify.BitStringSoundness
  Bridges the executable `BitString.clmulLoop` / `BitString.clmulMod` primitive
  used by `SBIR_EXACT_VM_V1` (`EvalVM`) to the algebraic `BigNat.clmul` proofs
  over `GF(2)[x]`, establishing that fixed-width `BitString` carries a full
  commutative ring structure `(BitString n, bitXor, clmulMod) ≅ GF(2)[x] / (x^n)`:
  - `clmulLoop_mod_eq_clmulAux`: exact equivalence modulo `2^bitLen`
  - `clmulMod_comm`: commutativity
  - `clmulMod_xor_left`, `clmulMod_xor_right`: full bilinearity over `bitXor`
  - `clmulMod_one_right`, `clmulMod_one_left`: multiplicative identity
  - `clmulMod_assoc`: full associativity modulo `x^bitLen`
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

import ZeroFloat.Primitives.BitString
import ZeroFloat.Verify.ClmulSoundness

namespace ZeroFloat.Verify.BitString

open ZeroFloat (BitString)
open ZeroFloat.Verify.BigNat

private theorem bitString_eq {n : Nat} {v1 v2 : Nat} {h1 : v1 < 2 ^ n} {h2 : v2 < 2 ^ n}
    (hv : v1 = v2) : (⟨n, v1, h1⟩ : BitString) = ⟨n, v2, h2⟩ := by
  subst hv; rfl

private theorem and_one_eq_mod_two (a : Nat) : (a &&& 1) = a % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ i =>
    have hmod : (a % 2).testBit (i + 1) = false := by
      have hlt : a % 2 < 2 ^ (i + 1) := by
        have h1 : a % 2 < 2 := Nat.mod_lt a (by decide)
        have h2 : 2 ≤ 2 ^ (i + 1) := by
          rw [Nat.pow_succ]
          have hp := Nat.two_pow_pos i
          omega
        omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      have hlt : 1 < 2 ^ (i + 1) := by
        rw [Nat.pow_succ]
        have hp := Nat.two_pow_pos i
        omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rw [Nat.testBit_and, h1, Bool.and_false, hmod]

private theorem shiftRight_one_eq_div_two (a : Nat) : (a >>> 1) = a / 2 := by
  simp [Nat.shiftRight_eq_div_pow]

private theorem shiftLeft_one_eq_mul_two (b : Nat) : (b <<< 1) = b * 2 := by
  simp [Nat.shiftLeft_eq]

private theorem xor_mod_two_pow (x y n : Nat) :
    (x ^^^ y) % 2 ^ n = (x % 2 ^ n) ^^^ (y % 2 ^ n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h : i < n
  · simp [h]
  · simp [h]

private theorem mul_two_mod_two_pow (b n : Nat) :
    ((b % 2 ^ n) * 2) % 2 ^ n = (b * 2) % 2 ^ n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Exact equivalence between the fast early-exit `BitString.clmulLoop` and `BigNat.clmulAux`
    modulo `2^n` (with swapped operand roles matching `clmulLoop`'s right-shift on `a`). -/
theorem clmulLoop_mod_eq_clmulAux (n k a b acc : Nat) :
    BitString.clmulLoop n k a (b % 2 ^ n) (acc % 2 ^ n) % 2 ^ n =
      clmulAux k b a acc % 2 ^ n := by
  induction k generalizing a b acc with
  | zero =>
    simp [BitString.clmulLoop, clmulAux]
  | succ k ih =>
    unfold BitString.clmulLoop
    by_cases ha : a = 0
    · subst ha
      simp [clmulAux_zero_right]
    · have hbeq : (a == 0) = false := beq_false_of_ne ha
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, and_one_eq_mod_two,
        shiftRight_one_eq_div_two, shiftLeft_one_eq_mul_two, mul_two_mod_two_pow]
      have hacc :
          (if a % 2 == 1 then acc % 2 ^ n ^^^ b % 2 ^ n else acc % 2 ^ n) =
            clmulBit b a acc % 2 ^ n := by
        unfold clmulBit
        split
        · exact (xor_mod_two_pow acc b n).symm
        · rfl
      rw [hacc]
      exact ih (a / 2) (b * 2) (clmulBit b a acc)

theorem clmulLoop_eq_clmul_mod {a b : BitString} (hlen : a.bitLen = b.bitLen) :
    BitString.clmulLoop a.bitLen a.bitLen a.val b.val 0 % 2 ^ a.bitLen =
      clmul a.val b.val a.bitLen % 2 ^ a.bitLen := by
  have hb : b.val < 2 ^ a.bitLen := hlen ▸ b.lt_pow
  have hb_mod : b.val % 2 ^ a.bitLen = b.val := Nat.mod_eq_of_lt hb
  have h0_mod : 0 % 2 ^ a.bitLen = 0 := Nat.zero_mod _
  have h1 := clmulLoop_mod_eq_clmulAux a.bitLen a.bitLen a.val b.val 0
  rw [hb_mod, h0_mod] at h1
  rw [h1]
  change clmul b.val a.val a.bitLen % 2 ^ a.bitLen = clmul a.val b.val a.bitLen % 2 ^ a.bitLen
  rw [clmul_comm hb a.lt_pow]

theorem clmulMod_eq_ofNat_clmul {a b : BitString} (hlen : a.bitLen = b.bitLen) :
    a.clmulMod b = some (BitString.ofNat a.bitLen (clmul a.val b.val a.bitLen)) := by
  unfold BitString.clmulMod
  have hb : (a.bitLen == b.bitLen) = true := beq_iff_eq.mpr hlen
  rw [hb]
  simp only [↓reduceIte, BitString.ofNat, clmulLoop_eq_clmul_mod hlen]

/-- Exact commutativity of `BitString.clmulMod` over `GF(2)[x] / (x^n)`. -/
theorem clmulMod_comm (a b : BitString) : a.clmulMod b = b.clmulMod a := by
  cases a with
  | mk la va ha =>
    cases b with
    | mk lb vb hb =>
      by_cases h : la = lb
      · subst h
        rw [clmulMod_eq_ofNat_clmul (a := ⟨la, va, ha⟩) (b := ⟨la, vb, hb⟩) rfl,
            clmulMod_eq_ofNat_clmul (a := ⟨la, vb, hb⟩) (b := ⟨la, va, ha⟩) rfl]
        simp only [clmul_comm ha hb]
      · have h1 : (la == lb) = false := beq_false_of_ne h
        have h2 : (lb == la) = false := beq_false_of_ne (Ne.symm h)
        simp [BitString.clmulMod, h1, h2]

/-- Left distributivity of `BitString.clmulMod` over `BitString.bitXor`. -/
theorem clmulMod_xor_left {a₁ a₂ b : BitString}
    (h1 : a₁.bitLen = a₂.bitLen) (h2 : a₁.bitLen = b.bitLen) :
    (a₁.bitXor a₂).bind (fun s => s.clmulMod b) =
      (a₁.clmulMod b).bind (fun p₁ => (a₂.clmulMod b).bind (fun p₂ => p₁.bitXor p₂)) := by
  have hb1 : (a₁.bitLen == a₂.bitLen) = true := beq_iff_eq.mpr h1
  have h2' : a₂.bitLen = b.bitLen := h1.symm.trans h2
  simp only [BitString.bitXor, hb1, ↓reduceIte, Option.bind_some]
  rw [clmulMod_eq_ofNat_clmul h2, clmulMod_eq_ofNat_clmul h2',
      clmulMod_eq_ofNat_clmul (show (BitString.ofNat a₁.bitLen (a₁.val ^^^ a₂.val)).bitLen = b.bitLen from h2)]
  simp only [Option.bind_some, BitString.ofNat, h1, beq_self_eq_true, ↓reduceIte]
  have hxor_lt : a₁.val ^^^ a₂.val < 2 ^ a₁.bitLen := by
    have hmod : (a₁.val ^^^ a₂.val) % 2 ^ a₁.bitLen = a₁.val ^^^ a₂.val := by
      rw [xor_mod_two_pow, Nat.mod_eq_of_lt a₁.lt_pow, Nat.mod_eq_of_lt (h1 ▸ a₂.lt_pow)]
    rw [← hmod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hmod_id : (a₁.val ^^^ a₂.val) % 2 ^ a₁.bitLen = a₁.val ^^^ a₂.val :=
    Nat.mod_eq_of_lt hxor_lt
  congr 1
  apply bitString_eq
  rw [← h1, hmod_id, clmul_xor_left, ← xor_mod_two_pow, Nat.mod_mod]

/-- Right distributivity of `BitString.clmulMod` over `BitString.bitXor`. -/
theorem clmulMod_xor_right {a b₁ b₂ : BitString}
    (h1 : b₁.bitLen = b₂.bitLen) (h2 : a.bitLen = b₁.bitLen) :
    (b₁.bitXor b₂).bind (fun s => a.clmulMod s) =
      (a.clmulMod b₁).bind (fun p₁ => (a.clmulMod b₂).bind (fun p₂ => p₁.bitXor p₂)) := by
  have hcomm_l : (b₁.bitXor b₂).bind (fun s => a.clmulMod s) =
      (b₁.bitXor b₂).bind (fun s => s.clmulMod a) := by
    cases b₁.bitXor b₂ <;> simp [clmulMod_comm]
  rw [hcomm_l, clmulMod_xor_left h1 h2.symm, clmulMod_comm b₁ a, clmulMod_comm b₂ a]

private theorem gf2ConvRange_mod_eq_of_lt (a b t n s k : Nat) (ht : t < n) (hsk : s + k ≤ n) :
    gf2ConvRange (a % 2 ^ n) (b % 2 ^ n) t s k = gf2ConvRange a b t s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold gf2ConvRange
    have hs : s < n := by omega
    have hb : (b % 2 ^ n).testBit s = b.testBit s := by
      rw [Nat.testBit_mod_two_pow]; simp [hs]
    have ha : (if s ≤ t then (a % 2 ^ n).testBit (t - s) else false) =
        (if s ≤ t then a.testBit (t - s) else false) := by
      split
      · have hts : t - s < n := by omega
        rw [Nat.testBit_mod_two_pow]; simp [hts]
      · rfl
    rw [hb, ha, ih (s + 1) (by omega)]

private theorem clmul_mod_left_right (a b n : Nat) :
    clmul (a % 2 ^ n) (b % 2 ^ n) n % 2 ^ n = clmul a b n % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases ht : t < n
  · simp only [ht, decide_true, Bool.true_and]
    rw [clmul_testBit, clmul_testBit]
    exact gf2ConvRange_mod_eq_of_lt a b t n 0 n ht (by omega)
  · simp [ht]

private theorem gf2ConvRange_zero_gt_local (a b t s k : Nat) (h : ∀ j, s ≤ j → ¬ (j ≤ t)) :
    gf2ConvRange a b t s k = false := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold gf2ConvRange
    simp only [h s (Nat.le_refl _), ↓reduceIte, Bool.and_false, Bool.false_xor]
    exact ih (s + 1) (fun j hj => h j (by omega))

private theorem gf2ConvRange_succ_local (a b t s k : Nat) :
    gf2ConvRange a b t s (k + 1) =
      xor (b.testBit s && (if s ≤ t then a.testBit (t - s) else false))
          (gf2ConvRange a b t (s + 1) k) := rfl

private theorem gf2ConvRange_add_local (a b t s k₁ k₂ : Nat) :
    gf2ConvRange a b t s (k₁ + k₂) =
      xor (gf2ConvRange a b t s k₁) (gf2ConvRange a b t (s + k₁) k₂) := by
  induction k₁ generalizing s with
  | zero => simp [gf2ConvRange]
  | succ k₁ ih =>
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega,
        gf2ConvRange_succ_local, gf2ConvRange_succ_local,
        ih (s + 1), show s + 1 + k₁ = s + (k₁ + 1) by omega]
    cases b.testBit s && (if s ≤ t then a.testBit (t - s) else false) <;>
      cases gf2ConvRange a b t (s + 1) k₁ <;>
      cases gf2ConvRange a b t (s + (k₁ + 1)) k₂ <;> rfl

private theorem clmul_trunc_bits (a b n : Nat) :
    clmul a b (n + n) % 2 ^ n = clmul a b n % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases ht : t < n
  · simp only [ht, decide_true, Bool.true_and]
    rw [clmul_testBit, clmul_testBit, gf2ConvRange_add_local]
    have hz : gf2ConvRange a b t (0 + n) n = false :=
      gf2ConvRange_zero_gt_local a b t (0 + n) n (fun j hj => by omega)
    rw [hz, Bool.xor_false]
  · simp [ht]

/-- Multiplicative right identity `ofNat n 1` in `GF(2)[x] / (x^n)`. -/
theorem clmulMod_one_right (a : BitString) :
    a.clmulMod (BitString.ofNat a.bitLen 1) = some a := by
  rw [clmulMod_eq_ofNat_clmul (show a.bitLen = (BitString.ofNat a.bitLen 1).bitLen from rfl)]
  cases hn : a.bitLen with
  | zero =>
    have ha0 : a.val = 0 := by
      have hlt := a.lt_pow
      rw [hn] at hlt
      omega
    cases a with
    | mk bl v hlt =>
      simp only at hn ha0
      subst hn; subst ha0
      simp [BitString.ofNat, clmul, clmulAux]
  | succ k =>
    have h1 : 1 < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have hp := Nat.two_pow_pos k
      omega
    have hmod1 : (BitString.ofNat (k + 1) 1).val = 1 := by
      simp [BitString.ofNat, Nat.mod_eq_of_lt h1]
    cases a with
    | mk bl v hlt =>
      simp only at hn
      subst hn
      simp only [hmod1]
      rw [clmul_one_right v (k + 1) (by omega)]
      simp [BitString.ofNat, Nat.mod_eq_of_lt hlt]

/-- Multiplicative left identity `ofNat n 1` in `GF(2)[x] / (x^n)`. -/
theorem clmulMod_one_left (a : BitString) :
    (BitString.ofNat a.bitLen 1).clmulMod a = some a := by
  rw [clmulMod_comm, clmulMod_one_right]

/-- Full associativity of `BitString.clmulMod` over `GF(2)[x] / (x^n)`. -/
theorem clmulMod_assoc (a b c : BitString) :
    (a.clmulMod b).bind (fun ab => ab.clmulMod c) =
      (b.clmulMod c).bind (fun bc => a.clmulMod bc) := by
  by_cases hab : a.bitLen = b.bitLen
  · by_cases hbc : b.bitLen = c.bitLen
    · have hac : a.bitLen = c.bitLen := hab.trans hbc
      rw [clmulMod_eq_ofNat_clmul hab, clmulMod_eq_ofNat_clmul hbc]
      simp only [Option.bind_some]
      rw [clmulMod_eq_ofNat_clmul (show (BitString.ofNat a.bitLen _).bitLen = c.bitLen from hac),
          clmulMod_eq_ofNat_clmul (show a.bitLen = (BitString.ofNat b.bitLen _).bitLen from hab)]
      congr 1
      apply bitString_eq
      have hc_mod : c.val % 2 ^ a.bitLen = c.val := Nat.mod_eq_of_lt (hac ▸ c.lt_pow)
      have ha_mod : a.val % 2 ^ a.bitLen = a.val := Nat.mod_eq_of_lt a.lt_pow
      have hb_lt : b.val < 2 ^ a.bitLen := hab ▸ b.lt_pow
      rw [← hab]
      calc clmul (clmul a.val b.val a.bitLen % 2 ^ a.bitLen) c.val a.bitLen % 2 ^ a.bitLen
        _ = clmul (clmul a.val b.val a.bitLen % 2 ^ a.bitLen) (c.val % 2 ^ a.bitLen) a.bitLen % 2 ^ a.bitLen := by
            rw [hc_mod]
        _ = clmul (clmul a.val b.val a.bitLen) c.val a.bitLen % 2 ^ a.bitLen :=
            clmul_mod_left_right (clmul a.val b.val a.bitLen) c.val a.bitLen
        _ = clmul a.val (clmul b.val c.val a.bitLen) (a.bitLen + a.bitLen) % 2 ^ a.bitLen := by
            rw [clmul_assoc hb_lt]
        _ = clmul a.val (clmul b.val c.val a.bitLen) a.bitLen % 2 ^ a.bitLen :=
            clmul_trunc_bits a.val (clmul b.val c.val a.bitLen) a.bitLen
        _ = clmul (a.val % 2 ^ a.bitLen) (clmul b.val c.val a.bitLen % 2 ^ a.bitLen) a.bitLen % 2 ^ a.bitLen :=
            (clmul_mod_left_right a.val (clmul b.val c.val a.bitLen) a.bitLen).symm
        _ = clmul a.val (clmul b.val c.val a.bitLen % 2 ^ a.bitLen) a.bitLen % 2 ^ a.bitLen := by
            rw [ha_mod]
    · have h1 : (b.bitLen == c.bitLen) = false := beq_false_of_ne hbc
      have h2 : (a.bitLen == c.bitLen) = false := beq_false_of_ne (by rw [hab]; exact hbc)
      rw [clmulMod_eq_ofNat_clmul hab]
      simp only [Option.bind_some, BitString.clmulMod, BitString.ofNat, h1, h2,
        Bool.false_eq_true, ↓reduceIte, Option.bind_none]
  · have h1 : (a.bitLen == b.bitLen) = false := beq_false_of_ne hab
    by_cases hbc : b.bitLen = c.bitLen
    · rw [clmulMod_eq_ofNat_clmul hbc]
      simp only [Option.bind_some, BitString.clmulMod, BitString.ofNat, h1,
        Bool.false_eq_true, ↓reduceIte, Option.bind_none]
    · have h2 : (b.bitLen == c.bitLen) = false := beq_false_of_ne hbc
      simp only [BitString.clmulMod, h1, h2, Bool.false_eq_true, ↓reduceIte, Option.bind_none]

theorem bitXor_comm (a b : BitString) : a.bitXor b = b.bitXor a := by
  cases a with
  | mk la va ha =>
    cases b with
    | mk lb vb hb =>
      by_cases h : la = lb
      · subst h
        simp [BitString.bitXor, Nat.xor_comm]
      · have h1 : (la == lb) = false := beq_false_of_ne h
        have h2 : (lb == la) = false := beq_false_of_ne (Ne.symm h)
        simp [BitString.bitXor, h1, h2]

theorem bitAnd_comm (a b : BitString) : a.bitAnd b = b.bitAnd a := by
  cases a with
  | mk la va ha =>
    cases b with
    | mk lb vb hb =>
      by_cases h : la = lb
      · subst h
        simp [BitString.bitAnd, Nat.and_comm]
      · have h1 : (la == lb) = false := beq_false_of_ne h
        have h2 : (lb == la) = false := beq_false_of_ne (Ne.symm h)
        simp [BitString.bitAnd, h1, h2]

theorem bitOr_comm (a b : BitString) : a.bitOr b = b.bitOr a := by
  cases a with
  | mk la va ha =>
    cases b with
    | mk lb vb hb =>
      by_cases h : la = lb
      · subst h
        simp [BitString.bitOr, Nat.or_comm]
      · have h1 : (la == lb) = false := beq_false_of_ne h
        have h2 : (lb == la) = false := beq_false_of_ne (Ne.symm h)
        simp [BitString.bitOr, h1, h2]

end ZeroFloat.Verify.BitString
