import ZeroFloat.Verify.BigNatSoundness

/-!
  ZeroFloat.Verify.ClmulSoundness
  Full algebraic soundness of `BigNat.clmul` over `GF(2)[x]` (`Init`-only Lean 4.37):
  - `clmulAux_acc_xor`: accumulator XOR linearity
  - `clmul_xor_left`, `clmul_xor_right`: full bilinearity over XOR (`GF(2)` addition)
  - `clmul_one_right`: multiplicative right identity
  - `clmul_testBit`: exact `GF(2)` polynomial convolution formula for bit `t`
  - `clmul_comm`: commutativity `clmul a b bits = clmul b a bits` for `a, b < 2^bits`
  Zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

namespace ZeroFloat.Verify.BigNat

private theorem mul_two_xor (x y : Nat) : (x ^^^ y) * 2 = x * 2 ^^^ y * 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ i =>
    have h1 : ∀ z, (z * 2).testBit (i + 1) = z.testBit i := by
      intro z
      rw [Nat.testBit_succ]
      simp
    rw [Nat.testBit_xor, h1, h1, h1, Nat.testBit_xor]

private theorem div_two_xor (x y : Nat) : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]

private theorem mod_two_xor (x y : Nat) : (x ^^^ y) % 2 = (x % 2) ^^^ (y % 2) := by
  have h := Nat.testBit_xor x y 0
  simp only [Nat.testBit_zero] at h
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hxy : (x ^^^ y) % 2 = 0 ∨ (x ^^^ y) % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hxy with hxy | hxy <;>
    simp_all

private theorem testBit_of_lt_two_pow {x j : Nat} (h : x < 2 ^ j) : x.testBit j = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

theorem clmulBit_acc_xor (a b x acc : Nat) :
    clmulBit a b (x ^^^ acc) = x ^^^ clmulBit a b acc := by
  unfold clmulBit
  split
  · exact Nat.xor_assoc x acc a
  · rfl

theorem clmulAux_acc_xor (k a b x acc : Nat) :
    clmulAux k a b (x ^^^ acc) = x ^^^ clmulAux k a b acc := by
  induction k generalizing a b acc with
  | zero => rfl
  | succ k ih =>
    unfold clmulAux
    rw [clmulBit_acc_xor, ih]

theorem clmulBit_xor_left (a₁ a₂ b acc₁ acc₂ : Nat) :
    clmulBit (a₁ ^^^ a₂) b (acc₁ ^^^ acc₂) = clmulBit a₁ b acc₁ ^^^ clmulBit a₂ b acc₂ := by
  unfold clmulBit
  split
  · calc (acc₁ ^^^ acc₂) ^^^ (a₁ ^^^ a₂)
      _ = acc₁ ^^^ (acc₂ ^^^ (a₁ ^^^ a₂)) := Nat.xor_assoc ..
      _ = acc₁ ^^^ ((acc₂ ^^^ a₁) ^^^ a₂) := by rw [← Nat.xor_assoc acc₂ a₁ a₂]
      _ = acc₁ ^^^ ((a₁ ^^^ acc₂) ^^^ a₂) := by rw [Nat.xor_comm acc₂ a₁]
      _ = acc₁ ^^^ (a₁ ^^^ (acc₂ ^^^ a₂)) := by rw [Nat.xor_assoc a₁ acc₂ a₂]
      _ = (acc₁ ^^^ a₁) ^^^ (acc₂ ^^^ a₂) := (Nat.xor_assoc ..).symm
  · rfl

theorem clmulAux_xor_left (k a₁ a₂ b acc₁ acc₂ : Nat) :
    clmulAux k (a₁ ^^^ a₂) b (acc₁ ^^^ acc₂) =
      clmulAux k a₁ b acc₁ ^^^ clmulAux k a₂ b acc₂ := by
  induction k generalizing a₁ a₂ b acc₁ acc₂ with
  | zero => rfl
  | succ k ih =>
    unfold clmulAux
    rw [clmulBit_xor_left, mul_two_xor, ih]

theorem clmul_xor_left (a₁ a₂ b bits : Nat) :
    clmul (a₁ ^^^ a₂) b bits = clmul a₁ b bits ^^^ clmul a₂ b bits := by
  unfold clmul
  have h := clmulAux_xor_left bits a₁ a₂ b 0 0
  simpa [Nat.xor_zero] using h

theorem clmulBit_xor_right (a b₁ b₂ acc₁ acc₂ : Nat) :
    clmulBit a (b₁ ^^^ b₂) (acc₁ ^^^ acc₂) = clmulBit a b₁ acc₁ ^^^ clmulBit a b₂ acc₂ := by
  unfold clmulBit
  have hm := mod_two_xor b₁ b₂
  have h1 : b₁ % 2 = 0 ∨ b₁ % 2 = 1 := by omega
  have h2 : b₂ % 2 = 0 ∨ b₂ % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · simp [hm, h1, h2]
  · simp only [hm, h1, h2, Nat.zero_xor, beq_self_eq_true, ↓reduceIte,
      show (0 == 1) = false from rfl]
    exact Nat.xor_assoc acc₁ acc₂ a
  · simp only [hm, h1, h2, Nat.xor_zero, beq_self_eq_true, ↓reduceIte,
      show (0 == 1) = false from rfl]
    calc (acc₁ ^^^ acc₂) ^^^ a
      _ = acc₁ ^^^ (acc₂ ^^^ a) := Nat.xor_assoc ..
      _ = acc₁ ^^^ (a ^^^ acc₂) := by rw [Nat.xor_comm acc₂ a]
      _ = (acc₁ ^^^ a) ^^^ acc₂ := (Nat.xor_assoc ..).symm
  · simp only [hm, h1, h2, Nat.xor_self, show (0 == 1) = false from rfl,
      beq_self_eq_true, ↓reduceIte]
    calc acc₁ ^^^ acc₂
      _ = acc₁ ^^^ (acc₂ ^^^ 0) := by rw [Nat.xor_zero]
      _ = acc₁ ^^^ (acc₂ ^^^ (a ^^^ a)) := by rw [Nat.xor_self]
      _ = acc₁ ^^^ ((acc₂ ^^^ a) ^^^ a) := by rw [← Nat.xor_assoc acc₂ a a]
      _ = acc₁ ^^^ ((a ^^^ acc₂) ^^^ a) := by rw [Nat.xor_comm acc₂ a]
      _ = acc₁ ^^^ (a ^^^ (acc₂ ^^^ a)) := by rw [Nat.xor_assoc a acc₂ a]
      _ = (acc₁ ^^^ a) ^^^ (acc₂ ^^^ a) := (Nat.xor_assoc ..).symm

theorem clmulAux_xor_right (k a b₁ b₂ acc₁ acc₂ : Nat) :
    clmulAux k a (b₁ ^^^ b₂) (acc₁ ^^^ acc₂) =
      clmulAux k a b₁ acc₁ ^^^ clmulAux k a b₂ acc₂ := by
  induction k generalizing a b₁ b₂ acc₁ acc₂ with
  | zero => rfl
  | succ k ih =>
    unfold clmulAux
    rw [clmulBit_xor_right, div_two_xor, ih]

theorem clmul_xor_right (a b₁ b₂ bits : Nat) :
    clmul a (b₁ ^^^ b₂) bits = clmul a b₁ bits ^^^ clmul a b₂ bits := by
  unfold clmul
  have h := clmulAux_xor_right bits a b₁ b₂ 0 0
  simpa [Nat.xor_zero] using h

theorem clmul_one_right (a bits : Nat) (h : 1 ≤ bits) : clmul a 1 bits = a := by
  cases bits with
  | zero => omega
  | succ k =>
    unfold clmul clmulAux clmulBit
    simp [clmulAux_zero_right]

private theorem testBit_mul_two_pow (a s t : Nat) :
    (a * 2 ^ s).testBit t = if s ≤ t then a.testBit (t - s) else false := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    cases t with
    | zero =>
      have : a * 2 ^ (s + 1) = (a * 2 ^ s) * 2 := by rw [Nat.pow_succ, ← Nat.mul_assoc]
      rw [this, Nat.testBit_zero]
      simp
    | succ t =>
      have : a * 2 ^ (s + 1) = (a * 2 ^ s) * 2 := by rw [Nat.pow_succ, ← Nat.mul_assoc]
      rw [this, Nat.testBit_succ]
      simp only [Nat.mul_div_cancel _ (by decide : 0 < 2)]
      rw [ih t]
      by_cases h : s ≤ t
      · have h1 : s + 1 ≤ t + 1 := by omega
        have h2 : t + 1 - (s + 1) = t - s := by omega
        simp [h, h1, h2]
      · have h1 : ¬ (s + 1 ≤ t + 1) := by omega
        simp [h, h1]

private theorem testBit_eq_div_mod_beq (b s : Nat) :
    ((b / 2 ^ s) % 2 == 1) = b.testBit s := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h : b / 2 ^ s % 2 = 0 ∨ b / 2 ^ s % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem clmulAux_step_shift (k a b s : Nat) :
    clmulAux (k + 1) (a * 2 ^ s) (b / 2 ^ s) 0 =
      (if b.testBit s then a * 2 ^ s else 0) ^^^
        clmulAux k (a * 2 ^ (s + 1)) (b / 2 ^ (s + 1)) 0 := by
  change clmulAux k (a * 2 ^ s * 2) (b / 2 ^ s / 2)
      (if (b / 2 ^ s) % 2 == 1 then 0 ^^^ a * 2 ^ s else 0) = _
  rw [testBit_eq_div_mod_beq]
  have hmul : a * 2 ^ s * 2 = a * 2 ^ (s + 1) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  have hdiv : b / 2 ^ s / 2 = b / 2 ^ (s + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  rw [hmul, hdiv]
  cases b.testBit s with
  | false =>
    simp [Nat.zero_xor]
  | true =>
    simp only [↓reduceIte, Nat.zero_xor]
    have hacc := clmulAux_acc_xor k (a * 2 ^ (s + 1)) (b / 2 ^ (s + 1)) (a * 2 ^ s) 0
    simpa [Nat.xor_zero] using hacc

/-- Exact `GF(2)` polynomial convolution over indices `[s, s + k)`. -/
def gf2ConvRange (a b t s : Nat) : Nat → Bool
  | 0 => false
  | k + 1 =>
    xor (b.testBit s && (if s ≤ t then a.testBit (t - s) else false))
        (gf2ConvRange a b t (s + 1) k)

private theorem gf2ConvRange_zero (a b t s : Nat) : gf2ConvRange a b t s 0 = false := rfl

private theorem gf2ConvRange_succ (a b t s k : Nat) :
    gf2ConvRange a b t s (k + 1) =
      xor (b.testBit s && (if s ≤ t then a.testBit (t - s) else false))
          (gf2ConvRange a b t (s + 1) k) := rfl

theorem clmulAux_testBit_range (k a b s t : Nat) :
    (clmulAux k (a * 2 ^ s) (b / 2 ^ s) 0).testBit t = gf2ConvRange a b t s k := by
  induction k generalizing s with
  | zero => simp [clmulAux, gf2ConvRange_zero]
  | succ k ih =>
    rw [clmulAux_step_shift, Nat.testBit_xor, ih (s + 1), gf2ConvRange_succ]
    cases hb : b.testBit s with
    | false => simp
    | true => simp [testBit_mul_two_pow]

/-- Exact bit-level `GF(2)` convolution soundness of `BigNat.clmul`. -/
theorem clmul_testBit (a b bits t : Nat) :
    (clmul a b bits).testBit t = gf2ConvRange a b t 0 bits := by
  unfold clmul
  have h := clmulAux_testBit_range bits a b 0 t
  simpa using h

private theorem gf2ConvRange_zero_beyond (a b t s k : Nat)
    (h : ∀ j, s ≤ j → j < s + k → b.testBit j = false) :
    gf2ConvRange a b t s k = false := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [gf2ConvRange_succ, h s (Nat.le_refl _) (by omega)]
    simp only [Bool.false_and, Bool.false_xor]
    exact ih (s + 1) (fun j hj1 hj2 => h j (by omega) (by omega))

private theorem gf2ConvRange_add (a b t s k₁ k₂ : Nat) :
    gf2ConvRange a b t s (k₁ + k₂) =
      xor (gf2ConvRange a b t s k₁) (gf2ConvRange a b t (s + k₁) k₂) := by
  induction k₁ generalizing s with
  | zero => simp [gf2ConvRange_zero]
  | succ k₁ ih =>
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega, gf2ConvRange_succ, gf2ConvRange_succ,
        ih (s + 1), show s + 1 + k₁ = s + (k₁ + 1) by omega]
    cases b.testBit s && (if s ≤ t then a.testBit (t - s) else false) <;>
      cases gf2ConvRange a b t (s + 1) k₁ <;>
      cases gf2ConvRange a b t (s + (k₁ + 1)) k₂ <;> rfl

private theorem gf2ConvRange_zero_gt (a b t s k : Nat) (h : ∀ j, s ≤ j → ¬ (j ≤ t)) :
    gf2ConvRange a b t s k = false := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [gf2ConvRange_succ]
    simp only [h s (Nat.le_refl _), ↓reduceIte, Bool.and_false, Bool.false_xor]
    exact ih (s + 1) (fun j hj => h j (by omega))

private theorem gf2ConvRange_eq_t_succ (a b t bits : Nat) (ht : t + 1 ≤ bits) :
    gf2ConvRange a b t 0 bits = gf2ConvRange a b t 0 (t + 1) := by
  have hsplit : bits = (t + 1) + (bits - (t + 1)) := by omega
  rw [hsplit, gf2ConvRange_add]
  rw [gf2ConvRange_zero_gt a b t (0 + (t + 1)) (bits - (t + 1)) (fun j hj => by omega)]
  exact Bool.xor_false _

private theorem gf2ConvRange_symm_aux (a b t : Nat) :
    ∀ k s, s + k = t + 1 →
      gf2ConvRange a b t s k = gf2ConvRange b a t 0 k := by
  intro k
  induction k with
  | zero => intro s _; rfl
  | succ k ih =>
    intro s hsk
    have hs : s = t - k := by omega
    have hslt : s ≤ t := by omega
    have hts : t - s = k := by omega
    have hklt : k ≤ t := by omega
    have htk : t - k = s := by omega
    rw [gf2ConvRange_succ a b t s k, gf2ConvRange_add b a t 0 k 1,
        gf2ConvRange_succ b a t (0 + k) 0, gf2ConvRange_zero, Bool.xor_false,
        ih (s + 1) (by omega)]
    simp only [Nat.zero_add, hslt, hts, hklt, htk, ↓reduceIte]
    cases b.testBit s <;> cases a.testBit k <;> cases gf2ConvRange b a t 0 k <;> rfl

/-- Full commutativity of `BigNat.clmul` over `GF(2)[x]` for bounded operands `a, b < 2^bits`. -/
theorem clmul_comm {a b bits : Nat} (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) :
    clmul a b bits = clmul b a bits := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [clmul_testBit, clmul_testBit]
  by_cases htb : t + 1 ≤ bits
  · rw [gf2ConvRange_eq_t_succ a b t bits htb, gf2ConvRange_eq_t_succ b a t bits htb]
    exact gf2ConvRange_symm_aux a b t (t + 1) 0 (by omega)
  · have h_ext : ∀ x y, y < 2 ^ bits →
        gf2ConvRange x y t 0 bits = gf2ConvRange x y t 0 (t + 1) := by
      intro x y hy
      have hsp : t + 1 = bits + (t + 1 - bits) := by omega
      rw [hsp, gf2ConvRange_add]
      have hz : gf2ConvRange x y t (0 + bits) (t + 1 - bits) = false := by
        apply gf2ConvRange_zero_beyond
        intro j hj1 _
        have hjlt : y < 2 ^ j :=
          Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega))
        exact testBit_of_lt_two_pow hjlt
      rw [hz, Bool.xor_false]
    rw [h_ext a b hb, h_ext b a ha]
    exact gf2ConvRange_symm_aux a b t (t + 1) 0 (by omega)

/-- Width-invariance: extending `bits` past the bit-width of `b` leaves `clmul a b bits` unchanged. -/
theorem clmul_eq_of_lt_two_pow {a b k₁ k₂ : Nat} (hb : b < 2 ^ k₁) (hle : k₁ ≤ k₂) :
    clmul a b k₁ = clmul a b k₂ := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [clmul_testBit, clmul_testBit]
  have hsp : k₂ = k₁ + (k₂ - k₁) := by omega
  rw [hsp, gf2ConvRange_add]
  have hz : gf2ConvRange a b t (0 + k₁) (k₂ - k₁) = false := by
    apply gf2ConvRange_zero_beyond
    intro j hj1 _
    have hjlt : b < 2 ^ j :=
      Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
    exact testBit_of_lt_two_pow hjlt
  rw [hz, Bool.xor_false]

private theorem clmulAux_mul_two_left (k a b acc : Nat) :
    clmulAux k (a * 2) b (acc * 2) = clmulAux k a b acc * 2 := by
  induction k generalizing a b acc with
  | zero => rfl
  | succ k ih =>
    unfold clmulAux clmulBit
    split
    · rw [← mul_two_xor, ih]
    · exact ih (a * 2) (b / 2) acc

theorem clmul_mul_two_left (a b bits : Nat) :
    clmul (a * 2) b bits = clmul a b bits * 2 := by
  unfold clmul
  simpa using clmulAux_mul_two_left bits a b 0

private theorem clmul_succ_right (a b k : Nat) :
    clmul a b (k + 1) = (if b % 2 == 1 then a else 0) ^^^ clmul a (b / 2) k * 2 := by
  unfold clmul
  change clmulAux k (a * 2) (b / 2) (if b % 2 == 1 then 0 ^^^ a else 0) = _
  cases h : (b % 2 == 1) with
  | false =>
    simp only [Nat.zero_xor]
    simpa using clmulAux_mul_two_left k a (b / 2) 0
  | true =>
    simp only [↓reduceIte, Nat.zero_xor]
    have hacc := clmulAux_acc_xor k (a * 2) (b / 2) a 0
    rw [Nat.xor_zero] at hacc
    rw [hacc]
    simpa using congrArg (a ^^^ ·) (clmulAux_mul_two_left k a (b / 2) 0)

theorem clmul_mul_two_right (a b k : Nat) :
    clmul a (b * 2) (k + 1) = clmul a b k * 2 := by
  rw [clmul_succ_right]
  have hmod : (b * 2) % 2 = 0 := Nat.mul_mod_left b 2
  have hdiv : (b * 2) / 2 = b := Nat.mul_div_cancel b (by decide : 0 < 2)
  rw [hmod, hdiv]
  simp [Nat.zero_xor]

/-- Full associativity of `BigNat.clmul` over `GF(2)[x]` whenever `b < 2^k₁`. -/
theorem clmul_assoc {a b c k₁ k₂ : Nat} (hb : b < 2 ^ k₁) :
    clmul (clmul a b k₁) c k₂ = clmul a (clmul b c k₂) (k₁ + k₂) := by
  induction k₂ generalizing c with
  | zero =>
    simp [clmul, clmulAux, clmulAux_zero_right]
  | succ k₂ ih =>
    rw [clmul_succ_right (clmul a b k₁) c k₂, clmul_succ_right b c k₂]
    rw [show k₁ + (k₂ + 1) = (k₁ + k₂) + 1 by omega, clmul_xor_right, clmul_mul_two_right]
    rw [← ih (c := c / 2)]
    cases (c % 2 == 1) with
    | false =>
      simp [clmul, clmulAux_zero_right]
    | true =>
      simp only [↓reduceIte]
      rw [← clmul_eq_of_lt_two_pow hb (show k₁ ≤ k₁ + k₂ + 1 by omega)]

private theorem xor_le_add_aux (n x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    x ^^^ y ≤ x + y := by
  induction n generalizing x y with
  | zero =>
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0; simp
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    have hx2 : x / 2 < 2 ^ n := by omega
    have hy2 : y / 2 < 2 ^ n := by omega
    have hih := ih (x / 2) (y / 2) hx2 hy2
    have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := div_two_xor x y
    have hmod : (x ^^^ y) % 2 ≤ x % 2 + y % 2 := by
      rw [mod_two_xor]
      have hx' : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy' : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;> simp [hx', hy']
    omega

private theorem xor_le_add (x y : Nat) : x ^^^ y ≤ x + y :=
  xor_le_add_aux (max x y + 1) x y
    (Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self)))
    (Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self)))

private theorem clmulAux_le_add_mul (k a b acc : Nat) :
    clmulAux k a b acc ≤ acc + a * b := by
  induction k generalizing a b acc with
  | zero =>
    simp [clmulAux]
  | succ k ih =>
    unfold clmulAux clmulBit
    dsimp only
    split
    · rename_i hmod
      have hm : b % 2 = 1 := beq_iff_eq.mp hmod
      have h1 := ih (a * 2) (b / 2) (acc ^^^ a)
      have h2 := xor_le_add acc a
      have hb : b = 2 * (b / 2) + 1 := by omega
      have hmul : a * b = a * 2 * (b / 2) + a := by
        calc a * b
          _ = a * (2 * (b / 2) + 1) := by rw [← hb]
          _ = a * (2 * (b / 2)) + a * 1 := Nat.mul_add ..
          _ = a * 2 * (b / 2) + a := by rw [Nat.mul_assoc, Nat.mul_one]
      omega
    · have h1 := ih (a * 2) (b / 2) acc
      have hb : 2 * (b / 2) ≤ b := by omega
      have hmul : a * 2 * (b / 2) ≤ a * b := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left a hb
      omega

/-- Carryless multiplication is bounded above by ordinary multiplication: `clmul a b bits ≤ a * b`. -/
theorem clmul_le_mul (a b bits : Nat) : clmul a b bits ≤ a * b := by
  simpa [clmul] using clmulAux_le_add_mul bits a b 0

/-- Bit-width bound: `a < 2^m ∧ b < 2^n → clmul a b n < 2^(m + n)`. -/
theorem clmul_lt_two_pow {a b m n : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ n) :
    clmul a b n < 2 ^ (m + n) := by
  have hle := clmul_le_mul a b n
  have hmul : a * b < 2 ^ m * 2 ^ n := by
    by_cases hb0 : b = 0
    · subst hb0
      simp [Nat.mul_zero]
      exact Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos n)
    · have h1 : a * b < 2 ^ m * b := Nat.mul_lt_mul_of_pos_right ha (Nat.pos_of_ne_zero hb0)
      have h2 : 2 ^ m * b < 2 ^ m * 2 ^ n := Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos m)
      exact Nat.lt_trans h1 h2
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt hle hmul

end ZeroFloat.Verify.BigNat

#print axioms ZeroFloat.Verify.BigNat.clmul_xor_left
#print axioms ZeroFloat.Verify.BigNat.clmul_xor_right
#print axioms ZeroFloat.Verify.BigNat.clmul_one_right
#print axioms ZeroFloat.Verify.BigNat.clmul_testBit
#print axioms ZeroFloat.Verify.BigNat.clmul_comm
#print axioms ZeroFloat.Verify.BigNat.clmul_assoc
#print axioms ZeroFloat.Verify.BigNat.clmul_le_mul
#print axioms ZeroFloat.Verify.BigNat.clmul_lt_two_pow
