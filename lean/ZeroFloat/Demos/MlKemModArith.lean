/-
  ZeroFloat Phase 1 Commercial CI Demo Target:
  FIPS 203 (ML-KEM / Kyber) Modular Arithmetic & NTT Butterfly Invariants (q = 3329)

  Models the exact float-free, bit-exact integer invariants produced when verifying
  Rust post-quantum cryptography implementations extracted to Lean 4 via Aeneas or hax:
    1. Modulus parameters: q = 3329 (q ≡ 1 mod 256), R = 2^16 = 65536,
       qinv = 62209 (q * qinv ≡ 1 mod R), qinvNeg = 3327 (q * qinvNeg + 1 ≡ 0 mod R).
    2. Barrett reduction soundness (range < q and exact congruence mod q for a < q^2).
    3. Montgomery reduction soundness (exact divisibility by R and congruence mod q).
    4. Modular add/sub and Cooley-Tukey / Gentleman-Sande NTT butterfly round-trip.

  100% constructive pure Lean 4 Init.Data.Nat (zero Mathlib, zero Float, zero String,
  zero omega/Int.Linear blowup, zero native_decide, zero sorry).
-/

namespace ZeroFloat.Demos.MlKemModArith

/-- FIPS 203 ML-KEM prime modulus q = 3329 = 13 * 2^8 + 1. -/
def q : Nat := 3329

/-- Montgomery radix R = 2^16 = 65536. -/
def R : Nat := 65536

/-- Modular inverse q^{-1} mod 2^16 = 62209. -/
def qinv : Nat := 62209

/-- Negative modular inverse -q^{-1} mod 2^16 = 3327. -/
def qinvNeg : Nat := 3327

/-- Barrett multiplier floor(2^26 / 3329) = 20158. -/
def barrettV : Nat := 20158

/-- Barrett shift denominator 2^26 = 67108864. -/
def barrettShift : Nat := 67108864

/-- Constant-time Barrett reduction over Nat (mirrors Rust `barrett_reduce`). -/
def barrettReduce (a : Nat) : Nat :=
  let t := (a * barrettV) / barrettShift
  let r := a - t * q
  if q ≤ r then r - q else r

/-- Unsigned Montgomery reduction over Nat (mirrors Rust `montgomery_reduce`). -/
def montgomeryReduce (a : Nat) : Nat :=
  let u := (a * qinvNeg) % R
  (a + u * q) / R

/-- Modular addition mod q on canonical residues [0, q). -/
def modAdd (a b : Nat) : Nat :=
  let s := a + b
  if q ≤ s then s - q else s

/-- Modular subtraction mod q on canonical residues [0, q). -/
def modSub (a b : Nat) : Nat :=
  if b ≤ a then a - b else a + q - b

/-- ML-KEM modulus supports 256-point NTT (256 | q - 1). -/
theorem mlkem_modulus_ntt_friendly : q % 256 = 1 := rfl

/-- Montgomery inverse identity: q * qinv ≡ 1 (mod 2^16). -/
theorem montgomery_qinv_unit : (q * qinv) % R = 1 := rfl

/-- Negative Montgomery inverse identity: q * qinvNeg + 1 ≡ 0 (mod 2^16). -/
theorem montgomery_qinv_neg_zero : (q * qinvNeg + 1) % R = 0 := rfl

/-- Exact Barrett remainder identity: 2^26 = barrettV * q + 2882. -/
private theorem barrettShift_eq : barrettShift = barrettV * q + 2882 := rfl

/-- Barrett multiplier lower bound: q * barrettV ≤ 2^26. -/
theorem barrett_mul_bounds :
    q * barrettV ≤ barrettShift ∧ barrettShift < q * (barrettV + 1) :=
  ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- Barrett quotient lower bound: ((a * barrettV) / barrettShift) * q ≤ a. -/
theorem barrett_quot_lower (a : Nat) :
    ((a * barrettV) / barrettShift) * q ≤ a := by
  have hpos : 0 < barrettShift := Nat.zero_lt_succ 67108863
  have hdiv : ((a * barrettV) / barrettShift) * barrettShift ≤ a * barrettV :=
    Nat.div_mul_le_self (a * barrettV) barrettShift
  have h1 : (((a * barrettV) / barrettShift) * barrettShift) * q ≤ (a * barrettV) * q :=
    Nat.mul_le_mul_right q hdiv
  have h2 : (a * barrettV) * q ≤ a * barrettShift := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left a (by rw [Nat.mul_comm]; exact barrett_mul_bounds.1)
  have h3 : (((a * barrettV) / barrettShift) * q) * barrettShift ≤ a * barrettShift := by
    have hcomm : (((a * barrettV) / barrettShift) * q) * barrettShift =
        (((a * barrettV) / barrettShift) * barrettShift) * q := by
      rw [Nat.mul_assoc, Nat.mul_comm q barrettShift, ← Nat.mul_assoc]
    rw [hcomm]
    exact Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_right h3 hpos

/-- General Barrett quotient upper bound for any parameters with `s = v * q + r` and `q * r ≤ s`. -/
private theorem barrett_quot_upper_gen (mq v s r a : Nat)
    (hs : s = v * mq + r) (hpos : 0 < s) (hqpos : 0 < mq)
    (hrem : mq * r ≤ s) (ha : a < mq * mq) :
    a < (((a * v) / s) + 2) * mq := by
  have hdm : s * ((a * v) / s) + (a * v) % s = a * v := Nat.div_add_mod (a * v) s
  have hmodlt : (a * v) % s < s := Nat.mod_lt (a * v) hpos
  have hlt1 : a * v < ((a * v) / s + 1) * s := by
    have hstep : s * ((a * v) / s) + (a * v) % s < s * ((a * v) / s) + s :=
      Nat.add_lt_add_left hmodlt _
    rw [hdm, Nat.mul_comm s _, ← Nat.succ_mul] at hstep
    exact hstep
  have hlt2 : (a * v) * mq < (((a * v) / s + 1) * s) * mq :=
    Nat.mul_lt_mul_of_pos_right hlt1 hqpos
  have hrem_le : a * r ≤ mq * s := by
    have h1 : a * r ≤ (mq * mq) * r := Nat.mul_le_mul_right r (Nat.le_of_lt ha)
    have h2 : (mq * mq) * r ≤ mq * s := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left mq hrem
    exact Nat.le_trans h1 h2
  have hsum : a * s < (((a * v) / s + 2) * mq) * s := by
    have hlhs : a * s = (a * v) * mq + a * r := by
      rw [hs, Nat.mul_add, Nat.mul_assoc]
    have hrhs : (((a * v) / s + 2) * mq) * s = (((a * v) / s + 1) * s) * mq + mq * s := by
      have h2eq : (a * v) / s + 2 = ((a * v) / s + 1) + 1 :=
        (Nat.add_assoc ((a * v) / s) 1 1).symm
      have hm : (((a * v) / s + 1) * mq) * s = (((a * v) / s + 1) * s) * mq := by
        rw [Nat.mul_assoc, Nat.mul_comm mq s, ← Nat.mul_assoc]
      rw [h2eq, Nat.add_mul, Nat.one_mul, Nat.add_mul, hm]
    rw [hlhs, hrhs]
    exact Nat.add_lt_add_of_lt_of_le hlt2 hrem_le
  exact Nat.lt_of_mul_lt_mul_right hsum

/-- Barrett quotient upper bound for all a < q^2: a < (t + 2) * q. -/
theorem barrett_quot_upper (a : Nat) (ha : a < q * q) :
    a < (((a * barrettV) / barrettShift) + 2) * q :=
  barrett_quot_upper_gen q barrettV barrettShift 2882 a
    barrettShift_eq (Nat.zero_lt_succ 67108863) (Nat.zero_lt_succ 3328)
    (Nat.le_of_ble_eq_true rfl) ha

/-- General Barrett reduction range theorem over abstract parameters. -/
private theorem barrett_reduce_lt_q_gen (mq t a : Nat) (hlo : t * mq ≤ a) (hhi : a < (t + 2) * mq) :
    (if mq ≤ a - t * mq then a - t * mq - mq else a - t * mq) < mq := by
  split
  next hge =>
    have hadd : (a - t * mq - mq) + (t * mq + mq) = a := by
      rw [← Nat.add_assoc, Nat.add_comm _ (t * mq),
          Nat.add_assoc, Nat.sub_add_cancel hge, Nat.add_comm, Nat.sub_add_cancel hlo]
    have hlt_add : (a - t * mq - mq) + (t * mq + mq) < mq + (t * mq + mq) := by
      rw [hadd]
      have h2 : (t + 2) * mq = mq + (t * mq + mq) := by
        have h2eq : t + 2 = (t + 1) + 1 := (Nat.add_assoc t 1 1).symm
        rw [h2eq, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [← h2]
      exact hhi
    exact Nat.lt_of_add_lt_add_right hlt_add
  next hlt =>
    exact Nat.lt_of_not_le hlt

/-- Barrett reduction always returns a canonical residue strictly less than q. -/
theorem barrett_reduce_lt_q (a : Nat) (ha : a < q * q) :
    barrettReduce a < q :=
  barrett_reduce_lt_q_gen q ((a * barrettV) / barrettShift) a
    (barrett_quot_lower a) (barrett_quot_upper a ha)

/-- General Barrett reduction exactness theorem over abstract parameters. -/
private theorem barrett_reduce_mod_eq_gen (mq t a : Nat) (hlo : t * mq ≤ a) (hhi : a < (t + 2) * mq) :
    (if mq ≤ a - t * mq then a - t * mq - mq else a - t * mq) = a % mq := by
  have hltq := barrett_reduce_lt_q_gen mq t a hlo hhi
  if hge : mq ≤ a - t * mq then
    simp only [hge, ite_true] at hltq ⊢
    have ha_eq : (a - t * mq - mq) + (t + 1) * mq = a := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc,
          Nat.add_comm _ (t * mq),
          Nat.add_assoc, Nat.sub_add_cancel hge, Nat.add_comm, Nat.sub_add_cancel hlo]
    have hmod : ((a - t * mq - mq) + (t + 1) * mq) % mq = a - t * mq - mq := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltq]
    rw [ha_eq] at hmod
    exact hmod.symm
  else
    simp only [hge, ite_false] at hltq ⊢
    have ha_eq : (a - t * mq) + t * mq = a := Nat.sub_add_cancel hlo
    have hmod : ((a - t * mq) + t * mq) % mq = a - t * mq := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltq]
    rw [ha_eq] at hmod
    exact hmod.symm

/-- Barrett reduction is exact: barrettReduce a = a % q for all a < q^2. -/
theorem barrett_reduce_mod_eq (a : Nat) (ha : a < q * q) :
    barrettReduce a = a % q :=
  barrett_reduce_mod_eq_gen q ((a * barrettV) / barrettShift) a
    (barrett_quot_lower a) (barrett_quot_upper a ha)

/-- Exact Montgomery inverse multiple: 1 + qinvNeg * q = 169 * R. -/
private theorem montgomery_factor_eq : 1 + qinvNeg * q = 169 * R := rfl

/-- General Montgomery divisibility theorem over abstract parameters. -/
private theorem montgomery_divisible_gen (mq mR mqi mk a : Nat) (hfac : 1 + mqi * mq = mk * mR) :
    (a + ((a * mqi) % mR) * mq) % mR = 0 := by
  have hdm : mR * ((a * mqi) / mR) + (a * mqi) % mR = a * mqi :=
    Nat.div_add_mod (a * mqi) mR
  have heq : (a + ((a * mqi) % mR) * mq) + (((a * mqi) / mR) * mq) * mR = (a * mk) * mR := by
    have h1 : (a + ((a * mqi) % mR) * mq) + (((a * mqi) / mR) * mq) * mR =
        a + (mR * ((a * mqi) / mR) + (a * mqi) % mR) * mq := by
      have hm : (((a * mqi) / mR) * mq) * mR = (mR * ((a * mqi) / mR)) * mq := by
        rw [Nat.mul_assoc, Nat.mul_comm mq mR, ← Nat.mul_assoc, Nat.mul_comm ((a * mqi) / mR) mR]
      rw [Nat.add_assoc, hm, Nat.add_comm (((a * mqi) % mR) * mq), ← Nat.add_mul]
    have hfactor : a + a * (mqi * mq) = a * (1 + mqi * mq) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [h1, hdm, Nat.mul_assoc, hfactor, hfac, ← Nat.mul_assoc]
  have hmod : ((a + ((a * mqi) % mR) * mq) + (((a * mqi) / mR) * mq) * mR) % mR = 0 := by
    rw [heq, Nat.mul_mod_left]
  rw [Nat.add_mul_mod_self_right] at hmod
  exact hmod

/-- Montgomery numerator a + u * q is always an exact multiple of R = 2^16. -/
theorem montgomery_divisible (a : Nat) :
    (a + ((a * qinvNeg) % R) * q) % R = 0 :=
  montgomery_divisible_gen q R qinvNeg 169 a montgomery_factor_eq

/-- General Montgomery reduction soundness theorem over abstract parameters. -/
private theorem montgomery_reduce_sound_gen (mq mR mqi a : Nat)
    (hdiv : (a + ((a * mqi) % mR) * mq) % mR = 0) :
    (((a + ((a * mqi) % mR) * mq) / mR) * mR) % mq = a % mq := by
  have hmul : ((a + ((a * mqi) % mR) * mq) / mR) * mR = a + ((a * mqi) % mR) * mq := by
    have hdm := Nat.div_add_mod (a + ((a * mqi) % mR) * mq) mR
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm
  rw [hmul, Nat.add_mul_mod_self_right]

/-- Montgomery reduction soundness: montgomeryReduce a * R ≡ a (mod q) for all a : Nat. -/
theorem montgomery_reduce_sound (a : Nat) :
    (montgomeryReduce a * R) % q = a % q :=
  montgomery_reduce_sound_gen q R qinvNeg a (montgomery_divisible a)

/-- General modular addition specification over abstract modulus `mq`. -/
private theorem modAdd_spec_gen (mq a b : Nat) (ha : a < mq) (hb : b < mq) :
    (if mq ≤ a + b then a + b - mq else a + b) = (a + b) % mq ∧
    (if mq ≤ a + b then a + b - mq else a + b) < mq := by
  split
  next hge =>
    have hlt : a + b - mq < mq := by
      have h1 : (a + b - mq) + mq = a + b := Nat.sub_add_cancel hge
      have h2 : a + b < mq + mq := Nat.add_lt_add ha hb
      rw [← h1] at h2
      exact Nat.lt_of_add_lt_add_right h2
    have hmod : ((a + b - mq) + mq) % mq = a + b - mq := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [Nat.sub_add_cancel hge] at hmod
    exact ⟨hmod.symm, hlt⟩
  next hlt =>
    have hlt' : a + b < mq := Nat.lt_of_not_le hlt
    exact ⟨(Nat.mod_eq_of_lt hlt').symm, hlt'⟩

/-- Modular addition specification on canonical residues [0, q). -/
theorem modAdd_spec (a b : Nat) (ha : a < q) (hb : b < q) :
    modAdd a b = (a + b) % q ∧ modAdd a b < q :=
  modAdd_spec_gen q a b ha hb

/-- General modular subtraction specification over abstract modulus `mq`. -/
private theorem modSub_spec_gen (mq a b : Nat) (ha : a < mq) (hb : b < mq) :
    ((if b ≤ a then a - b else a + mq - b) + b) % mq = a ∧
    (if b ≤ a then a - b else a + mq - b) < mq := by
  split
  next hle =>
    have hlt : a - b < mq := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
    rw [Nat.sub_add_cancel hle, Nat.mod_eq_of_lt ha]
    exact ⟨rfl, hlt⟩
  next hlt_ab =>
    have hab : a < b := Nat.lt_of_not_le hlt_ab
    have hble : b ≤ a + mq := Nat.le_trans (Nat.le_of_lt hb) (Nat.le_add_left mq a)
    have hlt : a + mq - b < mq := by
      have h1 : (a + mq - b) + b = a + mq := Nat.sub_add_cancel hble
      have h2 : a + mq < mq + b := by
        rw [Nat.add_comm mq b]
        exact Nat.add_lt_add_right hab mq
      rw [← h1] at h2
      exact Nat.lt_of_add_lt_add_right h2
    rw [Nat.sub_add_cancel hble, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    exact ⟨rfl, hlt⟩

/-- Modular subtraction specification on canonical residues [0, q). -/
theorem modSub_spec (a b : Nat) (ha : a < q) (hb : b < q) :
    (modSub a b + b) % q = a ∧ modSub a b < q :=
  modSub_spec_gen q a b ha hb

/-- General NTT butterfly round-trip invariant over abstract modulus `mq`. -/
private theorem ntt_butterfly_roundtrip_gen (mq a b x y : Nat)
    (ha : a < mq) (hb : b < mq)
    (hx : x = (a + b) % mq) (hy : (y + b) % mq = a) :
    (x + y) % mq = (2 * a) % mq := by
  have hsum : (x + (y + b)) % mq = (a + b + a) % mq := by
    rw [Nat.add_mod, hx, hy, Nat.mod_mod]
    have ha_mod : a = a % mq := (Nat.mod_eq_of_lt ha).symm
    have hstep : ((a + b) % mq + a % mq) % mq = (a + b + a) % mq := (Nat.add_mod (a + b) a mq).symm
    rw [← ha_mod] at hstep
    exact hstep
  have hlhs : x + (y + b) = (x + y) + b := (Nat.add_assoc _ _ _).symm
  have hrhs : a + b + a = 2 * a + b := by
    rw [Nat.two_mul, Nat.add_assoc, Nat.add_comm b a, ← Nat.add_assoc]
  rw [hlhs, hrhs] at hsum
  have hqb : b + (mq - b) = mq := Nat.add_sub_of_le (Nat.le_of_lt hb)
  have hstep : (((x + y) + b) + (mq - b)) % mq = ((2 * a + b) + (mq - b)) % mq := by
    rw [Nat.add_mod ((x + y) + b), hsum, ← Nat.add_mod]
  rw [Nat.add_assoc, hqb, Nat.add_mod_right, Nat.add_assoc, hqb, Nat.add_mod_right] at hstep
  exact hstep

/-- NTT butterfly round-trip invariant: (a ⊕ b) + (a ⊖ b) ≡ 2a (mod q) for all a, b < q. -/
theorem ntt_butterfly_roundtrip (a b : Nat) (ha : a < q) (hb : b < q) :
    (modAdd a b + modSub a b) % q = (2 * a) % q :=
  ntt_butterfly_roundtrip_gen q a b (modAdd a b) (modSub a b) ha hb
    (modAdd_spec a b ha hb).1 (modSub_spec a b ha hb).1

end ZeroFloat.Demos.MlKemModArith
