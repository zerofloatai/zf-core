/-
  ZeroFloat.Verify.BigNatOpsSoundness
  Mechanized soundness of the remaining `BigNat` operations matching
  `crates/zf-core/src/bignat.rs` and `arena_ndjson.rs`:
  - Canonical uniqueness (`canonical_toNat_inj`, `eqLimbs_iff`) and 3-way ordering (`cmpLimbs`)
  - Borrowing subtraction (`subLimbs`, `subTruncLimbs`)
  - Arbitrary limb+bit shifts (`shlBits`, `shrBits`)
  - Decimal digit parsing (`fromDecimalDigits`)
  - Bitwise limb operations (`andLimbs`, `orLimbs`, `xorLimbs`)
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

import ZeroFloat.Verify.BigNatSoundness

namespace ZeroFloat.Verify

namespace BigNat

/-! ### Canonical Uniqueness & 3-Way Comparison (`cmpLimbs`) -/

theorem toNat_inj_sameLen :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      BoundedLimbs xs → BoundedLimbs ys → toNat xs = toNat ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hbx, hby, heq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [toNat] at heq
    have hB : 0 < BASE := base_pos
    have hx : x < BASE := hbx.1
    have hy : y < BASE := hby.1
    have htail : toNat xs = toNat ys := by
      by_cases hlt : toNat xs < toNat ys
      · have hle : BASE * toNat xs + BASE ≤ BASE * toNat ys := by
          have h1 : BASE * (toNat xs + 1) ≤ BASE * toNat ys := Nat.mul_le_mul_left BASE hlt
          simpa [Nat.mul_add, Nat.mul_one] using h1
        omega
      · by_cases hgt : toNat ys < toNat xs
        · have h1 : BASE * (toNat ys + 1) ≤ BASE * toNat xs := Nat.mul_le_mul_left BASE hgt
          rw [Nat.mul_add, Nat.mul_one] at h1
          have h2 : y + BASE * toNat ys < BASE * toNat ys + BASE := by omega
          have h3 : y + BASE * toNat ys < BASE * toNat xs := Nat.lt_of_lt_of_le h2 h1
          omega
        · omega
    have hxy : x = y := by rw [htail] at heq; omega
    have hxs : xs = ys := toNat_inj_sameLen xs ys hlen hbx.2 hby.2 htail
    rw [hxy, hxs]
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

theorem canonical_toNat_inj {xs ys : List Nat}
    (hcx : Canonical xs) (hcy : Canonical ys) (heq : toNat xs = toNat ys) :
    xs = ys := by
  by_cases hlt : xs.length < ys.length
  · have := toNat_lt_of_length_lt hcx.1 hcy.2 hlt
    omega
  · by_cases hgt : ys.length < xs.length
    · have := toNat_lt_of_length_lt hcy.1 hcx.2 hgt
      omega
    · have hlen : xs.length = ys.length := by omega
      exact toNat_inj_sameLen xs ys hlen hcx.1 hcy.1 heq

theorem eqLimbs_iff {xs ys : List Nat} (hcx : Canonical xs) (hcy : Canonical ys) :
    xs = ys ↔ toNat xs = toNat ys :=
  ⟨fun h => by rw [h], canonical_toNat_inj hcx hcy⟩

/-- 3-way comparison of equal-length limb lists (from most-significant to least-significant). -/
def cmpSameLen : List Nat → List Nat → Ordering
  | [], [] => .eq
  | x :: xs, y :: ys =>
    match cmpSameLen xs ys with
    | .eq => compare x y
    | ord => ord
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt

/-- 3-way comparison of canonical limb lists matching `BigNat::cmp_nat`. -/
def cmpLimbs (xs ys : List Nat) : Ordering :=
  match compare xs.length ys.length with
  | .eq => cmpSameLen xs ys
  | ord => ord

private theorem compare_nat_lt {a b : Nat} (h : a < b) : compare a b = .lt := by
  simp [compare, compareOfLessAndEq, h]

private theorem compare_nat_gt {a b : Nat} (h : b < a) : compare a b = .gt := by
  have h1 : ¬ (a < b) := by omega
  have h2 : ¬ (a = b) := by omega
  simp [compare, compareOfLessAndEq, h1, h2]

private theorem compare_nat_eq {a b : Nat} (h : a = b) : compare a b = .eq := by
  subst h
  simp [compare, compareOfLessAndEq]

theorem cmpSameLen_eq_compare :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      BoundedLimbs xs → BoundedLimbs ys →
      cmpSameLen xs ys = compare (toNat xs) (toNat ys)
  | [], [], _, _, _ => by simp [cmpSameLen, toNat]
  | x :: xs, y :: ys, hlen, hbx, hby => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ih := cmpSameLen_eq_compare xs ys hlen hbx.2 hby.2
    unfold cmpSameLen
    rw [ih]
    have hx : x < BASE := hbx.1
    have hy : y < BASE := hby.1
    by_cases hlt : toNat xs < toNat ys
    · rw [compare_nat_lt hlt]
      have hmul : BASE * toNat xs + BASE ≤ BASE * toNat ys := by
        have : BASE * (toNat xs + 1) ≤ BASE * toNat ys := Nat.mul_le_mul_left BASE hlt
        simpa [Nat.mul_add, Nat.mul_one] using this
      have htot : toNat (x :: xs) < toNat (y :: ys) := by simp only [toNat]; omega
      exact (compare_nat_lt htot).symm
    · by_cases hgt : toNat ys < toNat xs
      · rw [compare_nat_gt hgt]
        have hmul : BASE * toNat ys + BASE ≤ BASE * toNat xs := by
          have : BASE * (toNat ys + 1) ≤ BASE * toNat xs := Nat.mul_le_mul_left BASE hgt
          simpa [Nat.mul_add, Nat.mul_one] using this
        have htot : toNat (y :: ys) < toNat (x :: xs) := by simp only [toNat]; omega
        exact (compare_nat_gt htot).symm
      · have heq : toNat xs = toNat ys := by omega
        rw [compare_nat_eq heq]
        simp only [toNat, heq]
        by_cases hxy1 : x < y
        · rw [compare_nat_lt hxy1, compare_nat_lt (by omega)]
        · by_cases hxy2 : y < x
          · rw [compare_nat_gt hxy2, compare_nat_gt (by omega)]
          · have : x = y := by omega
            subst this
            rw [compare_nat_eq rfl, compare_nat_eq rfl]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

theorem cmpLimbs_eq_compare {xs ys : List Nat}
    (hcx : Canonical xs) (hcy : Canonical ys) :
    cmpLimbs xs ys = compare (toNat xs) (toNat ys) := by
  unfold cmpLimbs
  by_cases hlt : xs.length < ys.length
  · rw [compare_nat_lt hlt]
    exact (compare_nat_lt (toNat_lt_of_length_lt hcx.1 hcy.2 hlt)).symm
  · by_cases hgt : ys.length < xs.length
    · rw [compare_nat_gt hgt]
      exact (compare_nat_gt (toNat_lt_of_length_lt hcy.1 hcx.2 hgt)).symm
    · have hlen : xs.length = ys.length := by omega
      rw [compare_nat_eq hlen]
      exact cmpSameLen_eq_compare xs ys hlen hcx.1 hcy.1

/-! ### Borrowing Subtraction (`subLimbs`, `subTruncLimbs`) -/

/-- Ripple-borrow limb subtraction with borrow `b ∈ {0, 1}`. -/
def subLimbsAux : List Nat → List Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, [], b =>
    if b ≤ x then (x - b) :: subLimbsAux xs [] 0
    else (x + BASE - b) :: subLimbsAux xs [] 1
  | x :: xs, y :: ys, b =>
    if y + b ≤ x then (x - (y + b)) :: subLimbsAux xs ys 0
    else (x + BASE - (y + b)) :: subLimbsAux xs ys 1

/-- Exact canonical limb subtraction (valid when `toNat ys ≤ toNat xs`). -/
def subLimbs (xs ys : List Nat) : List Nat :=
  normalize (subLimbsAux xs ys 0)

/-- Truncating limb subtraction matching `BigNat::sub_trunc`. -/
def subTruncLimbs (xs ys : List Nat) : List Nat :=
  match cmpLimbs xs ys with
  | .gt => subLimbs xs ys
  | _ => []

theorem boundedLimbs_subLimbsAux :
    ∀ (xs ys : List Nat) (b : Nat), b ≤ 1 →
      BoundedLimbs xs → BoundedLimbs ys → BoundedLimbs (subLimbsAux xs ys b)
  | [], _, _, _, _, _ => trivial
  | x :: xs, [], b, hb, hbx, _ => by
    unfold subLimbsAux
    have hx : x < BASE := hbx.1
    split
    · exact ⟨by omega, boundedLimbs_subLimbsAux xs [] 0 (by omega) hbx.2 trivial⟩
    · exact ⟨by omega, boundedLimbs_subLimbsAux xs [] 1 (by omega) hbx.2 trivial⟩
  | x :: xs, y :: ys, b, hb, hbx, hby => by
    unfold subLimbsAux
    have hx : x < BASE := hbx.1
    have hy : y < BASE := hby.1
    split
    · exact ⟨by omega, boundedLimbs_subLimbsAux xs ys 0 (by omega) hbx.2 hby.2⟩
    · exact ⟨by omega, boundedLimbs_subLimbsAux xs ys 1 (by omega) hbx.2 hby.2⟩

theorem toNat_subLimbsAux :
    ∀ (xs ys : List Nat) (b : Nat), b ≤ 1 →
      BoundedLimbs xs → BoundedLimbs ys → toNat ys + b ≤ toNat xs →
      toNat (subLimbsAux xs ys b) + toNat ys + b = toNat xs
  | [], ys, b, _, _, _, hle => by
    simp only [toNat] at hle
    have hys : toNat ys = 0 := by omega
    have hb : b = 0 := by omega
    simp [subLimbsAux, toNat, hys, hb]
  | x :: xs, [], b, hb, hbx, _, hle => by
    unfold subLimbsAux
    have hx : x < BASE := hbx.1
    simp only [toNat, Nat.add_zero] at hle ⊢
    split
    · rename_i hge
      have hle' : toNat [] + 0 ≤ toNat xs := by simp [toNat]
      have ih := toNat_subLimbsAux xs [] 0 (by omega) hbx.2 trivial hle'
      simp only [toNat, Nat.add_zero] at ih
      simp only [toNat, ih]
      omega
    · rename_i hlt
      have hxs : 1 ≤ toNat xs := by
        cases h0 : toNat xs with
        | zero =>
          rw [h0, Nat.mul_zero, Nat.add_zero] at hle
          omega
        | succ k => omega
      have ih := toNat_subLimbsAux xs [] 1 (by omega) hbx.2 trivial (by simp [toNat]; omega)
      simp only [toNat, Nat.add_zero] at ih
      have hmul : BASE * (toNat (subLimbsAux xs [] 1) + 1) = BASE * toNat xs := by rw [ih]
      rw [Nat.mul_add, Nat.mul_one] at hmul
      simp only [toNat]
      omega
  | x :: xs, y :: ys, b, hb, hbx, hby, hle => by
    unfold subLimbsAux
    have hx : x < BASE := hbx.1
    have hy : y < BASE := hby.1
    simp only [toNat] at hle ⊢
    split
    · rename_i hge
      have hys : toNat ys + 0 ≤ toNat xs := by
        by_cases hgt : toNat ys ≤ toNat xs
        · omega
        · have h1 : toNat xs + 1 ≤ toNat ys := by omega
          have hmul : BASE * (toNat xs + 1) ≤ BASE * toNat ys := Nat.mul_le_mul_left BASE h1
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
      have ih := toNat_subLimbsAux xs ys 0 (by omega) hbx.2 hby.2 hys
      simp only [Nat.add_zero] at ih
      have hmul : BASE * (toNat (subLimbsAux xs ys 0) + toNat ys) = BASE * toNat xs := by
        rw [ih]
      rw [Nat.mul_add] at hmul
      simp only [toNat]
      omega
    · rename_i hlt
      have hys : toNat ys + 1 ≤ toNat xs := by
        by_cases hgt : toNat ys + 1 ≤ toNat xs
        · exact hgt
        · have h1 : toNat xs ≤ toNat ys := by omega
          have hmul : BASE * toNat xs ≤ BASE * toNat ys := Nat.mul_le_mul_left BASE h1
          omega
      have ih := toNat_subLimbsAux xs ys 1 (by omega) hbx.2 hby.2 hys
      have hmul : BASE * (toNat (subLimbsAux xs ys 1) + toNat ys + 1) = BASE * toNat xs := by
        rw [ih]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
      simp only [toNat]
      omega

theorem toNat_subLimbs {xs ys : List Nat}
    (hbx : BoundedLimbs xs) (hby : BoundedLimbs ys) (hle : toNat ys ≤ toNat xs) :
    toNat (subLimbs xs ys) = toNat xs - toNat ys := by
  unfold subLimbs
  rw [toNat_normalize]
  have h := toNat_subLimbsAux xs ys 0 (by omega) hbx hby (by omega)
  omega

theorem canonical_subLimbs {xs ys : List Nat}
    (hbx : BoundedLimbs xs) (hby : BoundedLimbs ys) :
    Canonical (subLimbs xs ys) :=
  canonical_normalize (boundedLimbs_subLimbsAux xs ys 0 (by omega) hbx hby)

theorem toNat_subTruncLimbs {xs ys : List Nat}
    (hcx : Canonical xs) (hcy : Canonical ys) :
    toNat (subTruncLimbs xs ys) = toNat xs - toNat ys := by
  unfold subTruncLimbs
  rw [cmpLimbs_eq_compare hcx hcy]
  by_cases hgt : toNat ys < toNat xs
  · rw [compare_nat_gt hgt]
    exact toNat_subLimbs hcx.1 hcy.1 (by omega)
  · by_cases heq : toNat xs = toNat ys
    · rw [compare_nat_eq heq]
      simp [toNat, heq]
    · have hlt : toNat xs < toNat ys := by omega
      rw [compare_nat_lt hlt]
      simp [toNat]
      omega

theorem canonical_subTruncLimbs {xs ys : List Nat}
    (hcx : Canonical xs) (hcy : Canonical ys) :
    Canonical (subTruncLimbs xs ys) := by
  unfold subTruncLimbs
  cases cmpLimbs xs ys
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩
  · exact canonical_subLimbs hcx.1 hcy.1

/-! ### Arbitrary Limb + Bit Shifts (`shlBits`, `shrBits`) -/

/-- Shift limbs left by `s` bits (`s < 32`) with incoming carry. -/
def shlSmallAux : List Nat → Nat → Nat → List Nat
  | [], _, carry => if carry == 0 then [] else [carry]
  | x :: xs, s, carry =>
    let v := x * 2 ^ s + carry
    (v % BASE) :: shlSmallAux xs s (v / BASE)

/-- Arbitrary bit-level left shift matching `BigNat::shl`. -/
def shlBits (xs : List Nat) (k : Nat) : List Nat :=
  normalize (List.replicate (k / 32) 0 ++ shlSmallAux xs (k % 32) 0)

private theorem toNat_replicate_zero (w : Nat) (ys : List Nat) :
    toNat (List.replicate w 0 ++ ys) = BASE ^ w * toNat ys := by
  induction w with
  | zero => simp
  | succ w ih =>
    simp only [List.replicate_succ, List.cons_append, toNat, Nat.zero_add, ih]
    rw [Nat.pow_succ, Nat.mul_comm (BASE ^ w) BASE, Nat.mul_assoc]

private theorem toNat_shlSmallAux :
    ∀ (xs : List Nat) (s carry : Nat),
      toNat (shlSmallAux xs s carry) = toNat xs * 2 ^ s + carry
  | [], _, carry => by
    unfold shlSmallAux
    split
    · rename_i hc; simp only [beq_iff_eq] at hc; simp [toNat, hc]
    · simp [toNat]
  | x :: xs, s, carry => by
    unfold shlSmallAux
    have ih := toNat_shlSmallAux xs s ((x * 2 ^ s + carry) / BASE)
    simp only [toNat] at ih ⊢
    rw [ih]
    have hdm : (x * 2 ^ s + carry) % BASE + BASE * ((x * 2 ^ s + carry) / BASE) =
        x * 2 ^ s + carry := Nat.mod_add_div _ _
    have hmul : (x + BASE * toNat xs) * 2 ^ s + carry =
        x * 2 ^ s + carry + BASE * (toNat xs * 2 ^ s) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (toNat xs) (2 ^ s)]
      omega
    rw [hmul]
    rw [Nat.mul_add]
    omega

private theorem boundedLimbs_shlSmallAux :
    ∀ (xs : List Nat) (s carry : Nat),
      s < 32 → carry < 2 ^ s → BoundedLimbs xs → BoundedLimbs (shlSmallAux xs s carry)
  | [], s, carry, hs, hcarry, _ => by
    unfold shlSmallAux
    split
    · trivial
    · have hpow : 2 ^ s < BASE := by
        have : 2 ^ s < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hs
        simpa [BASE] using this
      exact ⟨by omega, trivial⟩
  | x :: xs, s, carry, hs, hcarry, hbx => by
    unfold shlSmallAux
    have hB : 0 < BASE := base_pos
    have hx : x < BASE := hbx.1
    have hlt : x * 2 ^ s + carry < BASE * 2 ^ s := by
      have h1 : x * 2 ^ s + 2 ^ s = (x + 1) * 2 ^ s := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (x + 1) * 2 ^ s ≤ BASE * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) (by omega)
      omega
    have hdiv : (x * 2 ^ s + carry) / BASE < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul hB]
      rwa [Nat.mul_comm (2 ^ s) BASE]
    exact ⟨Nat.mod_lt _ hB, boundedLimbs_shlSmallAux xs s ((x * 2 ^ s + carry) / BASE) hs hdiv hbx.2⟩

private theorem boundedLimbs_replicate_zero (w : Nat) {ys : List Nat} (hb : BoundedLimbs ys) :
    BoundedLimbs (List.replicate w 0 ++ ys) := by
  induction w with
  | zero => exact hb
  | succ w ih => exact ⟨base_pos, ih⟩

theorem toNat_shlBits (xs : List Nat) (k : Nat) :
    toNat (shlBits xs k) = toNat xs * 2 ^ k := by
  unfold shlBits
  rw [toNat_normalize, toNat_replicate_zero, toNat_shlSmallAux, Nat.add_zero]
  have hbase : BASE = 2 ^ 32 := by decide
  rw [hbase, ← Nat.pow_mul, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (32 * (k / 32))) (toNat xs),
    Nat.mul_assoc, ← Nat.pow_add, Nat.div_add_mod]

theorem canonical_shlBits {xs : List Nat} (hb : BoundedLimbs xs) (k : Nat) :
    Canonical (shlBits xs k) := by
  unfold shlBits
  apply canonical_normalize
  apply boundedLimbs_replicate_zero
  exact boundedLimbs_shlSmallAux xs (k % 32) 0 (Nat.mod_lt k (by omega)) (Nat.two_pow_pos _) hb

/-- Shift limbs right by `s` bits (`s < 32`). -/
def shrSmall (xs : List Nat) (s : Nat) : List Nat :=
  match xs with
  | [] => []
  | x :: rest =>
    let lo := x / 2 ^ s
    let hi := match rest with
      | [] => 0
      | y :: _ => (y % 2 ^ s) * 2 ^ (32 - s)
    (lo + hi) :: shrSmall rest s

/-- Arbitrary bit-level right shift matching `BigNat::shr`. -/
def shrBits (xs : List Nat) (k : Nat) : List Nat :=
  normalize (shrSmall (xs.drop (k / 32)) (k % 32))

private theorem toNat_drop {xs : List Nat} (hb : BoundedLimbs xs) (w : Nat) :
    toNat (xs.drop w) = toNat xs / BASE ^ w := by
  induction xs generalizing w with
  | nil => simp [toNat]
  | cons x xs ih =>
    cases w with
    | zero => simp
    | succ w =>
      simp only [List.drop_succ_cons, toNat]
      rw [ih hb.2 w]
      have hx : x < BASE := hb.1
      have hB : 0 < BASE := base_pos
      have hdiv1 : (x + BASE * toNat xs) / BASE = toNat xs := by
        rw [Nat.add_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hx, Nat.add_zero]
      rw [Nat.pow_succ, Nat.mul_comm (BASE ^ w) BASE, ← Nat.div_div_eq_div_mul, hdiv1]

private theorem boundedLimbs_drop {xs : List Nat} (hb : BoundedLimbs xs) (w : Nat) :
    BoundedLimbs (xs.drop w) := by
  induction xs generalizing w with
  | nil => simp [BoundedLimbs]
  | cons x xs ih =>
    cases w with
    | zero => exact hb
    | succ w => exact ih hb.2 w

private theorem toNat_shrSmall :
    ∀ (xs : List Nat) (s : Nat), s < 32 → BoundedLimbs xs →
      toNat (shrSmall xs s) = toNat xs / 2 ^ s
  | [], s, _, _ => by simp [shrSmall, toNat]
  | x :: rest, s, hs, hb => by
    have hpow_pos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hbase : BASE = 2 ^ s * 2 ^ (32 - s) := by
      have h1 : BASE = 2 ^ 32 := by decide
      rw [h1, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hs)]
    have hx : x < BASE := hb.1
    have ih := toNat_shrSmall rest s hs hb.2
    cases rest with
    | nil =>
      simp only [shrSmall, toNat, Nat.mul_zero, Nat.add_zero]
    | cons y ys =>
      simp only [shrSmall, toNat] at ih ⊢
      rw [ih]
      have hsplit : (y + BASE * toNat ys) / 2 ^ s =
          y / 2 ^ s + 2 ^ (32 - s) * toNat ys := by
        rw [hbase, Nat.mul_assoc, Nat.add_comm y _, Nat.mul_add_div hpow_pos, Nat.add_comm]
      have hhi : (y % 2 ^ s) * 2 ^ (32 - s) + BASE * (y / 2 ^ s) = y * 2 ^ (32 - s) := by
        have hdm : y % 2 ^ s + 2 ^ s * (y / 2 ^ s) = y := Nat.mod_add_div y (2 ^ s)
        have h1 : BASE * (y / 2 ^ s) = (2 ^ s * (y / 2 ^ s)) * 2 ^ (32 - s) := by
          rw [hbase, Nat.mul_right_comm]
        rw [h1, ← Nat.add_mul, hdm]
      have htot : (x + BASE * (y + BASE * toNat ys)) / 2 ^ s =
          x / 2 ^ s + 2 ^ (32 - s) * (y + BASE * toNat ys) := by
        rw [hbase, Nat.mul_assoc, Nat.add_comm x _, Nat.mul_add_div hpow_pos, Nat.add_comm]
      rw [htot, Nat.mul_add (2 ^ (32 - s)), hsplit, Nat.mul_add BASE]
      have h2 : BASE * (2 ^ (32 - s) * toNat ys) = 2 ^ (32 - s) * (BASE * toNat ys) :=
        Nat.mul_left_comm BASE (2 ^ (32 - s)) (toNat ys)
      rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_assoc (x / 2 ^ s), hhi,
        Nat.mul_comm y (2 ^ (32 - s)), h2]

private theorem boundedLimbs_shrSmall :
    ∀ (xs : List Nat) (s : Nat), s < 32 → BoundedLimbs xs → BoundedLimbs (shrSmall xs s)
  | [], _, _, _ => trivial
  | x :: rest, s, hs, hb => by
    have hpow_pos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hbase : BASE = 2 ^ s * 2 ^ (32 - s) := by
      have h1 : BASE = 2 ^ 32 := by decide
      rw [h1, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hs)]
    have hx : x < BASE := hb.1
    have hlo : x / 2 ^ s < 2 ^ (32 - s) := by
      rw [Nat.div_lt_iff_lt_mul hpow_pos]
      rwa [Nat.mul_comm (2 ^ (32 - s)) (2 ^ s), ← hbase]
    cases rest with
    | nil =>
      simp only [shrSmall]
      have hpow2 : 2 ^ (32 - s) ≤ BASE := by
        rw [hbase]
        exact Nat.le_mul_of_pos_left _ hpow_pos
      exact ⟨by omega, trivial⟩
    | cons y ys =>
      simp only [shrSmall]
      have hmod : y % 2 ^ s ≤ 2 ^ s - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt y hpow_pos)
      have hmul : (y % 2 ^ s) * 2 ^ (32 - s) ≤ (2 ^ s - 1) * 2 ^ (32 - s) :=
        Nat.mul_le_mul_right _ hmod
      have hsub : (2 ^ s - 1) * 2 ^ (32 - s) + 2 ^ (32 - s) = BASE := by
        have : 1 ≤ 2 ^ s := hpow_pos
        calc (2 ^ s - 1) * 2 ^ (32 - s) + 2 ^ (32 - s)
            = (2 ^ s - 1 + 1) * 2 ^ (32 - s) := by rw [Nat.add_mul, Nat.one_mul]
          _ = 2 ^ s * 2 ^ (32 - s) := by rw [Nat.sub_add_cancel this]
          _ = BASE := hbase.symm
      exact ⟨by omega, boundedLimbs_shrSmall (y :: ys) s hs hb.2⟩

theorem toNat_shrBits {xs : List Nat} (hb : BoundedLimbs xs) (k : Nat) :
    toNat (shrBits xs k) = toNat xs / 2 ^ k := by
  unfold shrBits
  rw [toNat_normalize, toNat_shrSmall _ _ (Nat.mod_lt k (by omega)) (boundedLimbs_drop hb _),
    toNat_drop hb, Nat.div_div_eq_div_mul]
  have hbase : BASE = 2 ^ 32 := by decide
  rw [hbase, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]

theorem canonical_shrBits {xs : List Nat} (hb : BoundedLimbs xs) (k : Nat) :
    Canonical (shrBits xs k) := by
  unfold shrBits
  exact canonical_normalize (boundedLimbs_shrSmall _ _ (Nat.mod_lt k (by omega)) (boundedLimbs_drop hb _))

/-! ### Decimal Digit Parsing (`fromDecimalDigits`) -/

/-- Parse a list of decimal digits (`0..9`, most-significant first) into canonical limbs. -/
def fromDecimalDigitsAux (acc : List Nat) : List Nat → List Nat
  | [] => acc
  | d :: ds =>
    let scaled := mulLimbs acc [10]
    let next := if d == 0 then scaled else addLimbs scaled [d]
    fromDecimalDigitsAux next ds

def fromDecimalDigits (ds : List Nat) : List Nat :=
  fromDecimalDigitsAux [] ds

/-- Reference `Nat` evaluator for decimal digit lists. -/
def evalDecimalAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | d :: ds => evalDecimalAux (acc * 10 + d) ds

def evalDecimal (ds : List Nat) : Nat :=
  evalDecimalAux 0 ds

theorem toNat_fromDecimalDigitsAux (acc : List Nat) (ds : List Nat) :
    toNat (fromDecimalDigitsAux acc ds) = evalDecimalAux (toNat acc) ds := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    unfold fromDecimalDigitsAux evalDecimalAux
    rw [ih]
    have hmul : toNat (mulLimbs acc [10]) = toNat acc * 10 := by
      rw [toNat_mulLimbs]
      simp [toNat]
    split
    · rename_i hd
      simp only [beq_iff_eq] at hd
      rw [hmul, hd, Nat.add_zero]
    · rw [toNat_addLimbs, hmul]
      simp [toNat]

theorem toNat_fromDecimalDigits (ds : List Nat) :
    toNat (fromDecimalDigits ds) = evalDecimal ds :=
  toNat_fromDecimalDigitsAux [] ds

private theorem boundedLimbs_addLimbsAux :
    ∀ (xs ys : List Nat) (c : Nat), c < BASE →
      BoundedLimbs xs → BoundedLimbs ys → BoundedLimbs (addLimbsAux xs ys c)
  | [], [], c, hc, _, _ => by
    unfold addLimbsAux
    split
    · trivial
    · exact ⟨hc, trivial⟩
  | x :: xs, [], c, hc, hbx, _ => by
    unfold addLimbsAux
    have hdiv : (x + c) / BASE < BASE := by
      rw [Nat.div_lt_iff_lt_mul base_pos]
      have hx := hbx.1
      have hB : 2 ≤ BASE := by decide
      have hB2 : 2 * BASE ≤ BASE * BASE := Nat.mul_le_mul_right BASE hB
      omega
    exact ⟨Nat.mod_lt _ base_pos,
      boundedLimbs_addLimbsAux xs [] ((x + c) / BASE) hdiv hbx.2 trivial⟩
  | [], y :: ys, c, hc, _, hby => by
    unfold addLimbsAux
    have hdiv : (y + c) / BASE < BASE := by
      rw [Nat.div_lt_iff_lt_mul base_pos]
      have hy := hby.1
      have hB : 2 ≤ BASE := by decide
      have hB2 : 2 * BASE ≤ BASE * BASE := Nat.mul_le_mul_right BASE hB
      omega
    exact ⟨Nat.mod_lt _ base_pos,
      boundedLimbs_addLimbsAux [] ys ((y + c) / BASE) hdiv trivial hby.2⟩
  | x :: xs, y :: ys, c, hc, hbx, hby => by
    unfold addLimbsAux
    have hdiv : (x + y + c) / BASE < BASE := by
      rw [Nat.div_lt_iff_lt_mul base_pos]
      have hx := hbx.1
      have hy := hby.1
      have hB : 3 ≤ BASE := by decide
      have h1 : x + y + c < 3 * BASE := by omega
      have h2 : 3 * BASE ≤ BASE * BASE := Nat.mul_le_mul_right BASE hB
      omega
    exact ⟨Nat.mod_lt _ base_pos,
      boundedLimbs_addLimbsAux xs ys ((x + y + c) / BASE) hdiv hbx.2 hby.2⟩

private theorem boundedLimbs_mulScalar :
    ∀ (x : Nat) (ys : List Nat) (c : Nat), x < BASE → c < BASE →
      BoundedLimbs ys → BoundedLimbs (mulScalar x ys c)
  | _, [], c, _, hc, _ => by
    unfold mulScalar
    split
    · trivial
    · exact ⟨hc, trivial⟩
  | x, y :: ys, c, hx, hc, hby => by
    unfold mulScalar
    have hdiv : (x * y + c) / BASE < BASE := by
      rw [Nat.div_lt_iff_lt_mul base_pos]
      have hy := hby.1
      have h1 : x * y + c < x * BASE + BASE := by
        have hxy : x * y ≤ x * (BASE - 1) := Nat.mul_le_mul_left x (Nat.le_sub_one_of_lt hy)
        have hxb : x * (BASE - 1) + x = x * BASE := by
          rw [← Nat.mul_succ, show (BASE - 1).succ = BASE by omega]
        omega
      have h2 : x * BASE + BASE = (x + 1) * BASE := by rw [Nat.add_mul, Nat.one_mul]
      have h3 : (x + 1) * BASE ≤ BASE * BASE := Nat.mul_le_mul_right BASE hx
      omega
    exact ⟨Nat.mod_lt _ base_pos, boundedLimbs_mulScalar x ys ((x * y + c) / BASE) hx hdiv hby.2⟩

private theorem boundedLimbs_mulLimbsAux :
    ∀ (xs ys : List Nat), BoundedLimbs xs → BoundedLimbs ys → BoundedLimbs (mulLimbsAux xs ys)
  | [], _, _, _ => trivial
  | x :: xs, ys, hbx, hby => by
    unfold mulLimbsAux
    apply boundedLimbs_addLimbsAux _ _ 0 base_pos
    · exact boundedLimbs_mulScalar x ys 0 hbx.1 base_pos hby
    · exact ⟨base_pos, boundedLimbs_mulLimbsAux xs ys hbx.2 hby⟩

theorem canonical_fromDecimalDigitsAux (acc : List Nat) (ds : List Nat)
    (hacc : Canonical acc) (hds : ∀ d ∈ ds, d < 10) :
    Canonical (fromDecimalDigitsAux acc ds) := by
  induction ds generalizing acc with
  | nil => exact hacc
  | cons d ds ih =>
    unfold fromDecimalDigitsAux
    apply ih
    · have h10 : BoundedLimbs [10] := ⟨by decide, trivial⟩
      have hmul : Canonical (mulLimbs acc [10]) := by
        unfold mulLimbs
        exact canonical_normalize (boundedLimbs_mulLimbsAux acc [10] hacc.1 h10)
      split
      · exact hmul
      · have hd : d < 10 := hds d (by simp)
        have hdb : BoundedLimbs [d] := ⟨by have : BASE = 4294967296 := rfl; omega, trivial⟩
        unfold addLimbs
        exact canonical_normalize (boundedLimbs_addLimbsAux _ _ 0 base_pos hmul.1 hdb)
    · intro x hx
      exact hds x (by simp [hx])

theorem canonical_fromDecimalDigits (ds : List Nat) (hds : ∀ d ∈ ds, d < 10) :
    Canonical (fromDecimalDigits ds) :=
  canonical_fromDecimalDigitsAux [] ds ⟨trivial, trivial⟩ hds

/-! ### Bitwise Limb Operations (`andLimbs`, `orLimbs`, `xorLimbs`) -/

def andLimbsAux : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x &&& y) :: andLimbsAux xs ys

def orLimbsAux : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x ||| y) :: orLimbsAux xs ys

def xorLimbsAux : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x ^^^ y) :: xorLimbsAux xs ys

def andLimbs (xs ys : List Nat) : List Nat := normalize (andLimbsAux xs ys)
def orLimbs (xs ys : List Nat) : List Nat := normalize (orLimbsAux xs ys)
def xorLimbs (xs ys : List Nat) : List Nat := normalize (xorLimbsAux xs ys)

private theorem testBit_eq_decide_div_mod (n i : Nat) :
    n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.and_comm 1, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : (n / 2 ^ i) % 2 with
  | zero => simp
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    simp

private theorem testBit_add_mul_base {x a i : Nat} (hx : x < BASE) :
    (x + BASE * a).testBit i = if i < 32 then x.testBit i else a.testBit (i - 32) := by
  have hbase : BASE = 2 ^ 32 := by decide
  rw [hbase, testBit_eq_decide_div_mod]
  by_cases hi : i < 32
  · simp only [hi, ↓reduceIte, testBit_eq_decide_div_mod]
    have hpow : 2 ^ 32 = 2 ^ i * (2 * 2 ^ (31 - i)) := by
      rw [show (32 : Nat) = i + (1 + (31 - i)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hpow_pos : 0 < 2 ^ i := Nat.two_pow_pos i
    rw [hpow, Nat.mul_assoc (2 ^ i), Nat.add_comm x _, Nat.mul_add_div hpow_pos,
      Nat.add_comm, Nat.mul_assoc 2 _, Nat.add_mul_mod_self_left]
  · simp only [hi, ↓reduceIte, testBit_eq_decide_div_mod]
    have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by
      rw [← Nat.pow_add, show 32 + (i - 32) = i by omega]
    have hdiv : (x + 2 ^ 32 * a) / 2 ^ 32 = a := by
      rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos 32),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]

private theorem testBit_and_add_mul_base {x y a b : Nat} (hx : x < BASE) (hy : y < BASE) :
    (x + BASE * a) &&& (y + BASE * b) = (x &&& y) + BASE * (a &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hxy : (x &&& y) < BASE := by
    have hy' : y < 2 ^ 32 := by simpa [BASE] using hy
    simpa [BASE] using Nat.and_lt_two_pow x hy'
  rw [Nat.testBit_and, testBit_add_mul_base hx, testBit_add_mul_base hy,
    testBit_add_mul_base hxy]
  split
  · rw [Nat.testBit_and]
  · rw [Nat.testBit_and]

private theorem testBit_or_add_mul_base {x y a b : Nat} (hx : x < BASE) (hy : y < BASE) :
    (x + BASE * a) ||| (y + BASE * b) = (x ||| y) + BASE * (a ||| b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hxy : (x ||| y) < BASE := by
    have hx' : x < 2 ^ 32 := by simpa [BASE] using hx
    have hy' : y < 2 ^ 32 := by simpa [BASE] using hy
    simpa [BASE] using Nat.or_lt_two_pow hx' hy'
  rw [Nat.testBit_or, testBit_add_mul_base hx, testBit_add_mul_base hy,
    testBit_add_mul_base hxy]
  split
  · rw [Nat.testBit_or]
  · rw [Nat.testBit_or]

private theorem testBit_xor_add_mul_base {x y a b : Nat} (hx : x < BASE) (hy : y < BASE) :
    (x + BASE * a) ^^^ (y + BASE * b) = (x ^^^ y) + BASE * (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hxy : (x ^^^ y) < BASE := by
    have hx' : x < 2 ^ 32 := by simpa [BASE] using hx
    have hy' : y < 2 ^ 32 := by simpa [BASE] using hy
    simpa [BASE] using Nat.xor_lt_two_pow hx' hy'
  rw [Nat.testBit_xor, testBit_add_mul_base hx, testBit_add_mul_base hy,
    testBit_add_mul_base hxy]
  split
  · rw [Nat.testBit_xor]
  · rw [Nat.testBit_xor]

theorem toNat_andLimbsAux :
    ∀ (xs ys : List Nat), BoundedLimbs xs → BoundedLimbs ys →
      toNat (andLimbsAux xs ys) = toNat xs &&& toNat ys
  | [], _, _, _ => by simp [andLimbsAux, toNat, Nat.zero_and]
  | _ :: _, [], _, _ => by simp [andLimbsAux, toNat, Nat.and_zero]
  | x :: xs, y :: ys, hbx, hby => by
    simp only [andLimbsAux, toNat]
    rw [toNat_andLimbsAux xs ys hbx.2 hby.2, testBit_and_add_mul_base hbx.1 hby.1]

theorem toNat_orLimbsAux :
    ∀ (xs ys : List Nat), BoundedLimbs xs → BoundedLimbs ys →
      toNat (orLimbsAux xs ys) = toNat xs ||| toNat ys
  | [], ys, _, _ => by simp [orLimbsAux, toNat, Nat.zero_or]
  | xs, [], _, _ => by cases xs <;> simp [orLimbsAux, toNat, Nat.or_zero]
  | x :: xs, y :: ys, hbx, hby => by
    simp only [orLimbsAux, toNat]
    rw [toNat_orLimbsAux xs ys hbx.2 hby.2, testBit_or_add_mul_base hbx.1 hby.1]

theorem toNat_xorLimbsAux :
    ∀ (xs ys : List Nat), BoundedLimbs xs → BoundedLimbs ys →
      toNat (xorLimbsAux xs ys) = toNat xs ^^^ toNat ys
  | [], ys, _, _ => by simp [xorLimbsAux, toNat, Nat.zero_xor]
  | xs, [], _, _ => by cases xs <;> simp [xorLimbsAux, toNat, Nat.xor_zero]
  | x :: xs, y :: ys, hbx, hby => by
    simp only [xorLimbsAux, toNat]
    rw [toNat_xorLimbsAux xs ys hbx.2 hby.2, testBit_xor_add_mul_base hbx.1 hby.1]

theorem toNat_andLimbs {xs ys : List Nat} (hbx : BoundedLimbs xs) (hby : BoundedLimbs ys) :
    toNat (andLimbs xs ys) = toNat xs &&& toNat ys := by
  unfold andLimbs; rw [toNat_normalize]; exact toNat_andLimbsAux xs ys hbx hby

theorem toNat_orLimbs {xs ys : List Nat} (hbx : BoundedLimbs xs) (hby : BoundedLimbs ys) :
    toNat (orLimbs xs ys) = toNat xs ||| toNat ys := by
  unfold orLimbs; rw [toNat_normalize]; exact toNat_orLimbsAux xs ys hbx hby

theorem toNat_xorLimbs {xs ys : List Nat} (hbx : BoundedLimbs xs) (hby : BoundedLimbs ys) :
    toNat (xorLimbs xs ys) = toNat xs ^^^ toNat ys := by
  unfold xorLimbs; rw [toNat_normalize]; exact toNat_xorLimbsAux xs ys hbx hby

private theorem boundedLimbs_andLimbsAux :
    ∀ (xs ys : List Nat), BoundedLimbs xs → BoundedLimbs ys → BoundedLimbs (andLimbsAux xs ys)
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | x :: xs, y :: ys, hbx, hby =>
    ⟨by have hy' : y < 2 ^ 32 := by simpa [BASE] using hby.1
        simpa [BASE] using Nat.and_lt_two_pow x hy',
     boundedLimbs_andLimbsAux xs ys hbx.2 hby.2⟩

private theorem boundedLimbs_orLimbsAux :
    ∀ (xs ys : List Nat), BoundedLimbs xs → BoundedLimbs ys → BoundedLimbs (orLimbsAux xs ys)
  | [], ys, _, hby => hby
  | x :: xs, [], hbx, _ => hbx
  | x :: xs, y :: ys, hbx, hby =>
    ⟨by have hx : x < 2 ^ 32 := by simpa [BASE] using hbx.1
        have hy : y < 2 ^ 32 := by simpa [BASE] using hby.1
        simpa [BASE] using Nat.or_lt_two_pow hx hy,
     boundedLimbs_orLimbsAux xs ys hbx.2 hby.2⟩

private theorem boundedLimbs_xorLimbsAux :
    ∀ (xs ys : List Nat), BoundedLimbs xs → BoundedLimbs ys → BoundedLimbs (xorLimbsAux xs ys)
  | [], ys, _, hby => hby
  | x :: xs, [], hbx, _ => hbx
  | x :: xs, y :: ys, hbx, hby =>
    ⟨by have hx : x < 2 ^ 32 := by simpa [BASE] using hbx.1
        have hy : y < 2 ^ 32 := by simpa [BASE] using hby.1
        simpa [BASE] using Nat.xor_lt_two_pow hx hy,
     boundedLimbs_xorLimbsAux xs ys hbx.2 hby.2⟩

theorem canonical_andLimbs {xs ys : List Nat} (hbx : BoundedLimbs xs) (hby : BoundedLimbs ys) :
    Canonical (andLimbs xs ys) :=
  canonical_normalize (boundedLimbs_andLimbsAux xs ys hbx hby)

theorem canonical_orLimbs {xs ys : List Nat} (hbx : BoundedLimbs xs) (hby : BoundedLimbs ys) :
    Canonical (orLimbs xs ys) :=
  canonical_normalize (boundedLimbs_orLimbsAux xs ys hbx hby)

theorem canonical_xorLimbs {xs ys : List Nat} (hbx : BoundedLimbs xs) (hby : BoundedLimbs ys) :
    Canonical (xorLimbs xs ys) :=
  canonical_normalize (boundedLimbs_xorLimbsAux xs ys hbx hby)

/-! ### Non-Vacuity Concrete Witness Theorems -/

theorem bigNatOps_witness_sub :
    subLimbs [0, 1] [1] = [4294967295] := by decide

theorem bigNatOps_witness_cmp :
    cmpLimbs [0, 1] [4294967295] = .gt := by decide

theorem bigNatOps_witness_shl_shr :
    shrBits (shlBits [5, 1] 35) 35 = [5, 1] := by decide

theorem bigNatOps_witness_decimal :
    toNat (fromDecimalDigits [4, 2, 9, 4, 9, 6, 7, 2, 9, 6]) = 4294967296 := by
  rw [toNat_fromDecimalDigits]
  decide

theorem bigNatOps_witness_bitwise :
    andLimbs [0xFF00, 3] [0x0FF0, 5] = [0x0F00, 1] ∧
    xorLimbs [0xFF00, 3] [0x0FF0, 5] = [0xF0F0, 6] := by decide

end BigNat
end ZeroFloat.Verify
