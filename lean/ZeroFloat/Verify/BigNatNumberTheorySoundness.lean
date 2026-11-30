/-
  ZeroFloat.Verify.BigNatNumberTheorySoundness
  Mechanized soundness of executable arbitrary-precision base-2^32 number-theoretic
  algorithms over canonical `BigNat` limb arrays:
  - `divModLimbs`, `divLimbs`, `modLimbs` (binary long division + `verifyDivMod` completeness)
  - `powLimbs` (binary exponentiation)
  - `modPowLimbs` (modular exponentiation)
  - `gcdLimbs` (Euclidean GCD)
  - Concrete non-vacuity witnesses for multi-limb inputs.
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

import ZeroFloat.Verify.BigNatSoundness
import ZeroFloat.Verify.BigNatOpsSoundness

namespace ZeroFloat.Verify

namespace BigNat

/-! ### Canonicality Helpers for `addLimbs` and `mulLimbs` -/

private theorem boundedLimbs_addLimbsAux' :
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
      boundedLimbs_addLimbsAux' xs [] ((x + c) / BASE) hdiv hbx.2 trivial⟩
  | [], y :: ys, c, hc, _, hby => by
    unfold addLimbsAux
    have hdiv : (y + c) / BASE < BASE := by
      rw [Nat.div_lt_iff_lt_mul base_pos]
      have hy := hby.1
      have hB : 2 ≤ BASE := by decide
      have hB2 : 2 * BASE ≤ BASE * BASE := Nat.mul_le_mul_right BASE hB
      omega
    exact ⟨Nat.mod_lt _ base_pos,
      boundedLimbs_addLimbsAux' [] ys ((y + c) / BASE) hdiv trivial hby.2⟩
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
      boundedLimbs_addLimbsAux' xs ys ((x + y + c) / BASE) hdiv hbx.2 hby.2⟩

theorem canonical_addLimbs {xs ys : List Nat}
    (hbx : BoundedLimbs xs) (hby : BoundedLimbs ys) :
    Canonical (addLimbs xs ys) :=
  canonical_normalize (boundedLimbs_addLimbsAux' xs ys 0 base_pos hbx hby)

private theorem boundedLimbs_mulScalar' :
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
    exact ⟨Nat.mod_lt _ base_pos, boundedLimbs_mulScalar' x ys ((x * y + c) / BASE) hx hdiv hby.2⟩

private theorem boundedLimbs_mulLimbsAux' :
    ∀ (xs ys : List Nat), BoundedLimbs xs → BoundedLimbs ys → BoundedLimbs (mulLimbsAux xs ys)
  | [], _, _, _ => trivial
  | x :: xs, ys, hbx, hby => by
    unfold mulLimbsAux
    apply boundedLimbs_addLimbsAux' _ _ 0 base_pos
    · exact boundedLimbs_mulScalar' x ys 0 hbx.1 base_pos hby
    · exact ⟨base_pos, boundedLimbs_mulLimbsAux' xs ys hbx.2 hby⟩

theorem canonical_mulLimbs {xs ys : List Nat}
    (hbx : BoundedLimbs xs) (hby : BoundedLimbs ys) :
    Canonical (mulLimbs xs ys) :=
  canonical_normalize (boundedLimbs_mulLimbsAux' xs ys hbx hby)

private theorem canonical_one : Canonical [1] :=
  ⟨⟨by decide, trivial⟩, by simp [NoTrailingZero]⟩

/-! ### Completeness of `ltLimbs` -/

theorem ltSameLen_of_lt :
    ∀ xs ys : List Nat, xs.length = ys.length → BoundedLimbs xs → BoundedLimbs ys →
      toNat xs < toNat ys → ltSameLen xs ys = true
  | [], [], _, _, _, hlt => by simp [toNat] at hlt
  | x :: xs, y :: ys, hlen, hbx, hby, hlt => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    unfold ltSameLen
    by_cases htl : toNat xs < toNat ys
    · rw [ltSameLen_of_lt xs ys hlen hbx.2 hby.2 htl]
      rfl
    · by_cases heq : toNat xs = toNat ys
      · have hlist : xs = ys := toNat_inj_sameLen xs ys hlen hbx.2 hby.2 heq
        have hxy : x < y := by
          simp only [toNat, heq] at hlt
          omega
        split
        · rfl
        · simp [hlist, hxy]
      · have hgt : toNat ys < toNat xs := by omega
        have hmul : BASE * toNat ys + BASE ≤ BASE * toNat xs := by
          have : BASE * (toNat ys + 1) ≤ BASE * toNat xs := Nat.mul_le_mul_left BASE hgt
          simpa [Nat.mul_add, Nat.mul_one] using this
        have hx : x < BASE := hbx.1
        have hy : y < BASE := hby.1
        simp only [toNat] at hlt
        omega
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

theorem ltLimbs_of_lt {xs ys : List Nat} (hcx : Canonical xs) (hcy : Canonical ys)
    (hlt : toNat xs < toNat ys) : ltLimbs xs ys = true := by
  unfold ltLimbs
  split
  · rfl
  · split
    · rename_i h1 h2
      have hbad := toNat_lt_of_length_lt hcy.1 hcx.2 h2
      omega
    · rename_i h1 h2
      have hlen : xs.length = ys.length := by omega
      exact ltSameLen_of_lt xs ys hlen hcx.1 hcy.1 hlt

/-! ### Binary Long Division (`divModLimbs`, `divLimbs`, `modLimbs`) -/

private theorem toNat_headD_mod_two (xs : List Nat) :
    toNat xs % 2 = xs.headD 0 % 2 := by
  cases xs with
  | nil => simp [toNat]
  | cons x xs =>
    simp only [toNat, List.headD_cons]
    have hB : BASE = 2 * 2147483648 := by decide
    rw [hB, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Shift `r` left by 1 bit and bring down bit `bitIdx` of `a`. -/
def divModShiftIn (a : List Nat) (bitIdx : Nat) (r : List Nat) : List Nat :=
  let r1 := shlBits r 1
  let bit := (shrBits a bitIdx).headD 0 % 2
  if bit == 1 then addLimbs r1 [1] else r1

/-- Single bit step of binary long division at bit index `bitIdx` of `a`. -/
def divModStep (a b : List Nat) (bitIdx : Nat) (qr : List Nat × List Nat) :
    List Nat × List Nat :=
  let r2 := divModShiftIn a bitIdx qr.2
  let q1 := shlBits qr.1 1
  match cmpLimbs r2 b with
  | .lt => (q1, r2)
  | _ => (addLimbs q1 [1], subLimbs r2 b)

/-- Binary long division loop processing bits `k - 1` down to `0`. -/
def divModLoop (a b : List Nat) : Nat → List Nat × List Nat → List Nat × List Nat
  | 0, qr => qr
  | k + 1, qr => divModLoop a b k (divModStep a b k qr)

/-- Executable Euclidean division with remainder on canonical `BigNat` limb arrays. -/
def divModLimbs (a b : List Nat) : List Nat × List Nat :=
  if b.isEmpty then ([], [])
  else divModLoop a b (32 * a.length) ([], [])

def divLimbs (a b : List Nat) : List Nat := (divModLimbs a b).1

def modLimbs (a b : List Nat) : List Nat := (divModLimbs a b).2

private theorem canonical_divModShiftIn (a : List Nat) (bitIdx : Nat) {r : List Nat}
    (hcr : Canonical r) : Canonical (divModShiftIn a bitIdx r) := by
  unfold divModShiftIn
  dsimp only
  have hcr1 : Canonical (shlBits r 1) := canonical_shlBits hcr.1 1
  split
  · exact canonical_addLimbs hcr1.1 canonical_one.1
  · exact hcr1

private theorem toNat_divModShiftIn {a : List Nat} (hba : BoundedLimbs a) (bitIdx : Nat)
    (r : List Nat) :
    toNat (divModShiftIn a bitIdx r) = 2 * toNat r + (toNat a / 2 ^ bitIdx) % 2 := by
  unfold divModShiftIn
  dsimp only
  have hr1 : toNat (shlBits r 1) = 2 * toNat r := by
    rw [toNat_shlBits]; simp [Nat.mul_comm]
  have hbit_val : (shrBits a bitIdx).headD 0 % 2 = (toNat a / 2 ^ bitIdx) % 2 := by
    rw [← toNat_headD_mod_two, toNat_shrBits hba bitIdx]
  have hmod2 : (toNat a / 2 ^ bitIdx) % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [← hbit_val]
  split
  · rename_i heq
    simp only [beq_iff_eq] at heq
    rw [toNat_addLimbs, hr1, heq]
    simp [toNat]
  · rename_i hne
    simp only [beq_iff_eq] at hne
    have h0 : (shrBits a bitIdx).headD 0 % 2 = 0 := by
      rw [hbit_val] at hne ⊢
      omega
    rw [hr1, h0]
    omega

private theorem divModStep_invariant {a b : List Nat} (hba : BoundedLimbs a) (hcb : Canonical b)
    (k : Nat) {q r : List Nat}
    (hcq : Canonical q) (hcr : Canonical r) (hrlt : toNat r < toNat b)
    (hinv : toNat a / 2 ^ (k + 1) = toNat b * toNat q + toNat r) :
    let qr' := divModStep a b k (q, r)
    Canonical qr'.1 ∧ Canonical qr'.2 ∧ toNat qr'.2 < toNat b ∧
      toNat a / 2 ^ k = toNat b * toNat qr'.1 + toNat qr'.2 := by
  dsimp only [divModStep]
  have hcq1 : Canonical (shlBits q 1) := canonical_shlBits hcq.1 1
  have hq1 : toNat (shlBits q 1) = 2 * toNat q := by
    rw [toNat_shlBits]; simp [Nat.mul_comm]
  have hcr2 : Canonical (divModShiftIn a k r) := canonical_divModShiftIn a k hcr
  have hr2 : toNat (divModShiftIn a k r) = 2 * toNat r + (toNat a / 2 ^ k) % 2 :=
    toNat_divModShiftIn hba k r
  have hdiv_step : toNat a / 2 ^ k = 2 * (toNat a / 2 ^ (k + 1)) + (toNat a / 2 ^ k) % 2 := by
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod (toNat a / 2 ^ k) 2
    omega
  have hmain : toNat a / 2 ^ k = toNat b * (2 * toNat q) + toNat (divModShiftIn a k r) := by
    rw [hr2, hdiv_step, hinv]
    have hmul : 2 * (toNat b * toNat q + toNat r) = toNat b * (2 * toNat q) + 2 * toNat r := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (toNat b), Nat.mul_assoc]
    omega
  have hr2_lt : toNat (divModShiftIn a k r) < 2 * toNat b := by
    have hmod2 : (toNat a / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [hr2]
    omega
  rw [cmpLimbs_eq_compare hcr2 hcb]
  cases hcmp : compare (toNat (divModShiftIn a k r)) (toNat b) with
  | lt =>
    have hlt : toNat (divModShiftIn a k r) < toNat b := by
      simp only [compare, compareOfLessAndEq] at hcmp
      split at hcmp
      · assumption
      · split at hcmp <;> cases hcmp
    exact ⟨hcq1, hcr2, hlt, by rw [hq1]; exact hmain⟩
  | eq =>
    have heq : toNat (divModShiftIn a k r) = toNat b := by
      simp only [compare, compareOfLessAndEq] at hcmp
      split at hcmp
      · cases hcmp
      · split at hcmp
        · assumption
        · cases hcmp
    refine ⟨canonical_addLimbs hcq1.1 canonical_one.1, canonical_subLimbs hcr2.1 hcb.1, ?_, ?_⟩
    · rw [toNat_subLimbs hcr2.1 hcb.1 (by omega)]
      omega
    · rw [toNat_addLimbs, hq1, toNat_subLimbs hcr2.1 hcb.1 (by omega)]
      simp only [toNat, Nat.mul_zero, Nat.add_zero]
      have hmul1 : toNat b * (2 * toNat q + 1) = toNat b * (2 * toNat q) + toNat b := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
  | gt =>
    have hgt : toNat b < toNat (divModShiftIn a k r) := by
      simp only [compare, compareOfLessAndEq] at hcmp
      split at hcmp
      · cases hcmp
      · split at hcmp
        · cases hcmp
        · omega
    refine ⟨canonical_addLimbs hcq1.1 canonical_one.1, canonical_subLimbs hcr2.1 hcb.1, ?_, ?_⟩
    · rw [toNat_subLimbs hcr2.1 hcb.1 (by omega)]
      omega
    · rw [toNat_addLimbs, hq1, toNat_subLimbs hcr2.1 hcb.1 (by omega)]
      simp only [toNat, Nat.mul_zero, Nat.add_zero]
      have hmul1 : toNat b * (2 * toNat q + 1) = toNat b * (2 * toNat q) + toNat b := by
        rw [Nat.mul_add, Nat.mul_one]
      omega

private theorem divModLoop_invariant {a b : List Nat} (hba : BoundedLimbs a) (hcb : Canonical b)
    (hbpos : 0 < toNat b) :
    ∀ (k : Nat) (qr : List Nat × List Nat),
      Canonical qr.1 → Canonical qr.2 → toNat qr.2 < toNat b →
      toNat a / 2 ^ k = toNat b * toNat qr.1 + toNat qr.2 →
      let res := divModLoop a b k qr
      Canonical res.1 ∧ Canonical res.2 ∧ toNat res.2 < toNat b ∧
        toNat a = toNat b * toNat res.1 + toNat res.2
  | 0, qr, hcq, hcr, hrlt, hinv => by
    simp only [divModLoop, Nat.pow_zero, Nat.div_one] at hinv ⊢
    exact ⟨hcq, hcr, hrlt, hinv⟩
  | k + 1, qr, hcq, hcr, hrlt, hinv => by
    unfold divModLoop
    have hstep := divModStep_invariant hba hcb k hcq hcr hrlt hinv
    exact divModLoop_invariant hba hcb hbpos k (divModStep a b k qr)
      hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2

theorem divModLimbs_spec {a b : List Nat}
    (hba : BoundedLimbs a) (hcb : Canonical b) (hbpos : 0 < toNat b) :
    let qr := divModLimbs a b
    Canonical qr.1 ∧ Canonical qr.2 ∧ toNat qr.2 < toNat b ∧
      toNat a = toNat b * toNat qr.1 + toNat qr.2 := by
  have hbne : b.isEmpty = false := by
    cases b with
    | nil => simp [toNat] at hbpos
    | cons _ _ => rfl
  unfold divModLimbs
  rw [hbne]
  dsimp only
  apply divModLoop_invariant hba hcb hbpos (32 * a.length) ([], []) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
  · simpa [toNat] using hbpos
  · have hlt : toNat a < 2 ^ (32 * a.length) := by
      have h1 := toNat_lt_base_pow hba
      have hbase : BASE = 2 ^ 32 := by decide
      rw [hbase, ← Nat.pow_mul] at h1
      exact h1
    rw [Nat.div_eq_of_lt hlt]
    simp [toNat]

theorem toNat_divModLimbs {a b : List Nat}
    (hca : Canonical a) (hcb : Canonical b) (hbpos : 0 < toNat b) :
    let qr := divModLimbs a b
    toNat a = toNat b * toNat qr.1 + toNat qr.2 ∧ toNat qr.2 < toNat b :=
  let h := divModLimbs_spec hca.1 hcb hbpos
  ⟨h.2.2.2, h.2.2.1⟩

theorem canonical_divModLimbs {a b : List Nat}
    (hca : Canonical a) (hcb : Canonical b) :
    let qr := divModLimbs a b
    Canonical qr.1 ∧ Canonical qr.2 := by
  by_cases hb0 : toNat b = 0
  · have hnil := (toNat_eq_zero_iff hcb.2).mp hb0
    subst hnil
    simp [divModLimbs, Canonical, BoundedLimbs, NoTrailingZero]
  · have h := divModLimbs_spec hca.1 hcb (by omega)
    exact ⟨h.1, h.2.1⟩

theorem divLimbs_eq_div {a b : List Nat}
    (hca : Canonical a) (hcb : Canonical b) (hbpos : 0 < toNat b) :
    toNat (divLimbs a b) = toNat a / toNat b := by
  have h := toNat_divModLimbs hca hcb hbpos
  unfold divLimbs
  rw [h.1, Nat.add_comm (toNat b * _), Nat.add_mul_div_left _ _ hbpos,
    Nat.div_eq_of_lt h.2, Nat.zero_add]

theorem modLimbs_eq_mod {a b : List Nat}
    (hca : Canonical a) (hcb : Canonical b) (hbpos : 0 < toNat b) :
    toNat (modLimbs a b) = toNat a % toNat b := by
  have h := toNat_divModLimbs hca hcb hbpos
  unfold modLimbs
  rw [h.1, Nat.mul_add_mod, Nat.mod_eq_of_lt h.2]

theorem verifyDivMod_divModLimbs {a b : List Nat}
    (hca : Canonical a) (hcb : Canonical b) (hbpos : 0 < toNat b) :
    let qr := divModLimbs a b
    verifyDivMod a b qr.1 qr.2 = true := by
  have hspec := divModLimbs_spec hca.1 hcb hbpos
  unfold verifyDivMod
  have hbne : b.isEmpty = false := by
    cases b with
    | nil => simp [toNat] at hbpos
    | cons _ _ => rfl
  have hlt : ltLimbs (divModLimbs a b).2 b = true := ltLimbs_of_lt hspec.2.1 hcb hspec.2.2.1
  have heq : normalize a = addLimbs (mulLimbs b (divModLimbs a b).1) (divModLimbs a b).2 := by
    apply canonical_toNat_inj (canonical_normalize hca.1)
      (canonical_addLimbs (canonical_mulLimbs hcb.1 hspec.1.1).1 hspec.2.1.1)
    rw [toNat_normalize, toNat_addLimbs, toNat_mulLimbs]
    exact hspec.2.2.2
  simp [hbne, hlt, heq]

/-! ### Binary Exponentiation (`powLimbs`) -/

/-- Binary exponentiation accumulator loop: computes `acc * base ^ e`. -/
def powLimbsAux (acc base : List Nat) (e : Nat) : List Nat :=
  if he : e = 0 then acc
  else
    let acc' := if e % 2 == 1 then mulLimbs acc base else acc
    powLimbsAux acc' (mulLimbs base base) (e / 2)
termination_by e
decreasing_by
  simp_wf
  exact Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)

/-- Executable binary exponentiation on `BigNat` limb arrays. -/
def powLimbs (a : List Nat) (e : Nat) : List Nat :=
  powLimbsAux [1] (normalize a) e

private theorem toNat_powLimbsAux (acc base : List Nat) (e : Nat) :
    toNat (powLimbsAux acc base e) = toNat acc * toNat base ^ e := by
  induction e using Nat.strongRecOn generalizing acc base with
  | ind e ih =>
    unfold powLimbsAux
    by_cases he : e = 0
    · simp [he]
    · split
      · contradiction
      · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
        rw [ih (e / 2) hlt _ (mulLimbs base base), toNat_mulLimbs]
        have hpow_sq : (toNat base * toNat base) ^ (e / 2) = toNat base ^ (2 * (e / 2)) := by
          rw [← Nat.pow_two, ← Nat.pow_mul]
        rw [hpow_sq]
        by_cases hmod : e % 2 = 1
        · simp only [hmod, beq_self_eq_true, ↓reduceIte, toNat_mulLimbs]
          rw [Nat.mul_assoc, ← Nat.pow_succ']
          have h1 : (2 * (e / 2)).succ = e := by omega
          rw [h1]
        · have hmod0 : e % 2 = 0 := by omega
          simp only [hmod0, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
          have h1 : 2 * (e / 2) = e := by omega
          rw [h1]

theorem toNat_powLimbs (a : List Nat) (e : Nat) :
    toNat (powLimbs a e) = toNat a ^ e := by
  unfold powLimbs
  rw [toNat_powLimbsAux, toNat_normalize]
  simp [toNat]

private theorem canonical_powLimbsAux (acc base : List Nat) (e : Nat)
    (hcacc : Canonical acc) (hcbase : Canonical base) :
    Canonical (powLimbsAux acc base e) := by
  induction e using Nat.strongRecOn generalizing acc base with
  | ind e ih =>
    unfold powLimbsAux
    by_cases he : e = 0
    · simp [he, hcacc]
    · split
      · contradiction
      · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
        apply ih (e / 2) hlt
        · split
          · exact canonical_mulLimbs hcacc.1 hcbase.1
          · exact hcacc
        · exact canonical_mulLimbs hcbase.1 hcbase.1

theorem canonical_powLimbs {a : List Nat} (hba : BoundedLimbs a) (e : Nat) :
    Canonical (powLimbs a e) :=
  canonical_powLimbsAux [1] (normalize a) e canonical_one (canonical_normalize hba)

/-! ### Modular Exponentiation (`modPowLimbs`) -/

/-- Modular binary exponentiation loop: computes `(acc * base ^ e) % m`. -/
def modPowLimbsAux (acc base m : List Nat) (e : Nat) : List Nat :=
  if he : e = 0 then acc
  else
    let acc' := if e % 2 == 1 then modLimbs (mulLimbs acc base) m else acc
    modPowLimbsAux acc' (modLimbs (mulLimbs base base) m) m (e / 2)
termination_by e
decreasing_by
  simp_wf
  exact Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)

/-- Executable modular exponentiation `a^e mod m` on `BigNat` limb arrays. -/
def modPowLimbs (a : List Nat) (e : Nat) (m : List Nat) : List Nat :=
  let m' := normalize m
  modPowLimbsAux (modLimbs [1] m') (modLimbs (normalize a) m') m' e

private theorem toNat_modPowLimbsAux (acc base m : List Nat) (e : Nat)
    (hcacc : Canonical acc) (hcbase : Canonical base) (hcm : Canonical m) (hmpos : 0 < toNat m)
    (hacc_lt : toNat acc < toNat m) :
    toNat (modPowLimbsAux acc base m e) = (toNat acc * toNat base ^ e) % toNat m := by
  induction e using Nat.strongRecOn generalizing acc base with
  | ind e ih =>
    unfold modPowLimbsAux
    by_cases he : e = 0
    · simp [he, Nat.mod_eq_of_lt hacc_lt]
    · split
      · contradiction
      · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
        have hsq_can : Canonical (modLimbs (mulLimbs base base) m) :=
          (canonical_divModLimbs (canonical_mulLimbs hcbase.1 hcbase.1) hcm).2
        have hsq_val : toNat (modLimbs (mulLimbs base base) m) = (toNat base * toNat base) % toNat m := by
          rw [modLimbs_eq_mod (canonical_mulLimbs hcbase.1 hcbase.1) hcm hmpos, toNat_mulLimbs]
        by_cases hmod : e % 2 = 1
        · have hacc'_can : Canonical (modLimbs (mulLimbs acc base) m) :=
            (canonical_divModLimbs (canonical_mulLimbs hcacc.1 hcbase.1) hcm).2
          have hacc'_lt : toNat (modLimbs (mulLimbs acc base) m) < toNat m := by
            rw [modLimbs_eq_mod (canonical_mulLimbs hcacc.1 hcbase.1) hcm hmpos]
            exact Nat.mod_lt _ hmpos
          simp only [hmod, beq_self_eq_true, ↓reduceIte]
          rw [ih (e / 2) hlt _ _ hacc'_can hsq_can hacc'_lt]
          rw [modLimbs_eq_mod (canonical_mulLimbs hcacc.1 hcbase.1) hcm hmpos, toNat_mulLimbs, hsq_val]
          have hpow : (toNat base * toNat base % toNat m) ^ (e / 2) % toNat m =
              (toNat base ^ (2 * (e / 2))) % toNat m := by
            rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
          rw [Nat.mul_mod (toNat acc * toNat base % toNat m), Nat.mod_mod, hpow, ← Nat.mul_mod,
            Nat.mul_assoc, ← Nat.pow_succ', show (2 * (e / 2)).succ = e by omega]
        · have hmod0 : e % 2 = 0 := by omega
          simp only [hmod0, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [ih (e / 2) hlt acc _ hcacc hsq_can hacc_lt]
          rw [hsq_val]
          have hpow : (toNat base * toNat base % toNat m) ^ (e / 2) % toNat m =
              (toNat base ^ (2 * (e / 2))) % toNat m := by
            rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
          rw [Nat.mul_mod (toNat acc), hpow, ← Nat.mul_mod, show 2 * (e / 2) = e by omega]

theorem toNat_modPowLimbs {a m : List Nat} (e : Nat)
    (hba : BoundedLimbs a) (hcm : Canonical m) (hmpos : 0 < toNat m) :
    toNat (modPowLimbs a e m) = (toNat a ^ e) % toNat m := by
  unfold modPowLimbs
  have hm' : normalize m = m := by
    apply canonical_toNat_inj (canonical_normalize hcm.1) hcm
    exact toNat_normalize m
  dsimp only
  rw [hm']
  have h1_can : Canonical (modLimbs [1] m) :=
    (canonical_divModLimbs canonical_one hcm).2
  have ha_can : Canonical (modLimbs (normalize a) m) :=
    (canonical_divModLimbs (canonical_normalize hba) hcm).2
  have h1_lt : toNat (modLimbs [1] m) < toNat m := by
    rw [modLimbs_eq_mod canonical_one hcm hmpos]
    exact Nat.mod_lt _ hmpos
  rw [toNat_modPowLimbsAux _ _ m e h1_can ha_can hcm hmpos h1_lt]
  rw [modLimbs_eq_mod canonical_one hcm hmpos,
    modLimbs_eq_mod (canonical_normalize hba) hcm hmpos, toNat_normalize]
  simp only [toNat, Nat.mul_zero, Nat.add_zero]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, ← Nat.mul_mod, Nat.one_mul, Nat.mod_mod, ← Nat.pow_mod]

theorem canonical_modPowLimbs {a m : List Nat} (e : Nat)
    (hba : BoundedLimbs a) (hbm : BoundedLimbs m) :
    Canonical (modPowLimbs a e m) := by
  unfold modPowLimbs
  dsimp only
  have hcm' : Canonical (normalize m) := canonical_normalize hbm
  have h1_can : Canonical (modLimbs [1] (normalize m)) :=
    (canonical_divModLimbs canonical_one hcm').2
  have ha_can : Canonical (modLimbs (normalize a) (normalize m)) :=
    (canonical_divModLimbs (canonical_normalize hba) hcm').2
  suffices ∀ (acc base : List Nat) (k : Nat),
      Canonical acc → Canonical base → Canonical (modPowLimbsAux acc base (normalize m) k) from
    this _ _ e h1_can ha_can
  intro acc base k hcacc hcbase
  induction k using Nat.strongRecOn generalizing acc base with
  | ind k ih =>
    unfold modPowLimbsAux
    by_cases hk : k = 0
    · simp [hk, hcacc]
    · split
      · contradiction
      · have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)
        apply ih (k / 2) hlt
        · split
          · exact (canonical_divModLimbs (canonical_mulLimbs hcacc.1 hcbase.1) hcm').2
          · exact hcacc
        · exact (canonical_divModLimbs (canonical_mulLimbs hcbase.1 hcbase.1) hcm').2

/-! ### Euclidean GCD (`gcdLimbs`) -/

/-- Executable Euclidean GCD on `BigNat` limb arrays. -/
def gcdLimbs (a b : List Nat) : List Nat :=
  let a' := normalize a
  let b' := normalize b
  if b'.isEmpty then a'
  else
    let r := modLimbs a' b'
    if _h : toNat r < toNat b' then gcdLimbs b' r
    else a'
termination_by toNat b
decreasing_by
  simp_wf
  rw [toNat_normalize] at _h
  exact _h

theorem toNat_gcdLimbs {a b : List Nat}
    (hba : BoundedLimbs a) (hbb : BoundedLimbs b) :
    toNat (gcdLimbs a b) = Nat.gcd (toNat a) (toNat b) := by
  unfold gcdLimbs
  dsimp only
  have hca' : Canonical (normalize a) := canonical_normalize hba
  have hcb' : Canonical (normalize b) := canonical_normalize hbb
  by_cases hbempty : (normalize b).isEmpty = true
  · simp only [hbempty, ↓reduceIte]
    have hbnil : normalize b = [] := by
      cases hnb : normalize b with
      | nil => rfl
      | cons _ _ => rw [hnb] at hbempty; simp at hbempty
    have hb0 : toNat b = 0 := by
      rw [← toNat_normalize b, hbnil]; rfl
    rw [hb0, Nat.gcd_zero_right, toNat_normalize]
  · have hbne : normalize b ≠ [] := by
      intro h; rw [h] at hbempty; simp at hbempty
    have hbpos : 0 < toNat (normalize b) := toNat_pos_of_nonempty hcb'.2 hbne
    have hr_val : toNat (modLimbs (normalize a) (normalize b)) =
        toNat (normalize a) % toNat (normalize b) :=
      modLimbs_eq_mod hca' hcb' hbpos
    have hr_lt : toNat (modLimbs (normalize a) (normalize b)) < toNat (normalize b) := by
      rw [hr_val]
      exact Nat.mod_lt _ hbpos
    have hnot : (normalize b).isEmpty = false := by
      cases hnb : normalize b with
      | nil => exact absurd hnb hbne
      | cons _ _ => rfl
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    split
    · have hr_can : Canonical (modLimbs (normalize a) (normalize b)) :=
        (canonical_divModLimbs hca' hcb').2
      rw [toNat_gcdLimbs hcb'.1 hr_can.1, hr_val, toNat_normalize, toNat_normalize]
      rw [Nat.gcd_comm (toNat b) _, ← Nat.gcd_rec, Nat.gcd_comm]
    · contradiction
termination_by toNat b
decreasing_by
  simp_wf
  rw [toNat_normalize] at hr_lt
  exact hr_lt

theorem canonical_gcdLimbs {a b : List Nat}
    (hba : BoundedLimbs a) (hbb : BoundedLimbs b) :
    Canonical (gcdLimbs a b) := by
  unfold gcdLimbs
  dsimp only
  have hca' : Canonical (normalize a) := canonical_normalize hba
  have hcb' : Canonical (normalize b) := canonical_normalize hbb
  by_cases hbempty : (normalize b).isEmpty = true
  · simp only [hbempty, ↓reduceIte]
    exact hca'
  · have hbne : normalize b ≠ [] := by
      intro h; rw [h] at hbempty; simp at hbempty
    have hbpos : 0 < toNat (normalize b) := toNat_pos_of_nonempty hcb'.2 hbne
    have hr_val : toNat (modLimbs (normalize a) (normalize b)) =
        toNat (normalize a) % toNat (normalize b) :=
      modLimbs_eq_mod hca' hcb' hbpos
    have hr_lt : toNat (modLimbs (normalize a) (normalize b)) < toNat (normalize b) := by
      rw [hr_val]
      exact Nat.mod_lt _ hbpos
    have hnot : (normalize b).isEmpty = false := by
      cases hnb : normalize b with
      | nil => exact absurd hnb hbne
      | cons _ _ => rfl
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    split
    · have hr_can : Canonical (modLimbs (normalize a) (normalize b)) :=
        (canonical_divModLimbs hca' hcb').2
      exact canonical_gcdLimbs hcb'.1 hr_can.1
    · contradiction
termination_by toNat b
decreasing_by
  simp_wf
  rw [toNat_normalize] at hr_lt
  exact hr_lt

/-! ### Concrete Multi-Limb Non-Vacuity Witnesses -/

theorem bigNatNT_witness_divMod :
    toNat (divLimbs [5, 1] [2]) = 2147483650 ∧
      toNat (modLimbs [5, 1] [2]) = 1 := by
  have hca : Canonical [5, 1] := ⟨⟨by decide, by decide, trivial⟩, by simp [NoTrailingZero]⟩
  have hcb : Canonical [2] := ⟨⟨by decide, trivial⟩, by simp [NoTrailingZero]⟩
  have hbpos : 0 < toNat [2] := by decide
  rw [divLimbs_eq_div hca hcb hbpos, modLimbs_eq_mod hca hcb hbpos]
  decide

theorem bigNatNT_witness_pow :
    toNat (powLimbs [0, 1] 2) = toNat [0, 0, 1] := by
  rw [toNat_powLimbs]
  decide

theorem bigNatNT_witness_modPow :
    toNat (modPowLimbs [3, 1] 5 [7, 1]) = (toNat [3, 1] ^ 5) % toNat [7, 1] := by
  have hba : BoundedLimbs [3, 1] := ⟨by decide, by decide, trivial⟩
  have hcm : Canonical [7, 1] := ⟨⟨by decide, by decide, trivial⟩, by simp [NoTrailingZero]⟩
  have hmpos : 0 < toNat [7, 1] := by decide
  exact toNat_modPowLimbs 5 hba hcm hmpos

theorem bigNatNT_witness_gcd :
    toNat (gcdLimbs [0, 6] [0, 4]) = toNat [0, 2] := by
  have hba : BoundedLimbs [0, 6] := ⟨by decide, by decide, trivial⟩
  have hbb : BoundedLimbs [0, 4] := ⟨by decide, by decide, trivial⟩
  rw [toNat_gcdLimbs hba hbb]
  decide

end BigNat

end ZeroFloat.Verify
