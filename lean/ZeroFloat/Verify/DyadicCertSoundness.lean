/-
  ZeroFloat.Verify.DyadicCertSoundness
  Mechanized soundness of `DyadicBall` extended operations and SBIR certificate checks
  over exact rationals `Q` (zero floating-point operations), matching `crates/zf-core/src/dyadic.rs`:
  - `containsZero_iff` & `containsZero_sound`
  - `disjoint` & `disjoint_sound`
  - `hull` (exact interval join) & `hull_left_sound` / `hull_right_sound`
  - `absBall` & `absBall_sound`
  - `powBall` & `powBall_sound`
  - `scalePow2` & `scalePow2_sound`
  - `widenErr` & `widenErr_sound`
  - `enclosedIn`, `checkDyadicAdd`, `checkDyadicMul`, `checkDyadicSqr`, `checkSylvester2x2`
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

import ZeroFloat.Primitives.DyadicBall

namespace ZeroFloat.Verify

namespace Dyadic

open ZeroFloat

/-! ### Rational Helpers (`Q`) -/

def qAbs (x : Q) : Q :=
  if x.num < 0 then x.neg else x

def qPow (x : Q) : Nat → Q
  | 0 => Q.ofInt 1
  | n + 1 => Q.mul x (qPow x n)

theorem qLt_irrefl (x : Q) : ¬ Q.lt x x := by
  simp only [Q.lt]
  omega

theorem qNot_eqv_of_lt {x y : Q} (h : Q.lt x y) : ¬ Q.eqv x y := by
  simp only [Q.lt, Q.eqv] at h ⊢
  omega

theorem qOfDyadic_zero (e : Int) : Q.eqv (Q.ofDyadic 0 e) (Q.ofInt 0) := by
  simp only [Q.ofDyadic, Q.ofInt, Q.eqv]
  split <;> simp

theorem qOfDyadic_one_zero : Q.eqv (Q.ofDyadic 1 0) (Q.ofInt 1) := by
  simp only [Q.ofDyadic, Q.ofInt, Q.eqv]
  decide

theorem qLe_ofDyadic_zero_iff (a e : Int) :
    Q.le (Q.ofDyadic a e) (Q.ofInt 0) ↔ a ≤ 0 := by
  cases e with
  | ofNat k =>
    simp only [Q.ofDyadic, Q.ofInt, Q.le, Int.ofNat_one, Int.mul_one]
    have hpos : (0 : Int) < ((2 ^ k : Nat) : Int) := by
      exact_mod_cast Nat.two_pow_pos k
    constructor
    · intro h
      have h0 : 0 * ((2 ^ k : Nat) : Int) = 0 := Int.zero_mul _
      rw [← h0] at h
      exact Int.le_of_mul_le_mul_right h hpos
    · intro h
      exact Int.mul_nonpos_of_nonpos_of_nonneg h (Int.le_of_lt hpos)
  | negSucc k =>
    simp only [Q.ofDyadic, Q.ofInt, Q.le, Int.ofNat_one, Int.mul_one, Int.zero_mul]

theorem qLe_zero_ofDyadic_iff (a e : Int) :
    Q.le (Q.ofInt 0) (Q.ofDyadic a e) ↔ 0 ≤ a := by
  cases e with
  | ofNat k =>
    simp only [Q.ofDyadic, Q.ofInt, Q.le, Int.ofNat_one, Int.mul_one]
    have hpos : (0 : Int) < ((2 ^ k : Nat) : Int) := by
      exact_mod_cast Nat.two_pow_pos k
    constructor
    · intro h
      have h0 : 0 * ((2 ^ k : Nat) : Int) = 0 := Int.zero_mul _
      rw [← h0] at h
      exact Int.le_of_mul_le_mul_right h hpos
    · intro h
      exact Int.mul_nonneg h (Int.le_of_lt hpos)
  | negSucc k =>
    simp only [Q.ofDyadic, Q.ofInt, Q.le, Int.ofNat_one, Int.mul_one, Int.zero_mul]

theorem qLe_ofDyadic_iff {a b e : Int} :
    Q.le (Q.ofDyadic a e) (Q.ofDyadic b e) ↔ a ≤ b := by
  constructor
  · intro h
    cases e with
    | ofNat k =>
      simp only [Q.ofDyadic, Q.le, Int.ofNat_one, Int.mul_one] at h
      have hpos : (0 : Int) < ((2 ^ k : Nat) : Int) := by
        exact_mod_cast Nat.two_pow_pos k
      exact Int.le_of_mul_le_mul_right h hpos
    | negSucc k =>
      simp only [Q.ofDyadic, Q.le] at h
      have hpos : (0 : Int) < ((2 ^ (k + 1) : Nat) : Int) := by
        exact_mod_cast Nat.two_pow_pos (k + 1)
      exact Int.le_of_mul_le_mul_right h hpos
  · exact Q.ofDyadic_le_of_le

private theorem qEqv_ofDyadic_shift {z e base : Int} (h : base ≤ e) :
    Q.eqv (Q.ofDyadic z e) (Q.ofDyadic (DyadicBall.shiftInt z (e - base).toNat) base) := by
  have he : base + ((e - base).toNat : Int) = e := by omega
  have h1 := Q.ofDyadic_shift z base (e - base).toNat
  rw [he] at h1
  exact Q.eqv_symm h1

private theorem qEqv_endpoints (a : DyadicBall) :
    let (lo, hi, base) := a.endpoints
    Q.eqv a.lowerQ (Q.ofDyadic lo base) ∧ Q.eqv a.upperQ (Q.ofDyadic hi base) := by
  simp only [DyadicBall.lowerQ, DyadicBall.upperQ]
  exact ⟨by rfl, by rfl⟩

/-! ### `containsZero` Soundness & Completeness -/

theorem containsZero_iff (a : DyadicBall) :
    a.containsZero = true ↔ a.Contains (Q.ofInt 0) := by
  unfold DyadicBall.containsZero DyadicBall.Contains DyadicBall.lowerQ DyadicBall.upperQ
  cases h : a.endpoints with
  | mk lo p =>
    cases p with
    | mk hi base =>
      simp only [decide_eq_true_eq]
      rw [qLe_ofDyadic_zero_iff, qLe_zero_ofDyadic_iff]

theorem containsZero_sound {a : DyadicBall} {x : Q}
    (hz : a.containsZero = false) (hx : a.Contains x) :
    ¬ Q.eqv x (Q.ofInt 0) := by
  intro heqv
  have h0 : a.Contains (Q.ofInt 0) :=
    ⟨Q.le_of_eqv_right hx.1 heqv, Q.le_of_eqv_left (Q.eqv_symm heqv) hx.2⟩
  have ht : a.containsZero = true := (containsZero_iff a).mpr h0
  rw [hz] at ht
  cases ht

/-! ### `disjoint` -/

def disjoint (a b : DyadicBall) : Bool :=
  a.strictlyLt b || b.strictlyLt a

theorem disjoint_sound {a b : DyadicBall} {x y : Q}
    (hd : disjoint a b = true) (hx : a.Contains x) (hy : b.Contains y) :
    ¬ Q.eqv x y := by
  unfold disjoint at hd
  simp only [Bool.or_eq_true] at hd
  rcases hd with h1 | h2
  · exact qNot_eqv_of_lt (DyadicBall.strictlyLt_sound h1 hx hy)
  · intro heqv
    exact qNot_eqv_of_lt (DyadicBall.strictlyLt_sound h2 hy hx) (Q.eqv_symm heqv)

/-! ### Exact Interval Join (`hull`) -/

def hull (a b : DyadicBall) : DyadicBall :=
  let base := min (min a.mExp a.errExp) (min b.mExp b.errExp)
  let aLo := DyadicBall.shiftInt a.m (a.mExp - base).toNat -
    (DyadicBall.shiftNat a.err (a.errExp - base).toNat : Int)
  let aHi := DyadicBall.shiftInt a.m (a.mExp - base).toNat +
    (DyadicBall.shiftNat a.err (a.errExp - base).toNat : Int)
  let bLo := DyadicBall.shiftInt b.m (b.mExp - base).toNat -
    (DyadicBall.shiftNat b.err (b.errExp - base).toNat : Int)
  let bHi := DyadicBall.shiftInt b.m (b.mExp - base).toNat +
    (DyadicBall.shiftNat b.err (b.errExp - base).toNat : Int)
  let lo := min aLo bLo
  let hi := max aHi bHi
  ⟨lo + hi, base - 1, (hi - lo).toNat, base - 1⟩

private theorem hull_endpoints_bounds (a b : DyadicBall) :
    let base := min (min a.mExp a.errExp) (min b.mExp b.errExp)
    let aLo := DyadicBall.shiftInt a.m (a.mExp - base).toNat -
      (DyadicBall.shiftNat a.err (a.errExp - base).toNat : Int)
    let aHi := DyadicBall.shiftInt a.m (a.mExp - base).toNat +
      (DyadicBall.shiftNat a.err (a.errExp - base).toNat : Int)
    let bLo := DyadicBall.shiftInt b.m (b.mExp - base).toNat -
      (DyadicBall.shiftNat b.err (b.errExp - base).toNat : Int)
    let bHi := DyadicBall.shiftInt b.m (b.mExp - base).toNat +
      (DyadicBall.shiftNat b.err (b.errExp - base).toNat : Int)
    let lo := min aLo bLo
    let hi := max aHi bHi
    Q.eqv (hull a b).lowerQ (Q.ofDyadic lo base) ∧
    Q.eqv (hull a b).upperQ (Q.ofDyadic hi base) := by
  intro base aLo aHi bLo bHi lo hi
  have hle : lo ≤ hi := by
    dsimp only [lo, hi, aLo, aHi, bLo, bHi]
    omega
  have htoNat : (((hi - lo).toNat : Nat) : Int) = hi - lo := by omega
  have hmin : min (base - 1) (base - 1) = base - 1 := Int.min_self _
  have hep : (hull a b).endpoints = (lo + hi - (hi - lo), lo + hi + (hi - lo), base - 1) := by
    change (⟨lo + hi, base - 1, (hi - lo).toNat, base - 1⟩ : DyadicBall).endpoints =
      (lo + hi - (hi - lo), lo + hi + (hi - lo), base - 1)
    unfold DyadicBall.endpoints
    dsimp only
    rw [hmin]
    simp only [Int.sub_self, Int.toNat_zero, DyadicBall.shiftInt, DyadicBall.shiftNat,
      Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.mul_one, htoNat]
  constructor
  · unfold DyadicBall.lowerQ
    rw [hep]
    have hsh := Q.ofDyadic_shift lo (base - 1) 1
    have hexp : base - 1 + (1 : Nat) = base := by omega
    rw [hexp] at hsh
    simp only [Nat.pow_one] at hsh
    have h1 : lo + hi - (hi - lo) = lo * ((2 : Nat) : Int) := by omega
    rw [h1]
    exact hsh
  · unfold DyadicBall.upperQ
    rw [hep]
    have hsh := Q.ofDyadic_shift hi (base - 1) 1
    have hexp : base - 1 + (1 : Nat) = base := by omega
    rw [hexp] at hsh
    simp only [Nat.pow_one] at hsh
    have h1 : lo + hi + (hi - lo) = hi * ((2 : Nat) : Int) := by omega
    rw [h1]
    exact hsh

private theorem shiftInt_add_shift {z : Int} {k1 k2 : Nat} :
    DyadicBall.shiftInt (DyadicBall.shiftInt z k1) k2 = DyadicBall.shiftInt z (k1 + k2) := by
  simp only [DyadicBall.shiftInt, Nat.pow_add, Int.natCast_mul, Int.mul_assoc]

private theorem shiftNat_add_shift {n k1 k2 : Nat} :
    DyadicBall.shiftNat (DyadicBall.shiftNat n k1) k2 = DyadicBall.shiftNat n (k1 + k2) := by
  simp only [DyadicBall.shiftNat, Nat.pow_add, Nat.mul_assoc]

private theorem lowerQ_eqv_at_base (a : DyadicBall) {base : Int}
    (hm : base ≤ a.mExp) (he : base ≤ a.errExp) :
    Q.eqv a.lowerQ (Q.ofDyadic
      (DyadicBall.shiftInt a.m (a.mExp - base).toNat -
        (DyadicBall.shiftNat a.err (a.errExp - base).toNat : Int)) base) := by
  unfold DyadicBall.lowerQ DyadicBall.endpoints
  dsimp only
  have hb0 : base ≤ min a.mExp a.errExp := by omega
  let b0 := min a.mExp a.errExp
  let k := (b0 - base).toNat
  have hsh := Q.ofDyadic_shift
    (DyadicBall.shiftInt a.m (a.mExp - b0).toNat -
      (DyadicBall.shiftNat a.err (a.errExp - b0).toNat : Int))
    base k
  have hexp : base + (k : Int) = b0 := by omega
  rw [hexp] at hsh
  have hmul :
      (DyadicBall.shiftInt a.m (a.mExp - b0).toNat -
        (DyadicBall.shiftNat a.err (a.errExp - b0).toNat : Int)) * (2 ^ k : Nat) =
      DyadicBall.shiftInt a.m (a.mExp - base).toNat -
        (DyadicBall.shiftNat a.err (a.errExp - base).toNat : Int) := by
    simp only [DyadicBall.shiftInt, DyadicBall.shiftNat]
    have h1 : (a.mExp - b0).toNat + k = (a.mExp - base).toNat := by omega
    have h2 : (a.errExp - b0).toNat + k = (a.errExp - base).toNat := by omega
    rw [Int.sub_mul, Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add, h1]
    rw [← Int.natCast_mul, Nat.mul_assoc, ← Nat.pow_add, h2]
  rw [hmul] at hsh
  exact Q.eqv_symm hsh

private theorem upperQ_eqv_at_base (a : DyadicBall) {base : Int}
    (hm : base ≤ a.mExp) (he : base ≤ a.errExp) :
    Q.eqv a.upperQ (Q.ofDyadic
      (DyadicBall.shiftInt a.m (a.mExp - base).toNat +
        (DyadicBall.shiftNat a.err (a.errExp - base).toNat : Int)) base) := by
  unfold DyadicBall.upperQ DyadicBall.endpoints
  dsimp only
  have hb0 : base ≤ min a.mExp a.errExp := by omega
  let b0 := min a.mExp a.errExp
  let k := (b0 - base).toNat
  have hsh := Q.ofDyadic_shift
    (DyadicBall.shiftInt a.m (a.mExp - b0).toNat +
      (DyadicBall.shiftNat a.err (a.errExp - b0).toNat : Int))
    base k
  have hexp : base + (k : Int) = b0 := by omega
  rw [hexp] at hsh
  have hmul :
      (DyadicBall.shiftInt a.m (a.mExp - b0).toNat +
        (DyadicBall.shiftNat a.err (a.errExp - b0).toNat : Int)) * (2 ^ k : Nat) =
      DyadicBall.shiftInt a.m (a.mExp - base).toNat +
        (DyadicBall.shiftNat a.err (a.errExp - base).toNat : Int) := by
    simp only [DyadicBall.shiftInt, DyadicBall.shiftNat]
    have h1 : (a.mExp - b0).toNat + k = (a.mExp - base).toNat := by omega
    have h2 : (a.errExp - b0).toNat + k = (a.errExp - base).toNat := by omega
    rw [Int.add_mul, Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add, h1]
    rw [← Int.natCast_mul, Nat.mul_assoc, ← Nat.pow_add, h2]
  rw [hmul] at hsh
  exact Q.eqv_symm hsh

theorem hull_left_sound {a b : DyadicBall} {x : Q} (hx : a.Contains x) :
    (hull a b).Contains x := by
  have hb := hull_endpoints_bounds a b
  have hbase_a : min (min a.mExp a.errExp) (min b.mExp b.errExp) ≤ a.mExp := by omega
  have hbase_ae : min (min a.mExp a.errExp) (min b.mExp b.errExp) ≤ a.errExp := by omega
  have hlo_a := lowerQ_eqv_at_base a hbase_a hbase_ae
  have hhi_a := upperQ_eqv_at_base a hbase_a hbase_ae
  constructor
  · have h1 : Q.le (hull a b).lowerQ a.lowerQ := by
      apply Q.le_of_eqv_left hb.1
      apply Q.le_of_eqv_right _ (Q.eqv_symm hlo_a)
      exact Q.ofDyadic_le_of_le (Int.min_le_left _ _)
    exact Q.le_trans h1 hx.1
  · have h2 : Q.le a.upperQ (hull a b).upperQ := by
      apply Q.le_of_eqv_left hhi_a
      apply Q.le_of_eqv_right _ (Q.eqv_symm hb.2)
      exact Q.ofDyadic_le_of_le (Int.le_max_left _ _)
    exact Q.le_trans hx.2 h2

theorem hull_right_sound {a b : DyadicBall} {y : Q} (hy : b.Contains y) :
    (hull a b).Contains y := by
  have hb := hull_endpoints_bounds a b
  have hbase_b : min (min a.mExp a.errExp) (min b.mExp b.errExp) ≤ b.mExp := by omega
  have hbase_be : min (min a.mExp a.errExp) (min b.mExp b.errExp) ≤ b.errExp := by omega
  have hlo_b := lowerQ_eqv_at_base b hbase_b hbase_be
  have hhi_b := upperQ_eqv_at_base b hbase_b hbase_be
  constructor
  · have h1 : Q.le (hull a b).lowerQ b.lowerQ := by
      apply Q.le_of_eqv_left hb.1
      apply Q.le_of_eqv_right _ (Q.eqv_symm hlo_b)
      exact Q.ofDyadic_le_of_le (Int.min_le_right _ _)
    exact Q.le_trans h1 hy.1
  · have h2 : Q.le b.upperQ (hull a b).upperQ := by
      apply Q.le_of_eqv_left hhi_b
      apply Q.le_of_eqv_right _ (Q.eqv_symm hb.2)
      exact Q.ofDyadic_le_of_le (Int.le_max_right _ _)
    exact Q.le_trans hy.2 h2

/-! ### Interval Absolute Value (`absBall`) -/

def absBall (a : DyadicBall) : DyadicBall :=
  let (lo, hi, base) := a.endpoints
  if 0 ≤ lo then a
  else if hi ≤ 0 then a.neg
  else
    let mBound := max (-lo) hi
    ⟨mBound, base - 1, mBound.toNat, base - 1⟩

private theorem qLe_neg_iff {x y : Q} : Q.le x.neg y.neg ↔ Q.le y x := by
  simp only [Q.le, Q.neg, Int.neg_mul]
  omega

private theorem qAbs_le_of_bounds {x lo hi : Q} (h1 : Q.le lo x) (h2 : Q.le x hi)
    (hlo : Q.le lo.neg hi) : Q.le (qAbs x) hi := by
  unfold qAbs
  split
  · exact Q.le_trans (qLe_neg_iff.mpr h1) hlo
  · exact h2

private theorem qLe_zero_qAbs (x : Q) : Q.le (Q.ofInt 0) (qAbs x) := by
  unfold qAbs Q.ofInt Q.le Q.neg
  split <;> simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] <;> omega

theorem absBall_sound {a : DyadicBall} {x : Q} (hx : a.Contains x) :
    (absBall a).Contains (qAbs x) := by
  unfold absBall
  cases h : a.endpoints with
  | mk lo p =>
    cases p with
    | mk hi base =>
      dsimp only
      split
      · rename_i h0
        have hlo0 : Q.le (Q.ofInt 0) a.lowerQ := by
          unfold DyadicBall.lowerQ
          rw [h]
          exact (qLe_zero_ofDyadic_iff lo base).mpr h0
        have hx0 : Q.le (Q.ofInt 0) x := Q.le_trans hlo0 hx.1
        have hxnum : 0 ≤ x.num := by
          simp only [Q.le, Q.ofInt, Int.zero_mul, Int.ofNat_one, Int.mul_one] at hx0
          exact hx0
        have heq : qAbs x = x := by
          unfold qAbs
          split
          · omega
          · rfl
        rw [heq]
        exact hx
      · split
        · rename_i hneg hhi0
          have hhi : Q.le a.upperQ (Q.ofInt 0) := by
            unfold DyadicBall.upperQ
            rw [h]
            exact (qLe_ofDyadic_zero_iff hi base).mpr hhi0
          have hx0 : Q.le x (Q.ofInt 0) := Q.le_trans hx.2 hhi
          have hxnum : x.num ≤ 0 := by
            simp only [Q.le, Q.ofInt, Int.zero_mul, Int.ofNat_one, Int.mul_one] at hx0
            exact hx0
          by_cases hzero : x.num = 0
          · have hq0 : Q.eqv x.neg (qAbs x) := by
              unfold qAbs Q.neg Q.eqv
              split
              · omega
              · simp [hzero]
            have hneg := DyadicBall.neg_sound hx
            exact ⟨Q.le_of_eqv_right hneg.1 hq0, Q.le_of_eqv_left (Q.eqv_symm hq0) hneg.2⟩
          · have hlt0 : x.num < 0 := by omega
            have heq : qAbs x = x.neg := by unfold qAbs; simp [hlt0]
            rw [heq]
            exact DyadicBall.neg_sound hx
        · rename_i hlo_neg hhi_pos
          have hmpos : 0 ≤ max (-lo) hi := by omega
          have hlo_eqv : Q.eqv (⟨max (-lo) hi, base - 1, (max (-lo) hi).toNat, base - 1⟩ : DyadicBall).lowerQ
              (Q.ofInt 0) := by
            unfold DyadicBall.lowerQ DyadicBall.endpoints
            rw [Int.min_self]
            simp only [Int.sub_self, Int.toNat_zero, DyadicBall.shiftInt, DyadicBall.shiftNat,
              Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.mul_one]
            have htoNat : (((max (-lo) hi).toNat : Nat) : Int) = max (-lo) hi := by omega
            rw [htoNat, Int.sub_self]
            exact qOfDyadic_zero _
          have hhi_eqv : Q.eqv (⟨max (-lo) hi, base - 1, (max (-lo) hi).toNat, base - 1⟩ : DyadicBall).upperQ
              (Q.ofDyadic (max (-lo) hi) base) := by
            unfold DyadicBall.upperQ DyadicBall.endpoints
            rw [Int.min_self]
            simp only [Int.sub_self, Int.toNat_zero, DyadicBall.shiftInt, DyadicBall.shiftNat,
              Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.mul_one]
            have htoNat : (((max (-lo) hi).toNat : Nat) : Int) = max (-lo) hi := by omega
            rw [htoNat]
            have hsh := Q.ofDyadic_shift (max (-lo) hi) (base - 1) 1
            have hexp : base - 1 + (1 : Nat) = base := by omega
            rw [hexp] at hsh
            simp only [Nat.pow_one] at hsh
            have h2 : max (-lo) hi + max (-lo) hi = max (-lo) hi * ((2 : Nat) : Int) := by omega
            rw [h2]
            exact hsh
          have ha_lo : a.lowerQ = Q.ofDyadic lo base := by unfold DyadicBall.lowerQ; rw [h]
          have ha_hi : a.upperQ = Q.ofDyadic hi base := by unfold DyadicBall.upperQ; rw [h]
          have hx1 : Q.le (Q.ofDyadic lo base) x := ha_lo ▸ hx.1
          have hx2 : Q.le x (Q.ofDyadic hi base) := ha_hi ▸ hx.2
          have hneg_le : Q.le (Q.ofDyadic lo base).neg (Q.ofDyadic (max (-lo) hi) base) := by
            apply Q.le_of_eqv_left (Q.eqv_symm (Q.ofDyadic_neg lo base))
            exact Q.ofDyadic_le_of_le (Int.le_max_left _ _)
          have hhi_le : Q.le x (Q.ofDyadic (max (-lo) hi) base) :=
            Q.le_trans hx2 (Q.ofDyadic_le_of_le (Int.le_max_right _ _))
          constructor
          · exact Q.le_of_eqv_left hlo_eqv (qLe_zero_qAbs x)
          · exact Q.le_of_eqv_right (qAbs_le_of_bounds hx1 hhi_le hneg_le) (Q.eqv_symm hhi_eqv)

/-! ### Interval Power (`powBall`) -/

def powBall (a : DyadicBall) : Nat → DyadicBall
  | 0 => ⟨1, 0, 0, 0⟩
  | n + 1 => a.mul (powBall a n)

theorem powBall_sound {a : DyadicBall} {x : Q} (n : Nat) (hx : a.Contains x) :
    (powBall a n).Contains (qPow x n) := by
  induction n with
  | zero =>
    unfold powBall qPow
    have hc := DyadicBall.contains_center ⟨1, 0, 0, 0⟩
    have heqv := qOfDyadic_one_zero
    exact ⟨Q.le_of_eqv_right hc.1 heqv, Q.le_of_eqv_left (Q.eqv_symm heqv) hc.2⟩
  | succ n ih =>
    unfold powBall qPow
    exact DyadicBall.mul_sound hx ih

/-! ### Scaling & Outward Widening (`scalePow2`, `widenErr`) -/

def scalePow2 (a : DyadicBall) (k : Int) : DyadicBall :=
  ⟨a.m, a.mExp + k, a.err, a.errExp + k⟩

private theorem endpoints_scalePow2 (a : DyadicBall) (k : Int) :
    (scalePow2 a k).endpoints =
      let (lo, hi, base) := a.endpoints
      (lo, hi, base + k) := by
  unfold scalePow2 DyadicBall.endpoints
  dsimp only
  have hmin : min (a.mExp + k) (a.errExp + k) = min a.mExp a.errExp + k := by omega
  have h1 : a.mExp + k - (min a.mExp a.errExp + k) = a.mExp - min a.mExp a.errExp := by omega
  have h2 : a.errExp + k - (min a.mExp a.errExp + k) = a.errExp - min a.mExp a.errExp := by omega
  rw [hmin, h1, h2]

theorem scalePow2_sound {a : DyadicBall} {x : Q} (k : Int) (hx : a.Contains x) :
    (scalePow2 a k).Contains (Q.mul x (Q.ofDyadic 1 k)) := by
  have hpos : Q.lt (Q.ofInt 0) (Q.ofDyadic 1 k) := Q.ofDyadic_pos_of_pos (by omega)
  have hpos_le : ∀ {u v : Q}, Q.le u v → Q.le (Q.mul u (Q.ofDyadic 1 k)) (Q.mul v (Q.ofDyadic 1 k)) := by
    intro u v huv
    simp only [Q.le, Q.mul] at huv ⊢
    have hnum_pos : 0 < (Q.ofDyadic 1 k).num := by
      simp only [Q.lt, Q.ofInt, Int.zero_mul] at hpos
      omega
    have hden_pos : (0 : Int) < ((Q.ofDyadic 1 k).den : Int) := Q.den_pos_int _
    have hmul : (u.num * (v.den : Int)) * ((Q.ofDyadic 1 k).num * ((Q.ofDyadic 1 k).den : Int)) ≤
        (v.num * (u.den : Int)) * ((Q.ofDyadic 1 k).num * ((Q.ofDyadic 1 k).den : Int)) :=
      Int.mul_le_mul_of_nonneg_right huv (Int.mul_nonneg (Int.le_of_lt hnum_pos) (Int.le_of_lt hden_pos))
    have hrearr (w : Q) (d : Nat) :
        w.num * (Q.ofDyadic 1 k).num * ((d * (Q.ofDyadic 1 k).den : Nat) : Int) =
        (w.num * (d : Int)) * ((Q.ofDyadic 1 k).num * ((Q.ofDyadic 1 k).den : Int)) := by
      rw [Int.natCast_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (Q.ofDyadic 1 k).num (d : Int)]
    rw [hrearr u v.den, hrearr v u.den]
    exact hmul
  have hep := endpoints_scalePow2 a k
  cases h : a.endpoints with
  | mk lo p =>
    cases p with
    | mk hi base =>
      rw [h] at hep
      have hlo_eq : (scalePow2 a k).lowerQ = Q.ofDyadic lo (base + k) := by
        unfold DyadicBall.lowerQ; rw [hep]
      have hhi_eq : (scalePow2 a k).upperQ = Q.ofDyadic hi (base + k) := by
        unfold DyadicBall.upperQ; rw [hep]
      have hmul_lo : Q.eqv (Q.ofDyadic lo (base + k)) (Q.mul a.lowerQ (Q.ofDyadic 1 k)) := by
        have h1 : a.lowerQ = Q.ofDyadic lo base := by unfold DyadicBall.lowerQ; rw [h]
        rw [h1]
        have hm := Q.ofDyadic_mul lo base 1 k
        rw [Int.mul_one] at hm
        exact Q.eqv_symm hm
      have hmul_hi : Q.eqv (Q.mul a.upperQ (Q.ofDyadic 1 k)) (Q.ofDyadic hi (base + k)) := by
        have h1 : a.upperQ = Q.ofDyadic hi base := by unfold DyadicBall.upperQ; rw [h]
        rw [h1]
        have hm := Q.ofDyadic_mul hi base 1 k
        rw [Int.mul_one] at hm
        exact hm
      constructor
      · rw [hlo_eq]
        exact Q.le_of_eqv_left hmul_lo (hpos_le hx.1)
      · rw [hhi_eq]
        exact Q.le_of_eqv_right (hpos_le hx.2) hmul_hi

/-! ### Certificate Verification (`enclosedIn`, `checkDyadicAdd`, `checkDyadicMul`, `checkSylvester2x2`) -/

def enclosedIn (inner outer : DyadicBall) : Bool :=
  let base := min (min inner.mExp inner.errExp) (min outer.mExp outer.errExp)
  let inLo := DyadicBall.shiftInt inner.m (inner.mExp - base).toNat -
    (DyadicBall.shiftNat inner.err (inner.errExp - base).toNat : Int)
  let inHi := DyadicBall.shiftInt inner.m (inner.mExp - base).toNat +
    (DyadicBall.shiftNat inner.err (inner.errExp - base).toNat : Int)
  let outLo := DyadicBall.shiftInt outer.m (outer.mExp - base).toNat -
    (DyadicBall.shiftNat outer.err (outer.errExp - base).toNat : Int)
  let outHi := DyadicBall.shiftInt outer.m (outer.mExp - base).toNat +
    (DyadicBall.shiftNat outer.err (outer.errExp - base).toNat : Int)
  decide (outLo ≤ inLo ∧ inHi ≤ outHi)

theorem enclosedIn_sound {inner outer : DyadicBall} {x : Q}
    (h : enclosedIn inner outer = true) (hx : inner.Contains x) :
    outer.Contains x := by
  unfold enclosedIn at h
  simp only [decide_eq_true_eq] at h
  have h1 := lowerQ_eqv_at_base inner (by omega : min (min inner.mExp inner.errExp) (min outer.mExp outer.errExp) ≤ inner.mExp) (by omega)
  have h2 := upperQ_eqv_at_base inner (by omega : min (min inner.mExp inner.errExp) (min outer.mExp outer.errExp) ≤ inner.mExp) (by omega)
  have h3 := lowerQ_eqv_at_base outer (by omega : min (min inner.mExp inner.errExp) (min outer.mExp outer.errExp) ≤ outer.mExp) (by omega)
  have h4 := upperQ_eqv_at_base outer (by omega : min (min inner.mExp inner.errExp) (min outer.mExp outer.errExp) ≤ outer.mExp) (by omega)
  constructor
  · have hlo : Q.le outer.lowerQ inner.lowerQ :=
      Q.le_of_eqv_left h3 (Q.le_of_eqv_right (Q.ofDyadic_le_of_le h.1) (Q.eqv_symm h1))
    exact Q.le_trans hlo hx.1
  · have hhi : Q.le inner.upperQ outer.upperQ :=
      Q.le_of_eqv_left h2 (Q.le_of_eqv_right (Q.ofDyadic_le_of_le h.2) (Q.eqv_symm h4))
    exact Q.le_trans hx.2 hhi

def widenErr (a : DyadicBall) (extraErr : Nat) (extraExp : Int) : DyadicBall :=
  let errExp := min a.errExp extraExp
  let err := DyadicBall.shiftNat a.err (a.errExp - errExp).toNat +
    DyadicBall.shiftNat extraErr (extraExp - errExp).toNat
  ⟨a.m, a.mExp, err, errExp⟩

theorem widenErr_sound {a : DyadicBall} {x : Q} (extraErr : Nat) (extraExp : Int)
    (hx : a.Contains x) :
    (widenErr a extraErr extraExp).Contains x := by
  have hencl : enclosedIn a (widenErr a extraErr extraExp) = true := by
    unfold enclosedIn widenErr
    dsimp only
    simp only [decide_eq_true_eq]
    have hshift : DyadicBall.shiftNat
        (DyadicBall.shiftNat a.err (a.errExp - min a.errExp extraExp).toNat +
          DyadicBall.shiftNat extraErr (extraExp - min a.errExp extraExp).toNat)
        (min a.errExp extraExp - min (min a.mExp a.errExp) (min a.mExp (min a.errExp extraExp))).toNat =
        DyadicBall.shiftNat a.err (a.errExp - min (min a.mExp a.errExp) (min a.mExp (min a.errExp extraExp))).toNat +
        DyadicBall.shiftNat extraErr (extraExp - min (min a.mExp a.errExp) (min a.mExp (min a.errExp extraExp))).toNat := by
      simp only [DyadicBall.shiftNat]
      have h1 : (a.errExp - min a.errExp extraExp).toNat +
          (min a.errExp extraExp - min (min a.mExp a.errExp) (min a.mExp (min a.errExp extraExp))).toNat =
          (a.errExp - min (min a.mExp a.errExp) (min a.mExp (min a.errExp extraExp))).toNat := by omega
      have h2 : (extraExp - min a.errExp extraExp).toNat +
          (min a.errExp extraExp - min (min a.mExp a.errExp) (min a.mExp (min a.errExp extraExp))).toNat =
          (extraExp - min (min a.mExp a.errExp) (min a.mExp (min a.errExp extraExp))).toNat := by omega
      rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, h1, Nat.mul_assoc, ← Nat.pow_add, h2]
    rw [hshift]
    omega
  exact enclosedIn_sound hencl hx

def checkDyadicAdd (a b cert : DyadicBall) : Bool :=
  enclosedIn (a.add b) cert

def checkDyadicMul (a b cert : DyadicBall) : Bool :=
  enclosedIn (a.mul b) cert

def checkDyadicSqr (a cert : DyadicBall) : Bool :=
  enclosedIn a.sqr cert

theorem checkDyadicAdd_sound {a b cert : DyadicBall} {x y : Q}
    (h : checkDyadicAdd a b cert = true) (hx : a.Contains x) (hy : b.Contains y) :
    cert.Contains (Q.add x y) :=
  enclosedIn_sound h (DyadicBall.add_sound hx hy)

theorem checkDyadicMul_sound {a b cert : DyadicBall} {x y : Q}
    (h : checkDyadicMul a b cert = true) (hx : a.Contains x) (hy : b.Contains y) :
    cert.Contains (Q.mul x y) :=
  enclosedIn_sound h (DyadicBall.mul_sound hx hy)

theorem checkDyadicSqr_sound {a cert : DyadicBall} {x : Q}
    (h : checkDyadicSqr a cert = true) (hx : a.Contains x) :
    cert.Contains (Q.mul x x) :=
  enclosedIn_sound h (DyadicBall.sqr_sound hx)

def checkSylvester2x2 (x00 x01 x11 : DyadicBall) : Bool :=
  x00.strictlyPos && ((x00.mul x11).sub x01.sqr).strictlyPos

theorem checkSylvester2x2_sound {x00 x01 x11 : DyadicBall} {a00 a01 a11 : Q}
    (h : checkSylvester2x2 x00 x01 x11 = true)
    (h00 : x00.Contains a00) (h01 : x01.Contains a01) (h11 : x11.Contains a11) :
    Q.lt (Q.ofInt 0) a00 ∧ Q.lt (Q.ofInt 0) (Q.sub (Q.mul a00 a11) (Q.mul a01 a01)) := by
  unfold checkSylvester2x2 at h
  simp only [Bool.and_eq_true] at h
  have hp1 : Q.lt (Q.ofInt 0) a00 := DyadicBall.strictlyPos_sound h.1 h00
  have hdet : ((x00.mul x11).sub x01.sqr).Contains (Q.sub (Q.mul a00 a11) (Q.mul a01 a01)) :=
    DyadicBall.sub_sound (DyadicBall.mul_sound h00 h11) (DyadicBall.sqr_sound h01)
  have hp2 : Q.lt (Q.ofInt 0) (Q.sub (Q.mul a00 a11) (Q.mul a01 a01)) :=
    DyadicBall.strictlyPos_sound h.2 hdet
  exact ⟨hp1, hp2⟩

/-! ### Non-Vacuity Concrete Witness Theorems -/

theorem dyadicCert_witness_containsZero :
    (⟨1, 0, 1, -1⟩ : DyadicBall).containsZero = false ∧
    (⟨1, -1, 1, 0⟩ : DyadicBall).containsZero = true := by decide

theorem dyadicCert_witness_disjoint_hull :
    disjoint ⟨1, 0, 1, -2⟩ ⟨2, 0, 1, -2⟩ = true ∧
    (hull ⟨1, 0, 1, -2⟩ ⟨2, 0, 1, -2⟩).containsZero = false := by decide

theorem dyadicCert_witness_sylvester :
    checkSylvester2x2 ⟨4, 0, 1, -2⟩ ⟨1, 0, 1, -2⟩ ⟨3, 0, 1, -2⟩ = true := by decide

end Dyadic
end ZeroFloat.Verify