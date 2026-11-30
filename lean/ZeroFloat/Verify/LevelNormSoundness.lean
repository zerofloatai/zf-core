/-
  ZeroFloat.Verify.LevelNormSoundness
  Universe-level simplification, executable `levelLeq`, and universe-parameter
  substitution soundness (CIC universe polymorphism), extending `LevelSoundness`.
  Init-only Lean 4.37; zero `sorry`, zero `native_decide`.
-/
import ZeroFloat.Verify.LevelSoundness

set_option linter.unusedSimpArgs false

namespace ZeroFloat.Verify
namespace Level

theorem nmax_eq (a b : Nat) : Nat.max a b = Max.max a b := rfl

/-! ### Smart constructors and `simplify` -/

def mkMax (a b : Level) : Level :=
  if a = .zero then b
  else if b = .zero then a
  else if a = b then a
  else match a, b with
    | .succ u, .succ w => .succ (.max u w)
    | _, _ => .max a b

def mkImax (a b : Level) : Level :=
  if b = .zero then .zero
  else if a = .zero then b
  else if a = .succ .zero then b
  else if a = b then a
  else match a, b with
    | .succ u, .succ w => .succ (.max u w)
    | _, .succ w => .max a (.succ w)
    | _, _ => .imax a b

theorem eval_mkMax (a b : Level) (v : Nat → Nat) :
    (mkMax a b).eval v = Nat.max (a.eval v) (b.eval v) := by
  unfold mkMax
  by_cases h1 : a = .zero
  · subst h1; simp [eval, nmax_eq]
  · by_cases h2 : b = .zero
    · subst h2; simp [h1, eval, nmax_eq]
    · by_cases h3 : a = b
      · subst h3
        simp [h1, nmax_eq]
        try split
        all_goals simp_all [eval, nmax_eq]
      · simp only [h1, h2, h3, ite_false]
        split
        · simp [eval, nmax_eq] <;> omega
        · simp [eval]

theorem eval_mkImax (a b : Level) (v : Nat → Nat) :
    (mkImax a b).eval v = (Level.imax a b).eval v := by
  unfold mkImax
  by_cases h1 : b = .zero
  · subst h1; simp [eval]
  · by_cases h2 : a = .zero
    · subst h2; simp [h1, eval, nmax_eq]
    · by_cases h2' : a = .succ .zero
      · subst h2'
        simp only [h1, h2, ite_false, ite_true, eval, nmax_eq]
        split <;> simp_all <;> omega
      · by_cases h3 : a = b
        · subst h3
          simp [h1, h2, h2', eval, nmax_eq]
          try split
          all_goals simp_all [eval, nmax_eq]
        · simp only [h1, h2, h2', h3, ite_false]
          split
          · simp [eval, nmax_eq] <;> omega
          · simp [eval, nmax_eq]
          · simp [eval]

def simplify : Level → Level
  | .zero => .zero
  | .succ a => .succ (simplify a)
  | .max a b => mkMax (simplify a) (simplify b)
  | .imax a b => mkImax (simplify a) (simplify b)
  | .param p => .param p

theorem eval_simplify (l : Level) (v : Nat → Nat) : (simplify l).eval v = l.eval v := by
  induction l with
  | zero => rfl
  | succ a ih => simp [simplify, eval, ih]
  | max a b iha ihb => simp [simplify, eval_mkMax, eval, iha, ihb]
  | imax a b iha ihb =>
    rw [simplify, eval_mkImax]
    simp only [eval, iha, ihb]
  | param p => rfl

theorem simplify_levelEq (l : Level) : ∀ v, (simplify l).eval v = l.eval v := eval_simplify l

/-! Individual rewrite rules (semantic form). -/
theorem imax_zero_left_eval (u : Level) (v) : (Level.imax .zero u).eval v = u.eval v := by
  simp only [eval]; split <;> simp_all [nmax_eq]
theorem imax_succ_right_eval (u w : Level) (v) :
    (Level.imax u (.succ w)).eval v = (Level.max u (.succ w)).eval v := by simp [eval]
theorem max_zero_right_eval (u : Level) (v) : (Level.max u .zero).eval v = u.eval v := by
  simp [eval, nmax_eq]
theorem max_zero_left_eval (u : Level) (v) : (Level.max .zero u).eval v = u.eval v := by
  simp [eval, nmax_eq]
theorem max_self_eval (u : Level) (v) : (Level.max u u).eval v = u.eval v := by
  simp [eval, nmax_eq]
theorem imax_self_eval (u : Level) (v) : (Level.imax u u).eval v = u.eval v := by
  simp only [eval]; split <;> simp_all [nmax_eq]
theorem max_succ_succ_eval (u w : Level) (v) :
    (Level.max (.succ u) (.succ w)).eval v = (Level.succ (.max u w)).eval v := by
  simp [eval, nmax_eq] <;> omega
theorem imax_succ_succ_max_eval (u w : Level) (v) :
    (Level.imax (.succ u) (.succ w)).eval v = (Level.succ (.max u w)).eval v := by
  simp [eval, nmax_eq] <;> omega

/-! ### `levelLeq` -/

/-- Executable `u ≤ v` for all valuations: `v` is the upper bound of `max u v`,
    decided by the `imax`-case-splitting `levelEq`. -/
def levelLeq (a b : Level) : Bool :=
  if a = b then true else levelEq (.max a b) b

theorem levelLeq_sound {a b : Level} (h : levelLeq a b = true) :
    ∀ v : Nat → Nat, a.eval v ≤ b.eval v := by
  intro v
  unfold levelLeq at h
  split at h
  · rename_i hab; subst hab; exact Nat.le_refl _
  · have := levelEq_sound h v
    simp only [eval, nmax_eq] at this
    omega

theorem levelLeq_refl (a : Level) : levelLeq a a = true := by simp [levelLeq]

theorem levelEq_of_levelLeq_antisym {a b : Level} (h1 : levelLeq a b = true)
    (h2 : levelLeq b a = true) : ∀ v, a.eval v = b.eval v := by
  intro v
  exact Nat.le_antisymm (levelLeq_sound h1 v) (levelLeq_sound h2 v)

theorem levelLeq_succ_of_le {a b : Level} (h : levelLeq a b = true) :
    ∀ v, (Level.succ a).eval v ≤ (Level.succ b).eval v := by
  intro v; have := levelLeq_sound h v; simp only [eval]; omega

theorem le_succ_eval (a : Level) (v) : a.eval v ≤ (Level.succ a).eval v := by
  simp only [eval]; omega

theorem levelLeq_max_left (a b : Level) (v) : a.eval v ≤ (Level.max a b).eval v := by
  simp only [eval, nmax_eq]; omega

theorem levelLeq_max_right (a b : Level) (v) : b.eval v ≤ (Level.max a b).eval v := by
  simp only [eval, nmax_eq]; omega

theorem levelLeq_imax_le_max (a b : Level) (v) :
    (Level.imax a b).eval v ≤ (Level.max a b).eval v := by
  simp only [eval]; split <;> simp_all [nmax_eq]

theorem levelLeq_trans {a b c : Level} (h1 : levelLeq a b = true) (h2 : levelLeq b c = true) :
    ∀ v, a.eval v ≤ c.eval v := fun v =>
  Nat.le_trans (levelLeq_sound h1 v) (levelLeq_sound h2 v)

/-! ### Universe-parameter substitution -/

def levelSubst : Level → (Nat → Level) → Level
  | .zero, _ => .zero
  | .succ a, env => .succ (levelSubst a env)
  | .max a b, env => .max (levelSubst a env) (levelSubst b env)
  | .imax a b, env => .imax (levelSubst a env) (levelSubst b env)
  | .param p, env => env p

theorem eval_levelSubst (l : Level) (env : Nat → Level) (v : Nat → Nat) :
    (levelSubst l env).eval v = l.eval (fun i => (env i).eval v) := by
  induction l with
  | zero => rfl
  | succ a ih => simp [levelSubst, eval, ih]
  | max a b iha ihb => simp [levelSubst, eval, iha, ihb]
  | imax a b iha ihb => simp [levelSubst, eval, iha, ihb]
  | param p => rfl

theorem levelLeq_subst_sound {a b : Level} (h : levelLeq a b = true) (env : Nat → Level)
    (v : Nat → Nat) : (levelSubst a env).eval v ≤ (levelSubst b env).eval v := by
  rw [eval_levelSubst, eval_levelSubst]
  exact levelLeq_sound h _

theorem levelEq_subst_sound {a b : Level} (h : levelEq a b = true) (env : Nat → Level)
    (v : Nat → Nat) : (levelSubst a env).eval v = (levelSubst b env).eval v := by
  rw [eval_levelSubst, eval_levelSubst]
  exact levelEq_sound h _

/-! ### Non-vacuity witnesses -/

example : levelLeq (.param 0) (.param 0) = true := levelLeq_refl _
example : ∀ v, (Level.param 0).eval v ≤ (Level.succ (.param 0)).eval v := le_succ_eval _
example : ∀ v, (Level.imax (.param 0) (.param 1)).eval v ≤ (Level.max (.param 0) (.param 1)).eval v :=
  levelLeq_imax_le_max _ _
example : simplify (.imax (.param 0) .zero) = .zero := by decide
example : simplify (.max (.succ (.param 0)) (.succ (.param 1))) =
    .succ (.max (.param 0) (.param 1)) := by decide
example : simplify (.imax (.succ .zero) (.param 3)) = .param 3 := by decide
example : simplify (.max (.param 2) (.param 2)) = .param 2 := by decide
example : simplify (.imax (.param 0) (.succ (.param 1))) =
    .max (.param 0) (.succ (.param 1)) := by decide
example : levelSubst (.max (.param 0) (.succ (.param 1))) (fun i => if i = 0 then .zero else .succ .zero)
    = .max .zero (.succ (.succ .zero)) := by decide

end Level
end ZeroFloat.Verify
