/-
  ZeroFloat.Verify.InductivePositivitySoundness
  Mechanized soundness of mutual & nested strict positivity and subsingleton
  index-determined uniqueness for `zf-inductive` / `arena_kernel.rs`:
  - `PosExpr` AST (atoms, parameters, recursive group refs, arrows, container apps)
  - Executable `strictlyPositive` & `strictlyPositiveGroup` checkers
  - Monotone set-operator semantics + Knaster-Tarski `lfp` fixed-point existence
  - `strictlyPositive_monotone` & `strictlyPositiveGroup_lfp_exists`
  - Nested container composition soundness (`strictlyPositive_substParam`)
  - Negative occurrence counterexamples (`e_neg_not_monotone`, `no_fixed_point_neg`,
    `badCont_not_sound`, `badCont_app_rejected`)
  - Subsingleton index-determined uniqueness (`subsingleton_ctor_fields_unique`)
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

namespace ZeroFloat.Verify

namespace InductivePositivity

/-! ### Type-Expression AST and Executable Strict Positivity Checker -/

/-- Minimal type-expression AST for mutual and nested inductive positivity checking. -/
inductive PosExpr where
  | atom : Nat → PosExpr
  | param : Nat → PosExpr
  | recRef : Nat → PosExpr
  | arrow : PosExpr → PosExpr → PosExpr
  | app : Nat → List PosExpr → PosExpr
  deriving Repr, BEq

/-- Container signature: for each container ID, `true` marks strictly-positive positions. -/
abbrev PosSig := Nat → List Bool

mutual
  /-- Returns `true` iff `recRef` does not occur anywhere in `e`. -/
  def noRecRef : PosExpr → Bool
    | .atom _ => true
    | .param _ => true
    | .recRef _ => false
    | .arrow dom cod => noRecRef dom && noRecRef cod
    | .app _ args => noRecRefList args

  def noRecRefList : List PosExpr → Bool
    | [] => true
    | e :: es => noRecRef e && noRecRefList es
end

mutual
  /-- Executable strict positivity checker for mutual + nested `PosExpr`s. -/
  def strictlyPositive (sigs : PosSig) : PosExpr → Bool
    | .atom _ => true
    | .param _ => true
    | .recRef _ => true
    | .arrow dom cod => noRecRef dom && strictlyPositive sigs cod
    | .app c args =>
      let mask := sigs c
      (args.length == mask.length) && strictlyPositiveArgs sigs mask args

  def strictlyPositiveArgs (sigs : PosSig) : List Bool → List PosExpr → Bool
    | [], [] => true
    | true :: bs, a :: as => strictlyPositive sigs a && strictlyPositiveArgs sigs bs as
    | false :: bs, a :: as => noRecRef a && strictlyPositiveArgs sigs bs as
    | _, _ => false
end

/-- Executable strict positivity check for a mutual inductive group
    (list of types, each a list of constructors, each a list of field types). -/
def strictlyPositiveGroup (sigs : PosSig) (decl : List (List (List PosExpr))) : Bool :=
  decl.all (fun ctors => ctors.all (fun fields => fields.all (strictlyPositive sigs)))

/-! ### Monotone Set-Operator Semantics & Knaster-Tarski Fixed Point -/

/-- Semantic environment interpreting atoms, parameters, and containers. -/
structure PosEnv where
  atomSem : Nat → Prop
  paramSem : Nat → Prop
  contSem : Nat → List Prop → Prop

/-- Pointwise implication on recursive group interpretations `Nat → Prop`. -/
def Le (R₁ R₂ : Nat → Prop) : Prop :=
  ∀ i, R₁ i → R₂ i

/-- Monotonicity of a predicate transformer `(Nat → Prop) → (Nat → Prop)`. -/
def MonotoneOp (F : (Nat → Prop) → (Nat → Prop)) : Prop :=
  ∀ R₁ R₂, Le R₁ R₂ → Le (F R₁) (F R₂)

/-- Argument-wise relation matching a container's positivity mask:
    monotone (`→`) on `true` positions, invariant (`↔`) on `false` positions. -/
def RelArgs : List Bool → List Prop → List Prop → Prop
  | [], [], [] => True
  | true :: bs, x :: xs, y :: ys => (x → y) ∧ RelArgs bs xs ys
  | false :: bs, x :: xs, y :: ys => (x ↔ y) ∧ RelArgs bs xs ys
  | _, _, _ => False

/-- A container semantics is sound w.r.t. `sigs` when it respects `RelArgs`. -/
def ContSound (sigs : PosSig) (contSem : Nat → List Prop → Prop) : Prop :=
  ∀ c xs ys, RelArgs (sigs c) xs ys → contSem c xs → contSem c ys

mutual
  /-- Evaluate a `PosExpr` under recursive group interpretation `R : Nat → Prop`. -/
  def eval (env : PosEnv) : PosExpr → (Nat → Prop) → Prop
    | .atom k, _ => env.atomSem k
    | .param k, _ => env.paramSem k
    | .recRef i, R => R i
    | .arrow dom cod, R => eval env dom R → eval env cod R
    | .app c args, R => env.contSem c (evalList env args R)

  def evalList (env : PosEnv) : List PosExpr → (Nat → Prop) → List Prop
    | [], _ => []
    | a :: as, R => eval env a R :: evalList env as R
end

private theorem evalList_length (env : PosEnv) (args : List PosExpr) (R : Nat → Prop) :
    (evalList env args R).length = args.length := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [evalList, ih]

mutual
  theorem eval_noRecRef (env : PosEnv) :
      ∀ (e : PosExpr), noRecRef e = true → ∀ R₁ R₂, eval env e R₁ ↔ eval env e R₂
    | .atom _, _, _, _ => Iff.rfl
    | .param _, _, _, _ => Iff.rfl
    | .recRef _, h, _, _ => by cases h
    | .arrow dom cod, h, R₁, R₂ => by
      simp only [noRecRef, Bool.and_eq_true] at h
      have ih1 := eval_noRecRef env dom h.1 R₁ R₂
      have ih2 := eval_noRecRef env cod h.2 R₁ R₂
      simp only [eval]
      exact ⟨fun f x => ih2.mp (f (ih1.mpr x)), fun f x => ih2.mpr (f (ih1.mp x))⟩
    | .app c args, h, R₁, R₂ => by
      simp only [noRecRef] at h
      have heq := evalList_noRecRef env args h R₁ R₂
      simp only [eval, heq]

  theorem evalList_noRecRef (env : PosEnv) :
      ∀ (es : List PosExpr), noRecRefList es = true → ∀ R₁ R₂,
        evalList env es R₁ = evalList env es R₂
    | [], _, _, _ => rfl
    | a :: as, h, R₁, R₂ => by
      simp only [noRecRefList, Bool.and_eq_true] at h
      have ha := propext (eval_noRecRef env a h.1 R₁ R₂)
      have has := evalList_noRecRef env as h.2 R₁ R₂
      simp only [evalList, ha, has]
end

mutual
  /-- **Strict Positivity Monotonicity Theorem**:
      every `strictlyPositive` `PosExpr` denotes a monotone operator. -/
  theorem strictlyPositive_monotone {sigs : PosSig} {env : PosEnv}
      (hcont : ContSound sigs env.contSem) :
      ∀ (e : PosExpr), strictlyPositive sigs e = true →
        ∀ R₁ R₂, Le R₁ R₂ → eval env e R₁ → eval env e R₂
    | .atom _, _, _, _, _, hx => hx
    | .param _, _, _, _, _, hx => hx
    | .recRef i, _, R₁, R₂, hle, hx => hle i hx
    | .arrow dom cod, h, R₁, R₂, hle, hf => by
      simp only [strictlyPositive, Bool.and_eq_true] at h
      have hdom := eval_noRecRef env dom h.1 R₁ R₂
      have hcod := strictlyPositive_monotone hcont cod h.2 R₁ R₂ hle
      intro x
      exact hcod (hf (hdom.mpr x))
    | .app c args, h, R₁, R₂, hle, hx => by
      simp only [strictlyPositive, Bool.and_eq_true, beq_iff_eq] at h
      have hrel := strictlyPositiveArgs_relArgs hcont (sigs c) args h.2 R₁ R₂ hle
      exact hcont c _ _ hrel hx

  theorem strictlyPositiveArgs_relArgs {sigs : PosSig} {env : PosEnv}
      (hcont : ContSound sigs env.contSem) :
      ∀ (bs : List Bool) (as : List PosExpr),
        strictlyPositiveArgs sigs bs as = true →
        ∀ R₁ R₂, Le R₁ R₂ → RelArgs bs (evalList env as R₁) (evalList env as R₂)
    | [], [], _, _, _, _ => trivial
    | true :: bs, a :: as, h, R₁, R₂, hle => by
      simp only [strictlyPositiveArgs, Bool.and_eq_true] at h
      exact ⟨strictlyPositive_monotone hcont a h.1 R₁ R₂ hle,
        strictlyPositiveArgs_relArgs hcont bs as h.2 R₁ R₂ hle⟩
    | false :: bs, a :: as, h, R₁, R₂, hle => by
      simp only [strictlyPositiveArgs, Bool.and_eq_true] at h
      exact ⟨eval_noRecRef env a h.1 R₁ R₂,
        strictlyPositiveArgs_relArgs hcont bs as h.2 R₁ R₂ hle⟩
    | [], _ :: _, h, _, _, _ => by simp [strictlyPositiveArgs] at h
    | _ :: _, [], h, _, _, _ => by simp [strictlyPositiveArgs] at h
end

private theorem getD_mem_or_eq_nil {α : Type u} :
    ∀ (l : List (List α)) (i : Nat), l.getD i [] ∈ l ∨ l.getD i [] = []
  | [], _ => Or.inr rfl
  | _ :: _, 0 => Or.inl (List.Mem.head _)
  | _ :: xs, i + 1 =>
    match getD_mem_or_eq_nil xs i with
    | Or.inl h => Or.inl (List.Mem.tail _ h)
    | Or.inr h => Or.inr h

/-- Semantics of a mutual inductive declaration as a predicate transformer. -/
def evalGroup (env : PosEnv) (decl : List (List (List PosExpr)))
    (R : Nat → Prop) (i : Nat) : Prop :=
  ∃ fields ∈ decl.getD i [], ∀ f ∈ fields, eval env f R

theorem strictlyPositiveGroup_monotone {sigs : PosSig} {env : PosEnv}
    (hcont : ContSound sigs env.contSem) {decl : List (List (List PosExpr))}
    (hsp : strictlyPositiveGroup sigs decl = true) :
    MonotoneOp (evalGroup env decl) := by
  intro R₁ R₂ hle i ⟨fields, hmem, hfields⟩
  refine ⟨fields, hmem, fun f hf => ?_⟩
  have hsp_f : strictlyPositive sigs f = true := by
    unfold strictlyPositiveGroup at hsp
    rw [List.all_eq_true] at hsp
    cases getD_mem_or_eq_nil decl i with
    | inl hin =>
      have h1 := hsp _ hin
      rw [List.all_eq_true] at h1
      have h2 := h1 fields hmem
      rw [List.all_eq_true] at h2
      exact h2 f hf
    | inr hempty =>
      rw [hempty] at hmem
      cases hmem
  exact strictlyPositive_monotone hcont f hsp_f R₁ R₂ hle (hfields f hf)

/-- Knaster-Tarski least fixed point of a predicate transformer `F`. -/
def lfp (F : (Nat → Prop) → (Nat → Prop)) : Nat → Prop :=
  fun i => ∀ R, Le (F R) R → R i

theorem lfp_le {F : (Nat → Prop) → (Nat → Prop)} {R : Nat → Prop} (h : Le (F R) R) :
    Le (lfp F) R :=
  fun _ hx => hx R h

theorem le_F_lfp {F : (Nat → Prop) → (Nat → Prop)} (hmono : MonotoneOp F) :
    Le (F (lfp F)) (lfp F) := by
  intro i hF R hR
  exact hR i (hmono (lfp F) R (lfp_le hR) i hF)

theorem lfp_fixed {F : (Nat → Prop) → (Nat → Prop)} (hmono : MonotoneOp F) :
    ∀ i, F (lfp F) i ↔ lfp F i := by
  intro i
  constructor
  · exact le_F_lfp hmono i
  · intro hlfp
    exact hlfp (F (lfp F)) (hmono (F (lfp F)) (lfp F) (le_F_lfp hmono))

theorem strictlyPositiveGroup_lfp_exists {sigs : PosSig} {env : PosEnv}
    (hcont : ContSound sigs env.contSem) {decl : List (List (List PosExpr))}
    (hsp : strictlyPositiveGroup sigs decl = true) :
    ∀ i, evalGroup env decl (lfp (evalGroup env decl)) i ↔ lfp (evalGroup env decl) i :=
  lfp_fixed (strictlyPositiveGroup_monotone hcont hsp)

/-! ### Nested Container Composition Soundness -/

mutual
  /-- Substitute `sub` for parameter `param k` in a `PosExpr`. -/
  def substParam (k : Nat) (sub : PosExpr) : PosExpr → PosExpr
    | .atom a => .atom a
    | .param j => if j == k then sub else .param j
    | .recRef i => .recRef i
    | .arrow dom cod => .arrow (substParam k sub dom) (substParam k sub cod)
    | .app c args => .app c (substParamList k sub args)

  def substParamList (k : Nat) (sub : PosExpr) : List PosExpr → List PosExpr
    | [] => []
    | a :: as => substParam k sub a :: substParamList k sub as
end

private theorem substParamList_length (k : Nat) (sub : PosExpr) (args : List PosExpr) :
    (substParamList k sub args).length = args.length := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [substParamList, ih]

mutual
  /-- Returns `true` iff `param k` does not occur anywhere in `e`. -/
  def noParam (k : Nat) : PosExpr → Bool
    | .atom _ => true
    | .param j => j != k
    | .recRef _ => true
    | .arrow dom cod => noParam k dom && noParam k cod
    | .app _ args => noParamList k args

  def noParamList (k : Nat) : List PosExpr → Bool
    | [] => true
    | a :: as => noParam k a && noParamList k as
end

mutual
  /-- Returns `true` iff `param k` occurs only in strictly-positive positions of `e`. -/
  def paramPositive (k : Nat) (sigs : PosSig) : PosExpr → Bool
    | .atom _ => true
    | .param _ => true
    | .recRef _ => true
    | .arrow dom cod => noParam k dom && paramPositive k sigs cod
    | .app c args => paramPositiveArgs k sigs (sigs c) args

  def paramPositiveArgs (k : Nat) (sigs : PosSig) : List Bool → List PosExpr → Bool
    | [], [] => true
    | true :: bs, a :: as => paramPositive k sigs a && paramPositiveArgs k sigs bs as
    | false :: bs, a :: as => noParam k a && paramPositiveArgs k sigs bs as
    | _, _ => false
end

mutual
  theorem noRecRef_substParam (k : Nat) (sub : PosExpr) (hsub : noRecRef sub = true) :
      ∀ (e : PosExpr), noRecRef e = true → noRecRef (substParam k sub e) = true
    | .atom _, _ => rfl
    | .param j, _ => by
      dsimp only [substParam]
      split
      · exact hsub
      · rfl
    | .recRef _, h => by cases h
    | .arrow dom cod, h => by
      simp only [noRecRef, Bool.and_eq_true] at h
      simp only [substParam, noRecRef, Bool.and_eq_true]
      exact ⟨noRecRef_substParam k sub hsub dom h.1, noRecRef_substParam k sub hsub cod h.2⟩
    | .app c args, h => by
      simp only [noRecRef] at h
      simp only [substParam, noRecRef]
      exact noRecRefList_substParam k sub hsub args h

  theorem noRecRefList_substParam (k : Nat) (sub : PosExpr) (hsub : noRecRef sub = true) :
      ∀ (es : List PosExpr), noRecRefList es = true →
        noRecRefList (substParamList k sub es) = true
    | [], _ => rfl
    | a :: as, h => by
      simp only [noRecRefList, Bool.and_eq_true] at h
      simp only [substParamList, noRecRefList, Bool.and_eq_true]
      exact ⟨noRecRef_substParam k sub hsub a h.1, noRecRefList_substParam k sub hsub as h.2⟩
end

mutual
  theorem noRecRef_substParam_of_noParam (k : Nat) (sub : PosExpr) :
      ∀ (e : PosExpr), noRecRef e = true → noParam k e = true →
        noRecRef (substParam k sub e) = true
    | .atom _, _, _ => rfl
    | .param j, _, hp => by
      simp only [noParam, bne_iff_ne, ne_eq] at hp
      have hbeq : (j == k) = false := beq_false_of_ne hp
      simp [substParam, hbeq, noRecRef]
    | .recRef _, hr, _ => by cases hr
    | .arrow dom cod, hr, hp => by
      simp only [noRecRef, noParam, Bool.and_eq_true] at hr hp
      simp only [substParam, noRecRef, Bool.and_eq_true]
      exact ⟨noRecRef_substParam_of_noParam k sub dom hr.1 hp.1,
        noRecRef_substParam_of_noParam k sub cod hr.2 hp.2⟩
    | .app c args, hr, hp => by
      simp only [noRecRef, noParam] at hr hp
      simp only [substParam, noRecRef]
      exact noRecRefList_substParam_of_noParam k sub args hr hp

  theorem noRecRefList_substParam_of_noParam (k : Nat) (sub : PosExpr) :
      ∀ (es : List PosExpr), noRecRefList es = true → noParamList k es = true →
        noRecRefList (substParamList k sub es) = true
    | [], _, _ => rfl
    | a :: as, hr, hp => by
      simp only [noRecRefList, noParamList, Bool.and_eq_true] at hr hp
      simp only [substParamList, noRecRefList, Bool.and_eq_true]
      exact ⟨noRecRef_substParam_of_noParam k sub a hr.1 hp.1,
        noRecRefList_substParam_of_noParam k sub as hr.2 hp.2⟩
end

mutual
  /-- **Nested Container Composition Soundness**: substituting a `strictlyPositive`
      expression into a strictly-positive parameter position preserves `strictlyPositive`. -/
  theorem strictlyPositive_substParam (k : Nat) (sigs : PosSig) (sub : PosExpr)
      (hsub : strictlyPositive sigs sub = true) :
      ∀ (e : PosExpr), strictlyPositive sigs e = true → paramPositive k sigs e = true →
        strictlyPositive sigs (substParam k sub e) = true
    | .atom _, _, _ => rfl
    | .param j, _, _ => by
      dsimp only [substParam]
      split
      · exact hsub
      · rfl
    | .recRef _, _, _ => rfl
    | .arrow dom cod, hsp, hpp => by
      simp only [strictlyPositive, paramPositive, Bool.and_eq_true] at hsp hpp
      simp only [substParam, strictlyPositive, Bool.and_eq_true]
      exact ⟨noRecRef_substParam_of_noParam k sub dom hsp.1 hpp.1,
        strictlyPositive_substParam k sigs sub hsub cod hsp.2 hpp.2⟩
    | .app c args, hsp, hpp => by
      simp only [strictlyPositive, Bool.and_eq_true, beq_iff_eq] at hsp
      simp only [paramPositive] at hpp
      simp only [substParam, strictlyPositive, Bool.and_eq_true, beq_iff_eq,
        substParamList_length]
      exact ⟨hsp.1, strictlyPositiveArgs_substParam k sigs sub hsub (sigs c) args hsp.2 hpp⟩

  theorem strictlyPositiveArgs_substParam (k : Nat) (sigs : PosSig) (sub : PosExpr)
      (hsub : strictlyPositive sigs sub = true) :
      ∀ (bs : List Bool) (as : List PosExpr),
        strictlyPositiveArgs sigs bs as = true → paramPositiveArgs k sigs bs as = true →
        strictlyPositiveArgs sigs bs (substParamList k sub as) = true
    | [], [], _, _ => rfl
    | true :: bs, a :: as, hsp, hpp => by
      simp only [strictlyPositiveArgs, paramPositiveArgs, Bool.and_eq_true] at hsp hpp
      simp only [substParamList, strictlyPositiveArgs, Bool.and_eq_true]
      exact ⟨strictlyPositive_substParam k sigs sub hsub a hsp.1 hpp.1,
        strictlyPositiveArgs_substParam k sigs sub hsub bs as hsp.2 hpp.2⟩
    | false :: bs, a :: as, hsp, hpp => by
      simp only [strictlyPositiveArgs, paramPositiveArgs, Bool.and_eq_true] at hsp hpp
      simp only [substParamList, strictlyPositiveArgs, Bool.and_eq_true]
      exact ⟨noRecRef_substParam_of_noParam k sub a hsp.1 hpp.1,
        strictlyPositiveArgs_substParam k sigs sub hsub bs as hsp.2 hpp.2⟩
    | [], _ :: _, hsp, _ => by simp [strictlyPositiveArgs] at hsp
    | _ :: _, [], hsp, _ => by simp [strictlyPositiveArgs] at hsp
end

theorem substParam_monotone {sigs : PosSig} {env : PosEnv}
    (hcont : ContSound sigs env.contSem) (k : Nat) (body sub : PosExpr)
    (hbody : strictlyPositive sigs body = true)
    (hpp : paramPositive k sigs body = true)
    (hsub : strictlyPositive sigs sub = true) :
    ∀ R₁ R₂, Le R₁ R₂ → eval env (substParam k sub body) R₁ → eval env (substParam k sub body) R₂ :=
  strictlyPositive_monotone hcont (substParam k sub body)
    (strictlyPositive_substParam k sigs sub hsub body hbody hpp)

/-! ### Negative Occurrence Counterexamples (Soundness Witnesses) -/

/-- Canonical negative occurrence `X → False`. -/
def e_neg : PosExpr := .arrow (.recRef 0) (.atom 0)

theorem strictlyPositive_e_neg_false (sigs : PosSig) :
    strictlyPositive sigs e_neg = false := by
  rfl

theorem e_neg_not_monotone :
    let env : PosEnv := ⟨fun _ => False, fun _ => False, fun _ _ => False⟩
    ¬ (∀ R₁ R₂, Le R₁ R₂ → eval env e_neg R₁ → eval env e_neg R₂) := by
  intro env hmono
  have hle : Le (fun _ => False) (fun _ => True) := fun _ h => False.elim h
  have h1 : eval env e_neg (fun _ => False) := fun h => False.elim h
  have h2 : eval env e_neg (fun _ => True) := hmono (fun _ => False) (fun _ => True) hle h1
  exact h2 trivial

theorem no_fixed_point_neg : ¬ ∃ X : Prop, (X ↔ (X → False)) := by
  rintro ⟨X, hiff⟩
  have hnx : X → False := fun hx => (hiff.mp hx) hx
  exact hnx (hiff.mpr hnx)

theorem badCont_not_sound :
    let sigs : PosSig := fun _ => [true]
    let contSem : Nat → List Prop → Prop := fun _ xs =>
      match xs with
      | [x] => x → False
      | _ => False
    ¬ ContSound sigs contSem := by
  intro sigs contSem hsound
  have hrel : RelArgs (sigs 0) [False] [True] := ⟨fun h => False.elim h, trivial⟩
  have h1 : contSem 0 [False] := fun h => False.elim h
  have h2 : contSem 0 [True] := hsound 0 [False] [True] hrel h1
  exact h2 trivial

theorem badCont_app_rejected :
    let sigs : PosSig := fun _ => [false]
    strictlyPositive sigs (.app 0 [.recRef 0]) = false := by
  rfl

/-! ### Subsingleton Index-Determined Uniqueness -/

/-- Model of a 1-constructor `Prop` inductive family whose non-`Prop` fields `Data`
    are uniquely determined by the return index `Idx`. -/
structure SingleCtorPropFamily (Idx : Type u) (Data : Type v) where
  propField : Data → Prop
  retIdx : Data → Idx
  idx_inj : ∀ d₁ d₂, retIdx d₁ = retIdx d₂ → d₁ = d₂

/-- A constructor witness at index `i : Idx`. -/
structure CtorWitness {Idx : Type u} {Data : Type v}
    (F : SingleCtorPropFamily Idx Data) (i : Idx) where
  data : Data
  pf : F.propField data
  idx_eq : F.retIdx data = i

/-- **Subsingleton Index-Determined Uniqueness**: any two constructor witnesses
    at the same index have equal non-`Prop` fields and are equal as witnesses. -/
theorem subsingleton_ctor_fields_unique {Idx : Type u} {Data : Type v}
    (F : SingleCtorPropFamily Idx Data) (i : Idx)
    (w₁ w₂ : CtorWitness F i) :
    w₁.data = w₂.data ∧ w₁ = w₂ := by
  have hd : w₁.data = w₂.data := F.idx_inj w₁.data w₂.data (w₁.idx_eq.trans w₂.idx_eq.symm)
  cases w₁ with
  | mk d₁ pf₁ eq₁ =>
    cases w₂ with
    | mk d₂ pf₂ eq₂ =>
      dsimp only at hd
      subst hd
      exact ⟨rfl, rfl⟩

/-- Concrete instantiation for `Acc r` (whose single constructor `Acc.intro` fixes `x`
    by its return index). -/
def accFamily {α : Type u} (r : α → α → Prop) : SingleCtorPropFamily α α where
  propField := fun x => ∀ y, r y x → Acc r y
  retIdx := fun x => x
  idx_inj := fun _ _ h => h

/-- Concrete instantiation for `Eq a` (whose single constructor `Eq.refl` has no
    extra data beyond `PUnit`). -/
def eqFamily {α : Type u} (a : α) : SingleCtorPropFamily α PUnit where
  propField := fun _ => True
  retIdx := fun _ => a
  idx_inj := fun _ _ _ => rfl

theorem acc_ctor_unique {α : Type u} (r : α → α → Prop) (x : α)
    (w₁ w₂ : CtorWitness (accFamily r) x) : w₁ = w₂ :=
  (subsingleton_ctor_fields_unique (accFamily r) x w₁ w₂).2

theorem eq_ctor_unique {α : Type u} (a x : α)
    (w₁ w₂ : CtorWitness (eqFamily a) x) : w₁ = w₂ :=
  (subsingleton_ctor_fields_unique (eqFamily a) x w₁ w₂).2

end InductivePositivity

end ZeroFloat.Verify
