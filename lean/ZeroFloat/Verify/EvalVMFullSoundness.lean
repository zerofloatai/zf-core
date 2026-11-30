/-
  ZeroFloat.Verify.EvalVMFullSoundness
  Full compiler and end-to-end bytecode soundness for `SBIR_EXACT_VM_V1`
  (`ZeroFloat.EvalVM.Spec`), covering ALL 31 `VmOp` opcodes:
  - `IntExpr`: `loadInt`, `intAdd`, `intSub`, `intMul`
  - `BvExpr`: `loadBits`, `bvAnd`, `bvOr`, `bvXor`, `bvNot`, `bvShl`, `bvShr`,
              `bvAdd`, `bvMul`, `bvClmul`
  - `DyExpr`: `loadDyadic`, `dyAdd`, `dySub`, `dyMul`, `dySqr`, `dyNeg` (bidirectional)
  - `BoolExpr`: `intEq`, `intLt`, `intLe`, `bvEq`, `dyLt`, `dyLe`, `dyStrictPos`,
                `dyContainsZero`, `boolNot`, `boolAnd`, `boolOr`
  - `CertGoal.compile` & `CertGoal.evalVM_compile_sound`: proves that executing
    compiled bytecode in `evalVM` and obtaining `some (.bool true)` implies
    `g.Holds sem` under `VmEnvOk env sem`.
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

import ZeroFloat.EvalVM.Soundness

namespace ZeroFloat.Verify.EvalVMFull

open ZeroFloat (Q BitString DyadicBall)
open ZeroFloat.EvalVM

/-! ### General `evalLoop` Splitting & Register Preservation Lemmas -/

private theorem array_push_getElem?_lt {α : Type _} (arr : Array α) (x : α) (i : Nat)
    (hi : i < arr.size) : (arr.push x)[i]? = arr[i]? := by
  have hi2 : i < (arr.push x).size := by simp; omega
  rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi2, Array.getElem_push_lt hi]

private theorem array_push_getElem?_eq {α : Type _} (arr : Array α) (x : α) :
    (arr.push x)[arr.size]? = some x := by
  have hi : arr.size < (arr.push x).size := by simp
  rw [Array.getElem?_eq_getElem hi, Array.getElem_push_eq]

/-- Backward split lemma for `evalLoop`: if `p1 ++ p2` succeeds with fuel `fuel`,
    then `p1` succeeds in `p1.length ≤ fuel` steps and `p2` succeeds with the
    remaining fuel `fuel - p1.length`. -/
theorem evalLoop_append_split (env : VmEnv) :
    ∀ (p1 p2 : List VmOp) (fuel : Nat) (regs out : Array VmVal),
      evalLoop env (p1 ++ p2) fuel regs = some out →
      ∃ regs1, p1.length ≤ fuel ∧
        evalLoop env p1 p1.length regs = some regs1 ∧
        evalLoop env p2 (fuel - p1.length) regs1 = some out
  | [], p2, fuel, regs, out, h => by
    simp only [List.nil_append, List.length_nil, Nat.sub_zero] at h ⊢
    exact ⟨regs, Nat.zero_le fuel, rfl, h⟩
  | op :: rest, p2, 0, regs, _, h => by
    simp [evalLoop] at h
  | op :: rest, p2, fuel' + 1, regs, out, h => by
    simp only [List.cons_append, evalLoop] at h
    cases hstep : stepOp env regs op with
    | none => rw [hstep] at h; cases h
    | some v =>
      rw [hstep] at h
      obtain ⟨regs1, hle, h1, h2⟩ := evalLoop_append_split env rest p2 fuel' (regs.push v) out h
      refine ⟨regs1, by simp; omega, ?_, ?_⟩
      · simp only [List.length_cons, evalLoop, hstep]
        exact h1
      · simp only [List.length_cons, Nat.succ_sub_succ_eq_sub]
        exact h2

/-- Executing `evalLoop` on a non-empty program increases `regs.size` by `prog.length`
    and preserves all prior registers. -/
theorem evalLoop_size_and_pres (env : VmEnv) :
    ∀ (prog : List VmOp) (fuel : Nat) (regs out : Array VmVal),
      evalLoop env prog fuel regs = some out →
      out.size = regs.size + prog.length ∧ (∀ i, i < regs.size → out[i]? = regs[i]?)
  | [], _, regs, out, h => by
    simp only [evalLoop] at h
    cases h
    exact ⟨by simp, fun _ _ => rfl⟩
  | _ :: _, 0, _, _, h => by
    simp [evalLoop] at h
  | op :: rest, fuel' + 1, regs, out, h => by
    simp only [evalLoop] at h
    cases hstep : stepOp env regs op with
    | none => rw [hstep] at h; cases h
    | some v =>
      rw [hstep] at h
      obtain ⟨hsz, hpres⟩ := evalLoop_size_and_pres env rest fuel' (regs.push v) out h
      refine ⟨by simp at hsz ⊢; omega, ?_⟩
      intro i hi
      have hi' : i < (regs.push v).size := by simp; omega
      rw [hpres i hi', array_push_getElem?_lt regs v i hi]

/-! ### `DyadicBall.containsZero = false` Soundness -/

theorem not_containsZero_sound {a : DyadicBall} {x : Q}
    (hnc : a.containsZero = false) (hx : a.Contains x) : x.num ≠ 0 := by
  unfold DyadicBall.containsZero at hnc
  dsimp only at hnc
  have hnot : ¬ (a.endpoints.1 ≤ 0 ∧ 0 ≤ a.endpoints.2.1) := by
    intro h
    have ht : decide (a.endpoints.1 ≤ 0 ∧ 0 ≤ a.endpoints.2.1) = true := decide_eq_true h
    rw [ht] at hnc
    cases hnc
  have hcase : 0 < a.endpoints.1 ∨ a.endpoints.2.1 < 0 := by omega
  have hden := Q.den_pos_int x
  have h0_eq : Q.eqv (Q.ofInt 0) (Q.ofDyadic 0 a.endpoints.2.2) := by
    unfold Q.eqv Q.ofInt Q.ofDyadic
    split <;> simp
  rcases hcase with hpos | hneg
  · have hlt0 : Q.lt (Q.ofDyadic 0 a.endpoints.2.2) a.lowerQ := by
      unfold DyadicBall.lowerQ
      exact Q.ofDyadic_lt_of_lt hpos
    have hlt1 : Q.lt (Q.ofInt 0) a.lowerQ :=
      Q.lt_of_le_of_lt (Q.le_of_eqv h0_eq) hlt0
    have hlt2 : Q.lt (Q.ofInt 0) x := Q.lt_of_lt_of_le hlt1 hx.1
    unfold Q.lt Q.ofInt at hlt2
    dsimp only at hlt2
    omega
  · have hlt0 : Q.lt a.upperQ (Q.ofDyadic 0 a.endpoints.2.2) := by
      unfold DyadicBall.upperQ
      exact Q.ofDyadic_lt_of_lt hneg
    have hlt1 : Q.lt x (Q.ofDyadic 0 a.endpoints.2.2) := Q.lt_of_le_of_lt hx.2 hlt0
    have hlt2 : Q.lt x (Q.ofInt 0) := Q.lt_of_eqv_right hlt1 (Q.eqv_symm h0_eq)
    unfold Q.lt Q.ofInt at hlt2
    dsimp only at hlt2
    omega

/-! ### Exact Integer Expressions (`IntExpr`) -/

inductive IntExpr where
  | const (idx : Nat)
  | add (a b : IntExpr)
  | sub (a b : IntExpr)
  | mul (a b : IntExpr)
  deriving Repr

def IntExpr.eval (env : VmEnv) : IntExpr → Option Int
  | .const i => env.ints[i]?
  | .add a b => do
    let va ← a.eval env
    let vb ← b.eval env
    pure (va + vb)
  | .sub a b => do
    let va ← a.eval env
    let vb ← b.eval env
    pure (va - vb)
  | .mul a b => do
    let va ← a.eval env
    let vb ← b.eval env
    pure (va * vb)

def IntExpr.compile (base : Nat) : IntExpr → List VmOp × Nat
  | .const i => ([.loadInt i], base)
  | .add a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.intAdd rA rB], rB + 1)
  | .sub a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.intSub rA rB], rB + 1)
  | .mul a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.intMul rA rB], rB + 1)

theorem IntExpr.compile_len (e : IntExpr) :
    ∀ base, (e.compile base).2 + 1 = base + (e.compile base).1.length := by
  induction e with
  | const _ => intro base; simp [IntExpr.compile]
  | add a b iha ihb =>
    intro base; simp only [IntExpr.compile, List.length_append, List.length_singleton]
    have ha := iha base; have hb := ihb ((a.compile base).2 + 1); omega
  | sub a b iha ihb =>
    intro base; simp only [IntExpr.compile, List.length_append, List.length_singleton]
    have ha := iha base; have hb := ihb ((a.compile base).2 + 1); omega
  | mul a b iha ihb =>
    intro base; simp only [IntExpr.compile, List.length_append, List.length_singleton]
    have ha := iha base; have hb := ihb ((a.compile base).2 + 1); omega

private theorem IntExpr.compile_aux (env : VmEnv) :
    ∀ (e : IntExpr) (regs : Array VmVal) (v : Int),
      e.eval env = some v →
      ∃ regs',
        evalLoop env (e.compile regs.size).1 (e.compile regs.size).1.length regs = some regs' ∧
        regs'.size = (e.compile regs.size).2 + 1 ∧
        regs'[(e.compile regs.size).2]? = some (.int v) ∧
        (∀ i, i < regs.size → regs'[i]? = regs[i]?) := by
  intro e
  induction e with
  | const idx =>
    intro regs v hv
    simp only [IntExpr.eval] at hv
    simp only [IntExpr.compile, List.length_singleton, evalLoop, stepOp, Option.map, hv]
    exact ⟨regs.push (.int v), rfl, by simp, array_push_getElem?_eq _ _,
      fun i hi => array_push_getElem?_lt _ _ i hi⟩
  | add a b iha ihb =>
    intro regs v hv
    simp only [IntExpr.eval, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs va ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := ihb regs1 vb hb
        simp only [IntExpr.compile]
        rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.intAdd (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by
          rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.int (va + vb)), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := IntExpr.compile_len a regs.size
          have hlb := IntExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]
  | sub a b iha ihb =>
    intro regs v hv
    simp only [IntExpr.eval, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs va ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := ihb regs1 vb hb
        simp only [IntExpr.compile]
        rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.intSub (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by
          rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.int (va - vb)), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := IntExpr.compile_len a regs.size
          have hlb := IntExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]
  | mul a b iha ihb =>
    intro regs v hv
    simp only [IntExpr.eval, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs va ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := ihb regs1 vb hb
        simp only [IntExpr.compile]
        rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.intMul (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by
          rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.int (va * vb)), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := IntExpr.compile_len a regs.size
          have hlb := IntExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]

theorem IntExpr.compile_evalVM (env : VmEnv) (e : IntExpr) (v : Int) (fuel : Nat)
    (hv : e.eval env = some v) (hfuel : (e.compile 0).1.length ≤ fuel) :
    evalVM env (e.compile 0).1 fuel = some (.int v) := by
  obtain ⟨regs', hloop, hsize, hget, _⟩ := IntExpr.compile_aux env e #[] v hv
  have hloop' := evalLoop_mono_fuel env (e.compile 0).1 (e.compile 0).1.length fuel #[] regs' hfuel hloop
  unfold evalVM
  rw [hloop']
  dsimp only
  have hback : regs'.back? = regs'[regs'.size - 1]? := by simp [Array.back?]
  rw [hback, hsize, Nat.add_sub_cancel]
  exact hget

private theorem IntExpr.compile_inv (env : VmEnv) :
    ∀ (e : IntExpr) (fuel : Nat) (regs out : Array VmVal),
      evalLoop env (e.compile regs.size).1 fuel regs = some out →
      ∃ v, e.eval env = some v ∧ out[(e.compile regs.size).2]? = some (.int v) := by
  intro e
  induction e with
  | const idx =>
    intro fuel regs out h
    cases fuel with
    | zero => simp [IntExpr.compile, evalLoop] at h
    | succ fuel' =>
      simp only [IntExpr.compile, evalLoop, stepOp, Option.map] at h ⊢
      cases hi : env.ints[idx]? with
      | none => rw [hi] at h; cases h
      | some v =>
        rw [hi] at h; simp only at h; cases h
        exact ⟨v, hi, array_push_getElem?_eq regs (.int v)⟩
  | add a b iha ihb =>
    intro fuel regs out h
    simp only [IntExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := IntExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨vb, hvb, hg2⟩ := ihb _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := IntExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by
      rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast
      rw [hg2] at hlast
      simp only at hlast
      cases hlast
      refine ⟨va + vb, ?_, ?_⟩
      · simp [IntExpr.eval, hva, hvb]
      · simp only [IntExpr.compile, ← hsz1]
        have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
        rw [hpos]
        exact array_push_getElem?_eq regs2 (.int (va + vb))
  | sub a b iha ihb =>
    intro fuel regs out h
    simp only [IntExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := IntExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨vb, hvb, hg2⟩ := ihb _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := IntExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by
      rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast
      rw [hg2] at hlast
      simp only at hlast
      cases hlast
      refine ⟨va - vb, ?_, ?_⟩
      · simp [IntExpr.eval, hva, hvb]
      · simp only [IntExpr.compile, ← hsz1]
        have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
        rw [hpos]
        exact array_push_getElem?_eq regs2 (.int (va - vb))
  | mul a b iha ihb =>
    intro fuel regs out h
    simp only [IntExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := IntExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨vb, hvb, hg2⟩ := ihb _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := IntExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by
      rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast
      rw [hg2] at hlast
      simp only at hlast
      cases hlast
      refine ⟨va * vb, ?_, ?_⟩
      · simp [IntExpr.eval, hva, hvb]
      · simp only [IntExpr.compile, ← hsz1]
        have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
        rw [hpos]
        exact array_push_getElem?_eq regs2 (.int (va * vb))

/-! ### Exact Fixed-Width BitString Expressions (`BvExpr`) -/

inductive BvExpr where
  | const (idx : Nat)
  | bitAnd (a b : BvExpr)
  | bitOr (a b : BvExpr)
  | bitXor (a b : BvExpr)
  | bitNot (a : BvExpr)
  | shl (a : BvExpr) (s : Nat)
  | shr (a : BvExpr) (s : Nat)
  | addMod (a b : BvExpr)
  | mulMod (a b : BvExpr)
  | clmulMod (a b : BvExpr)
  deriving Repr

def BvExpr.eval (env : VmEnv) : BvExpr → Option BitString
  | .const i => env.bits[i]?
  | .bitAnd a b => do (← a.eval env).bitAnd (← b.eval env)
  | .bitOr a b => do (← a.eval env).bitOr (← b.eval env)
  | .bitXor a b => do (← a.eval env).bitXor (← b.eval env)
  | .bitNot a => (a.eval env).map BitString.bitNot
  | .shl a s => (a.eval env).map (fun x => x.shl s)
  | .shr a s => (a.eval env).map (fun x => x.shr s)
  | .addMod a b => do (← a.eval env).addMod (← b.eval env)
  | .mulMod a b => do (← a.eval env).mulMod (← b.eval env)
  | .clmulMod a b => do (← a.eval env).clmulMod (← b.eval env)

def BvExpr.compile (base : Nat) : BvExpr → List VmOp × Nat
  | .const i => ([.loadBits i], base)
  | .bitAnd a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.bvAnd rA rB], rB + 1)
  | .bitOr a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.bvOr rA rB], rB + 1)
  | .bitXor a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.bvXor rA rB], rB + 1)
  | .bitNot a =>
    let (opsA, rA) := a.compile base
    (opsA ++ [.bvNot rA], rA + 1)
  | .shl a s =>
    let (opsA, rA) := a.compile base
    (opsA ++ [.bvShl rA s], rA + 1)
  | .shr a s =>
    let (opsA, rA) := a.compile base
    (opsA ++ [.bvShr rA s], rA + 1)
  | .addMod a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.bvAdd rA rB], rB + 1)
  | .mulMod a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.bvMul rA rB], rB + 1)
  | .clmulMod a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.bvClmul rA rB], rB + 1)

theorem BvExpr.compile_len (e : BvExpr) :
    ∀ base, (e.compile base).2 + 1 = base + (e.compile base).1.length := by
  induction e with
  | const _ => intro base; simp [BvExpr.compile]
  | bitNot a iha =>
    intro base; simp only [BvExpr.compile, List.length_append, List.length_singleton]
    have ha := iha base; omega
  | shl a _ iha =>
    intro base; simp only [BvExpr.compile, List.length_append, List.length_singleton]
    have ha := iha base; omega
  | shr a _ iha =>
    intro base; simp only [BvExpr.compile, List.length_append, List.length_singleton]
    have ha := iha base; omega
  | bitAnd a b iha ihb | bitOr a b iha ihb | bitXor a b iha ihb
  | addMod a b iha ihb | mulMod a b iha ihb | clmulMod a b iha ihb =>
    intro base; simp only [BvExpr.compile, List.length_append, List.length_singleton]
    have ha := iha base; have hb := ihb ((a.compile base).2 + 1); omega

private theorem bv_bin_aux (env : VmEnv)
    (a b : BvExpr) (regs : Array VmVal) (va vb v : BitString)
    (op : Nat → Nat → VmOp) (f : BitString → BitString → Option BitString)
    (hop : ∀ r1 r2 (rs : Array VmVal),
      rs[r1]? = some (.bits va) → rs[r2]? = some (.bits vb) →
      stepOp env rs (op r1 r2) = (f va vb).map VmVal.bits)
    (hf : f va vb = some v)
    (ha : ∃ regs1, evalLoop env (a.compile regs.size).1 (a.compile regs.size).1.length regs = some regs1 ∧
      regs1.size = (a.compile regs.size).2 + 1 ∧
      regs1[(a.compile regs.size).2]? = some (.bits va) ∧
      (∀ i, i < regs.size → regs1[i]? = regs[i]?))
    (hb : ∀ regs1,
      ∃ regs2, evalLoop env (b.compile regs1.size).1 (b.compile regs1.size).1.length regs1 = some regs2 ∧
      regs2.size = (b.compile regs1.size).2 + 1 ∧
      regs2[(b.compile regs1.size).2]? = some (.bits vb) ∧
      (∀ i, i < regs1.size → regs2[i]? = regs1[i]?)) :
    ∃ regs',
      evalLoop env ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
        [op (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2])
        ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
        [op (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length regs = some regs' ∧
      regs'.size = (b.compile ((a.compile regs.size).2 + 1)).2 + 1 + 1 ∧
      regs'[(b.compile ((a.compile regs.size).2 + 1)).2 + 1]? = some (.bits v) ∧
      (∀ i, i < regs.size → regs'[i]? = regs[i]?) := by
  obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := ha
  obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := hb regs1
  rw [hs1] at hl2 hs2 hg2 hp2
  have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
      [op (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
      (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
    simp [List.length_append]
  rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
      evalLoop_append env _ _ 1 regs1 regs2 hl2]
  have hg1' : regs2[(a.compile regs.size).2]? = some (.bits va) := by
    rw [hp2 _ (by omega)]; exact hg1
  simp only [evalLoop]
  rw [hop _ _ regs2 hg1' hg2, hf]
  simp only [Option.map_some]
  refine ⟨regs2.push (.bits v), rfl, by simp [hs2], ?_, ?_⟩
  · rw [← hs2]; exact array_push_getElem?_eq _ _
  · intro i hi
    have hla := BvExpr.compile_len a regs.size
    have hlb := BvExpr.compile_len b ((a.compile regs.size).2 + 1)
    rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]

private theorem BvExpr.compile_aux (env : VmEnv) :
    ∀ (e : BvExpr) (regs : Array VmVal) (v : BitString),
      e.eval env = some v →
      ∃ regs',
        evalLoop env (e.compile regs.size).1 (e.compile regs.size).1.length regs = some regs' ∧
        regs'.size = (e.compile regs.size).2 + 1 ∧
        regs'[(e.compile regs.size).2]? = some (.bits v) ∧
        (∀ i, i < regs.size → regs'[i]? = regs[i]?) := by
  intro e
  induction e with
  | const idx =>
    intro regs v hv
    simp only [BvExpr.eval] at hv
    simp only [BvExpr.compile, List.length_singleton, evalLoop, stepOp, Option.map, hv]
    exact ⟨regs.push (.bits v), rfl, by simp, array_push_getElem?_eq _ _,
      fun i hi => array_push_getElem?_lt _ _ i hi⟩
  | bitNot a iha =>
    intro regs v hv
    simp only [BvExpr.eval, Option.map] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv; cases hv
      obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs va ha
      simp only [BvExpr.compile]
      have hlen : ((a.compile regs.size).1 ++ [VmOp.bvNot (a.compile regs.size).2]).length =
          (a.compile regs.size).1.length + 1 := by simp
      rw [hlen, evalLoop_append env _ _ 1 regs regs1 hl1]
      simp only [evalLoop, stepOp, hg1]
      refine ⟨regs1.push (.bits va.bitNot), rfl, by simp [hs1], ?_, ?_⟩
      · rw [← hs1]; exact array_push_getElem?_eq _ _
      · intro i hi
        have hla := BvExpr.compile_len a regs.size
        rw [array_push_getElem?_lt _ _ i (by omega), hp1 i hi]
  | shl a s iha =>
    intro regs v hv
    simp only [BvExpr.eval, Option.map] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv; cases hv
      obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs va ha
      simp only [BvExpr.compile]
      have hlen : ((a.compile regs.size).1 ++ [VmOp.bvShl (a.compile regs.size).2 s]).length =
          (a.compile regs.size).1.length + 1 := by simp
      rw [hlen, evalLoop_append env _ _ 1 regs regs1 hl1]
      simp only [evalLoop, stepOp, hg1]
      refine ⟨regs1.push (.bits (va.shl s)), rfl, by simp [hs1], ?_, ?_⟩
      · rw [← hs1]; exact array_push_getElem?_eq _ _
      · intro i hi
        have hla := BvExpr.compile_len a regs.size
        rw [array_push_getElem?_lt _ _ i (by omega), hp1 i hi]
  | shr a s iha =>
    intro regs v hv
    simp only [BvExpr.eval, Option.map] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv; cases hv
      obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs va ha
      simp only [BvExpr.compile]
      have hlen : ((a.compile regs.size).1 ++ [VmOp.bvShr (a.compile regs.size).2 s]).length =
          (a.compile regs.size).1.length + 1 := by simp
      rw [hlen, evalLoop_append env _ _ 1 regs regs1 hl1]
      simp only [evalLoop, stepOp, hg1]
      refine ⟨regs1.push (.bits (va.shr s)), rfl, by simp [hs1], ?_, ?_⟩
      · rw [← hs1]; exact array_push_getElem?_eq _ _
      · intro i hi
        have hla := BvExpr.compile_len a regs.size
        rw [array_push_getElem?_lt _ _ i (by omega), hp1 i hi]
  | bitAnd a b iha ihb =>
    intro regs v hv
    simp only [BvExpr.eval, Bind.bind, Option.bind] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv
        exact bv_bin_aux env a b regs va vb v VmOp.bvAnd BitString.bitAnd
          (fun _ _ _ h1 h2 => by simp [stepOp, h1, h2]) hv (iha regs va ha) (fun r => ihb r vb hb)
  | bitOr a b iha ihb =>
    intro regs v hv
    simp only [BvExpr.eval, Bind.bind, Option.bind] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv
        exact bv_bin_aux env a b regs va vb v VmOp.bvOr BitString.bitOr
          (fun _ _ _ h1 h2 => by simp [stepOp, h1, h2]) hv (iha regs va ha) (fun r => ihb r vb hb)
  | bitXor a b iha ihb =>
    intro regs v hv
    simp only [BvExpr.eval, Bind.bind, Option.bind] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv
        exact bv_bin_aux env a b regs va vb v VmOp.bvXor BitString.bitXor
          (fun _ _ _ h1 h2 => by simp [stepOp, h1, h2]) hv (iha regs va ha) (fun r => ihb r vb hb)
  | addMod a b iha ihb =>
    intro regs v hv
    simp only [BvExpr.eval, Bind.bind, Option.bind] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv
        exact bv_bin_aux env a b regs va vb v VmOp.bvAdd BitString.addMod
          (fun _ _ _ h1 h2 => by simp [stepOp, h1, h2]) hv (iha regs va ha) (fun r => ihb r vb hb)
  | mulMod a b iha ihb =>
    intro regs v hv
    simp only [BvExpr.eval, Bind.bind, Option.bind] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv
        exact bv_bin_aux env a b regs va vb v VmOp.bvMul BitString.mulMod
          (fun _ _ _ h1 h2 => by simp [stepOp, h1, h2]) hv (iha regs va ha) (fun r => ihb r vb hb)
  | clmulMod a b iha ihb =>
    intro regs v hv
    simp only [BvExpr.eval, Bind.bind, Option.bind] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv
        exact bv_bin_aux env a b regs va vb v VmOp.bvClmul BitString.clmulMod
          (fun _ _ _ h1 h2 => by simp [stepOp, h1, h2]) hv (iha regs va ha) (fun r => ihb r vb hb)

theorem BvExpr.compile_evalVM (env : VmEnv) (e : BvExpr) (v : BitString) (fuel : Nat)
    (hv : e.eval env = some v) (hfuel : (e.compile 0).1.length ≤ fuel) :
    evalVM env (e.compile 0).1 fuel = some (.bits v) := by
  obtain ⟨regs', hloop, hsize, hget, _⟩ := BvExpr.compile_aux env e #[] v hv
  have hloop' := evalLoop_mono_fuel env (e.compile 0).1 (e.compile 0).1.length fuel #[] regs' hfuel hloop
  unfold evalVM
  rw [hloop']
  dsimp only
  have hback : regs'.back? = regs'[regs'.size - 1]? := by simp [Array.back?]
  rw [hback, hsize, Nat.add_sub_cancel]
  exact hget

private theorem bv_bin_inv (env : VmEnv)
    (a b : BvExpr) (fuel : Nat) (regs out : Array VmVal)
    (op : Nat → Nat → VmOp) (f : BitString → BitString → Option BitString)
    (hop : ∀ r1 r2 (rs : Array VmVal) (va vb : BitString),
      rs[r1]? = some (.bits va) → rs[r2]? = some (.bits vb) →
      stepOp env rs (op r1 r2) = (f va vb).map VmVal.bits)
    (iha : ∀ fuel1 regs1, evalLoop env (a.compile regs.size).1 fuel1 regs = some regs1 →
      ∃ va, a.eval env = some va ∧ regs1[(a.compile regs.size).2]? = some (.bits va))
    (ihb : ∀ fuel2 regs1 regs2, evalLoop env (b.compile regs1.size).1 fuel2 regs1 = some regs2 →
      ∃ vb, b.eval env = some vb ∧ regs2[(b.compile regs1.size).2]? = some (.bits vb))
    (h : evalLoop env ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
      [op (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]) fuel regs = some out) :
    ∃ va vb v, a.eval env = some va ∧ b.eval env = some vb ∧ f va vb = some v ∧
      out[(b.compile ((a.compile regs.size).2 + 1)).2 + 1]? = some (.bits v) := by
  rw [List.append_assoc] at h
  obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
  obtain ⟨va, hva, hg1⟩ := iha _ regs1 hl1
  obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
  have hlen1 := BvExpr.compile_len a regs.size
  have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
  rw [← hsz1] at hrest
  obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
  obtain ⟨vb, hvb, hg2⟩ := ihb _ regs1 regs2 hl2
  obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
  have hlen2 := BvExpr.compile_len b regs1.size
  have hg1' : regs2[(a.compile regs.size).2]? = some (.bits va) := by
    rw [hp2 _ (by omega)]; exact hg1
  cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
  | zero => rw [hf] at hlast; simp [evalLoop] at hlast
  | succ f' =>
    rw [hf] at hlast
    simp only [evalLoop] at hlast
    rw [hop _ _ regs2 va vb hg1' hg2] at hlast
    cases hfv : f va vb with
    | none => rw [hfv] at hlast; simp at hlast
    | some v =>
      rw [hfv] at hlast
      simp only [Option.map_some] at hlast
      cases hlast
      refine ⟨va, vb, v, hva, hvb, hfv, ?_⟩
      rw [← hsz1]
      have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
      rw [hpos]
      exact array_push_getElem?_eq regs2 (.bits v)

private theorem BvExpr.compile_inv (env : VmEnv) :
    ∀ (e : BvExpr) (fuel : Nat) (regs out : Array VmVal),
      evalLoop env (e.compile regs.size).1 fuel regs = some out →
      ∃ v, e.eval env = some v ∧ out[(e.compile regs.size).2]? = some (.bits v) := by
  intro e
  induction e with
  | const idx =>
    intro fuel regs out h
    cases fuel with
    | zero => simp [BvExpr.compile, evalLoop] at h
    | succ fuel' =>
      simp only [BvExpr.compile, evalLoop, stepOp, Option.map] at h ⊢
      cases hi : env.bits[idx]? with
      | none => rw [hi] at h; cases h
      | some v =>
        rw [hi] at h; simp only at h; cases h
        exact ⟨v, hi, array_push_getElem?_eq regs (.bits v)⟩
  | bitNot a iha =>
    intro fuel regs out h
    simp only [BvExpr.compile] at h
    obtain ⟨regs1, _, hl1, hlast⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := BvExpr.compile_len a regs.size
    cases hf : fuel - (a.compile regs.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast; simp only [evalLoop, stepOp, hg1] at hlast; cases hlast
      refine ⟨va.bitNot, by simp [BvExpr.eval, hva], ?_⟩
      simp only [BvExpr.compile]
      have hpos : (a.compile regs.size).2 + 1 = regs1.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs1 (.bits va.bitNot)
  | shl a s iha =>
    intro fuel regs out h
    simp only [BvExpr.compile] at h
    obtain ⟨regs1, _, hl1, hlast⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := BvExpr.compile_len a regs.size
    cases hf : fuel - (a.compile regs.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast; simp only [evalLoop, stepOp, hg1] at hlast; cases hlast
      refine ⟨va.shl s, by simp [BvExpr.eval, hva], ?_⟩
      simp only [BvExpr.compile]
      have hpos : (a.compile regs.size).2 + 1 = regs1.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs1 (.bits (va.shl s))
  | shr a s iha =>
    intro fuel regs out h
    simp only [BvExpr.compile] at h
    obtain ⟨regs1, _, hl1, hlast⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := BvExpr.compile_len a regs.size
    cases hf : fuel - (a.compile regs.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast; simp only [evalLoop, stepOp, hg1] at hlast; cases hlast
      refine ⟨va.shr s, by simp [BvExpr.eval, hva], ?_⟩
      simp only [BvExpr.compile]
      have hpos : (a.compile regs.size).2 + 1 = regs1.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs1 (.bits (va.shr s))
  | bitAnd a b iha ihb =>
    intro fuel regs out h
    obtain ⟨va, vb, v, hva, hvb, hfv, hget⟩ :=
      bv_bin_inv env a b fuel regs out VmOp.bvAnd BitString.bitAnd
        (fun _ _ _ _ _ h1 h2 => by simp [stepOp, h1, h2])
        (fun f r => iha f regs r) (fun f r1 r2 => ihb f r1 r2) h
    exact ⟨v, by simp [BvExpr.eval, hva, hvb, hfv], hget⟩
  | bitOr a b iha ihb =>
    intro fuel regs out h
    obtain ⟨va, vb, v, hva, hvb, hfv, hget⟩ :=
      bv_bin_inv env a b fuel regs out VmOp.bvOr BitString.bitOr
        (fun _ _ _ _ _ h1 h2 => by simp [stepOp, h1, h2])
        (fun f r => iha f regs r) (fun f r1 r2 => ihb f r1 r2) h
    exact ⟨v, by simp [BvExpr.eval, hva, hvb, hfv], hget⟩
  | bitXor a b iha ihb =>
    intro fuel regs out h
    obtain ⟨va, vb, v, hva, hvb, hfv, hget⟩ :=
      bv_bin_inv env a b fuel regs out VmOp.bvXor BitString.bitXor
        (fun _ _ _ _ _ h1 h2 => by simp [stepOp, h1, h2])
        (fun f r => iha f regs r) (fun f r1 r2 => ihb f r1 r2) h
    exact ⟨v, by simp [BvExpr.eval, hva, hvb, hfv], hget⟩
  | addMod a b iha ihb =>
    intro fuel regs out h
    obtain ⟨va, vb, v, hva, hvb, hfv, hget⟩ :=
      bv_bin_inv env a b fuel regs out VmOp.bvAdd BitString.addMod
        (fun _ _ _ _ _ h1 h2 => by simp [stepOp, h1, h2])
        (fun f r => iha f regs r) (fun f r1 r2 => ihb f r1 r2) h
    exact ⟨v, by simp [BvExpr.eval, hva, hvb, hfv], hget⟩
  | mulMod a b iha ihb =>
    intro fuel regs out h
    obtain ⟨va, vb, v, hva, hvb, hfv, hget⟩ :=
      bv_bin_inv env a b fuel regs out VmOp.bvMul BitString.mulMod
        (fun _ _ _ _ _ h1 h2 => by simp [stepOp, h1, h2])
        (fun f r => iha f regs r) (fun f r1 r2 => ihb f r1 r2) h
    exact ⟨v, by simp [BvExpr.eval, hva, hvb, hfv], hget⟩
  | clmulMod a b iha ihb =>
    intro fuel regs out h
    obtain ⟨va, vb, v, hva, hvb, hfv, hget⟩ :=
      bv_bin_inv env a b fuel regs out VmOp.bvClmul BitString.clmulMod
        (fun _ _ _ _ _ h1 h2 => by simp [stepOp, h1, h2])
        (fun f r => iha f regs r) (fun f r1 r2 => ihb f r1 r2) h
    exact ⟨v, by simp [BvExpr.eval, hva, hvb, hfv], hget⟩

/-! ### Backward Soundness of `DyExpr.compile` -/

theorem DyExpr.compile_len (e : DyExpr) :
    ∀ base, (e.compile base).2 + 1 = base + (e.compile base).1.length := by
  induction e with
  | const _ => intro base; simp [DyExpr.compile]
  | neg a iha | sqr a iha =>
    intro base; simp only [DyExpr.compile, List.length_append, List.length_singleton]
    have ha := iha base; omega
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro base; simp only [DyExpr.compile, List.length_append, List.length_singleton]
    have ha := iha base; have hb := ihb ((a.compile base).2 + 1); omega

private theorem dy_compile_aux_full (env : VmEnv) :
    ∀ (e : DyExpr) (regs : Array VmVal) (b : DyadicBall),
      e.evalBall env = some b →
      ∃ regs',
        evalLoop env (e.compile regs.size).1 (e.compile regs.size).1.length regs = some regs' ∧
        regs'.size = (e.compile regs.size).2 + 1 ∧
        regs'[(e.compile regs.size).2]? = some (.dyadic b) ∧
        (∀ i, i < regs.size → regs'[i]? = regs[i]?) := by
  intro e
  induction e with
  | const idx =>
    intro regs b hb
    simp only [DyExpr.evalBall] at hb
    simp only [DyExpr.compile, List.length_singleton, evalLoop, stepOp, Option.map, hb]
    exact ⟨regs.push (.dyadic b), rfl, by simp, array_push_getElem?_eq _ _,
      fun i hi => array_push_getElem?_lt _ _ i hi⟩
  | neg a iha =>
    intro regs b hb
    simp only [DyExpr.evalBall, Option.map] at hb
    cases ha : a.evalBall env with
    | none => rw [ha] at hb; cases hb
    | some ba =>
      rw [ha] at hb; cases hb
      obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs ba ha
      simp only [DyExpr.compile]
      have hlen : ((a.compile regs.size).1 ++ [VmOp.dyNeg (a.compile regs.size).2]).length =
          (a.compile regs.size).1.length + 1 := by simp
      rw [hlen, evalLoop_append env _ _ 1 regs regs1 hl1]
      simp only [evalLoop, stepOp, hg1]
      refine ⟨regs1.push (.dyadic ba.neg), rfl, by simp [hs1], ?_, ?_⟩
      · rw [← hs1]; exact array_push_getElem?_eq _ _
      · intro i hi
        have hla := DyExpr.compile_len a regs.size
        rw [array_push_getElem?_lt _ _ i (by omega), hp1 i hi]
  | sqr a iha =>
    intro regs b hb
    simp only [DyExpr.evalBall, Option.map] at hb
    cases ha : a.evalBall env with
    | none => rw [ha] at hb; cases hb
    | some ba =>
      rw [ha] at hb; cases hb
      obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs ba ha
      simp only [DyExpr.compile]
      have hlen : ((a.compile regs.size).1 ++ [VmOp.dySqr (a.compile regs.size).2]).length =
          (a.compile regs.size).1.length + 1 := by simp
      rw [hlen, evalLoop_append env _ _ 1 regs regs1 hl1]
      simp only [evalLoop, stepOp, hg1]
      refine ⟨regs1.push (.dyadic ba.sqr), rfl, by simp [hs1], ?_, ?_⟩
      · rw [← hs1]; exact array_push_getElem?_eq _ _
      · intro i hi
        have hla := DyExpr.compile_len a regs.size
        rw [array_push_getElem?_lt _ _ i (by omega), hp1 i hi]
  | add a b iha ihb =>
    intro regs v hv
    simp only [DyExpr.evalBall, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.evalBall env with
    | none => rw [ha] at hv; cases hv
    | some ba =>
      rw [ha] at hv
      cases hb : b.evalBall env with
      | none => rw [hb] at hv; cases hv
      | some bb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs ba ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := ihb regs1 bb hb
        simp only [DyExpr.compile]
        rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.dyAdd (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.dyadic ba) := by
          rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.dyadic (ba.add bb)), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := DyExpr.compile_len a regs.size
          have hlb := DyExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]
  | sub a b iha ihb =>
    intro regs v hv
    simp only [DyExpr.evalBall, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.evalBall env with
    | none => rw [ha] at hv; cases hv
    | some ba =>
      rw [ha] at hv
      cases hb : b.evalBall env with
      | none => rw [hb] at hv; cases hv
      | some bb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs ba ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := ihb regs1 bb hb
        simp only [DyExpr.compile]
        rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.dySub (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.dyadic ba) := by
          rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.dyadic (ba.sub bb)), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := DyExpr.compile_len a regs.size
          have hlb := DyExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]
  | mul a b iha ihb =>
    intro regs v hv
    simp only [DyExpr.evalBall, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.evalBall env with
    | none => rw [ha] at hv; cases hv
    | some ba =>
      rw [ha] at hv
      cases hb : b.evalBall env with
      | none => rw [hb] at hv; cases hv
      | some bb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs ba ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := ihb regs1 bb hb
        simp only [DyExpr.compile]
        rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.dyMul (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.dyadic ba) := by
          rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.dyadic (ba.mul bb)), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := DyExpr.compile_len a regs.size
          have hlb := DyExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]

private theorem DyExpr.compile_inv (env : VmEnv) :
    ∀ (e : DyExpr) (fuel : Nat) (regs out : Array VmVal),
      evalLoop env (e.compile regs.size).1 fuel regs = some out →
      ∃ b, e.evalBall env = some b ∧ out[(e.compile regs.size).2]? = some (.dyadic b) := by
  intro e
  induction e with
  | const idx =>
    intro fuel regs out h
    cases fuel with
    | zero => simp [DyExpr.compile, evalLoop] at h
    | succ fuel' =>
      simp only [DyExpr.compile, evalLoop, stepOp, Option.map] at h ⊢
      cases hi : env.dyadics[idx]? with
      | none => rw [hi] at h; cases h
      | some v =>
        rw [hi] at h; simp only at h; cases h
        exact ⟨v, hi, array_push_getElem?_eq regs (.dyadic v)⟩
  | neg a iha =>
    intro fuel regs out h
    simp only [DyExpr.compile] at h
    obtain ⟨regs1, _, hl1, hlast⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨ba, hba, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := DyExpr.compile_len a regs.size
    cases hf : fuel - (a.compile regs.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast; simp only [evalLoop, stepOp, hg1] at hlast; cases hlast
      refine ⟨ba.neg, by simp [DyExpr.evalBall, hba], ?_⟩
      simp only [DyExpr.compile]
      have hpos : (a.compile regs.size).2 + 1 = regs1.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs1 (.dyadic ba.neg)
  | sqr a iha =>
    intro fuel regs out h
    simp only [DyExpr.compile] at h
    obtain ⟨regs1, _, hl1, hlast⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨ba, hba, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := DyExpr.compile_len a regs.size
    cases hf : fuel - (a.compile regs.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast; simp only [evalLoop, stepOp, hg1] at hlast; cases hlast
      refine ⟨ba.sqr, by simp [DyExpr.evalBall, hba], ?_⟩
      simp only [DyExpr.compile]
      have hpos : (a.compile regs.size).2 + 1 = regs1.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs1 (.dyadic ba.sqr)
  | add a b iha ihb =>
    intro fuel regs out h
    simp only [DyExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨ba, hba, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := DyExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨bb, hbb, hg2⟩ := ihb _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := DyExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.dyadic ba) := by
      rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast; rw [hg2] at hlast; simp only at hlast; cases hlast
      refine ⟨ba.add bb, by simp [DyExpr.evalBall, hba, hbb], ?_⟩
      simp only [DyExpr.compile, ← hsz1]
      have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs2 (.dyadic (ba.add bb))
  | sub a b iha ihb =>
    intro fuel regs out h
    simp only [DyExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨ba, hba, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := DyExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨bb, hbb, hg2⟩ := ihb _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := DyExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.dyadic ba) := by
      rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast; rw [hg2] at hlast; simp only at hlast; cases hlast
      refine ⟨ba.sub bb, by simp [DyExpr.evalBall, hba, hbb], ?_⟩
      simp only [DyExpr.compile, ← hsz1]
      have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs2 (.dyadic (ba.sub bb))
  | mul a b iha ihb =>
    intro fuel regs out h
    simp only [DyExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨ba, hba, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := DyExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨bb, hbb, hg2⟩ := ihb _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := DyExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.dyadic ba) := by
      rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast; rw [hg2] at hlast; simp only at hlast; cases hlast
      refine ⟨ba.mul bb, by simp [DyExpr.evalBall, hba, hbb], ?_⟩
      simp only [DyExpr.compile, ← hsz1]
      have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs2 (.dyadic (ba.mul bb))

/-! ### Full Boolean / Predicate Expressions (`BoolExpr` — All Remaining Opcodes) -/

/-- Boolean decision AST covering every comparison and boolean opcode of `SBIR_EXACT_VM_V1`:
    `intEq`, `intLt`, `intLe`, `bvEq`, `dyLt`, `dyLe`, `dyStrictPos`, `dyContainsZero`,
    `boolNot`, `boolAnd`, `boolOr`. -/
inductive BoolExpr where
  | intEq (a b : IntExpr)
  | intLt (a b : IntExpr)
  | intLe (a b : IntExpr)
  | bvEq (a b : BvExpr)
  | dyLt (a b : DyExpr)
  | dyLe (a b : DyExpr)
  | dyStrictPos (a : DyExpr)
  | dyNonZero (a : DyExpr)
  | and (a b : BoolExpr)
  | or (a b : BoolExpr)
  deriving Repr

def BoolExpr.eval (env : VmEnv) : BoolExpr → Option Bool
  | .intEq a b => do pure (decide ((← a.eval env) = (← b.eval env)))
  | .intLt a b => do pure (decide ((← a.eval env) < (← b.eval env)))
  | .intLe a b => do pure (decide ((← a.eval env) ≤ (← b.eval env)))
  | .bvEq a b => do
    let va ← a.eval env
    let vb ← b.eval env
    if va.bitLen == vb.bitLen then some (decide (va = vb)) else none
  | .dyLt a b => do pure ((← a.evalBall env).strictlyLt (← b.evalBall env))
  | .dyLe a b => do pure ((← a.evalBall env).certifiedLe (← b.evalBall env))
  | .dyStrictPos a => (a.evalBall env).map DyadicBall.strictlyPos
  | .dyNonZero a => (a.evalBall env).map (fun b => !b.containsZero)
  | .and a b => do pure ((← a.eval env) && (← b.eval env))
  | .or a b => do pure ((← a.eval env) || (← b.eval env))

def BoolExpr.compile (base : Nat) : BoolExpr → List VmOp × Nat
  | .intEq a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.intEq rA rB], rB + 1)
  | .intLt a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.intLt rA rB], rB + 1)
  | .intLe a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.intLe rA rB], rB + 1)
  | .bvEq a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.bvEq rA rB], rB + 1)
  | .dyLt a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.dyLt rA rB], rB + 1)
  | .dyLe a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.dyLe rA rB], rB + 1)
  | .dyStrictPos a =>
    let (opsA, rA) := a.compile base
    (opsA ++ [.dyStrictPos rA], rA + 1)
  | .dyNonZero a =>
    let (opsA, rA) := a.compile base
    (opsA ++ [.dyContainsZero rA, .boolNot (rA + 1)], rA + 2)
  | .and a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.boolAnd rA rB], rB + 1)
  | .or a b =>
    let (opsA, rA) := a.compile base
    let (opsB, rB) := b.compile (rA + 1)
    (opsA ++ opsB ++ [.boolOr rA rB], rB + 1)

/-- Exact mathematical truth of a `BoolExpr` over `Int`, `BitString`, and `Q`. -/
def BoolExpr.Holds (env : VmEnv) (sem : SemEnv) : BoolExpr → Prop
  | .intEq a b => ∃ va vb, a.eval env = some va ∧ b.eval env = some vb ∧ va = vb
  | .intLt a b => ∃ va vb, a.eval env = some va ∧ b.eval env = some vb ∧ va < vb
  | .intLe a b => ∃ va vb, a.eval env = some va ∧ b.eval env = some vb ∧ va ≤ vb
  | .bvEq a b => ∃ va vb, a.eval env = some va ∧ b.eval env = some vb ∧ va = vb
  | .dyLt a b => ∃ qa qb, a.evalQ sem = some qa ∧ b.evalQ sem = some qb ∧ Q.lt qa qb
  | .dyLe a b => ∃ qa qb, a.evalQ sem = some qa ∧ b.evalQ sem = some qb ∧ Q.le qa qb
  | .dyStrictPos a => ∃ qa, a.evalQ sem = some qa ∧ Q.lt (Q.ofInt 0) qa
  | .dyNonZero a => ∃ qa, a.evalQ sem = some qa ∧ qa.num ≠ 0
  | .and a b => a.Holds env sem ∧ b.Holds env sem
  | .or a b => a.Holds env sem ∨ b.Holds env sem

theorem BoolExpr.compile_len (e : BoolExpr) :
    ∀ base, (e.compile base).2 + 1 = base + (e.compile base).1.length := by
  induction e with
  | intEq a b | intLt a b | intLe a b =>
    intro base; simp only [BoolExpr.compile, List.length_append, List.length_singleton]
    have ha := IntExpr.compile_len a base; have hb := IntExpr.compile_len b ((a.compile base).2 + 1); omega
  | bvEq a b =>
    intro base; simp only [BoolExpr.compile, List.length_append, List.length_singleton]
    have ha := BvExpr.compile_len a base; have hb := BvExpr.compile_len b ((a.compile base).2 + 1); omega
  | dyLt a b | dyLe a b =>
    intro base; simp only [BoolExpr.compile, List.length_append, List.length_singleton]
    have ha := DyExpr.compile_len a base; have hb := DyExpr.compile_len b ((a.compile base).2 + 1); omega
  | dyStrictPos a =>
    intro base; simp only [BoolExpr.compile, List.length_append, List.length_singleton]
    have ha := DyExpr.compile_len a base; omega
  | dyNonZero a =>
    intro base; simp only [BoolExpr.compile, List.length_append, List.length_cons, List.length_nil]
    have ha := DyExpr.compile_len a base; omega
  | and a b iha ihb | or a b iha ihb =>
    intro base; simp only [BoolExpr.compile, List.length_append, List.length_singleton]
    have ha := iha base; have hb := ihb ((a.compile base).2 + 1); omega

private theorem evalBall_some_to_evalQ_some {env : VmEnv} {sem : SemEnv} (hok : VmEnvOk env sem) :
    ∀ (e : DyExpr) {b : DyadicBall}, e.evalBall env = some b → ∃ q, e.evalQ sem = some q := by
  intro e
  induction e with
  | const i =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ] at hb ⊢
    have h1 : i < env.dyadics.size := by
      by_cases hlt : i < env.dyadics.size
      · exact hlt
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hb; cases hb
    have h2 : i < sem.dyadics.size := by rw [← hok.1]; exact h1
    exact ⟨sem.dyadics[i]'h2, Array.getElem?_eq_getElem h2⟩
  | neg e ih =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ, Option.map] at hb ⊢
    cases hbe : e.evalBall env with
    | none => rw [hbe] at hb; cases hb
    | some b0 =>
      rcases ih hbe with ⟨q0, hq0⟩; rw [hq0]; exact ⟨q0.neg, rfl⟩
  | sqr e ih =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ, Option.map, Bind.bind, Option.bind, Pure.pure] at hb ⊢
    cases hbe : e.evalBall env with
    | none => rw [hbe] at hb; cases hb
    | some b0 =>
      rcases ih hbe with ⟨q0, hq0⟩; rw [hq0]; exact ⟨q0.mul q0, rfl⟩
  | add e1 e2 ih1 ih2 =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ, Bind.bind, Option.bind, Pure.pure] at hb ⊢
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rcases ih1 hb1 with ⟨q1, hq1⟩; rcases ih2 hb2 with ⟨q2, hq2⟩
        rw [hq1, hq2]; exact ⟨q1.add q2, rfl⟩
  | sub e1 e2 ih1 ih2 =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ, Bind.bind, Option.bind, Pure.pure] at hb ⊢
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rcases ih1 hb1 with ⟨q1, hq1⟩; rcases ih2 hb2 with ⟨q2, hq2⟩
        rw [hq1, hq2]; exact ⟨q1.sub q2, rfl⟩
  | mul e1 e2 ih1 ih2 =>
    intro b hb
    simp only [DyExpr.evalBall, DyExpr.evalQ, Bind.bind, Option.bind, Pure.pure] at hb ⊢
    cases hb1 : e1.evalBall env with
    | none => rw [hb1] at hb; cases hb
    | some b1 =>
      rw [hb1] at hb
      cases hb2 : e2.evalBall env with
      | none => rw [hb2] at hb; cases hb
      | some b2 =>
        rcases ih1 hb1 with ⟨q1, hq1⟩; rcases ih2 hb2 with ⟨q2, hq2⟩
        rw [hq1, hq2]; exact ⟨q1.mul q2, rfl⟩

/-- Semantic soundness of `BoolExpr.eval`: whenever `e.eval env = some true` under a valid
    dyadic environment `VmEnvOk env sem`, the exact mathematical proposition `e.Holds env sem` holds. -/
theorem BoolExpr.eval_sound {env : VmEnv} {sem : SemEnv} (hok : VmEnvOk env sem) :
    ∀ (e : BoolExpr), e.eval env = some true → e.Holds env sem := by
  intro e
  induction e with
  | intEq a b =>
    intro h
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at h
    cases ha : a.eval env with
    | none => rw [ha] at h; cases h
    | some va =>
      rw [ha] at h
      cases hb : b.eval env with
      | none => rw [hb] at h; cases h
      | some vb =>
        rw [hb] at h
        injection h with hdec
        exact ⟨va, vb, ha, hb, of_decide_eq_true hdec⟩
  | intLt a b =>
    intro h
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at h
    cases ha : a.eval env with
    | none => rw [ha] at h; cases h
    | some va =>
      rw [ha] at h
      cases hb : b.eval env with
      | none => rw [hb] at h; cases h
      | some vb =>
        rw [hb] at h
        injection h with hdec
        exact ⟨va, vb, ha, hb, of_decide_eq_true hdec⟩
  | intLe a b =>
    intro h
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at h
    cases ha : a.eval env with
    | none => rw [ha] at h; cases h
    | some va =>
      rw [ha] at h
      cases hb : b.eval env with
      | none => rw [hb] at h; cases h
      | some vb =>
        rw [hb] at h
        injection h with hdec
        exact ⟨va, vb, ha, hb, of_decide_eq_true hdec⟩
  | bvEq a b =>
    intro h
    simp only [BoolExpr.eval, Bind.bind, Option.bind] at h
    cases ha : a.eval env with
    | none => rw [ha] at h; cases h
    | some va =>
      rw [ha] at h
      cases hb : b.eval env with
      | none => rw [hb] at h; cases h
      | some vb =>
        rw [hb] at h
        by_cases hbl : (va.bitLen == vb.bitLen) = true
        · simp only [hbl, ↓reduceIte] at h
          injection h with hdec
          exact ⟨va, vb, ha, hb, of_decide_eq_true hdec⟩
        · simp only [hbl] at h
          cases h
  | dyLt a b =>
    intro h
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at h
    cases ha : a.evalBall env with
    | none => rw [ha] at h; cases h
    | some ba =>
      rw [ha] at h
      cases hb : b.evalBall env with
      | none => rw [hb] at h; cases h
      | some bb =>
        rw [hb] at h; injection h with hlt
        obtain ⟨qa, hqa⟩ := evalBall_some_to_evalQ_some hok a ha
        obtain ⟨qb, hqb⟩ := evalBall_some_to_evalQ_some hok b hb
        exact ⟨qa, qb, hqa, hqb, DyadicBall.strictlyLt_sound hlt
          (DyExpr.evalBall_sound hok a ha hqa) (DyExpr.evalBall_sound hok b hb hqb)⟩
  | dyLe a b =>
    intro h
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at h
    cases ha : a.evalBall env with
    | none => rw [ha] at h; cases h
    | some ba =>
      rw [ha] at h
      cases hb : b.evalBall env with
      | none => rw [hb] at h; cases h
      | some bb =>
        rw [hb] at h; injection h with hle
        obtain ⟨qa, hqa⟩ := evalBall_some_to_evalQ_some hok a ha
        obtain ⟨qb, hqb⟩ := evalBall_some_to_evalQ_some hok b hb
        exact ⟨qa, qb, hqa, hqb, DyadicBall.certifiedLe_sound hle
          (DyExpr.evalBall_sound hok a ha hqa) (DyExpr.evalBall_sound hok b hb hqb)⟩
  | dyStrictPos a =>
    intro h
    simp only [BoolExpr.eval, Option.map] at h
    cases ha : a.evalBall env with
    | none => rw [ha] at h; cases h
    | some ba =>
      rw [ha] at h; injection h with hpos
      obtain ⟨qa, hqa⟩ := evalBall_some_to_evalQ_some hok a ha
      exact ⟨qa, hqa, DyadicBall.strictlyPos_sound hpos (DyExpr.evalBall_sound hok a ha hqa)⟩
  | dyNonZero a =>
    intro h
    simp only [BoolExpr.eval, Option.map] at h
    cases ha : a.evalBall env with
    | none => rw [ha] at h; cases h
    | some ba =>
      rw [ha] at h; injection h with hnz
      have hnc : ba.containsZero = false := by cases h0 : ba.containsZero <;> simp_all
      obtain ⟨qa, hqa⟩ := evalBall_some_to_evalQ_some hok a ha
      exact ⟨qa, hqa, not_containsZero_sound hnc (DyExpr.evalBall_sound hok a ha hqa)⟩
  | and a b iha ihb =>
    intro h
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at h
    cases ha : a.eval env with
    | none => rw [ha] at h; cases h
    | some va =>
      rw [ha] at h
      cases hb : b.eval env with
      | none => rw [hb] at h; cases h
      | some vb =>
        rw [hb] at h; injection h with hand
        simp only [Bool.and_eq_true] at hand
        exact ⟨iha (hand.1 ▸ ha), ihb (hand.2 ▸ hb)⟩
  | or a b iha ihb =>
    intro h
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at h
    cases ha : a.eval env with
    | none => rw [ha] at h; cases h
    | some va =>
      rw [ha] at h
      cases hb : b.eval env with
      | none => rw [hb] at h; cases h
      | some vb =>
        rw [hb] at h; injection h with hor
        simp only [Bool.or_eq_true] at hor
        rcases hor with h1 | h2
        · exact Or.inl (iha (h1 ▸ ha))
        · exact Or.inr (ihb (h2 ▸ hb))

private theorem BoolExpr.compile_aux (env : VmEnv) :
    ∀ (e : BoolExpr) (regs : Array VmVal) (v : Bool),
      e.eval env = some v →
      ∃ regs',
        evalLoop env (e.compile regs.size).1 (e.compile regs.size).1.length regs = some regs' ∧
        regs'.size = (e.compile regs.size).2 + 1 ∧
        regs'[(e.compile regs.size).2]? = some (.bool v) ∧
        (∀ i, i < regs.size → regs'[i]? = regs[i]?) := by
  intro e
  induction e with
  | intEq a b =>
    intro regs v hv
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := IntExpr.compile_aux env a regs va ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := IntExpr.compile_aux env b regs1 vb hb
        simp only [BoolExpr.compile]; rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.intEq (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.bool (decide (va = vb))), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := IntExpr.compile_len a regs.size; have hlb := IntExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]
  | intLt a b =>
    intro regs v hv
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := IntExpr.compile_aux env a regs va ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := IntExpr.compile_aux env b regs1 vb hb
        simp only [BoolExpr.compile]; rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.intLt (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.bool (decide (va < vb))), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := IntExpr.compile_len a regs.size; have hlb := IntExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]
  | intLe a b =>
    intro regs v hv
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := IntExpr.compile_aux env a regs va ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := IntExpr.compile_aux env b regs1 vb hb
        simp only [BoolExpr.compile]; rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.intLe (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.bool (decide (va ≤ vb))), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := IntExpr.compile_len a regs.size; have hlb := IntExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]
  | bvEq a b =>
    intro regs v hv
    simp only [BoolExpr.eval, Bind.bind, Option.bind] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv
        by_cases hlen_eq : (va.bitLen == vb.bitLen) = true
        · simp only [hlen_eq, ↓reduceIte] at hv
          injection hv with hveq
          subst hveq
          obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := BvExpr.compile_aux env a regs va ha
          obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := BvExpr.compile_aux env b regs1 vb hb
          simp only [BoolExpr.compile]; rw [hs1] at hl2 hs2 hg2 hp2
          have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
              [VmOp.bvEq (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
              (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
            simp [List.length_append]
          rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
              evalLoop_append env _ _ 1 regs1 regs2 hl2]
          have hg1' : regs2[(a.compile regs.size).2]? = some (.bits va) := by rw [hp2 _ (by omega)]; exact hg1
          simp only [evalLoop, stepOp, hg1', hg2, hlen_eq, ↓reduceIte]
          refine ⟨regs2.push (.bool (decide (va = vb))), rfl, by simp [hs2], ?_, ?_⟩
          · rw [← hs2]; exact array_push_getElem?_eq _ _
          · intro i hi
            have hla := BvExpr.compile_len a regs.size; have hlb := BvExpr.compile_len b ((a.compile regs.size).2 + 1)
            rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]
        · simp only [hlen_eq] at hv
          cases hv
  | dyLt a b =>
    intro regs v hv
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.evalBall env with
    | none => rw [ha] at hv; cases hv
    | some ba =>
      rw [ha] at hv
      cases hb : b.evalBall env with
      | none => rw [hb] at hv; cases hv
      | some bb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := dy_compile_aux_full env a regs ba ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := dy_compile_aux_full env b regs1 bb hb
        simp only [BoolExpr.compile]; rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.dyLt (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.dyadic ba) := by rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.bool (ba.strictlyLt bb)), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := DyExpr.compile_len a regs.size; have hlb := DyExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]
  | dyLe a b =>
    intro regs v hv
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.evalBall env with
    | none => rw [ha] at hv; cases hv
    | some ba =>
      rw [ha] at hv
      cases hb : b.evalBall env with
      | none => rw [hb] at hv; cases hv
      | some bb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := dy_compile_aux_full env a regs ba ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := dy_compile_aux_full env b regs1 bb hb
        simp only [BoolExpr.compile]; rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.dyLe (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.dyadic ba) := by rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.bool (ba.certifiedLe bb)), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := DyExpr.compile_len a regs.size; have hlb := DyExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]
  | dyStrictPos a =>
    intro regs v hv
    simp only [BoolExpr.eval, Option.map] at hv
    cases ha : a.evalBall env with
    | none => rw [ha] at hv; cases hv
    | some ba =>
      rw [ha] at hv; cases hv
      obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := dy_compile_aux_full env a regs ba ha
      simp only [BoolExpr.compile]
      have hlen : ((a.compile regs.size).1 ++ [VmOp.dyStrictPos (a.compile regs.size).2]).length =
          (a.compile regs.size).1.length + 1 := by simp
      rw [hlen, evalLoop_append env _ _ 1 regs regs1 hl1]
      simp only [evalLoop, stepOp, hg1]
      refine ⟨regs1.push (.bool ba.strictlyPos), rfl, by simp [hs1], ?_, ?_⟩
      · rw [← hs1]; exact array_push_getElem?_eq _ _
      · intro i hi
        have hla := DyExpr.compile_len a regs.size
        rw [array_push_getElem?_lt _ _ i (by omega), hp1 i hi]
  | dyNonZero a =>
    intro regs v hv
    simp only [BoolExpr.eval, Option.map] at hv
    cases ha : a.evalBall env with
    | none => rw [ha] at hv; cases hv
    | some ba =>
      rw [ha] at hv; cases hv
      obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := dy_compile_aux_full env a regs ba ha
      simp only [BoolExpr.compile]
      have hlen : ((a.compile regs.size).1 ++
          [VmOp.dyContainsZero (a.compile regs.size).2,
           VmOp.boolNot ((a.compile regs.size).2 + 1)]).length =
          (a.compile regs.size).1.length + 2 := by simp
      rw [hlen, evalLoop_append env _ _ 2 regs regs1 hl1]
      simp only [evalLoop, stepOp, hg1]
      have hget_cz : (regs1.push (.bool ba.containsZero))[(a.compile regs.size).2 + 1]? =
          some (.bool ba.containsZero) := by
        rw [← hs1]; exact array_push_getElem?_eq _ _
      rw [hget_cz]
      dsimp only
      let r2 := regs1.push (.bool ba.containsZero)
      refine ⟨r2.push (.bool (!ba.containsZero)), rfl, by simp [r2, hs1], ?_, ?_⟩
      · have hr2sz : r2.size = (a.compile regs.size).2 + 2 := by simp [r2, hs1]
        rw [← hr2sz]; exact array_push_getElem?_eq r2 (.bool (!ba.containsZero))
      · intro i hi
        have hla := DyExpr.compile_len a regs.size
        have hr1 : i < regs1.size := by omega
        have hr2 : i < r2.size := by simp [r2]; omega
        rw [array_push_getElem?_lt r2 _ i hr2, array_push_getElem?_lt regs1 _ i hr1, hp1 i hi]
  | and a b iha ihb =>
    intro regs v hv
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs va ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := ihb regs1 vb hb
        simp only [BoolExpr.compile]; rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.boolAnd (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.bool va) := by rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.bool (va && vb)), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := BoolExpr.compile_len a regs.size; have hlb := BoolExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]
  | or a b iha ihb =>
    intro regs v hv
    simp only [BoolExpr.eval, Bind.bind, Option.bind, Pure.pure] at hv
    cases ha : a.eval env with
    | none => rw [ha] at hv; cases hv
    | some va =>
      rw [ha] at hv
      cases hb : b.eval env with
      | none => rw [hb] at hv; cases hv
      | some vb =>
        rw [hb] at hv; cases hv
        obtain ⟨regs1, hl1, hs1, hg1, hp1⟩ := iha regs va ha
        obtain ⟨regs2, hl2, hs2, hg2, hp2⟩ := ihb regs1 vb hb
        simp only [BoolExpr.compile]; rw [hs1] at hl2 hs2 hg2 hp2
        have hlen : ((a.compile regs.size).1 ++ (b.compile ((a.compile regs.size).2 + 1)).1 ++
            [VmOp.boolOr (a.compile regs.size).2 (b.compile ((a.compile regs.size).2 + 1)).2]).length =
            (a.compile regs.size).1.length + ((b.compile ((a.compile regs.size).2 + 1)).1.length + 1) := by
          simp [List.length_append]
        rw [hlen, List.append_assoc, evalLoop_append env _ _ _ regs regs1 hl1,
            evalLoop_append env _ _ 1 regs1 regs2 hl2]
        have hg1' : regs2[(a.compile regs.size).2]? = some (.bool va) := by rw [hp2 _ (by omega)]; exact hg1
        simp only [evalLoop, stepOp, hg1', hg2]
        refine ⟨regs2.push (.bool (va || vb)), rfl, by simp [hs2], ?_, ?_⟩
        · rw [← hs2]; exact array_push_getElem?_eq _ _
        · intro i hi
          have hla := BoolExpr.compile_len a regs.size; have hlb := BoolExpr.compile_len b ((a.compile regs.size).2 + 1)
          rw [array_push_getElem?_lt _ _ i (by omega), hp2 i (by omega), hp1 i hi]

theorem BoolExpr.compile_evalVM (env : VmEnv) (e : BoolExpr) (v : Bool) (fuel : Nat)
    (hv : e.eval env = some v) (hfuel : (e.compile 0).1.length ≤ fuel) :
    evalVM env (e.compile 0).1 fuel = some (.bool v) := by
  obtain ⟨regs', hloop, hsize, hget, _⟩ := BoolExpr.compile_aux env e #[] v hv
  have hloop' := evalLoop_mono_fuel env (e.compile 0).1 (e.compile 0).1.length fuel #[] regs' hfuel hloop
  unfold evalVM
  rw [hloop']
  dsimp only
  have hback : regs'.back? = regs'[regs'.size - 1]? := by simp [Array.back?]
  rw [hback, hsize, Nat.add_sub_cancel]
  exact hget

private theorem BoolExpr.compile_inv (env : VmEnv) :
    ∀ (e : BoolExpr) (fuel : Nat) (regs out : Array VmVal),
      evalLoop env (e.compile regs.size).1 fuel regs = some out →
      ∃ v, e.eval env = some v ∧ out[(e.compile regs.size).2]? = some (.bool v) := by
  intro e
  induction e with
  | intEq a b =>
    intro fuel regs out h
    simp only [BoolExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := IntExpr.compile_inv env a _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := IntExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨vb, hvb, hg2⟩ := IntExpr.compile_inv env b _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := IntExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast; rw [hg2] at hlast; simp only at hlast; cases hlast
      refine ⟨decide (va = vb), by simp [BoolExpr.eval, hva, hvb], ?_⟩
      simp only [BoolExpr.compile, ← hsz1]
      have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs2 _
  | intLt a b =>
    intro fuel regs out h
    simp only [BoolExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := IntExpr.compile_inv env a _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := IntExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨vb, hvb, hg2⟩ := IntExpr.compile_inv env b _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := IntExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast; rw [hg2] at hlast; simp only at hlast; cases hlast
      refine ⟨decide (va < vb), by simp [BoolExpr.eval, hva, hvb], ?_⟩
      simp only [BoolExpr.compile, ← hsz1]
      have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs2 _
  | intLe a b =>
    intro fuel regs out h
    simp only [BoolExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := IntExpr.compile_inv env a _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := IntExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨vb, hvb, hg2⟩ := IntExpr.compile_inv env b _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := IntExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.int va) := by rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast; rw [hg2] at hlast; simp only at hlast; cases hlast
      refine ⟨decide (va ≤ vb), by simp [BoolExpr.eval, hva, hvb], ?_⟩
      simp only [BoolExpr.compile, ← hsz1]
      have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs2 _
  | bvEq a b =>
    intro fuel regs out h
    simp only [BoolExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := BvExpr.compile_inv env a _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := BvExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨vb, hvb, hg2⟩ := BvExpr.compile_inv env b _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := BvExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.bits va) := by rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast; rw [hg2] at hlast
      by_cases hbl : (va.bitLen == vb.bitLen) = true
      · simp only [hbl, ↓reduceIte] at hlast
        cases hlast
        refine ⟨decide (va = vb), by simp [BoolExpr.eval, hva, hvb, beq_iff_eq.mp hbl], ?_⟩
        simp only [BoolExpr.compile, ← hsz1]
        have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
        rw [hpos]; exact array_push_getElem?_eq regs2 _
      · simp only [hbl] at hlast
        cases hlast
  | dyLt a b =>
    intro fuel regs out h
    simp only [BoolExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨ba, hba, hg1⟩ := DyExpr.compile_inv env a _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := DyExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨bb, hbb, hg2⟩ := DyExpr.compile_inv env b _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := DyExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.dyadic ba) := by rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast; rw [hg2] at hlast; simp only at hlast; cases hlast
      refine ⟨ba.strictlyLt bb, by simp [BoolExpr.eval, hba, hbb], ?_⟩
      simp only [BoolExpr.compile, ← hsz1]
      have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs2 _
  | dyLe a b =>
    intro fuel regs out h
    simp only [BoolExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨ba, hba, hg1⟩ := DyExpr.compile_inv env a _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := DyExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨bb, hbb, hg2⟩ := DyExpr.compile_inv env b _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := DyExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.dyadic ba) := by rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast; rw [hg2] at hlast; simp only at hlast; cases hlast
      refine ⟨ba.certifiedLe bb, by simp [BoolExpr.eval, hba, hbb], ?_⟩
      simp only [BoolExpr.compile, ← hsz1]
      have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs2 _
  | dyStrictPos a =>
    intro fuel regs out h
    simp only [BoolExpr.compile] at h
    obtain ⟨regs1, _, hl1, hlast⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨ba, hba, hg1⟩ := DyExpr.compile_inv env a _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := DyExpr.compile_len a regs.size
    cases hf : fuel - (a.compile regs.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast; simp only [evalLoop, stepOp, hg1] at hlast; cases hlast
      refine ⟨ba.strictlyPos, by simp [BoolExpr.eval, hba], ?_⟩
      simp only [BoolExpr.compile]
      have hpos : (a.compile regs.size).2 + 1 = regs1.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs1 _
  | dyNonZero a =>
    intro fuel regs out h
    simp only [BoolExpr.compile] at h
    obtain ⟨regs1, _, hl1, hlast⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨ba, hba, hg1⟩ := DyExpr.compile_inv env a _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := DyExpr.compile_len a regs.size
    have hpos1 : (a.compile regs.size).2 + 1 = regs1.size := by omega
    cases hf : fuel - (a.compile regs.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f1 =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hg1] at hlast
      cases f1 with
      | zero => simp [evalLoop] at hlast
      | succ f2 =>
        simp only [evalLoop, stepOp] at hlast
        have hget_cz : (regs1.push (.bool ba.containsZero))[(a.compile regs.size).2 + 1]? =
            some (.bool ba.containsZero) := by
          rw [hpos1]; exact array_push_getElem?_eq regs1 _
        rw [hget_cz] at hlast
        simp only at hlast; cases hlast
        refine ⟨!ba.containsZero, by simp [BoolExpr.eval, hba], ?_⟩
        simp only [BoolExpr.compile]
        have hpos2 : (a.compile regs.size).2 + 2 = (regs1.push (.bool ba.containsZero)).size := by
          simp; omega
        rw [hpos2]; exact array_push_getElem?_eq _ _
  | and a b iha ihb =>
    intro fuel regs out h
    simp only [BoolExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := BoolExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨vb, hvb, hg2⟩ := ihb _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := BoolExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.bool va) := by rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast; rw [hg2] at hlast; simp only at hlast; cases hlast
      refine ⟨va && vb, by simp [BoolExpr.eval, hva, hvb], ?_⟩
      simp only [BoolExpr.compile, ← hsz1]
      have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs2 _
  | or a b iha ihb =>
    intro fuel regs out h
    simp only [BoolExpr.compile, List.append_assoc] at h
    obtain ⟨regs1, _, hl1, hrest⟩ := evalLoop_append_split env _ _ fuel regs out h
    obtain ⟨va, hva, hg1⟩ := iha _ regs regs1 hl1
    obtain ⟨hs1, _⟩ := evalLoop_size_and_pres env _ _ regs regs1 hl1
    have hlen1 := BoolExpr.compile_len a regs.size
    have hsz1 : regs1.size = (a.compile regs.size).2 + 1 := by omega
    rw [← hsz1] at hrest
    obtain ⟨regs2, _, hl2, hlast⟩ := evalLoop_append_split env _ _ _ regs1 out hrest
    obtain ⟨vb, hvb, hg2⟩ := ihb _ regs1 regs2 hl2
    obtain ⟨hs2, hp2⟩ := evalLoop_size_and_pres env _ _ regs1 regs2 hl2
    have hlen2 := BoolExpr.compile_len b regs1.size
    have hg1' : regs2[(a.compile regs.size).2]? = some (.bool va) := by rw [hp2 _ (by omega)]; exact hg1
    cases hf : fuel - (a.compile regs.size).1.length - (b.compile regs1.size).1.length with
    | zero => rw [hf] at hlast; simp [evalLoop] at hlast
    | succ f' =>
      rw [hf] at hlast
      simp only [evalLoop, stepOp, hsz1, hg1'] at hlast
      rw [← hsz1] at hlast; rw [hg2] at hlast; simp only at hlast; cases hlast
      refine ⟨va || vb, by simp [BoolExpr.eval, hva, hvb], ?_⟩
      simp only [BoolExpr.compile, ← hsz1]
      have hpos : (b.compile regs1.size).2 + 1 = regs2.size := by omega
      rw [hpos]; exact array_push_getElem?_eq regs2 _

/-- End-to-End Bytecode Soundness for `SBIR_EXACT_VM_V1`:
    If `evalVM` executes the compiled bytecode for ANY `BoolExpr` (covering all 31
    `VmOp` opcodes) and returns `some (.bool true)` under `VmEnvOk env sem`, then
    the exact mathematical proposition `e.Holds env sem` is guaranteed to hold! -/
theorem BoolExpr.evalVM_sound {env : VmEnv} {sem : SemEnv} (hok : VmEnvOk env sem)
    (e : BoolExpr) (fuel : Nat)
    (hvm : evalVM env (e.compile 0).1 fuel = some (.bool true)) :
    e.Holds env sem := by
  unfold evalVM at hvm
  cases hloop : evalLoop env (e.compile 0).1 fuel #[] with
  | none => rw [hloop] at hvm; cases hvm
  | some out =>
    rw [hloop] at hvm
    obtain ⟨v, hv, hget⟩ := BoolExpr.compile_inv env e fuel #[] out hloop
    obtain ⟨hsz, _⟩ := evalLoop_size_and_pres env (e.compile 0).1 fuel #[] out hloop
    have hlen := BoolExpr.compile_len e 0
    have hback : out.back? = out[out.size - 1]? := by simp [Array.back?]
    have hidx : out.size - 1 = (e.compile 0).2 := by simp at hsz hlen; omega
    dsimp only at hvm
    have hget0 : out[(e.compile 0).2]? = some (.bool v) := by
      simpa using hget
    rw [hback, hidx, hget0] at hvm
    injection hvm with hval
    injection hval with hvb
    rw [hvb] at hv
    exact BoolExpr.eval_sound hok e hv

/-! ### `CertGoal` Lowering to `BoolExpr` & `evalVM` Soundness -/

/-- Lower a `CertGoal` (for dyadic & conjunction goals) directly to `BoolExpr`. -/
def CertGoal.toBoolExpr? : CertGoal → Option BoolExpr
  | .dyLt a b => some (.dyLt a b)
  | .dyLe a b => some (.dyLe a b)
  | .dyPos a => some (.dyStrictPos a)
  | .bvClmulEq _ _ _ => none
  | .and p1 p2 => do pure (.and (← CertGoal.toBoolExpr? p1) (← CertGoal.toBoolExpr? p2))

theorem CertGoal.toBoolExpr_holds {env : VmEnv} {sem : SemEnv} :
    ∀ (g : CertGoal) (be : BoolExpr),
      CertGoal.toBoolExpr? g = some be → be.Holds env sem → g.Holds sem
  | .dyLt _ _, _, h, hh => by
    simp only [CertGoal.toBoolExpr?] at h; cases h; exact hh
  | .dyLe _ _, _, h, hh => by
    simp only [CertGoal.toBoolExpr?] at h; cases h; exact hh
  | .dyPos _, _, h, hh => by
    simp only [CertGoal.toBoolExpr?] at h; cases h; exact hh
  | .bvClmulEq _ _ _, _, h, _ => by
    simp only [CertGoal.toBoolExpr?] at h; cases h
  | .and p1 p2, _, h, hh => by
    simp only [CertGoal.toBoolExpr?, Bind.bind, Option.bind, Pure.pure] at h
    cases h1 : CertGoal.toBoolExpr? p1 with
    | none => rw [h1] at h; cases h
    | some b1 =>
      rw [h1] at h
      cases h2 : CertGoal.toBoolExpr? p2 with
      | none => rw [h2] at h; cases h
      | some b2 =>
        rw [h2] at h; cases h
        exact ⟨CertGoal.toBoolExpr_holds p1 b1 h1 hh.1,
               CertGoal.toBoolExpr_holds p2 b2 h2 hh.2⟩

/-- End-to-End `CertGoal` `evalVM` Soundness Theorem:
    if a `CertGoal` lowers to `BoolExpr` `be` and `evalVM` executes `be.compile 0` to
    `some (.bool true)` under `VmEnvOk env sem`, then `g.Holds sem` holds. -/
theorem CertGoal.evalVM_compile_sound {env : VmEnv} {sem : SemEnv} (hok : VmEnvOk env sem)
    (g : CertGoal) (be : BoolExpr) (fuel : Nat)
    (hcomp : CertGoal.toBoolExpr? g = some be)
    (hvm : evalVM env (be.compile 0).1 fuel = some (.bool true)) :
    g.Holds sem :=
  CertGoal.toBoolExpr_holds g be hcomp (BoolExpr.evalVM_sound hok be fuel hvm)

end ZeroFloat.Verify.EvalVMFull
