import LeanCompiler.Untyped.Base

namespace LeanCompiler.Untyped.CPS

open LeanCompiler.Untyped.Base

mutual
  inductive Exp (var : Type) : Type where
    | EHalt : var → Exp var
    | Call : var → var → Exp var
    | Bind : Primop var → (var → Exp var) → Exp var
    | ECase : var → (var → Exp var) → (var → Exp var) → Exp var
    | EUncaught : var → Exp var

  inductive Primop (var : Type) : Type where
    | Abs : (var → var → Exp var) → Primop var
    | Unit : Primop var
    | Pair : var → var → Primop var
    | EFst : var → Primop var
    | ESnd : var → Primop var
    | EInl : var → Primop var
    | EInr : var → Primop var
    | New : var → Primop var
    | Read : var → Primop var
    | Write : var → var → Primop var
    | Const : Base → Primop var
    | Eq : var → var → Primop var
end

abbrev ExpClosed : Type 1 := (var : Type) → Exp var
abbrev PrimopClosed : Type 1 := (var : Type) → Primop var

axiom arbitrary {α : Sort u} : α

noncomputable instance {var : Type} : Inhabited (Exp var) := ⟨.EHalt arbitrary⟩
instance {var : Type} : Inhabited (Primop var) := ⟨.Unit⟩

inductive Val : Type where
  | VCont : Nat → Val
  | VUnit : Val
  | VPair : Val → Val → Val
  | VInl : Val → Val
  | VInr : Val → Val
  | VRef : Nat → Val
  | VBase : Base → Val
  deriving DecidableEq, Repr

abbrev ExpV : Type := Exp Val
abbrev PrimopV : Type := Primop Val
abbrev Closure : Type := Val → Val → ExpV
abbrev Closures : Type := List Closure
abbrev Heap : Type := List Val

@[simp] def updateAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: updateAt xs n v

@[simp] def lookup? {α : Type} (xs : List α) (n : Nat) : Option α :=
  xs[n]?

/--
Closure lookup indexed from the end of the list (matching LambdaTamer `grab`).
This keeps continuation labels stable when new closures are pushed at the head.
-/
@[simp] def lookupClosure? : Closures → Nat → Option Closure
  | [], _ => none
  | f :: s, l =>
      if l = s.length then
        some f
      else
        lookupClosure? s l

inductive Result : Type where
  | Ans : Val → Result
  | Ex : Val → Result
  deriving DecidableEq, Repr

inductive EvalP : Closures → Heap → PrimopV → Closures → Heap → Val → Prop where
  | EvalAbs : ∀ s h e1,
      EvalP s h (.Abs e1) (e1 :: s) h (.VCont s.length)

  | EvalUnit : ∀ s h,
      EvalP s h .Unit s h .VUnit

  | EvalPair : ∀ s h v1 v2,
      EvalP s h (.Pair v1 v2) s h (.VPair v1 v2)
  | EvalFst : ∀ s h v1 v2,
      EvalP s h (.EFst (.VPair v1 v2)) s h v1
  | EvalSnd : ∀ s h v1 v2,
      EvalP s h (.ESnd (.VPair v1 v2)) s h v2

  | EvalInl : ∀ s h v,
      EvalP s h (.EInl v) s h (.VInl v)
  | EvalInr : ∀ s h v,
      EvalP s h (.EInr v) s h (.VInr v)

  | EvalNew : ∀ s h v,
      EvalP s h (.New v) s (v :: h) (.VRef h.length)
  | EvalRead : ∀ s h r v,
      lookup? h r = some v →
      EvalP s h (.Read (.VRef r)) s h v
  | EvalWrite : ∀ s h r v,
      EvalP s h (.Write (.VRef r) v) s (updateAt h r v) .VUnit

  | EvalConst : ∀ s h b,
      EvalP s h (.Const b) s h (.VBase b)
  | EvalEqT : ∀ s h b,
      EvalP s h (.Eq (.VBase b) (.VBase b)) s h (.VInr .VUnit)
  | EvalEqF : ∀ s h b1 b2,
      b1 ≠ b2 →
      EvalP s h (.Eq (.VBase b1) (.VBase b2)) s h (.VInl .VUnit)

inductive Eval : Closures → Heap → ExpV → Result → Prop where
  | EvalHalt : ∀ s h v,
      Eval s h (.EHalt v) (.Ans v)
  | EvalApp : ∀ s1 h1 l v1 (f : Closure) v2,
      lookupClosure? s1 l = some f →
      Eval s1 h1 (f (.VCont l) v1) v2 →
      Eval s1 h1 (.Call (.VCont l) v1) v2

  | EvalBind : ∀ s1 h1 p e s2 h2 v1 v2,
      EvalP s1 h1 p s2 h2 v1 →
      Eval s2 h2 (e v1) v2 →
      Eval s1 h1 (.Bind p e) v2
  | EvalCaseL : ∀ s1 h1 v e1 e2 r,
      Eval s1 h1 (e1 v) r →
      Eval s1 h1 (.ECase (.VInl v) e1 e2) r
  | EvalCaseR : ∀ s1 h1 v e1 e2 r,
      Eval s1 h1 (e2 v) r →
      Eval s1 h1 (.ECase (.VInr v) e1 e2) r

  | EvalUncaught : ∀ s h v,
      Eval s h (.EUncaught v) (.Ex v)

theorem evalP_det :
    ∀ {s1 h1 p s2 h2 v},
      EvalP s1 h1 p s2 h2 v →
        ∀ {s2' h2' v'},
          EvalP s1 h1 p s2' h2' v' →
            s2 = s2' ∧ h2 = h2' ∧ v = v' := by
  intro s1 h1 p s2 h2 v hEval1 s2' h2' v' hEval2
  cases hEval1 <;> cases hEval2 <;> simp at *
  case EvalRead.EvalRead hLookup hLookup2 =>
    rw [hLookup] at hLookup2
    cases hLookup2
    simp

theorem eval_det :
  ∀ {s h e r1},
    Eval s h e r1 →
      ∀ {r2},
        Eval s h e r2 →
          r1 = r2 := by
  intro s h e r1 hEval1
  induction hEval1 with
  | EvalHalt s h v =>
      intro r2 hEval2
      cases hEval2
      rfl
  | EvalApp s1 h1 l v1 f v2 hLookup hCall ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalApp _ _ _ _ _ _ hLookup2 hCall2 =>
          rw [hLookup] at hLookup2
          cases hLookup2
          exact ih hCall2
  | EvalBind s1 h1 p e s2 h2 v1 v2 hPrim hCont ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalBind _ _ _ _ _ _ _ _ hPrim2 hCont2 =>
          rcases evalP_det hPrim hPrim2 with ⟨hs, hh, hv⟩
          cases hs
          cases hh
          cases hv
          exact ih hCont2
  | EvalCaseL s1 h1 v e1 e2 r hCase ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalCaseL _ _ _ _ _ _ hCase2 =>
          exact ih hCase2
  | EvalCaseR s1 h1 v e1 e2 r hCase ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalCaseR _ _ _ _ _ _ hCase2 =>
          exact ih hCase2
  | EvalUncaught s h v =>
      intro r2 hEval2
      cases hEval2
      rfl

section Equiv

variable {var1 var2 : Type}

mutual
  inductive PrimopEquiv : List (var1 × var2) → Primop var1 → Primop var2 → Prop where
    | EqAbs : ∀ G f1 f2,
        (∀ F1 F2 v1 v2, ExpEquiv ((F1, F2) :: (v1, v2) :: G) (f1 F1 v1) (f2 F2 v2)) →
        PrimopEquiv G (.Abs f1) (.Abs f2)

    | EqUnit : ∀ G,
        PrimopEquiv G .Unit .Unit

    | EqPair : ∀ G x y x' y',
        (x, x') ∈ G →
        (y, y') ∈ G →
        PrimopEquiv G (.Pair x y) (.Pair x' y')
    | EqFst : ∀ G v v',
        (v, v') ∈ G →
        PrimopEquiv G (.EFst v) (.EFst v')
    | EqSnd : ∀ G v v',
        (v, v') ∈ G →
        PrimopEquiv G (.ESnd v) (.ESnd v')

    | EqInl : ∀ G v v',
        (v, v') ∈ G →
        PrimopEquiv G (.EInl v) (.EInl v')
    | EqInr : ∀ G v v',
        (v, v') ∈ G →
        PrimopEquiv G (.EInr v) (.EInr v')

    | EqNew : ∀ G v1 v2,
        (v1, v2) ∈ G →
        PrimopEquiv G (.New v1) (.New v2)
    | EqRead : ∀ G v1 v2,
        (v1, v2) ∈ G →
        PrimopEquiv G (.Read v1) (.Read v2)
    | EqWrite : ∀ G v1 v1' v2 v2',
        (v1, v2) ∈ G →
        (v1', v2') ∈ G →
        PrimopEquiv G (.Write v1 v1') (.Write v2 v2')

    | EqConst : ∀ G b,
        PrimopEquiv G (.Const b) (.Const b)
    | EqEq : ∀ G v1 v1' v2 v2',
        (v1, v2) ∈ G →
        (v1', v2') ∈ G →
        PrimopEquiv G (.Eq v1 v1') (.Eq v2 v2')

  inductive ExpEquiv : List (var1 × var2) → Exp var1 → Exp var2 → Prop where
    | EqHalt : ∀ G v v',
        (v, v') ∈ G →
        ExpEquiv G (.EHalt v) (.EHalt v')
    | EqUncaught : ∀ G v v',
        (v, v') ∈ G →
        ExpEquiv G (.EUncaught v) (.EUncaught v')

    | EqBind : ∀ G p1 p2 e1 e2,
        PrimopEquiv G p1 p2 →
        (∀ v1 v2, ExpEquiv ((v1, v2) :: G) (e1 v1) (e2 v2)) →
        ExpEquiv G (.Bind p1 e1) (.Bind p2 e2)

    | EqApp : ∀ G f1 x1 f2 x2,
        (f1, f2) ∈ G →
        (x1, x2) ∈ G →
        ExpEquiv G (.Call f1 x1) (.Call f2 x2)

    | EqCase : ∀ G v v' e1 e1' e2 e2',
        (v, v') ∈ G →
        (∀ v1 v2, ExpEquiv ((v1, v2) :: G) (e1 v1) (e1' v2)) →
        (∀ v1 v2, ExpEquiv ((v1, v2) :: G) (e2 v1) (e2' v2)) →
        ExpEquiv G (.ECase v e1 e2) (.ECase v' e1' e2')
end

end Equiv

def ExpWf (E : ExpClosed) : Prop :=
  ∀ var1 var2, ExpEquiv (var1 := var1) (var2 := var2) [] (E var1) (E var2)

end LeanCompiler.Untyped.CPS
