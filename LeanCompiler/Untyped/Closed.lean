import LeanCompiler.Untyped.Base

namespace LeanCompiler.Untyped.Closed

open LeanCompiler.Untyped.Base

inductive Primop (var : Type) : Type where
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

inductive Exp (var : Type) : Type where
  | EHalt : var → Exp var
  | Call : var → var → Exp var
  | Bind : Primop var → (var → Exp var) → Exp var
  | ECase : var → (var → Exp var) → (var → Exp var) → Exp var
  | EUncaught : var → Exp var

inductive Prog (var : Type) : Type where
  | Abs : (var → var → Exp var) → (var → Prog var) → Prog var
  | EBody : Exp var → Prog var

abbrev PrimopClosed : Type 1 := (var : Type) → Primop var
abbrev ExpClosed : Type 1 := (var : Type) → Exp var
abbrev ProgClosed : Type 1 := (var : Type) → Prog var

axiom arbitrary {α : Sort u} : α

noncomputable instance {var : Type} : Inhabited (Exp var) := ⟨.EHalt arbitrary⟩
instance {var : Type} : Inhabited (Primop var) := ⟨.Unit⟩
noncomputable instance {var : Type} : Inhabited (Prog var) := ⟨.EBody arbitrary⟩

inductive Val : Type where
  | VCont : Nat → Val
  | VUnit : Val
  | VPair : Val → Val → Val
  | VInl : Val → Val
  | VInr : Val → Val
  | VRef : Nat → Val
  | VBase : Base → Val
  deriving DecidableEq, Repr

abbrev ProgV : Type := Prog Val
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

inductive EvalP : Heap → PrimopV → Heap → Val → Prop where
  | EvalUnit : ∀ h,
      EvalP h .Unit h .VUnit

  | EvalPair : ∀ h v1 v2,
      EvalP h (.Pair v1 v2) h (.VPair v1 v2)
  | EvalFst : ∀ h v1 v2,
      EvalP h (.EFst (.VPair v1 v2)) h v1
  | EvalSnd : ∀ h v1 v2,
      EvalP h (.ESnd (.VPair v1 v2)) h v2

  | EvalInl : ∀ h v,
      EvalP h (.EInl v) h (.VInl v)
  | EvalInr : ∀ h v,
      EvalP h (.EInr v) h (.VInr v)

  | EvalNew : ∀ h v,
      EvalP h (.New v) (v :: h) (.VRef h.length)
  | EvalRead : ∀ h r v,
      lookup? h r = some v →
      EvalP h (.Read (.VRef r)) h v
  | EvalWrite : ∀ h r v,
      EvalP h (.Write (.VRef r) v) (updateAt h r v) .VUnit

  | EvalConst : ∀ h b,
      EvalP h (.Const b) h (.VBase b)
  | EvalEqT : ∀ h b,
      EvalP h (.Eq (.VBase b) (.VBase b)) h (.VInr .VUnit)
  | EvalEqF : ∀ h b1 b2,
      b1 ≠ b2 →
      EvalP h (.Eq (.VBase b1) (.VBase b2)) h (.VInl .VUnit)

inductive Result : Type where
  | Ans : Val → Result
  | Ex : Val → Result
  deriving DecidableEq, Repr

inductive Eval (s : Closures) : Heap → ExpV → Result → Prop where
  | EvalHalt : ∀ h v,
      Eval s h (.EHalt v) (.Ans v)
  | EvalApp : ∀ h1 l v (f : Closure) r,
      lookup? s l = some f →
      Eval s h1 (f (.VCont l) v) r →
      Eval s h1 (.Call (.VCont l) v) r

  | EvalBind : ∀ h1 p e h2 v1 v2,
      EvalP h1 p h2 v1 →
      Eval s h2 (e v1) v2 →
      Eval s h1 (.Bind p e) v2
  | EvalCaseL : ∀ h1 v e1 e2 r,
      Eval s h1 (e1 v) r →
      Eval s h1 (.ECase (.VInl v) e1 e2) r
  | EvalCaseR : ∀ h1 v e1 e2 r,
      Eval s h1 (e2 v) r →
      Eval s h1 (.ECase (.VInr v) e1 e2) r

  | EvalUncaught : ∀ h v,
      Eval s h (.EUncaught v) (.Ex v)

inductive EvalPr : Closures → ProgV → Result → Prop where
  | EvalBody : ∀ s e r,
      Eval s [] e r →
      EvalPr s (.EBody e) r
  | EvalAbs : ∀ s f pr r,
      EvalPr (f :: s) (pr (.VCont s.length)) r →
      EvalPr s (.Abs f pr) r

theorem evalP_det :
    ∀ {h1 p h2 v},
      EvalP h1 p h2 v →
        ∀ {h2' v'},
          EvalP h1 p h2' v' →
            h2 = h2' ∧ v = v' := by
  intro h1 p h2 v hEval1 h2' v' hEval2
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
  | EvalHalt h v =>
      intro r2 hEval2
      cases hEval2
      rfl
  | EvalApp h1 l v f r hLookup hCall ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalApp _ _ _ _ _ hLookup2 hCall2 =>
          rw [hLookup] at hLookup2
          cases hLookup2
          exact ih hCall2
  | EvalBind h1 p e h2 v1 v2 hPrim hCont ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalBind _ _ _ _ _ _ hPrim2 hCont2 =>
          rcases evalP_det hPrim hPrim2 with ⟨hh, hv⟩
          cases hh
          cases hv
          exact ih hCont2
  | EvalCaseL h1 v e1 e2 r hCase ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalCaseL _ _ _ _ _ hCase2 =>
          exact ih hCase2
  | EvalCaseR h1 v e1 e2 r hCase ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalCaseR _ _ _ _ _ hCase2 =>
          exact ih hCase2
  | EvalUncaught h v =>
      intro r2 hEval2
      cases hEval2
      rfl

theorem evalPr_det :
    ∀ {s p r1},
      EvalPr s p r1 →
        ∀ {r2},
          EvalPr s p r2 →
            r1 = r2 := by
  intro s p r1 hEval1
  induction hEval1 with
  | EvalBody s e r hEval =>
      intro r2 hEval2
      cases hEval2 with
      | EvalBody _ _ _ hEval2 =>
          exact eval_det hEval hEval2
  | EvalAbs s f pr r hEval ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalAbs _ _ _ _ hEval2 =>
          exact ih hEval2

abbrev EvalClosed (s : Closures) (h1 : Heap) (E : ExpClosed) (r : Result) : Prop :=
  Eval s h1 (E Val) r

abbrev EvalPClosed (h1 : Heap) (P : PrimopClosed) (h2 : Heap) (v : Val) : Prop :=
  EvalP h1 (P Val) h2 v

abbrev EvalPrClosed (s : Closures) (P : ProgClosed) (r : Result) : Prop :=
  EvalPr s (P Val) r

end LeanCompiler.Untyped.Closed
