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

@[simp] def lookupRev? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: xs, n =>
      if n = xs.length then
        some x
      else
        lookupRev? xs n

theorem lookupRev?_some_lt :
    ∀ {α : Type} {xs : List α} {n : Nat} {x : α},
      lookupRev? xs n = some x →
      n < xs.length := by
  intro α xs
  induction xs with
  | nil =>
      intro n x h
      simp [lookupRev?] at h
  | cons y ys ih =>
      intro n x h
      simp [lookupRev?] at h
      by_cases hEq : n = ys.length
      · simp [hEq]
      · have hRec : lookupRev? ys n = some x := by
          simpa [hEq] using h
        have hLt : n < ys.length := ih hRec
        exact Nat.lt_trans hLt (Nat.lt_succ_self ys.length)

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
      lookupRev? s l = some f →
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

section Equiv

variable {var1 var2 : Type}

inductive PrimopEquiv : List (var1 × var2) → Primop var1 → Primop var2 → Prop where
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
  | EqHalt : ∀ G v1 v2,
      (v1, v2) ∈ G →
      ExpEquiv G (.EHalt v1) (.EHalt v2)
  | EqUncaught : ∀ G v1 v2,
      (v1, v2) ∈ G →
      ExpEquiv G (.EUncaught v1) (.EUncaught v2)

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

inductive ProgEquiv : List (var1 × var2) → Prog var1 → Prog var2 → Prop where
  | EqBody : ∀ G e1 e2,
      ExpEquiv G e1 e2 →
      ProgEquiv G (.EBody e1) (.EBody e2)
  | EqAbs : ∀ G f1 f2 pr1 pr2,
      (∀ F1 F2 v1 v2, ExpEquiv ((F1, F2) :: (v1, v2) :: G) (f1 F1 v1) (f2 F2 v2)) →
      (∀ v1 v2, ProgEquiv ((v1, v2) :: G) (pr1 v1) (pr2 v2)) →
      ProgEquiv G (.Abs f1 pr1) (.Abs f2 pr2)

end Equiv

def ProgWf (P : ProgClosed) : Prop :=
  ∀ var1 var2, ProgEquiv (var1 := var1) (var2 := var2) [] (P var1) (P var2)

class ProgParametricity (P : ProgClosed) : Prop where
  closed :
    ∀ var1 var2, ProgEquiv (var1 := var1) (var2 := var2) [] (P var1) (P var2)

theorem progEquivClosed {P : ProgClosed} [ProgParametricity P] :
    ∀ var1 var2, ProgEquiv (var1 := var1) (var2 := var2) [] (P var1) (P var2) :=
  ProgParametricity.closed

end LeanCompiler.Untyped.Closed
