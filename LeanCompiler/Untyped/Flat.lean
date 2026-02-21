import LeanCompiler.Untyped.Base

namespace LeanCompiler.Untyped.Flat

open LeanCompiler.Untyped.Base

inductive Var : Type where
  | Slot : Nat → Var
  | FuncVar : Nat → Var
  deriving DecidableEq, Repr, Inhabited

inductive Primop : Type where
  | Unit : Primop
  | Pair : Var → Var → Primop
  | EFst : Var → Primop
  | ESnd : Var → Primop
  | EInl : Var → Primop
  | EInr : Var → Primop
  | New : Var → Primop
  | Read : Var → Primop
  | Write : Var → Var → Primop
  | Const : Base → Primop
  | Eq : Var → Var → Primop
  deriving DecidableEq, Repr, Inhabited

inductive Exp : Type where
  | EHalt : Var → Exp
  | Call : Var → Var → Exp
  | Assign : Nat → Primop → Exp → Exp
  | ECase : Var → Nat → Exp → Nat → Exp → Exp
  | EUncaught : Var → Exp
  deriving DecidableEq, Repr, Inhabited

structure Func : Type where
  nslots : Nat
  body : Exp
  deriving DecidableEq, Repr, Inhabited

structure Prog : Type where
  funcs : List Func
  nslots : Nat
  body : Exp
  deriving DecidableEq, Repr, Inhabited

inductive Val : Type where
  | VProc : Nat → Val
  | VUnit : Val
  | VPair : Val → Val → Val
  | VInl : Val → Val
  | VInr : Val → Val
  | VRef : Nat → Val
  | VBase : Base → Val
  deriving DecidableEq, Repr, Inhabited

@[simp] def updateAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: updateAt xs n v

@[simp] def lookup? {α : Type} (xs : List α) (n : Nat) : Option α :=
  xs[n]?

@[simp] def get (slots : List (Option Val)) (x : Var) : Option Val :=
  match x with
  | .Slot f =>
      match lookup? slots f with
      | some o => o
      | none => none
  | .FuncVar f => some (.VProc f)

inductive EvalP (slots : List (Option Val)) : List Val → Primop → List Val → Val → Prop where
  | EvalUnit : ∀ h,
      EvalP slots h .Unit h .VUnit

  | EvalPair : ∀ h x1 x2 v1 v2,
      get slots x1 = some v1 →
      get slots x2 = some v2 →
      EvalP slots h (.Pair x1 x2) h (.VPair v1 v2)
  | EvalFst : ∀ h x v1 v2,
      get slots x = some (.VPair v1 v2) →
      EvalP slots h (.EFst x) h v1
  | EvalSnd : ∀ h x v1 v2,
      get slots x = some (.VPair v1 v2) →
      EvalP slots h (.ESnd x) h v2

  | EvalInl : ∀ h x v,
      get slots x = some v →
      EvalP slots h (.EInl x) h (.VInl v)
  | EvalInr : ∀ h x v,
      get slots x = some v →
      EvalP slots h (.EInr x) h (.VInr v)

  | EvalNew : ∀ h x v,
      get slots x = some v →
      EvalP slots h (.New x) (v :: h) (.VRef h.length)
  | EvalRead : ∀ h x l v,
      get slots x = some (.VRef l) →
      lookup? h l = some v →
      EvalP slots h (.Read x) h v
  | EvalWrite : ∀ h x1 x2 l v,
      get slots x1 = some (.VRef l) →
      get slots x2 = some v →
      EvalP slots h (.Write x1 x2) (updateAt h l v) .VUnit

  | EvalConst : ∀ h b,
      EvalP slots h (.Const b) h (.VBase b)
  | EvalEqT : ∀ h x1 x2 b,
      get slots x1 = some (.VBase b) →
      get slots x2 = some (.VBase b) →
      EvalP slots h (.Eq x1 x2) h (.VInr .VUnit)
  | EvalEqF : ∀ h x1 x2 b1 b2,
      get slots x1 = some (.VBase b1) →
      get slots x2 = some (.VBase b2) →
      b1 ≠ b2 →
      EvalP slots h (.Eq x1 x2) h (.VInl .VUnit)

@[simp] def filler : Nat → List (Option Val)
  | 0 => []
  | n + 1 => none :: filler n

inductive Result : Type where
  | Ans : Val → Result
  | Ex : Val → Result
  deriving DecidableEq, Repr, Inhabited

inductive Eval (funcs : List Func) : List Val → List (Option Val) → Exp → Result → Prop where
  | EvalHalt : ∀ h sls x v,
      get sls x = some v →
      Eval funcs h sls (.EHalt x) (.Ans v)
  | EvalCall : ∀ h sls f fn fc x xv r,
      get sls f = some (.VProc fn) →
      get sls x = some xv →
      lookup? funcs fn = some fc →
      Eval funcs h
        (filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn), some xv])
        fc.body r →
      Eval funcs h sls (.Call f x) r
  | EvalAssign : ∀ sls h1 p h2 v sl e r,
      EvalP sls h1 p h2 v →
      sl < sls.length →
      Eval funcs h2 (updateAt sls sl (some v)) e r →
      Eval funcs h1 sls (.Assign sl p e) r
  | EvalCaseL : ∀ sls x v h sl1 e1 r sl2 e2,
      get sls x = some (.VInl v) →
      sl1 < sls.length →
      Eval funcs h (updateAt sls sl1 (some v)) e1 r →
      Eval funcs h sls (.ECase x sl1 e1 sl2 e2) r
  | EvalCaseR : ∀ sls x v h sl1 e1 r sl2 e2,
      get sls x = some (.VInr v) →
      sl2 < sls.length →
      Eval funcs h (updateAt sls sl2 (some v)) e2 r →
      Eval funcs h sls (.ECase x sl1 e1 sl2 e2) r
  | EvalUncaught : ∀ h sls x v,
      get sls x = some v →
      Eval funcs h sls (.EUncaught x) (.Ex v)

def evalPr (pr : Prog) (r : Result) : Prop :=
  Eval pr.funcs [] (filler pr.nslots) pr.body r

end LeanCompiler.Untyped.Flat
