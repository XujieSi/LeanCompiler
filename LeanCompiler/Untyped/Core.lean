import LeanCompiler.Untyped.Base
import LeanCompiler.Untyped.TailList

namespace LeanCompiler.Untyped.Core

open LeanCompiler.Untyped.Base

inductive Exp (var : Type) : Type where
  | Var : var → Exp var
  | App : Exp var → Exp var → Exp var
  | Abs : (var → var → Exp var) → Exp var
  | ELet : Exp var → (var → Exp var) → Exp var
  | Unit : Exp var
  | Pair : Exp var → Exp var → Exp var
  | EFst : Exp var → Exp var
  | ESnd : Exp var → Exp var
  | EInl : Exp var → Exp var
  | EInr : Exp var → Exp var
  | ECase : Exp var → (var → Exp var) → (var → Exp var) → Exp var
  | New : Exp var → Exp var
  | Read : Exp var → Exp var
  | Write : Exp var → Exp var → Exp var
  | EThrow : Exp var → Exp var
  | ECatch : Exp var → (var → Exp var) → Exp var
  | Const : Base → Exp var
  | Eq : Exp var → Exp var → Exp var

/- 
Scoped surface syntax for untyped Core expressions (close to the original Coq notations).
Enable with:
`open scoped LeanCompiler.Untyped.Core.Syntax`
-/
namespace Syntax

scoped prefix:max "#" => Exp.Var
scoped infixl:77 " @ " => Exp.App
scoped notation "()" => Exp.Unit
scoped notation "[< " e1 " , " e2 " >]" => Exp.Pair e1 e2
scoped notation "Fst " e => Exp.EFst e
scoped notation "Snd " e => Exp.ESnd e
scoped notation "Inl " e => Exp.EInl e
scoped notation "Inr " e => Exp.EInr e
scoped notation "Ref " e => Exp.New e
scoped prefix:71 "!" => Exp.Read
scoped infix:71 " ::= " => Exp.Write
scoped notation "Throw " e => Exp.EThrow e
scoped prefix:71 "^^" => Exp.Const
scoped infix:71 " == " => Exp.Eq

scoped syntax:81 "Fun " ident " => " term : term
scoped syntax:81 "Fix " ident " , " ident " => " term : term
scoped syntax:81 "Let " ident " := " term " in " term : term
scoped syntax:80 "Case " term " Of " ident " => " term " | " ident " => " term : term
scoped syntax:80 term " Catch " ident " => " term : term

scoped macro_rules
  | `(Fun $x:ident => $e:term) =>
      `(Exp.Abs (fun _ $x => $e))
  | `(Fix $F:ident , $x:ident => $e:term) =>
      `(Exp.Abs (fun $F $x => $e))
  | `(Let $x:ident := $e1:term in $e2:term) =>
      `(Exp.ELet $e1 (fun $x => $e2))
  | `(Case $e:term Of $x:ident => $e1:term | $y:ident => $e2:term) =>
      `(Exp.ECase $e (fun $x => $e1) (fun $y => $e2))
  | `($e1:term Catch $x:ident => $e2:term) =>
      `(Exp.ECatch $e1 (fun $x => $e2))

end Syntax

abbrev ExpClosed : Type 1 := (var : Type) → Exp var

inductive Val : Type where
  | VFunc : Nat → Val
  | VUnit : Val
  | VPair : Val → Val → Val
  | VInl : Val → Val
  | VInr : Val → Val
  | VRef : Nat → Val
  | VBase : Base → Val
  deriving DecidableEq, Repr

abbrev ExpV : Type := Exp Val
abbrev Closure : Type := Val → Val → ExpV
abbrev Closures : Type := List Closure
abbrev Heap : Type := List Val

abbrev updateAt {α : Type} := TailList.updateAt (α := α)
abbrev lookup? {α : Type} := TailList.lookup? (α := α)

/--
Closure lookup indexed from the end of the list (matching LambdaTamer `grab`).
This keeps function labels stable when new closures are pushed at the head.
-/
abbrev lookupClosure? : Closures → Nat → Option Closure := TailList.lookup?

inductive Result : Type where
  | Ans : Val → Result
  | Ex : Val → Result
  deriving DecidableEq, Repr

inductive Eval : Closures → Heap → ExpV → Closures → Heap → Result → Prop where
  | EvalVar : ∀ s h v,
      Eval s h (.Var v) s h (.Ans v)

  | EvalApp : ∀ e1 e2 s1 h1 s2 h2 l (f : Closure) s3 h3 v1 s4 h4 v2,
      Eval s1 h1 e1 s2 h2 (.Ans (.VFunc l)) →
      lookupClosure? s2 l = some f →
      Eval s2 h2 e2 s3 h3 (.Ans v1) →
      Eval s3 h3 (f (.VFunc l) v1) s4 h4 v2 →
      Eval s1 h1 (.App e1 e2) s4 h4 v2
  | EvalAppEx1 : ∀ e1 e2 s1 h1 s2 h2 v,
      Eval s1 h1 e1 s2 h2 (.Ex v) →
      Eval s1 h1 (.App e1 e2) s2 h2 (.Ex v)
  | EvalAppEx2 : ∀ e1 e2 s1 h1 s2 h2 l s3 h3 v,
      Eval s1 h1 e1 s2 h2 (.Ans (.VFunc l)) →
      Eval s2 h2 e2 s3 h3 (.Ex v) →
      Eval s1 h1 (.App e1 e2) s3 h3 (.Ex v)

  | EvalAbs : ∀ s h e1,
      Eval s h (.Abs e1) (e1 :: s) h (.Ans (.VFunc s.length))

  | EvalLet : ∀ s1 h1 e1 s2 h2 v s3 h3 e2 r,
      Eval s1 h1 e1 s2 h2 (.Ans v) →
      Eval s2 h2 (e2 v) s3 h3 r →
      Eval s1 h1 (.ELet e1 e2) s3 h3 r
  | EvalLetEx : ∀ s1 h1 e1 s2 h2 v e2,
      Eval s1 h1 e1 s2 h2 (.Ex v) →
      Eval s1 h1 (.ELet e1 e2) s2 h2 (.Ex v)

  | EvalPair : ∀ s1 h1 e1 s2 h2 v1 e2 s3 h3 v2,
      Eval s1 h1 e1 s2 h2 (.Ans v1) →
      Eval s2 h2 e2 s3 h3 (.Ans v2) →
      Eval s1 h1 (.Pair e1 e2) s3 h3 (.Ans (.VPair v1 v2))
  | EvalPairEx1 : ∀ s1 h1 e1 s2 h2 v e2,
      Eval s1 h1 e1 s2 h2 (.Ex v) →
      Eval s1 h1 (.Pair e1 e2) s2 h2 (.Ex v)
  | EvalPairEx2 : ∀ s1 h1 e1 s2 h2 v1 e2 s3 h3 v2,
      Eval s1 h1 e1 s2 h2 (.Ans v1) →
      Eval s2 h2 e2 s3 h3 (.Ex v2) →
      Eval s1 h1 (.Pair e1 e2) s3 h3 (.Ex v2)

  | EvalUnit : ∀ s h,
      Eval s h .Unit s h (.Ans .VUnit)

  | EvalFst : ∀ s1 h1 e s2 h2 v1 v2,
      Eval s1 h1 e s2 h2 (.Ans (.VPair v1 v2)) →
      Eval s1 h1 (.EFst e) s2 h2 (.Ans v1)
  | EvalFstEx : ∀ s1 h1 e s2 h2 v,
      Eval s1 h1 e s2 h2 (.Ex v) →
      Eval s1 h1 (.EFst e) s2 h2 (.Ex v)
  | EvalSnd : ∀ s1 h1 e s2 h2 v1 v2,
      Eval s1 h1 e s2 h2 (.Ans (.VPair v1 v2)) →
      Eval s1 h1 (.ESnd e) s2 h2 (.Ans v2)
  | EvalSndEx : ∀ s1 h1 e s2 h2 v,
      Eval s1 h1 e s2 h2 (.Ex v) →
      Eval s1 h1 (.ESnd e) s2 h2 (.Ex v)

  | EvalInl : ∀ s1 h1 e s2 h2 v,
      Eval s1 h1 e s2 h2 (.Ans v) →
      Eval s1 h1 (.EInl e) s2 h2 (.Ans (.VInl v))
  | EvalInlEx : ∀ s1 h1 e s2 h2 v,
      Eval s1 h1 e s2 h2 (.Ex v) →
      Eval s1 h1 (.EInl e) s2 h2 (.Ex v)
  | EvalInr : ∀ s1 h1 e s2 h2 v,
      Eval s1 h1 e s2 h2 (.Ans v) →
      Eval s1 h1 (.EInr e) s2 h2 (.Ans (.VInr v))
  | EvalInrEx : ∀ s1 h1 e s2 h2 v,
      Eval s1 h1 e s2 h2 (.Ex v) →
      Eval s1 h1 (.EInr e) s2 h2 (.Ex v)

  | EvalCaseL : ∀ s1 h1 e e1 e2 s2 h2 v s3 h3 r,
      Eval s1 h1 e s2 h2 (.Ans (.VInl v)) →
      Eval s2 h2 (e1 v) s3 h3 r →
      Eval s1 h1 (.ECase e e1 e2) s3 h3 r
  | EvalCaseR : ∀ s1 h1 e e1 e2 s2 h2 v s3 h3 r,
      Eval s1 h1 e s2 h2 (.Ans (.VInr v)) →
      Eval s2 h2 (e2 v) s3 h3 r →
      Eval s1 h1 (.ECase e e1 e2) s3 h3 r
  | EvalCaseEx : ∀ s1 h1 e e1 e2 s2 h2 v,
      Eval s1 h1 e s2 h2 (.Ex v) →
      Eval s1 h1 (.ECase e e1 e2) s2 h2 (.Ex v)

  | EvalNew : ∀ s1 h1 e s2 h2 v,
      Eval s1 h1 e s2 h2 (.Ans v) →
      Eval s1 h1 (.New e) s2 (v :: h2) (.Ans (.VRef h2.length))
  | EvalNewEx : ∀ s1 h1 e s2 h2 v,
      Eval s1 h1 e s2 h2 (.Ex v) →
      Eval s1 h1 (.New e) s2 h2 (.Ex v)

  | EvalRead : ∀ s1 h1 e s2 h2 r v,
      Eval s1 h1 e s2 h2 (.Ans (.VRef r)) →
      lookup? h2 r = some v →
      Eval s1 h1 (.Read e) s2 h2 (.Ans v)
  | EvalReadEx : ∀ s1 h1 e s2 h2 v,
      Eval s1 h1 e s2 h2 (.Ex v) →
      Eval s1 h1 (.Read e) s2 h2 (.Ex v)

  | EvalWrite : ∀ s1 h1 e1 s2 h2 e2 r s3 h3 v,
      Eval s1 h1 e1 s2 h2 (.Ans (.VRef r)) →
      Eval s2 h2 e2 s3 h3 (.Ans v) →
      Eval s1 h1 (.Write e1 e2) s3 (updateAt h3 r v) (.Ans .VUnit)
  | EvalWriteEx1 : ∀ s1 h1 e1 s2 h2 e2 v,
      Eval s1 h1 e1 s2 h2 (.Ex v) →
      Eval s1 h1 (.Write e1 e2) s2 h2 (.Ex v)
  | EvalWriteEx2 : ∀ s1 h1 e1 s2 h2 e2 r s3 h3 v,
      Eval s1 h1 e1 s2 h2 (.Ans (.VRef r)) →
      Eval s2 h2 e2 s3 h3 (.Ex v) →
      Eval s1 h1 (.Write e1 e2) s3 h3 (.Ex v)

  | EvalThrow : ∀ s1 h1 e1 s2 h2 v,
      Eval s1 h1 e1 s2 h2 (.Ans v) →
      Eval s1 h1 (.EThrow e1) s2 h2 (.Ex v)
  | EvalThrowEx : ∀ s1 h1 e1 s2 h2 v,
      Eval s1 h1 e1 s2 h2 (.Ex v) →
      Eval s1 h1 (.EThrow e1) s2 h2 (.Ex v)

  | EvalCatch : ∀ s1 h1 e1 s2 h2 v e2,
      Eval s1 h1 e1 s2 h2 (.Ans v) →
      Eval s1 h1 (.ECatch e1 e2) s2 h2 (.Ans v)
  | EvalCatchEx : ∀ s1 h1 e1 s2 h2 v e2 s3 h3 r,
      Eval s1 h1 e1 s2 h2 (.Ex v) →
      Eval s2 h2 (e2 v) s3 h3 r →
      Eval s1 h1 (.ECatch e1 e2) s3 h3 r

  | EvalConst : ∀ s h b,
      Eval s h (.Const b) s h (.Ans (.VBase b))

  | EvalEqT : ∀ s1 h1 e1 s2 h2 e2 b s3 h3,
      Eval s1 h1 e1 s2 h2 (.Ans (.VBase b)) →
      Eval s2 h2 e2 s3 h3 (.Ans (.VBase b)) →
      Eval s1 h1 (.Eq e1 e2) s3 h3 (.Ans (.VInr .VUnit))
  | EvalEqF : ∀ s1 h1 e1 s2 h2 e2 b1 s3 h3 b2,
      Eval s1 h1 e1 s2 h2 (.Ans (.VBase b1)) →
      Eval s2 h2 e2 s3 h3 (.Ans (.VBase b2)) →
      b1 ≠ b2 →
      Eval s1 h1 (.Eq e1 e2) s3 h3 (.Ans (.VInl .VUnit))
  | EvalEqEx1 : ∀ s1 h1 e1 s2 h2 e2 v,
      Eval s1 h1 e1 s2 h2 (.Ex v) →
      Eval s1 h1 (.Eq e1 e2) s2 h2 (.Ex v)
  | EvalEqEx2 : ∀ s1 h1 e1 s2 h2 e2 b s3 h3 v,
      Eval s1 h1 e1 s2 h2 (.Ans (.VBase b)) →
      Eval s2 h2 e2 s3 h3 (.Ex v) →
      Eval s1 h1 (.Eq e1 e2) s3 h3 (.Ex v)

abbrev Ctxt (var1 var2 : Type) : Type := List (var1 × var2)

inductive ExpEquiv {var1 var2 : Type} : Ctxt var1 var2 → Exp var1 → Exp var2 → Prop where
  | EqVar : ∀ {G v1 v2},
      (v1, v2) ∈ G →
      ExpEquiv G (.Var v1) (.Var v2)

  | EqApp : ∀ {G f1 x1 f2 x2},
      ExpEquiv G f1 f2 →
      ExpEquiv G x1 x2 →
      ExpEquiv G (.App f1 x1) (.App f2 x2)
  | EqAbs : ∀ {G f1 f2},
      (∀ F1 F2 v1 v2, ExpEquiv ((v1, v2) :: (F1, F2) :: G) (f1 F1 v1) (f2 F2 v2)) →
      ExpEquiv G (.Abs f1) (.Abs f2)

  | EqLet : ∀ {G f1 x1 f2 x2},
      ExpEquiv G f1 f2 →
      (∀ v1 v2, ExpEquiv ((v1, v2) :: G) (x1 v1) (x2 v2)) →
      ExpEquiv G (.ELet f1 x1) (.ELet f2 x2)

  | EqUnit : ∀ {G},
      ExpEquiv G .Unit .Unit

  | EqPair : ∀ {G x1 y1 x2 y2},
      ExpEquiv G x1 x2 →
      ExpEquiv G y1 y2 →
      ExpEquiv G (.Pair x1 y1) (.Pair x2 y2)
  | EqFst : ∀ {G e1 e2},
      ExpEquiv G e1 e2 →
      ExpEquiv G (.EFst e1) (.EFst e2)
  | EqSnd : ∀ {G e1 e2},
      ExpEquiv G e1 e2 →
      ExpEquiv G (.ESnd e1) (.ESnd e2)

  | EqInl : ∀ {G e1 e2},
      ExpEquiv G e1 e2 →
      ExpEquiv G (.EInl e1) (.EInl e2)
  | EqInr : ∀ {G e1 e2},
      ExpEquiv G e1 e2 →
      ExpEquiv G (.EInr e1) (.EInr e2)
  | EqCase : ∀ {G e e' e1 e1' e2 e2'},
      ExpEquiv G e e' →
      (∀ v1 v2, ExpEquiv ((v1, v2) :: G) (e1 v1) (e1' v2)) →
      (∀ v1 v2, ExpEquiv ((v1, v2) :: G) (e2 v1) (e2' v2)) →
      ExpEquiv G (.ECase e e1 e2) (.ECase e' e1' e2')

  | EqNew : ∀ {G e1 e2},
      ExpEquiv G e1 e2 →
      ExpEquiv G (.New e1) (.New e2)
  | EqRead : ∀ {G e1 e2},
      ExpEquiv G e1 e2 →
      ExpEquiv G (.Read e1) (.Read e2)
  | EqWrite : ∀ {G e1 e2 e1' e2'},
      ExpEquiv G e1 e2 →
      ExpEquiv G e1' e2' →
      ExpEquiv G (.Write e1 e1') (.Write e2 e2')

  | EqThrow : ∀ {G e1 e2},
      ExpEquiv G e1 e2 →
      ExpEquiv G (.EThrow e1) (.EThrow e2)
  | EqCatch : ∀ {G e1 e2 e1' e2'},
      ExpEquiv G e1 e1' →
      (∀ v1 v2, ExpEquiv ((v1, v2) :: G) (e2 v1) (e2' v2)) →
      ExpEquiv G (.ECatch e1 e2) (.ECatch e1' e2')

  | EqConst : ∀ {G b},
      ExpEquiv G (.Const b) (.Const b)
  | EqEq : ∀ {G e1 e2 e1' e2'},
      ExpEquiv G e1 e2 →
      ExpEquiv G e1' e2' →
      ExpEquiv G (.Eq e1 e1') (.Eq e2 e2')

def ExpWf (E : ExpClosed) : Prop :=
  ∀ var1 var2, ExpEquiv ([] : Ctxt var1 var2) (E var1) (E var2)

class ExpParametricity : Prop where
  closed :
    ∀ (E : ExpClosed) (var1 var2 : Type),
      ExpEquiv ([] : Ctxt var1 var2) (E var1) (E var2)

theorem expEquivClosed [ExpParametricity] :
    ∀ (E : ExpClosed) (var1 var2 : Type),
      ExpEquiv ([] : Ctxt var1 var2) (E var1) (E var2) :=
  ExpParametricity.closed

end LeanCompiler.Untyped.Core
