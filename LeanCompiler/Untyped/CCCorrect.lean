import LeanCompiler.Untyped.Core
import LeanCompiler.Untyped.CPS
import LeanCompiler.Untyped.CPSify
import LeanCompiler.Untyped.CPSifyCorrect
import LeanCompiler.Untyped.Closed
import LeanCompiler.Untyped.CC

namespace LeanCompiler.Untyped.CCCorrect

open LeanCompiler.Untyped.Core
open LeanCompiler.Untyped.CPS
open LeanCompiler.Untyped.CPSify
open LeanCompiler.Untyped.CPSifyCorrect
open LeanCompiler.Untyped.Closed
open LeanCompiler.Untyped.CC

/-- Value-level projection from CPS runtime domain into Closed runtime domain. -/
@[simp] def toClosedVal : CPS.Val → Closed.Val
  | .VCont l => .VCont l
  | .VUnit => .VUnit
  | .VPair x y => .VPair (toClosedVal x) (toClosedVal y)
  | .VInl v => .VInl (toClosedVal v)
  | .VInr v => .VInr (toClosedVal v)
  | .VRef l => .VRef l
  | .VBase b => .VBase b

@[simp] def toClosedResult : CPS.Result → Closed.Result
  | .Ans v => .Ans (toClosedVal v)
  | .Ex v => .Ex (toClosedVal v)

@[simp] def toClosedHeap : CPS.Heap → Closed.Heap :=
  List.map toClosedVal

@[simp] def toClosedPrimop : CPS.PrimopV → Closed.PrimopV
  | .Abs _ => .Unit
  | .Unit => .Unit
  | .Pair x y => .Pair (toClosedVal x) (toClosedVal y)
  | .EFst x => .EFst (toClosedVal x)
  | .ESnd x => .ESnd (toClosedVal x)
  | .EInl x => .EInl (toClosedVal x)
  | .EInr x => .EInr (toClosedVal x)
  | .New x => .New (toClosedVal x)
  | .Read x => .Read (toClosedVal x)
  | .Write x y => .Write (toClosedVal x) (toClosedVal y)
  | .Const b => .Const b
  | .Eq x y => .Eq (toClosedVal x) (toClosedVal y)

theorem lookup_toClosedHeap
    {h : CPS.Heap} {n : Nat} {v : CPS.Val} :
    CPS.lookup? h n = some v →
      Closed.lookup? (toClosedHeap h) n = some (toClosedVal v) := by
  intro hLookup
  have hMap : Option.map toClosedVal (CPS.lookup? h n) = Option.map toClosedVal (some v) := by
    exact congrArg (Option.map toClosedVal) hLookup
  simpa [CPS.lookup?, Closed.lookup?, toClosedHeap] using hMap

@[simp] theorem updateAt_toClosedHeap
    (h : CPS.Heap) (n : Nat) (v : CPS.Val) :
    toClosedHeap (CPS.updateAt h n v) =
      Closed.updateAt (toClosedHeap h) n (toClosedVal v) := by
  induction h generalizing n with
  | nil =>
      cases n <;> simp [CPS.updateAt, Closed.updateAt, toClosedHeap]
  | cons x xs ih =>
      cases n with
      | zero =>
          simp [CPS.updateAt, Closed.updateAt, toClosedHeap]
      | succ n =>
          simpa [CPS.updateAt, Closed.updateAt, toClosedHeap] using ih n

inductive NoAbsPrimop {var : Type} : CPS.Primop var → Prop where
  | unit : NoAbsPrimop .Unit
  | pair : ∀ x y, NoAbsPrimop (.Pair x y)
  | fst : ∀ x, NoAbsPrimop (.EFst x)
  | snd : ∀ x, NoAbsPrimop (.ESnd x)
  | inl : ∀ x, NoAbsPrimop (.EInl x)
  | inr : ∀ x, NoAbsPrimop (.EInr x)
  | new : ∀ x, NoAbsPrimop (.New x)
  | read : ∀ x, NoAbsPrimop (.Read x)
  | write : ∀ x y, NoAbsPrimop (.Write x y)
  | const : ∀ b, NoAbsPrimop (.Const b)
  | eq : ∀ x y, NoAbsPrimop (.Eq x y)

theorem evalP_toClosed_of_noAbsPrimop
    {s : CPS.Closures}
    {h1 h2 : CPS.Heap}
    {p : CPS.PrimopV}
    {s2 : CPS.Closures}
    {v : CPS.Val} :
    CPS.EvalP s h1 p s2 h2 v →
    NoAbsPrimop p →
      s2 = s ∧ Closed.EvalP (toClosedHeap h1) (toClosedPrimop p) (toClosedHeap h2) (toClosedVal v) := by
  intro hEval hNoAbs
  cases hEval <;> cases hNoAbs
  case EvalUnit.unit =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalUnit (h := toClosedHeap h1))
  case EvalPair.pair =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalPair (h := toClosedHeap h1) _ _)
  case EvalFst.fst =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalFst (h := toClosedHeap h1) _ _)
  case EvalSnd.snd =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalSnd (h := toClosedHeap h1) _ _)
  case EvalInl.inl =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalInl (h := toClosedHeap h1) _)
  case EvalInr.inr =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalInr (h := toClosedHeap h1) _)
  case EvalNew.new =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop, toClosedHeap] using (Closed.EvalP.EvalNew (h := toClosedHeap h1) _)
  case EvalRead.read =>
    refine ⟨rfl, ?_⟩
    apply Closed.EvalP.EvalRead (h := toClosedHeap h1)
    exact lookup_toClosedHeap (by assumption)
  case EvalWrite.write =>
    refine ⟨rfl, ?_⟩
    rw [updateAt_toClosedHeap]
    simpa [toClosedPrimop] using (Closed.EvalP.EvalWrite (h := toClosedHeap h1) _ _)
  case EvalConst.const =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalConst (h := toClosedHeap h1) _)
  case EvalEqT.eq =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalEqT (h := toClosedHeap h1) _)
  case EvalEqF.eq =>
    refine ⟨rfl, ?_⟩
    apply Closed.EvalP.EvalEqF (h := toClosedHeap h1)
    assumption

/--
Bridge obligation between CPSify and closure conversion.
Given a Core↔CPS simulation witness for `CpsExp`, produce a Closed evaluation
for the closure-converted CPS program, with any caller-chosen Core→Closed result map.
-/
def CpsToClosedBridgeSpec (toClosed : Core.Result → Closed.Result) : Prop :=
  ∀ (e : Core.ExpClosed)
    (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result)
    (sCps : CPS.Closures) (hCps : CPS.Heap) (rCps : CPS.Result),
    CPSifyCorrect.CompR sCore sCps rCore rCps →
    CPSifyCorrect.CompH sCore sCps hCore hCps →
    CPS.Eval sCps hCps (CpsExp e CPS.Val) rCps →
      Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (toClosed rCore)

end LeanCompiler.Untyped.CCCorrect
