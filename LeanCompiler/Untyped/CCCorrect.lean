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
CPS→Closed value relation used by the `nil/nil` bridge.
It is shape-preserving on continuations/refs to support deterministic
result projection.
-/
inductive Comp : CPS.Val → Closed.Val → Prop where
  | CompCont : ∀ (l : Nat),
      Comp (.VCont l) (.VCont l)
  | CompUnit :
      Comp .VUnit .VUnit
  | CompPair : ∀ v1 v2 w1 w2,
      Comp v1 w1 →
      Comp v2 w2 →
      Comp (.VPair v1 v2) (.VPair w1 w2)
  | CompInl : ∀ v w,
      Comp v w →
      Comp (.VInl v) (.VInl w)
  | CompInr : ∀ v w,
      Comp v w →
      Comp (.VInr v) (.VInr w)
  | CompRef : ∀ (l : Nat),
      Comp (.VRef l) (.VRef l)
  | CompBase : ∀ (b : LeanCompiler.Untyped.Base.Base),
      Comp (.VBase b) (.VBase b)

inductive CompR : CPS.Result → Closed.Result → Prop where
  | CompAns : ∀ v w,
      Comp v w →
      CompR (.Ans v) (.Ans w)
  | CompEx : ∀ v w,
      Comp v w →
      CompR (.Ex v) (.Ex w)

/--
Coq-aligned closure-conversion correctness shape:
`CcProg` preserves CPS evaluation from `nil/nil`, up to `CompR`.
-/
def CcProgCorrectNilSpec : Prop :=
  ∀ (E : CPS.ExpClosed) (rCps : CPS.Result),
    CPS.Eval [] [] (E CPS.Val) rCps →
      ∃ (rClosed : Closed.Result),
        Closed.EvalPr [] (CcProg E Closed.Val) rClosed ∧
        CompR rCps rClosed

/--
Porting placeholder for the Coq theorem `CcProg_correct`.
This theorem will eventually discharge `CcProgCorrectNilSpec` directly.
-/
theorem CcProg_correct_nil : CcProgCorrectNilSpec := by
  sorry

/--
Coq-aligned correctness shape for the full closure-conversion pass in `CC.Full`.
Unlike `CcProgCorrectNilSpec`, this targets the first-orderized/well-formedness-guided
translator `CcProgFull`.
-/
def CcProgFullCorrectNilSpec : Prop :=
  ∀ (E : CPS.ExpClosed) (hWf : CC.Full.wfE 0 (E Nat)) (rCps : CPS.Result),
    CPS.Eval [] [] (E CPS.Val) rCps →
      ∃ (rClosed : Closed.Result),
        Closed.EvalPr [] (CC.Full.CcProgFull E hWf Closed.Val) rClosed ∧
        CompR rCps rClosed

/--
Porting placeholder for the Coq theorem `CcProg_correct`, instantiated to the
full closure-conversion pass (`CC.Full.CcProgFull`).
-/
theorem CcProgFull_correct_nil : CcProgFullCorrectNilSpec := by
  sorry

/--
Concrete counterexample showing `CcProgCorrectNilSpec` is not derivable from the
current `CcProg` definition in `CC.lean` (which maps `Abs` to `Unit`).
-/
def ccCounterexampleExp : CPS.ExpClosed :=
  fun _ =>
    CPS.Exp.Bind
      (CPS.Primop.Abs (fun _ x => CPS.Exp.EHalt x))
      (fun f => CPS.Exp.EHalt f)

theorem ccCounterexampleEvalCps :
    CPS.Eval [] [] (ccCounterexampleExp CPS.Val) (CPS.Result.Ans (CPS.Val.VCont 0)) := by
  unfold ccCounterexampleExp
  exact CPS.Eval.EvalBind
    (s1 := [])
    (h1 := [])
    (p := CPS.Primop.Abs (fun _ x => CPS.Exp.EHalt x))
    (e := fun f => CPS.Exp.EHalt f)
    (s2 := [fun _ x => CPS.Exp.EHalt x])
    (h2 := [])
    (v1 := CPS.Val.VCont 0)
    (v2 := CPS.Result.Ans (CPS.Val.VCont 0))
    (CPS.EvalP.EvalAbs (s := []) (h := []) (e1 := fun _ x => CPS.Exp.EHalt x))
    (by
      simpa using
        (CPS.Eval.EvalHalt (s := [fun _ x => CPS.Exp.EHalt x]) (h := []) (v := CPS.Val.VCont 0)))

theorem ccCounterexampleEvalClosed :
    Closed.EvalPr [] (CcProg ccCounterexampleExp Closed.Val) (Closed.Result.Ans Closed.Val.VUnit) := by
  have hEval :
      Closed.EvalPr []
        (Closed.Prog.EBody (Closed.Exp.Bind Closed.Primop.Unit (fun u => Closed.Exp.EHalt u)))
        (Closed.Result.Ans Closed.Val.VUnit) := by
    exact Closed.EvalPr.EvalBody
      (s := [])
      (e := Closed.Exp.Bind Closed.Primop.Unit (fun u => Closed.Exp.EHalt u))
      (r := Closed.Result.Ans Closed.Val.VUnit)
      (Closed.Eval.EvalBind
        (s := [])
        (h1 := [])
        (p := Closed.Primop.Unit)
        (e := fun u => Closed.Exp.EHalt u)
        (h2 := [])
        (v1 := Closed.Val.VUnit)
        (v2 := Closed.Result.Ans Closed.Val.VUnit)
        (Closed.EvalP.EvalUnit (h := []))
        (by
          simpa using (Closed.Eval.EvalHalt (s := []) (h := []) (v := Closed.Val.VUnit))))
  simpa [CcProg, ccCounterexampleExp, CC.ccExp, CC.ccPrimop] using hEval

theorem ccCounterexample_noCompR :
    ¬ CompR (CPS.Result.Ans (CPS.Val.VCont 0)) (Closed.Result.Ans Closed.Val.VUnit) := by
  intro hCompR
  cases hCompR with
  | CompAns _ _ hComp =>
      cases hComp

theorem ccProg_correct_nil_not_universal :
    ¬ CcProgCorrectNilSpec := by
  intro hCc
  rcases hCc ccCounterexampleExp (CPS.Result.Ans (CPS.Val.VCont 0)) ccCounterexampleEvalCps with
    ⟨rClosed, hEvalClosed, hCompR⟩
  have hEq : rClosed = Closed.Result.Ans Closed.Val.VUnit :=
    Closed.evalPr_det hEvalClosed ccCounterexampleEvalClosed
  have hBad : CompR (CPS.Result.Ans (CPS.Val.VCont 0)) (Closed.Result.Ans Closed.Val.VUnit) := by
    simpa [hEq] using hCompR
  exact ccCounterexample_noCompR hBad

/--
Bridging post-condition needed to combine `CPSifyCorrect.CompRW` with
`CCCorrect.CompR` and recover a concrete Core→Closed result map.
-/
def CoreToClosedMatchSpec (toClosed : Core.Result → Closed.Result) : Prop :=
  ∀ (rCore : Core.Result) (rCps : CPS.Result) (rClosed : Closed.Result),
    CPSifyCorrect.CompRW rCore rCps →
    CompR rCps rClosed →
      rClosed = toClosed rCore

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

/--
Coq-aligned bridge shape: consume a weak Core↔CPS result relation and a
`nil/nil` CPS evaluation of `CpsExp`, producing a Closed evaluation.
-/
def CpsToClosedNilBridgeSpec (toClosed : Core.Result → Closed.Result) : Prop :=
  ∀ (e : Core.ExpClosed) (rCore : Core.Result) (rCps : CPS.Result),
    CPSifyCorrect.CompRW rCore rCps →
    CPS.Eval [] [] (CpsExp e CPS.Val) rCps →
      Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (toClosed rCore)

/--
Full-CC version of `CpsToClosedNilBridgeSpec`, targeting `CC.Full.CcProgFull`.
-/
def CpsToClosedFullNilBridgeSpec (toClosed : Core.Result → Closed.Result) : Prop :=
  ∀ (e : Core.ExpClosed) (hWf : CC.Full.wfE 0 (CpsExp e Nat))
    (rCore : Core.Result) (rCps : CPS.Result),
    CPSifyCorrect.CompRW rCore rCps →
    CPS.Eval [] [] (CpsExp e CPS.Val) rCps →
      Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) hWf Closed.Val) (toClosed rCore)

theorem cpsToClosedNilBridge_of_specs
    (toClosed : Core.Result → Closed.Result)
    (hCc : CcProgCorrectNilSpec)
    (hMatch : CoreToClosedMatchSpec toClosed) :
    CpsToClosedNilBridgeSpec toClosed := by
  intro e rCore rCps hComp hEval
  rcases hCc (CpsExp e) rCps hEval with ⟨rClosed, hEvalClosed, hCompClosed⟩
  have hEq : rClosed = toClosed rCore := hMatch rCore rCps rClosed hComp hCompClosed
  simpa [hEq] using hEvalClosed

theorem cpsToClosedFullNilBridge_of_specs
    (toClosed : Core.Result → Closed.Result)
    (hCc : CcProgFullCorrectNilSpec)
    (hMatch : CoreToClosedMatchSpec toClosed) :
    CpsToClosedFullNilBridgeSpec toClosed := by
  intro e hWf rCore rCps hComp hEval
  rcases hCc (CpsExp e) hWf rCps hEval with ⟨rClosed, hEvalClosed, hCompClosed⟩
  have hEq : rClosed = toClosed rCore := hMatch rCore rCps rClosed hComp hCompClosed
  simpa [hEq] using hEvalClosed

end LeanCompiler.Untyped.CCCorrect
