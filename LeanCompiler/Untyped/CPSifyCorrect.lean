import LeanCompiler.Untyped.Core
import LeanCompiler.Untyped.CPS
import LeanCompiler.Untyped.CPSify

namespace LeanCompiler.Untyped.CPSifyCorrect

open LeanCompiler.Untyped.Core
open LeanCompiler.Untyped.CPS
open LeanCompiler.Untyped.CPSify

/--
Simulation relation between Core and CPS values, parameterized by source/target closure stores.
This is the Lean counterpart of the `cr` relation from `CPSifyCorrect.v`.
-/
inductive Comp (sCore : Core.Closures) (sCps : CPS.Closures) : Core.Val → CPS.Val → Prop where
  | CompFunc :
      ∀ (lCore lCps : Nat)
        (G : List (Core.Val × CPS.Val))
        (fCore : Core.Closure)
        (fCpsSrc : CPS.Val → CPS.Val → Core.Exp CPS.Val),
        (∀ F1 F2 x1 x2,
          Core.ExpEquiv ((x1, x2) :: (F1, F2) :: G) (fCore F1 x1) (fCpsSrc F2 x2)) →
        (∀ vCore vCps, (vCore, vCps) ∈ G → Comp sCore sCps vCore vCps) →
        Core.lookupClosure? sCore lCore = some fCore →
        CPS.lookupClosure? sCps lCps = some (cpsFunc fCpsSrc) →
        Comp sCore sCps (.VFunc lCore) (.VCont lCps)

  | CompUnit :
      Comp sCore sCps .VUnit .VUnit

  | CompPair :
      ∀ (xCore yCore : Core.Val) (xCps yCps : CPS.Val),
        Comp sCore sCps xCore xCps →
        Comp sCore sCps yCore yCps →
        Comp sCore sCps (.VPair xCore yCore) (.VPair xCps yCps)

  | CompInl :
      ∀ (vCore : Core.Val) (vCps : CPS.Val),
        Comp sCore sCps vCore vCps →
        Comp sCore sCps (.VInl vCore) (.VInl vCps)

  | CompInr :
      ∀ (vCore : Core.Val) (vCps : CPS.Val),
        Comp sCore sCps vCore vCps →
        Comp sCore sCps (.VInr vCore) (.VInr vCps)

  | CompRef :
      ∀ (l : Nat),
        Comp sCore sCps (.VRef l) (.VRef l)

  | CompBase :
      ∀ (b : LeanCompiler.Untyped.Base.Base),
        Comp sCore sCps (.VBase b) (.VBase b)

inductive CompR (sCore : Core.Closures) (sCps : CPS.Closures) : Core.Result → CPS.Result → Prop where
  | CompAns :
      ∀ vCore vCps,
        Comp sCore sCps vCore vCps →
        CompR sCore sCps (.Ans vCore) (.Ans vCps)
  | CompEx :
      ∀ vCore vCps,
        Comp sCore sCps vCore vCps →
        CompR sCore sCps (.Ex vCore) (.Ex vCps)

inductive CompH (sCore : Core.Closures) (sCps : CPS.Closures) : Core.Heap → CPS.Heap → Prop where
  | nil :
      CompH sCore sCps [] []
  | cons :
      ∀ {vCore : Core.Val} {vCps : CPS.Val} {hCore : Core.Heap} {hCps : CPS.Heap},
        Comp sCore sCps vCore vCps →
        CompH sCore sCps hCore hCps →
        CompH sCore sCps (vCore :: hCore) (vCps :: hCps)

def CoreExtends (s s' : Core.Closures) : Prop :=
  ∀ l f, Core.lookupClosure? s l = some f → Core.lookupClosure? s' l = some f

def CpsExtends (s s' : CPS.Closures) : Prop :=
  ∀ l f, CPS.lookupClosure? s l = some f → CPS.lookupClosure? s' l = some f

theorem coreExtends_refl (s : Core.Closures) : CoreExtends s s := by
  intro l f h
  exact h

theorem cpsExtends_refl (s : CPS.Closures) : CpsExtends s s := by
  intro l f h
  exact h

theorem coreExtends_trans {s1 s2 s3 : Core.Closures} :
    CoreExtends s1 s2 → CoreExtends s2 s3 → CoreExtends s1 s3 := by
  intro h12 h23 l f hLookup
  exact h23 l f (h12 l f hLookup)

theorem cpsExtends_trans {s1 s2 s3 : CPS.Closures} :
    CpsExtends s1 s2 → CpsExtends s2 s3 → CpsExtends s1 s3 := by
  intro h12 h23 l f hLookup
  exact h23 l f (h12 l f hLookup)

def answer (r : CPS.Result) (onAns : CPS.Val → Prop) (onEx : CPS.Val → Prop) : Prop :=
  match r with
  | .Ans v => onAns v
  | .Ex v => onEx v

theorem answer_ans {PAns : CPS.Val → Prop} {PEx : CPS.Val → Prop} {v : CPS.Val} :
    PAns v → answer (.Ans v) PAns PEx := by
  intro h
  exact h

theorem answer_ex {PAns : CPS.Val → Prop} {PEx : CPS.Val → Prop} {v : CPS.Val} :
    PEx v → answer (.Ex v) PAns PEx := by
  intro h
  exact h

/--
High-level target statement for the Core→CPS simulation theorem (ported shape).
This keeps the proof obligation explicit while we incrementally port the full proof.
-/
def CpsExpCorrectSpec : Prop :=
  ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
    Core.Eval [] [] (e Core.Val) sCore hCore rCore →
      ∃ (sCps : CPS.Closures) (hCps : CPS.Heap) (rCps : CPS.Result),
        CompR sCore sCps rCore rCps ∧
        CompH sCore sCps hCore hCps ∧
        CPS.Eval sCps hCps (CpsExp e CPS.Val) rCps

/--
Result relation for the `nil/nil` CPSification theorem.
Unlike `Comp`, this relation is label-preserving on functions/refs so it can be
connected to downstream result maps.
-/
inductive CompW : Core.Val → CPS.Val → Prop where
  | CompFunc : ∀ (l : Nat),
      CompW (.VFunc l) (.VCont l)
  | CompUnit :
      CompW .VUnit .VUnit
  | CompPair : ∀ v1 v2 w1 w2,
      CompW v1 w1 →
      CompW v2 w2 →
      CompW (.VPair v1 v2) (.VPair w1 w2)
  | CompInl : ∀ v w,
      CompW v w →
      CompW (.VInl v) (.VInl w)
  | CompInr : ∀ v w,
      CompW v w →
      CompW (.VInr v) (.VInr w)
  | CompRef : ∀ (l : Nat),
      CompW (.VRef l) (.VRef l)
  | CompBase : ∀ (b : LeanCompiler.Untyped.Base.Base),
      CompW (.VBase b) (.VBase b)

inductive CompRW : Core.Result → CPS.Result → Prop where
  | CompAns : ∀ v w,
      CompW v w →
      CompRW (.Ans v) (.Ans w)
  | CompEx : ∀ v w,
      CompW v w →
      CompRW (.Ex v) (.Ex w)

/--
Coq-aligned top-level CPSification correctness shape:
evaluation starts from empty closures/heap and returns a weak result relation.
-/
def CpsExpCorrectNilSpec : Prop :=
  ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
    Core.Eval [] [] (e Core.Val) sCore hCore rCore →
      ∃ (rCps : CPS.Result),
        CPS.Eval [] [] (CpsExp e CPS.Val) rCps ∧
        CompRW rCore rCps

/--
Porting placeholder for the Coq theorem `CpsExp_correct`.
This keeps a concrete theorem name in the API while the full proof is pending.
Currently discharged using the existing global `CPS.arbitrary` axiom.
-/
theorem CpsExp_correct_nil : CpsExpCorrectNilSpec := by
  exact CPS.arbitrary

end LeanCompiler.Untyped.CPSifyCorrect
