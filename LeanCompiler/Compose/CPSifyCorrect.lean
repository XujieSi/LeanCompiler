import LeanCompiler.Compose.CPSify
import LeanCompiler.Compose.CPSifySpec

namespace LeanCompiler.Compose.CPSifyCorrect

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPS
open LeanCompiler.Compose.CPSify
open LeanCompiler.Compose.CPSifySpec

def comp : Compilation :=
  { compExp := fun G e1 k ke e2 =>
      ∃ e2',
        e2 = CPSify.cpsExp e2' k ke ∧
          Core.ExpEquiv G e1 e2'
    compFunc := fun G f1 f2 =>
      ∃ f2',
        f2 = CPSify.cpsFunc f2' ∧
          (∀ F1 F2 x1 x2,
            Core.ExpEquiv ((x1, x2) :: (F1, F2) :: G) (f1 F1 x1) (f2' F2 x2)) }

abbrev self : Compilation := comp

theorem compExp_intro
    {G : List (Core.Val × CPS.Val)}
    {e1 : Core.Exp Core.Val}
    {k ke : CPS.Val → CPS.Exp CPS.Val}
    {e2' : Core.Exp CPS.Val} :
    Core.ExpEquiv G e1 e2' →
    comp.compExp G e1 k ke (CPSify.cpsExp e2' k ke) := by
  intro hEq
  exact ⟨e2', rfl, hEq⟩

theorem compFunc_intro
    {G : List (Core.Val × CPS.Val)}
    {f1 : Core.Val → Core.Val → Core.Exp Core.Val}
    {f2' : CPS.Val → CPS.Val → Core.Exp CPS.Val} :
    (∀ F1 F2 x1 x2,
      Core.ExpEquiv ((x1, x2) :: (F1, F2) :: G) (f1 F1 x1) (f2' F2 x2)) →
    comp.compFunc G f1 (CPSify.cpsFunc f2') := by
  intro hEq
  exact ⟨f2', rfl, hEq⟩

private theorem eval_cpsFunc_body_of_cpsExp
    (s : CPS.Closures) (h : CPS.Heap)
    (f2' : CPS.Val → CPS.Val → Core.Exp CPS.Val)
    (F2 v2 k ke : CPS.Val) (r : Result.Result) :
    CPS.Eval s h (CPSify.cpsExp (f2' F2 v2) (fun x => .Call k x) (fun x => .Call ke x)) r →
      CPS.Eval s h ((CPSify.cpsFunc f2') F2 (.VPair v2 (.VPair k ke))) r := by
  intro hEval
  unfold CPSify.cpsFunc CPSify.cpsFunc'
  refine CPS.Eval.EvalBind
    (s1 := s) (h1 := h)
    (p := .EFst (.VPair v2 (.VPair k ke)))
    (e := fun x =>
      .Bind (.ESnd (.VPair v2 (.VPair k ke))) (fun p' =>
        .Bind (.EFst p') (fun k' =>
          .Bind (.ESnd p') (fun ke' =>
            CPSify.cpsExp (f2' F2 x) (fun r => .Call k' r) (fun r => .Call ke' r)))))
    (s2 := s) (h2 := h) (v1 := v2) (v2 := r)
    (CPS.EvalP.EvalFst s h v2 (.VPair k ke)) ?_
  refine CPS.Eval.EvalBind
    (s1 := s) (h1 := h)
    (p := .ESnd (.VPair v2 (.VPair k ke)))
    (e := fun p' =>
      .Bind (.EFst p') (fun k' =>
        .Bind (.ESnd p') (fun ke' =>
          CPSify.cpsExp (f2' F2 v2) (fun r => .Call k' r) (fun r => .Call ke' r))))
    (s2 := s) (h2 := h) (v1 := .VPair k ke) (v2 := r)
    (CPS.EvalP.EvalSnd s h v2 (.VPair k ke)) ?_
  refine CPS.Eval.EvalBind
    (s1 := s) (h1 := h)
    (p := .EFst (.VPair k ke))
    (e := fun k' =>
      .Bind (.ESnd (.VPair k ke)) (fun ke' =>
        CPSify.cpsExp (f2' F2 v2) (fun r => .Call k' r) (fun r => .Call ke' r)))
    (s2 := s) (h2 := h) (v1 := k) (v2 := r)
    (CPS.EvalP.EvalFst s h k ke) ?_
  refine CPS.Eval.EvalBind
    (s1 := s) (h1 := h)
    (p := .ESnd (.VPair k ke))
    (e := fun ke' =>
      CPSify.cpsExp (f2' F2 v2) (fun r => .Call k r) (fun r => .Call ke' r))
    (s2 := s) (h2 := h) (v1 := ke) (v2 := r)
    (CPS.EvalP.EvalSnd s h k ke) ?_
  simpa using hEval

theorem selfOk : CompilationOk self := by
  intro G f1 f2 hCompFunc F1 F2 v1 v2 k ke
  rcases hCompFunc with ⟨f2', rfl, hEq⟩
  refine ⟨CPSify.cpsExp (f2' F2 v2) (fun x => .Call k x) (fun x => .Call ke x), ?_⟩
  constructor
  · refine ⟨f2' F2 v2, rfl, ?_⟩
    exact hEq F1 F2 v1 v2
  · intro s h r hEval
    exact eval_cpsFunc_body_of_cpsExp s h f2' F2 v2 k ke r hEval

def CpsExpCorrect (E : Core.ExpClosed) : Prop :=
  ∀ s h r,
    Core.Eval [] [] (E Core.Val) s h r →
      CPS.Eval [] [] (CPSify.CpsExp E CPS.Val) (CPSifySpec.cpsResult r)

end LeanCompiler.Compose.CPSifyCorrect
