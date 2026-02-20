import LeanCompiler.Compose.CPSifySpec
import LeanCompiler.Compose.CPSifyTail

namespace LeanCompiler.Compose.CPSifyTailCorrect

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPS
open LeanCompiler.Compose.CPSifySpec
open LeanCompiler.Compose.CPSifyTail

def comp : Compilation :=
  { compExp := fun G e1 k ke e2 =>
      ∃ e2' k' ke',
        e2 = CPSifyTail.cpsExp e2' k' ke' ∧
          k = CPSifyTail.apply k' ∧
          ke = CPSifyTail.apply ke' ∧
          Core.ExpEquiv G e1 e2'
    compFunc := fun G f1 f2 =>
      ∃ f2',
        f2 = CPSifyTail.cpsFunc f2' ∧
          (∀ F1 F2 x1 x2,
            Core.ExpEquiv ((x1, x2) :: (F1, F2) :: G) (f1 F1 x1) (f2' F2 x2)) }

abbrev self : Compilation := comp

theorem compExp_intro
    {G : List (Core.Val × CPS.Val)}
    {e1 : Core.Exp Core.Val}
    {k ke : CPS.Val → CPS.Exp CPS.Val}
    {e2' : Core.Exp CPS.Val}
    {k' ke' : CPSifyTail.Cont CPS.Val} :
    k = CPSifyTail.apply k' →
    ke = CPSifyTail.apply ke' →
    Core.ExpEquiv G e1 e2' →
    comp.compExp G e1 k ke (CPSifyTail.cpsExp e2' k' ke') := by
  intro hk hke hEq
  exact ⟨e2', k', ke', rfl, hk, hke, hEq⟩

theorem compFunc_intro
    {G : List (Core.Val × CPS.Val)}
    {f1 : Core.Val → Core.Val → Core.Exp Core.Val}
    {f2' : CPS.Val → CPS.Val → Core.Exp CPS.Val} :
    (∀ F1 F2 x1 x2,
      Core.ExpEquiv ((x1, x2) :: (F1, F2) :: G) (f1 F1 x1) (f2' F2 x2)) →
    comp.compFunc G f1 (CPSifyTail.cpsFunc f2') := by
  intro hEq
  exact ⟨f2', rfl, hEq⟩

def CpsExpCorrect (E : Core.ExpClosed) : Prop :=
  ∀ s h r,
    Core.Eval [] [] (E Core.Val) s h r →
      CPS.Eval [] [] (CPSifyTail.CpsExp E CPS.Val) (CPSifySpec.cpsResult r)

end LeanCompiler.Compose.CPSifyTailCorrect
