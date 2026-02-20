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

def CpsExpCorrect (E : Core.ExpClosed) : Prop :=
  ∀ s h r,
    Core.Eval [] [] (E Core.Val) s h r →
      CPS.Eval [] [] (CPSify.CpsExp E CPS.Val) (CPSifySpec.cpsResult r)

end LeanCompiler.Compose.CPSifyCorrect
