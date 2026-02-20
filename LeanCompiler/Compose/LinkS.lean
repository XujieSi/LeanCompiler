import LeanCompiler.Compose.CPSify
import LeanCompiler.Compose.CPSifyCorrect
import LeanCompiler.Compose.Link
import LeanCompiler.Compose.CPSifySpec
import LeanCompiler.Compose.Swap
import LeanCompiler.Compose.SwapPre

namespace LeanCompiler.Compose.LinkS

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPS
open LeanCompiler.Compose.CPSify
open LeanCompiler.Compose.CPSifyCorrect
open LeanCompiler.Compose.CPSifySpec
open LeanCompiler.Compose.Link
open LeanCompiler.Compose.Swap
open LeanCompiler.Compose.SwapPre

def linkFfiSwapCore (E : Exp1) : Core.ExpClosed :=
  fun var => .ELet (SwapAppPair var) (E var)

def linkFfiSwapCps (E : Exp1) : CPS.ExpClosed :=
  fun var =>
    .Bind (SwapAppPair' var) (fun f =>
      CPSify.cpsExp (E var f) (fun _ => .EHalt) (fun _ => .EUncaught))

def ffiSwap : Compilation :=
  Join CPSifyCorrect.self Swap.self

theorem ffiSwapOk : CompilationOk ffiSwap := by
  unfold ffiSwap
  exact compilationOk_join CPSifyCorrect.self Swap.self
    CPSifyCorrect.selfOk Swap.selfOk

def LinkFfiSwapStatement (E : Exp1) : Prop :=
  ∀ s h r,
    Core.Eval [] [] (linkFfiSwapCore E Core.Val) s h r →
      Exp1Wf E →
        CPS.Eval [] [] (linkFfiSwapCps E CPS.Val) (CPSifySpec.cpsResult r)

end LeanCompiler.Compose.LinkS
