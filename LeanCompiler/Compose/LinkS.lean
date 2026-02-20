import LeanCompiler.Compose.CPSify
import LeanCompiler.Compose.Link
import LeanCompiler.Compose.CPSifySpec
import LeanCompiler.Compose.SwapPre

namespace LeanCompiler.Compose.LinkS

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPS
open LeanCompiler.Compose.CPSify
open LeanCompiler.Compose.CPSifySpec
open LeanCompiler.Compose.Link
open LeanCompiler.Compose.SwapPre

def linkFfiSwapCore (E : Exp1) : Core.ExpClosed :=
  fun var => .ELet (SwapAppPair var) (E var)

def linkFfiSwapCps (E : Exp1) : CPS.ExpClosed :=
  fun var =>
    .Bind (SwapAppPair' var) (fun f =>
      CPSify.cpsExp (E var f) (fun _ => .EHalt) (fun _ => .EUncaught))

def LinkFfiSwapStatement (E : Exp1) : Prop :=
  ∀ s h r,
    Core.Eval [] [] (linkFfiSwapCore E Core.Val) s h r →
      Exp1Wf E →
        CPS.Eval [] [] (linkFfiSwapCps E CPS.Val) (CPSifySpec.cpsResult r)

end LeanCompiler.Compose.LinkS
