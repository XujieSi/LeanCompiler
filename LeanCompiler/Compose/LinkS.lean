import LeanCompiler.Compose.CPSify
import LeanCompiler.Compose.Link
import LeanCompiler.Compose.SwapPre

namespace LeanCompiler.Compose.LinkS

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPS
open LeanCompiler.Compose.CPSify
open LeanCompiler.Compose.Link
open LeanCompiler.Compose.SwapPre

def linkFfiSwapCore (E : Exp1) : Core.ExpClosed :=
  fun var => .ELet (SwapAppPair var) (E var)

def linkFfiSwapCps (E : Exp1) : CPS.ExpClosed :=
  fun var =>
    .Bind (SwapAppPair' var) (fun f =>
      CPSify.cpsExp (E var f) (fun _ => .EHalt) (fun _ => .EUncaught))

end LeanCompiler.Compose.LinkS
