import LeanCompiler.Compose.Core
import LeanCompiler.Compose.CPS
import LeanCompiler.Compose.CPSify
import LeanCompiler.Compose.CPSifyCorrect
import LeanCompiler.Compose.CPSifySpec
import LeanCompiler.Compose.CPSifyTail
import LeanCompiler.Compose.CPSifyTailCorrect
import LeanCompiler.Compose.Ident

namespace LeanCompiler.Compose.Link

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPS
open LeanCompiler.Compose.CPSify
open LeanCompiler.Compose.CPSifyCorrect
open LeanCompiler.Compose.CPSifySpec
open LeanCompiler.Compose.CPSifyTail
open LeanCompiler.Compose.CPSifyTailCorrect
open LeanCompiler.Compose.Ident

def both : Compilation :=
  Join CPSifyCorrect.self CPSifyTailCorrect.self

def ffi : Compilation :=
  Join CPSifyCorrect.self Ident.self

theorem bothOk : CompilationOk both := by
  unfold both
  exact compilationOk_join CPSifyCorrect.self CPSifyTailCorrect.self
    CPSifyCorrect.selfOk CPSifyTailCorrect.selfOk

theorem ffiOk : CompilationOk ffi := by
  unfold ffi
  exact compilationOk_join CPSifyCorrect.self Ident.self
    CPSifyCorrect.selfOk Ident.selfOk

theorem includesCpsifyInBoth : Includes CPSifyCorrect.self both :=
  includes_join_left CPSifyCorrect.self CPSifyTailCorrect.self

theorem includesTailInBoth : Includes CPSifyTailCorrect.self both :=
  includes_join_right CPSifyCorrect.self CPSifyTailCorrect.self

theorem includesCpsifyInFfi : Includes CPSifyCorrect.self ffi :=
  includes_join_left CPSifyCorrect.self Ident.self

theorem includesIdentInFfi : Includes Ident.self ffi :=
  includes_join_right CPSifyCorrect.self Ident.self

abbrev Exp1 : Type 1 := (var : Type) → var → Core.Exp var
abbrev Exp2 : Type 1 := (var : Type) → var → var → Core.Exp var

def Exp1Wf (E : Exp1) : Prop :=
  ∀ var1 var2 (x1 : var1) (x2 : var2),
    Core.ExpEquiv ([(x1, x2)] : Core.Ctxt var1 var2) (E var1 x1) (E var2 x2)

def Exp2Wf (E : Exp2) : Prop :=
  ∀ var1 var2 (F1 : var1) (F2 : var2) (x1 : var1) (x2 : var2),
    Core.ExpEquiv ([(x1, x2), (F1, F2)] : Core.Ctxt var1 var2) (E var1 F1 x1) (E var2 F2 x2)

def linkOneFuncCore (F : Exp2) (E : Exp1) : Core.ExpClosed :=
  fun var => .ELet (.Abs (F var)) (E var)

def linkOneFuncCps (F : Exp2) (E : Exp1) : CPS.ExpClosed :=
  fun var =>
    .Bind (.Abs (CPSify.cpsFunc (var := var) (F var))) (fun f =>
      CPSifyTail.cpsExp (var := var) (E var f)
        (.CFunc (fun _ => .EHalt))
        (.CFunc (fun _ => .EUncaught)))

def ffiIdentCore (E : Exp1) : Core.ExpClosed :=
  fun var => .ELet (.Abs (fun _F x => .Var x)) (E var)

def ffiIdentCps (E : Exp1) : CPS.ExpClosed :=
  fun var =>
    .Bind (.Abs (fun _F p =>
      .Bind (.EFst p) (fun x =>
        .Bind (.ESnd p) (fun p' =>
          .Bind (.EFst p') (fun k =>
            .Call k x))))) (fun f =>
      CPSify.cpsExp (E var f) (fun _ => .EHalt) (fun _ => .EUncaught))

def LinkOneFuncStatement (F : Exp2) (E : Exp1) : Prop :=
  ∀ s h r,
    Core.Eval [] [] (linkOneFuncCore F E Core.Val) s h r →
      Exp2Wf F →
        Exp1Wf E →
          CPS.Eval [] [] (linkOneFuncCps F E CPS.Val) (CPSifySpec.cpsResult r)

def LinkFfiIdentStatement (E : Exp1) : Prop :=
  ∀ s h r,
    Core.Eval [] [] (ffiIdentCore E Core.Val) s h r →
      Exp1Wf E →
        CPS.Eval [] [] (ffiIdentCps E CPS.Val) (CPSifySpec.cpsResult r)

end LeanCompiler.Compose.Link
