import LeanCompiler.Untyped.Compiler

namespace LeanCompiler.Untyped.Examples

open LeanCompiler.Untyped.Core
open LeanCompiler.Untyped.Compiler
open LeanCompiler.Untyped.Asm

def eunit : Core.ExpClosed :=
  fun _ => .Unit

def etrue : Core.ExpClosed :=
  fun _ => .EInl .Unit

def eident : Core.ExpClosed :=
  fun _ => .Abs (fun _ x => .Var x)

def eidentApp : Core.ExpClosed :=
  fun var => .App (eident var) (etrue var)

def ethrow : Core.ExpClosed :=
  fun _ => .EThrow .Unit

def ecatchUnit : Core.ExpClosed :=
  fun _ => .ECatch (.EThrow .Unit) (fun _ => .Unit)

def econstEqT : Core.ExpClosed :=
  fun _ => .Eq (.Const 7) (.Const 7)

def econstEqF : Core.ExpClosed :=
  fun _ => .Eq (.Const 7) (.Const 8)

def c_eunit : Asm.Prog 4 :=
  Compile 4 eunit

def c_etrue : Asm.Prog 4 :=
  Compile 4 etrue

def c_eidentApp : Asm.Prog 4 :=
  Compile 4 eidentApp

def c_ethrow : Asm.Prog 4 :=
  Compile 4 ethrow

def c_ecatchUnit : Asm.Prog 4 :=
  Compile 4 ecatchUnit

def c_econstEqT : Asm.Prog 4 :=
  Compile 4 econstEqT

def c_econstEqF : Asm.Prog 4 :=
  Compile 4 econstEqF

def runCompiled (e : Core.ExpClosed) : Asm.Heap 4 × Asm.Result :=
  Asm.evalPr (Compile 4 e)

def run_eunit : Asm.Heap 4 × Asm.Result :=
  runCompiled eunit

def run_etrue : Asm.Heap 4 × Asm.Result :=
  runCompiled etrue

def run_econstEqT : Asm.Heap 4 × Asm.Result :=
  runCompiled econstEqT

def run_econstEqF : Asm.Heap 4 × Asm.Result :=
  runCompiled econstEqF

def run_ethrow : Asm.Heap 4 × Asm.Result :=
  runCompiled ethrow

def run_ecatchUnit : Asm.Heap 4 × Asm.Result :=
  runCompiled ecatchUnit

def run_eidentApp : Asm.Heap 4 × Asm.Result :=
  runCompiled eidentApp

theorem run_eunit_expected :
    run_eunit = (#[], .Ans 0) := by
  native_decide

theorem run_etrue_expected :
    run_etrue = (#[0, 0, 0, 0, 0], .Ans 3) := by
  native_decide

theorem run_econstEqT_expected :
    run_econstEqT = (#[0, 0, 0, 1], .Ans 3) := by
  native_decide

theorem run_econstEqF_expected :
    run_econstEqF = (#[0, 0, 0, 0, 0], .Ans 4) := by
  native_decide

theorem run_ethrow_expected :
    run_ethrow = (#[], .Ex 0) := by
  native_decide

theorem run_ecatchUnit_expected :
    run_ecatchUnit = (#[], .Ans 0) := by
  native_decide

theorem run_eidentApp_expected :
    run_eidentApp = (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7], .Ex 0) := by
  native_decide

end LeanCompiler.Untyped.Examples
