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

noncomputable def c_eunit : Asm.Prog 4 :=
  Compile 4 eunit

noncomputable def c_etrue : Asm.Prog 4 :=
  Compile 4 etrue

noncomputable def c_eidentApp : Asm.Prog 4 :=
  Compile 4 eidentApp

noncomputable def c_ethrow : Asm.Prog 4 :=
  Compile 4 ethrow

noncomputable def c_ecatchUnit : Asm.Prog 4 :=
  Compile 4 ecatchUnit

noncomputable def c_econstEqT : Asm.Prog 4 :=
  Compile 4 econstEqT

noncomputable def c_econstEqF : Asm.Prog 4 :=
  Compile 4 econstEqF

end LeanCompiler.Untyped.Examples
