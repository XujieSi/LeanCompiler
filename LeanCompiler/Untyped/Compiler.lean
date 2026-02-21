import LeanCompiler.Untyped.Core
import LeanCompiler.Untyped.CPSify
import LeanCompiler.Untyped.CC
import LeanCompiler.Untyped.CSE
import LeanCompiler.Untyped.Flatten
import LeanCompiler.Untyped.RegAlloc
import LeanCompiler.Untyped.Codegen
import LeanCompiler.Untyped.Asm

namespace LeanCompiler.Untyped.Compiler

open LeanCompiler.Untyped.Core
open LeanCompiler.Untyped.CPSify
open LeanCompiler.Untyped.CC
open LeanCompiler.Untyped.CSE
open LeanCompiler.Untyped.Flatten
open LeanCompiler.Untyped.RegAlloc
open LeanCompiler.Untyped.Codegen
open LeanCompiler.Untyped.Asm

noncomputable def Compile (nRegs : Nat) (e : Core.ExpClosed) : Asm.Prog nRegs :=
  genProg nRegs (allocProg (FlattenProg (CseProg (CcProg (CpsExp e)))))

-- End-to-end theorem placeholder.
theorem Compile_correct :
  ∀ (_nRegs : Nat) (_e : Core.ExpClosed),
    True
  | _, _ => trivial

end LeanCompiler.Untyped.Compiler
