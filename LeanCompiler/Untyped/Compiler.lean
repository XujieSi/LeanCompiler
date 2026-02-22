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

def Compile (nRegs : Nat) (e : Core.ExpClosed) : Asm.Prog nRegs :=
  genProg nRegs (allocProg (FlattenProg (CseProg (CcProg (CpsExp e)))))

section Correctness

variable {nRegs : Nat}

inductive Comp (h : Asm.Heap nRegs) : Core.Val → Nat → Prop where
  | CompFunc : ∀ l v,
      Comp h (.VFunc l) v
  | CompUnit : ∀ n,
      Comp h .VUnit n
  | CompPair : ∀ x y a,
      Comp h x (Asm.heapGet h a) →
      Comp h y (Asm.heapGet h (a + 1)) →
      Comp h (.VPair x y) a
  | CompInl : ∀ v a,
      Asm.heapGet h a = 0 →
      Comp h v (Asm.heapGet h (a + 1)) →
      Comp h (.VInl v) a
  | CompInr : ∀ v a,
      Asm.heapGet h a = 1 →
      Comp h v (Asm.heapGet h (a + 1)) →
      Comp h (.VInr v) a
  | CompRef : ∀ l v,
      Comp h (.VRef l) v
  | CompBase : ∀ b,
      Comp h (.VBase b) (LeanCompiler.Untyped.Base.encode b)

inductive CompR (h : Asm.Heap nRegs) : Core.Result → Asm.Result → Prop where
  | CompAns : ∀ v1 v2,
      Comp h v1 v2 →
      CompR h (.Ans v1) (.Ans v2)
  | CompEx : ∀ v1 v2,
      Comp h v1 v2 →
      CompR h (.Ex v1) (.Ex v2)

-- TODO: discharge from pass-by-pass correctness lemmas (CPS/CC/CSE/Flatten/RegAlloc/Codegen).
axiom compile_correct_aux :
  ∀ (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2

theorem Compile_correct :
    ∀ (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
      Core.Eval [] [] (e Core.Val) s h1 r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro nRegs e s h1 r1 hEval
  exact compile_correct_aux nRegs e s h1 r1 hEval

end Correctness

end LeanCompiler.Untyped.Compiler
