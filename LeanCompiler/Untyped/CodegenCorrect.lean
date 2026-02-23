import LeanCompiler.Untyped.Flat
import LeanCompiler.Untyped.Codegen
import LeanCompiler.Untyped.Asm

namespace LeanCompiler.Untyped.CodegenCorrect

open LeanCompiler.Untyped.Flat
open LeanCompiler.Untyped.Codegen
open LeanCompiler.Untyped.Asm

inductive Comp {nRegs : Nat} (h : Asm.Heap nRegs) : Flat.Val → Nat → Prop where
  | CompProc : ∀ l v,
      Comp h (.VProc l) v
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

inductive CompR {nRegs : Nat} (h : Asm.Heap nRegs) : Flat.Result → Asm.Result → Prop where
  | CompAns : ∀ v1 v2,
      Comp h v1 v2 →
      CompR h (.Ans v1) (.Ans v2)
  | CompEx : ∀ v1 v2,
      Comp h v1 v2 →
      CompR h (.Ex v1) (.Ex v2)

theorem genProg_correct {nRegs : Nat} :
    ∀ (pr : Flat.Prog) (r1 : Flat.Result),
      Flat.evalPr pr r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2 := by
  sorry

end LeanCompiler.Untyped.CodegenCorrect
