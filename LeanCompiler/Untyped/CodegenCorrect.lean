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

@[simp] def refAddr (scratch l : Nat) : Nat :=
  4 * scratch + 4 * l

inductive CComp {nRegs : Nat}
    (fs : List Flat.Func) (scratch top : Nat) (hf : List Flat.Val) (ha : Asm.Heap nRegs) :
    Flat.Val → Nat → Prop where
  | CompProc : ∀ l,
      CComp fs scratch top hf ha (.VProc l) (genLabel fs l)
  | CompUnit : ∀ n,
      CComp fs scratch top hf ha .VUnit n
  | CompPair : ∀ x y a,
      a + 1 < top →
      a % 4 = 1 →
      CComp fs scratch top hf ha x (Asm.heapGet ha a) →
      CComp fs scratch top hf ha y (Asm.heapGet ha (a + 1)) →
      CComp fs scratch top hf ha (.VPair x y) a
  | CompInl : ∀ v a,
      a + 1 < top →
      a % 4 = 1 →
      Asm.heapGet ha a = 0 →
      CComp fs scratch top hf ha v (Asm.heapGet ha (a + 1)) →
      CComp fs scratch top hf ha (.VInl v) a
  | CompInr : ∀ v a,
      a + 1 < top →
      a % 4 = 1 →
      Asm.heapGet ha a = 1 →
      CComp fs scratch top hf ha v (Asm.heapGet ha (a + 1)) →
      CComp fs scratch top hf ha (.VInr v) a
  | CompRef : ∀ l,
      CComp fs scratch top hf ha (.VRef l) (refAddr scratch l)
  | CompBase : ∀ b,
      CComp fs scratch top hf ha (.VBase b) (LeanCompiler.Untyped.Base.encode b)

def SlotsOk {nRegs : Nat}
    (fs : List Flat.Func) (scratch top : Nat) (hf : List Flat.Val) (sls : List (Option Flat.Val))
    (rs : Asm.Regs nRegs) (ha : Asm.Heap nRegs) : Prop :=
  ∀ sl v,
    Flat.get sls (.Slot sl) = some v →
      CComp fs scratch top hf ha v (Asm.get rs ha (genSlotR nRegs sl))

def HeapOk {nRegs : Nat}
    (fs : List Flat.Func) (scratch top : Nat) (hf : List Flat.Val) (ha : Asm.Heap nRegs) : Prop :=
  ∀ l v,
    Flat.lookup? hf l = some v →
      CComp fs scratch top hf ha v (Asm.heapGet ha (refAddr scratch l))

def StateOk {nRegs : Nat}
    (fs : List Flat.Func) (scratch top : Nat) (hf : List Flat.Val) (sls : List (Option Flat.Val))
    (rs : Asm.Regs nRegs) (ha : Asm.Heap nRegs) : Prop :=
  Asm.getReg rs (hptr nRegs) = top ∧
  Asm.getReg rs (rptr nRegs) = refAddr scratch hf.length ∧
  top % 4 = 1 ∧
  SlotsOk fs scratch top hf sls rs ha ∧
  HeapOk fs scratch top hf ha

theorem comp_of_ccomp {nRegs : Nat} :
    ∀ {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
      {v : Flat.Val} {w : Nat},
      CComp fs scratch top hf ha v w →
        Comp ha v w := by
  intro fs scratch top hf ha v w hComp
  induction hComp with
  | CompProc l =>
      exact Comp.CompProc l (genLabel fs l)
  | CompUnit n =>
      exact Comp.CompUnit n
  | CompPair x y a _ _ hx hy ihx ihy =>
      exact Comp.CompPair x y a ihx ihy
  | CompInl v a _ _ hTag hv ih =>
      exact Comp.CompInl v a hTag ih
  | CompInr v a _ _ hTag hv ih =>
      exact Comp.CompInr v a hTag ih
  | CompRef l =>
      exact Comp.CompRef l (refAddr scratch l)
  | CompBase b =>
      exact Comp.CompBase b

theorem genProg_correct {nRegs : Nat} :
    ∀ (pr : Flat.Prog) (r1 : Flat.Result),
      Flat.evalPr pr r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2 := by
  sorry

end LeanCompiler.Untyped.CodegenCorrect
