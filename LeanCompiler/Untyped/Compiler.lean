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

def compileFlat (e : Core.ExpClosed) : Flat.Prog :=
  FlattenProg (CseProg (CcProg (CpsExp e)))

def Compile (nRegs : Nat) (e : Core.ExpClosed) : Asm.Prog nRegs :=
  genProg nRegs (allocProg (compileFlat e))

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

def coreToClosedVal : Core.Val → Closed.Val
  | .VFunc l => .VCont l
  | .VUnit => .VUnit
  | .VPair x y => .VPair (coreToClosedVal x) (coreToClosedVal y)
  | .VInl v => .VInl (coreToClosedVal v)
  | .VInr v => .VInr (coreToClosedVal v)
  | .VRef l => .VRef l
  | .VBase b => .VBase b

def coreToClosedResult : Core.Result → Closed.Result
  | .Ans v => .Ans (coreToClosedVal v)
  | .Ex v => .Ex (coreToClosedVal v)

def coreToFlatVal : Core.Val → Flat.Val
  | .VFunc l => .VProc l
  | .VUnit => .VUnit
  | .VPair x y => .VPair (coreToFlatVal x) (coreToFlatVal y)
  | .VInl v => .VInl (coreToFlatVal v)
  | .VInr v => .VInr (coreToFlatVal v)
  | .VRef l => .VRef l
  | .VBase b => .VBase b

def coreToFlatResult : Core.Result → Flat.Result
  | .Ans v => .Ans (coreToFlatVal v)
  | .Ex v => .Ex (coreToFlatVal v)

@[simp] theorem toFlatVal_coreToClosedVal (v : Core.Val) :
    toFlatVal (coreToClosedVal v) = coreToFlatVal v := by
  induction v with
  | VFunc l =>
      rfl
  | VUnit =>
      rfl
  | VPair x y ihx ihy =>
      simp [coreToClosedVal, toFlatVal, coreToFlatVal, ihx, ihy]
  | VInl v ih =>
      simp [coreToClosedVal, toFlatVal, coreToFlatVal, ih]
  | VInr v ih =>
      simp [coreToClosedVal, toFlatVal, coreToFlatVal, ih]
  | VRef l =>
      rfl
  | VBase b =>
      rfl

@[simp] theorem toFlatResult_coreToClosedResult (r : Core.Result) :
    toFlatResult (coreToClosedResult r) = coreToFlatResult r := by
  cases r with
  | Ans v =>
      simp [coreToClosedResult, toFlatResult, toFlatVal_coreToClosedVal, coreToFlatResult]
  | Ex v =>
      simp [coreToClosedResult, toFlatResult, toFlatVal_coreToClosedVal, coreToFlatResult]

theorem compile_correct_aux
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  have hCc : Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1) :=
    cpsCc_correct e s h1 r1 hEval
  have hCse :
      Closed.EvalPr [] (CseProg (CcProg (CpsExp e)) Closed.Val) (coreToClosedResult r1) := by
    exact CseProg_correct (Pr := CcProg (CpsExp e)) (r := coreToClosedResult r1) (ccCps_wf e) hCc
  have hFlatClosed :
      Flat.evalPr (FlattenProg (CseProg (CcProg (CpsExp e))))
        (toFlatResult (coreToClosedResult r1)) := by
    exact flatten_correct (P := CseProg (CcProg (CpsExp e))) (r := coreToClosedResult r1) hCse
  have hFlat :
      Flat.evalPr (compileFlat e) (coreToFlatResult r1) := by
    simpa using hFlatClosed
  have hAlloc :
      Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r1) := by
    exact regAlloc_correct e r1 hFlat
  simpa [Compile] using codegen_correct
    (nRegs := nRegs)
    (pr := allocProg (compileFlat e))
    (r1 := r1)
    hAlloc

theorem compile_correct_aux_of_flatten_wf
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (cseCcCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CseProg (CcProg (CpsExp e))))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  have hCc : Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1) :=
    cpsCc_correct e s h1 r1 hEval
  have hCse :
      Closed.EvalPr [] (CseProg (CcProg (CpsExp e)) Closed.Val) (coreToClosedResult r1) := by
    exact CseProg_correct (Pr := CcProg (CpsExp e)) (r := coreToClosedResult r1) (ccCps_wf e) hCc
  have hFlatClosed :
      Flat.evalPr (FlattenProg (CseProg (CcProg (CpsExp e))))
        (toFlatResult (coreToClosedResult r1)) := by
    exact FlattenProg_correct
      (P := CseProg (CcProg (CpsExp e)))
      (r := coreToClosedResult r1)
      hCse
      (cseCcCps_wf e)
  have hFlat :
      Flat.evalPr (compileFlat e) (coreToFlatResult r1) := by
    simpa using hFlatClosed
  have hAlloc :
      Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r1) := by
    exact regAlloc_correct e r1 hFlat
  simpa [Compile] using codegen_correct
    (nRegs := nRegs)
    (pr := allocProg (compileFlat e))
    (r1 := r1)
    hAlloc

theorem compile_correct_aux_of_cc_wf
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact compile_correct_aux_of_flatten_wf
    cpsCc_correct
    ccCps_wf
    (fun e => CseProg_wf (Pr := CcProg (CpsExp e)) (ccCps_wf e))
    regAlloc_correct
    codegen_correct
    nRegs e s h1 r1 hEval

theorem compile_correct_aux_of_cps_wf
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (cps_wf :
      ∀ (e : Core.ExpClosed),
        CPS.ExpWf (CpsExp e))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact compile_correct_aux_of_cc_wf
    cpsCc_correct
    (fun e => CcProg_wf (E := CpsExp e) (cps_wf e))
    regAlloc_correct
    codegen_correct
    nRegs e s h1 r1 hEval

theorem compile_correct_aux_of_core_wf
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (core_wf :
      ∀ (e : Core.ExpClosed),
        Core.ExpWf e)
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact compile_correct_aux_of_cps_wf
    cpsCc_correct
    (fun e => CpsExp_wf (E := e) (core_wf e))
    regAlloc_correct
    codegen_correct
    nRegs e s h1 r1 hEval

theorem regAlloc_correct_of_compileFlat_assumptions
    (compileFlat_regAlloc_assumptions :
      ∀ (e : Core.ExpClosed),
        (compileFlat e).funcs = [] ∧
        (compileFlat e).nslots ≤ 1 ∧
        noEraseExp (compileFlat e).body = true) :
    ∀ (e : Core.ExpClosed) (r : Core.Result),
      Flat.evalPr (compileFlat e) (coreToFlatResult r) →
        Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r) := by
  intro e r hEval
  rcases compileFlat_regAlloc_assumptions e with ⟨hFuncs, hSmall, hNoErase⟩
  exact allocProg_correct_checked_emptyFuncs_smallSlots
    (pr := compileFlat e) (r := coreToFlatResult r)
    hFuncs hSmall hNoErase hEval

theorem Compile_correct_of_regAlloc_assumptions
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (compileFlat_regAlloc_assumptions :
      ∀ (e : Core.ExpClosed),
        (compileFlat e).funcs = [] ∧
        (compileFlat e).nslots ≤ 1 ∧
        noEraseExp (compileFlat e).body = true)
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact compile_correct_aux cpsCc_correct ccCps_wf flatten_correct
    (regAlloc_correct_of_compileFlat_assumptions compileFlat_regAlloc_assumptions)
    codegen_correct nRegs e s h1 r1 hEval

theorem Compile_correct
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact compile_correct_aux cpsCc_correct ccCps_wf flatten_correct regAlloc_correct codegen_correct nRegs e s h1 r1 hEval

theorem Compile_correct_of_flatten_wf
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (cseCcCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CseProg (CcProg (CpsExp e))))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact compile_correct_aux_of_flatten_wf
    cpsCc_correct ccCps_wf cseCcCps_wf regAlloc_correct codegen_correct
    nRegs e s h1 r1 hEval

theorem Compile_correct_of_cc_wf
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact compile_correct_aux_of_cc_wf
    cpsCc_correct ccCps_wf regAlloc_correct codegen_correct
    nRegs e s h1 r1 hEval

theorem Compile_correct_of_cps_wf
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (cps_wf :
      ∀ (e : Core.ExpClosed),
        CPS.ExpWf (CpsExp e))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact compile_correct_aux_of_cps_wf
    cpsCc_correct cps_wf regAlloc_correct codegen_correct
    nRegs e s h1 r1 hEval

theorem Compile_correct_of_core_wf
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (core_wf :
      ∀ (e : Core.ExpClosed),
        Core.ExpWf e)
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact compile_correct_aux_of_core_wf
    cpsCc_correct core_wf regAlloc_correct codegen_correct
    nRegs e s h1 r1 hEval

end Correctness

end LeanCompiler.Untyped.Compiler
