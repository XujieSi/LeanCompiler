import LeanCompiler.Untyped.Core
import LeanCompiler.Untyped.Source
import LeanCompiler.Untyped.PHOASify
import LeanCompiler.Untyped.CPSify
import LeanCompiler.Untyped.CPSifyCorrect
import LeanCompiler.Untyped.CC
import LeanCompiler.Untyped.CCCorrect
import LeanCompiler.Untyped.CSE
import LeanCompiler.Untyped.Flatten
import LeanCompiler.Untyped.RegAlloc
import LeanCompiler.Untyped.Codegen
import LeanCompiler.Untyped.CodegenCorrect
import LeanCompiler.Untyped.Asm

namespace LeanCompiler.Untyped.Compiler

open LeanCompiler.Untyped.Core
open LeanCompiler.Untyped.Source
open LeanCompiler.Untyped.PHOASify
open LeanCompiler.Untyped.CPSify
open LeanCompiler.Untyped.CPSifyCorrect
open LeanCompiler.Untyped.CC
open LeanCompiler.Untyped.CCCorrect
open LeanCompiler.Untyped.CSE
open LeanCompiler.Untyped.Flatten
open LeanCompiler.Untyped.RegAlloc
open LeanCompiler.Untyped.Codegen
open LeanCompiler.Untyped.CodegenCorrect
open LeanCompiler.Untyped.Asm

def compileFlat (e : Core.ExpClosed) : Flat.Prog :=
  FlattenProg (CseProg (CcProg (CpsExp e)))

noncomputable def compileFlatFull (e : Core.ExpClosed) (hWf : CC.Full.wfE 0 (CpsExp e Nat)) : Flat.Prog :=
  FlattenProg (CseProg (CC.Full.CcProgFull (CpsExp e) hWf))

/--
Coq-aligned source→CPS well-formedness witness:
`Phoasify_wf` then `CpsExp_wf`, finally bridged to `CC.Full.wfE` via `CC.Full.WfE`.
-/
theorem ccFull_wf_of_phoasify (e : Source.ExpClosed) :
    CC.Full.wfE 0 (CpsExp (Phoasify e) Nat) := by
  exact CC.Full.WfE
    (E := CpsExp (Phoasify e))
    (CpsExp_wf (E := Phoasify e) (Phoasify_wf e))

/--
Coq-aligned source compilation pipeline:
`Flatten ∘ CSE ∘ CcProgFull ∘ CpsExp ∘ Phoasify`,
with wf evidence constructed from `Phoasify_wf` and `CpsExp_wf`.
-/
noncomputable def compileFlatSourceAligned (e : Source.ExpClosed) : Flat.Prog :=
  compileFlatFull (Phoasify e) (ccFull_wf_of_phoasify e)

def Compile (nRegs : Nat) (e : Core.ExpClosed) : Asm.Prog nRegs :=
  genProg nRegs (allocProg (compileFlat e))

noncomputable def CompileFull (nRegs : Nat) (e : Core.ExpClosed) (hWf : CC.Full.wfE 0 (CpsExp e Nat)) :
    Asm.Prog nRegs :=
  genProg nRegs (allocProg (compileFlatFull e hWf))

def CompileSource (nRegs : Nat) (e : Source.ExpClosed) : Asm.Prog nRegs :=
  Compile nRegs (Phoasify e)

/--
Coq-aligned source-level compiler entrypoint (corresponds to `Compiler.v`'s `Compile`).
-/
noncomputable def CompileSourceAligned (nRegs : Nat) (e : Source.ExpClosed) : Asm.Prog nRegs :=
  genProg nRegs (allocProg (compileFlatSourceAligned e))

noncomputable def CompileSourceFull (nRegs : Nat) (e : Source.ExpClosed)
    (hWf : CC.Full.wfE 0 (CpsExp (Phoasify e) Nat)) : Asm.Prog nRegs :=
  CompileFull nRegs (Phoasify e) hWf

@[simp] theorem compileFlatSourceAligned_eq_compileFlatFull_phoasify
    (e : Source.ExpClosed) :
    compileFlatSourceAligned e = compileFlatFull (Phoasify e) (ccFull_wf_of_phoasify e) := rfl

@[simp] theorem CompileSourceAligned_eq_CompileSourceFull
    (nRegs : Nat) (e : Source.ExpClosed) :
    CompileSourceAligned nRegs e =
      CompileSourceFull nRegs e (ccFull_wf_of_phoasify e) := by
  rfl

section Correctness

variable {nRegs : Nat}

theorem compileFlat_funcs_nil (e : Core.ExpClosed) :
    (compileFlat e).funcs = [] := by
  simp [compileFlat, FlattenProg, CseProg, CcProg, cseProg, flattenPr]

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

inductive CompS (h : Asm.Heap nRegs) : Source.Val → Nat → Prop where
  | CompFunc : ∀ l v,
      CompS h (.VFunc l) v
  | CompUnit : ∀ n,
      CompS h .VUnit n
  | CompPair : ∀ x y a,
      CompS h x (Asm.heapGet h a) →
      CompS h y (Asm.heapGet h (a + 1)) →
      CompS h (.VPair x y) a
  | CompInl : ∀ v a,
      Asm.heapGet h a = 0 →
      CompS h v (Asm.heapGet h (a + 1)) →
      CompS h (.VInl v) a
  | CompInr : ∀ v a,
      Asm.heapGet h a = 1 →
      CompS h v (Asm.heapGet h (a + 1)) →
      CompS h (.VInr v) a
  | CompRef : ∀ l v,
      CompS h (.VRef l) v
  | CompBase : ∀ b,
      CompS h (.VBase b) (LeanCompiler.Untyped.Base.encode b)

inductive CompRS (h : Asm.Heap nRegs) : Source.Result → Asm.Result → Prop where
  | CompAns : ∀ v1 v2,
      CompS h v1 v2 →
      CompRS h (.Ans v1) (.Ans v2)
  | CompEx : ∀ v1 v2,
      CompS h v1 v2 →
      CompRS h (.Ex v1) (.Ex v2)

theorem comp_trans
    (h : Asm.Heap nRegs) :
    ∀ {vSrc : Source.Val} {vCore : Core.Val} {w : Nat},
      PHOASify.Comp vSrc vCore →
      Comp h vCore w →
      CompS h vSrc w := by
  intro vSrc vCore w hSrcCore hCoreAsm
  induction hSrcCore generalizing w with
  | CompFunc l v =>
      exact CompS.CompFunc l w
  | CompUnit =>
      cases hCoreAsm with
      | CompUnit =>
          exact CompS.CompUnit w
  | CompPair x1 y1 x2 y2 hx hy ihx ihy =>
      cases hCoreAsm with
      | CompPair _ _ _ hx' hy' =>
          exact CompS.CompPair x1 y1 w (ihx hx') (ihy hy')
  | CompInl v1 v2 hv ih =>
      cases hCoreAsm with
      | CompInl _ _ hTag hSub =>
          exact CompS.CompInl v1 w hTag (ih hSub)
  | CompInr v1 v2 hv ih =>
      cases hCoreAsm with
      | CompInr _ _ hTag hSub =>
          exact CompS.CompInr v1 w hTag (ih hSub)
  | CompRef l v =>
      exact CompS.CompRef l w
  | CompBase b =>
      cases hCoreAsm with
      | CompBase _ =>
          exact CompS.CompBase b

theorem compR_trans
    (h : Asm.Heap nRegs) :
    ∀ {rSrc : Source.Result} {rCore : Core.Result} {rAsm : Asm.Result},
      PHOASify.CompR rSrc rCore →
      CompR h rCore rAsm →
      CompRS h rSrc rAsm := by
  intro rSrc rCore rAsm hSrcCore hCoreAsm
  cases hSrcCore with
  | CompAns vSrc vCore hComp =>
      cases hCoreAsm with
      | CompAns _ w hCompCoreAsm =>
          exact CompRS.CompAns vSrc w (comp_trans (h := h) hComp hCompCoreAsm)
  | CompEx vSrc vCore hComp =>
      cases hCoreAsm with
      | CompEx _ w hCompCoreAsm =>
          exact CompRS.CompEx vSrc w (comp_trans (h := h) hComp hCompCoreAsm)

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

theorem comp_of_codegenComp (h : Asm.Heap nRegs) :
    ∀ {v : Core.Val} {w : Nat},
      CodegenCorrect.Comp h (coreToFlatVal v) w →
      Comp h v w := by
  intro v w hComp
  induction v generalizing w with
  | VFunc l =>
      cases hComp with
      | CompProc =>
          exact Comp.CompFunc l w
  | VUnit =>
      cases hComp with
      | CompUnit =>
          exact Comp.CompUnit w
  | VPair x y ihx ihy =>
      cases hComp with
      | CompPair _ _ _ hx hy =>
          exact Comp.CompPair x y w (ihx hx) (ihy hy)
  | VInl v ih =>
      cases hComp with
      | CompInl _ _ hTag hSub =>
          exact Comp.CompInl v w hTag (ih hSub)
  | VInr v ih =>
      cases hComp with
      | CompInr _ _ hTag hSub =>
          exact Comp.CompInr v w hTag (ih hSub)
  | VRef l =>
      cases hComp with
      | CompRef =>
          exact Comp.CompRef l w
  | VBase b =>
      cases hComp with
      | CompBase =>
          exact Comp.CompBase b

theorem compR_of_codegenCompR (h : Asm.Heap nRegs) :
    ∀ {r : Core.Result} {rAsm : Asm.Result},
      CodegenCorrect.CompR h (coreToFlatResult r) rAsm →
      CompR h r rAsm := by
  intro r rAsm hCompR
  cases r with
  | Ans v =>
      cases hCompR with
      | CompAns _ w hComp =>
          exact CompR.CompAns v w (comp_of_codegenComp (h := h) hComp)
  | Ex v =>
      cases hCompR with
      | CompEx _ w hComp =>
          exact CompR.CompEx v w (comp_of_codegenComp (h := h) hComp)

theorem codegen_correct_of_ported_placeholder :
    ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
      Flat.evalPr pr (coreToFlatResult r1) →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro nRegs pr r1 hEval
  rcases (CodegenCorrect.genProg_correct (nRegs := nRegs) pr (coreToFlatResult r1) hEval) with
    ⟨h2, r2, hAsm, hCompR⟩
  exact ⟨h2, r2, hAsm, compR_of_codegenCompR (h := h2) hCompR⟩

theorem codegen_correct_rel_of_ported_placeholder :
    ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
      Flat.evalPr pr rFlat →
        ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
          Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
          CodegenCorrect.CompR h2 rFlat rAsm := by
  intro nRegs pr rFlat hEval
  exact CodegenCorrect.genProg_correct (nRegs := nRegs) pr rFlat hEval

theorem compW_ccLoose_flattenLoose_codegen_to_comp
    (h : Asm.Heap nRegs) :
    ∀ {vCore : Core.Val} {vCps : CPS.Val} {vClosed : Closed.Val} {vFlat : Flat.Val} {w : Nat},
      CPSifyCorrect.CompW vCore vCps →
      CCCorrect.CompLoose vCps vClosed →
      Flatten.CompLoose vClosed vFlat →
      CodegenCorrect.Comp h vFlat w →
      Comp h vCore w := by
  intro vCore vCps vClosed vFlat w hCompWCps hCompCc hCompFlat hCompCodegen
  induction hCompWCps generalizing vClosed vFlat w with
  | CompFunc l =>
      exact Comp.CompFunc l w
  | CompUnit =>
      cases hCompCc with
      | CompUnit =>
          cases hCompFlat with
          | CompUnit =>
              cases hCompCodegen with
              | CompUnit =>
                  exact Comp.CompUnit w
  | CompPair v1 v2 w1 w2 h1 h2 ih1 ih2 =>
      cases hCompCc with
      | CompPair _ _ _ _ hCc1 hCc2 =>
          cases hCompFlat with
          | CompPair _ _ _ _ hFl1 hFl2 =>
              cases hCompCodegen with
              | CompPair _ _ _ hCg1 hCg2 =>
                  exact Comp.CompPair v1 v2 w (ih1 hCc1 hFl1 hCg1) (ih2 hCc2 hFl2 hCg2)
  | CompInl v w' hSub ih =>
      cases hCompCc with
      | CompInl _ _ hCcSub =>
          cases hCompFlat with
          | CompInl _ _ hFlSub =>
              cases hCompCodegen with
              | CompInl _ _ hTagCg hCgSub =>
                  exact Comp.CompInl v w hTagCg (ih hCcSub hFlSub hCgSub)
  | CompInr v w' hSub ih =>
      cases hCompCc with
      | CompInr _ _ hCcSub =>
          cases hCompFlat with
          | CompInr _ _ hFlSub =>
              cases hCompCodegen with
              | CompInr _ _ hTagCg hCgSub =>
                  exact Comp.CompInr v w hTagCg (ih hCcSub hFlSub hCgSub)
  | CompRef l =>
      exact Comp.CompRef l w
  | CompBase b =>
      cases hCompCc with
      | CompBase =>
          cases hCompFlat with
          | CompBase =>
              cases hCompCodegen with
              | CompBase =>
                  exact Comp.CompBase b

theorem compRW_ccRLoose_flattenRLoose_codegenR_to_compR
    (h : Asm.Heap nRegs) :
    ∀ {rCore : Core.Result} {rCps : CPS.Result} {rClosed : Closed.Result}
      {rFlat : Flat.Result} {rAsm : Asm.Result},
      CPSifyCorrect.CompRW rCore rCps →
      CCCorrect.CompRLoose rCps rClosed →
      Flatten.CompRLoose rClosed rFlat →
      CodegenCorrect.CompR h rFlat rAsm →
      CompR h rCore rAsm := by
  intro rCore rCps rClosed rFlat rAsm hCompRW hCompCc hCompFlat hCompCodegen
  cases hCompRW with
  | CompAns vCore vCps hCompWCps =>
      cases hCompCc with
      | CompAns _ vClosed hCompCcV =>
          cases hCompFlat with
          | CompAns _ vFlat hCompFlatV =>
              cases hCompCodegen with
              | CompAns _ w hCompCodegenV =>
                  exact CompR.CompAns vCore w
                    (compW_ccLoose_flattenLoose_codegen_to_comp
                      (h := h) hCompWCps hCompCcV hCompFlatV hCompCodegenV)
  | CompEx vCore vCps hCompWCps =>
      cases hCompCc with
      | CompEx _ vClosed hCompCcV =>
          cases hCompFlat with
          | CompEx _ vFlat hCompFlatV =>
              cases hCompCodegen with
              | CompEx _ w hCompCodegenV =>
                  exact CompR.CompEx vCore w
                    (compW_ccLoose_flattenLoose_codegen_to_comp
                      (h := h) hCompWCps hCompCcV hCompFlatV hCompCodegenV)

theorem compLoose_ccLoose_flattenLoose_codegen_to_comp
    (h : Asm.Heap nRegs) :
    ∀ {vCore : Core.Val} {vCps : CPS.Val} {vClosed : Closed.Val} {vFlat : Flat.Val} {w : Nat},
      CPSifyCorrect.CompLoose vCore vCps →
      CCCorrect.CompLoose vCps vClosed →
      Flatten.CompLoose vClosed vFlat →
      CodegenCorrect.Comp h vFlat w →
      Comp h vCore w := by
  intro vCore vCps vClosed vFlat w hCompCoreCps hCompCc hCompFlat hCompCodegen
  induction hCompCoreCps generalizing vClosed vFlat w with
  | CompFunc l _ =>
      exact Comp.CompFunc l w
  | CompUnit =>
      cases hCompCc with
      | CompUnit =>
          cases hCompFlat with
          | CompUnit =>
              cases hCompCodegen with
              | CompUnit =>
                  exact Comp.CompUnit w
  | CompPair xCore yCore xCps yCps hX hY ihX ihY =>
      cases hCompCc with
      | CompPair _ _ _ _ hCcX hCcY =>
          cases hCompFlat with
          | CompPair _ _ _ _ hFlX hFlY =>
              cases hCompCodegen with
              | CompPair _ _ _ hCgX hCgY =>
                  exact Comp.CompPair xCore yCore w
                    (ihX hCcX hFlX hCgX)
                    (ihY hCcY hFlY hCgY)
  | CompInl vCore vCps hSub ih =>
      cases hCompCc with
      | CompInl _ _ hCcSub =>
          cases hCompFlat with
          | CompInl _ _ hFlSub =>
              cases hCompCodegen with
              | CompInl _ _ hTag hCgSub =>
                  exact Comp.CompInl vCore w hTag (ih hCcSub hFlSub hCgSub)
  | CompInr vCore vCps hSub ih =>
      cases hCompCc with
      | CompInr _ _ hCcSub =>
          cases hCompFlat with
          | CompInr _ _ hFlSub =>
              cases hCompCodegen with
              | CompInr _ _ hTag hCgSub =>
                  exact Comp.CompInr vCore w hTag (ih hCcSub hFlSub hCgSub)
  | CompRef l _ =>
      exact Comp.CompRef l w
  | CompBase b =>
      cases hCompCc with
      | CompBase =>
          cases hCompFlat with
          | CompBase =>
              cases hCompCodegen with
              | CompBase =>
                  exact Comp.CompBase b

theorem compRLoose_ccRLoose_flattenRLoose_codegenR_to_compR
    (h : Asm.Heap nRegs) :
    ∀ {rCore : Core.Result} {rCps : CPS.Result} {rClosed : Closed.Result}
      {rFlat : Flat.Result} {rAsm : Asm.Result},
      CPSifyCorrect.CompRLoose rCore rCps →
      CCCorrect.CompRLoose rCps rClosed →
      Flatten.CompRLoose rClosed rFlat →
      CodegenCorrect.CompR h rFlat rAsm →
      CompR h rCore rAsm := by
  intro rCore rCps rClosed rFlat rAsm hCompCoreCps hCompCc hCompFlat hCompCodegen
  cases hCompCoreCps with
  | CompAns vCore vCps hCompCoreCpsV =>
      cases hCompCc with
      | CompAns _ vClosed hCompCcV =>
          cases hCompFlat with
          | CompAns _ vFlat hCompFlatV =>
              cases hCompCodegen with
              | CompAns _ w hCompCodegenV =>
                  exact CompR.CompAns vCore w
                    (compLoose_ccLoose_flattenLoose_codegen_to_comp
                      (h := h) hCompCoreCpsV hCompCcV hCompFlatV hCompCodegenV)
  | CompEx vCore vCps hCompCoreCpsV =>
      cases hCompCc with
      | CompEx _ vClosed hCompCcV =>
          cases hCompFlat with
          | CompEx _ vFlat hCompFlatV =>
              cases hCompCodegen with
              | CompEx _ w hCompCodegenV =>
                  exact CompR.CompEx vCore w
                    (compLoose_ccLoose_flattenLoose_codegen_to_comp
                      (h := h) hCompCoreCpsV hCompCcV hCompFlatV hCompCodegenV)

theorem compW_comp_to_coreToClosedVal
    {vCore : Core.Val} {vCps : CPS.Val} {vClosed : Closed.Val} :
    CPSifyCorrect.CompW vCore vCps →
    CCCorrect.Comp vCps vClosed →
      vClosed = coreToClosedVal vCore := by
  intro hCompWCps hCompClosed
  induction hCompWCps generalizing vClosed with
  | CompFunc l =>
      cases hCompClosed with
      | CompCont =>
          rfl
  | CompUnit =>
      cases hCompClosed with
      | CompUnit =>
          rfl
  | CompPair v1 v2 w1 w2 h1 h2 ih1 ih2 =>
      cases hCompClosed with
      | CompPair _ _ _ _ h1' h2' =>
          simp [coreToClosedVal, ih1 h1', ih2 h2']
  | CompInl v w h ih =>
      cases hCompClosed with
      | CompInl _ _ h' =>
          simp [coreToClosedVal, ih h']
  | CompInr v w h ih =>
      cases hCompClosed with
      | CompInr _ _ h' =>
          simp [coreToClosedVal, ih h']
  | CompRef l =>
      cases hCompClosed with
      | CompRef =>
          rfl
  | CompBase b =>
      cases hCompClosed with
      | CompBase =>
          rfl

theorem coreToClosed_match :
    CCCorrect.CoreToClosedMatchSpec coreToClosedResult := by
  intro rCore rCps rClosed hCompRCps hCompRClosed
  cases hCompRCps with
  | CompAns vCore vCps hCompWCps =>
      cases hCompRClosed with
      | CompAns _ vClosed hCompClosed =>
          simp [coreToClosedResult, compW_comp_to_coreToClosedVal hCompWCps hCompClosed]
  | CompEx vCore vCps hCompWCps =>
      cases hCompRClosed with
      | CompEx _ vClosed hCompClosed =>
          simp [coreToClosedResult, compW_comp_to_coreToClosedVal hCompWCps hCompClosed]

theorem cpsCc_correct_strict_of_cpsify_spec
    (hCpsify : CPSifyCorrect.CpsExpCorrectSpec)
    (hCpsToClosed : CCCorrect.CpsToClosedBridgeSpec coreToClosedResult) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult rCore) := by
  intro e sCore hCore rCore hEval
  rcases hCpsify e sCore hCore rCore hEval with ⟨sCps, hCps, rCps, hCompR, hCompH, hEvalCps⟩
  exact hCpsToClosed e sCore hCore rCore sCps hCps rCps hCompR hCompH hEvalCps

theorem cpsCc_correct_strict_of_nil_specs
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilStrictSpec)
    (hCpsToClosed : CCCorrect.CpsToClosedNilBridgeSpec coreToClosedResult) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult rCore) := by
  intro e sCore hCore rCore hEval
  rcases hCpsify e sCore hCore rCore hEval with ⟨rCps, hEvalCps, hCompR⟩
  exact hCpsToClosed e rCore rCps hCompR hEvalCps

theorem cpsCc_correct_strict_of_nil_specs_via_cc
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilStrictSpec)
    (hCc : CCCorrect.CcProgCorrectNilStrictSpec) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult rCore) := by
  exact cpsCc_correct_strict_of_nil_specs hCpsify
    (CCCorrect.cpsToClosedNilBridge_of_specs coreToClosedResult hCc coreToClosed_match)

theorem cpsCc_full_correct_of_nil_specs_via_cc
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilStrictSpec)
    (hCcFull : CCCorrect.CcProgFullCorrectNilStrictSpec)
    (hWf : ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat)) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) (hWf e) Closed.Val) (coreToClosedResult rCore) := by
  intro e sCore hCore rCore hEval
  rcases hCpsify e sCore hCore rCore hEval with ⟨rCps, hEvalCps, hCompR⟩
  exact
    (CCCorrect.cpsToClosedFullNilBridge_of_specs coreToClosedResult hCcFull coreToClosed_match)
      e (hWf e) rCore rCps hCompR hEvalCps

theorem cpsCc_loose_of_nil_specs
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilSpec)
    (hCpsToClosedLoose : CCCorrect.CpsToClosedNilBridgeLooseSpec) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
          CPSifyCorrect.CompRLoose rCore rCps ∧
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
          CCCorrect.CompRLoose rCps rClosed := by
  intro e sCore hCore rCore hEval
  rcases hCpsify e sCore hCore rCore hEval with ⟨rCps, hEvalCps, hCompR⟩
  rcases hCpsToClosedLoose e rCore rCps hCompR hEvalCps with
    ⟨rClosed, hEvalClosed, hCompCc⟩
  exact ⟨rCps, rClosed, hCompR, hEvalClosed, hCompCc⟩

theorem cpsExpCorrectNil_of_wf_spec
    (hCpsify : CPSifyCorrect.CpsExpCorrectWfSpec)
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e) :
    CPSifyCorrect.CpsExpCorrectNilSpec := by
  intro e sCore hCore rCore hEval
  exact hCpsify e sCore hCore rCore hEval (core_wf e)

theorem cpsCc_loose_of_cpsify_wf_spec
    (hCpsify : CPSifyCorrect.CpsExpCorrectWfSpec)
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e)
    (hCpsToClosedLoose : CCCorrect.CpsToClosedNilBridgeLooseSpec) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
          CPSifyCorrect.CompRLoose rCore rCps ∧
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
          CCCorrect.CompRLoose rCps rClosed := by
  exact cpsCc_loose_of_nil_specs
    (cpsExpCorrectNil_of_wf_spec hCpsify core_wf)
    hCpsToClosedLoose

theorem cpsCc_full_loose_of_nil_specs
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilSpec)
    (hCpsToClosedFullLoose : CCCorrect.CpsToClosedFullNilBridgeLooseSpec)
    (hWf : ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat)) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
          CPSifyCorrect.CompRLoose rCore rCps ∧
          Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) (hWf e) Closed.Val) rClosed ∧
          CCCorrect.CompRLoose rCps rClosed := by
  intro e sCore hCore rCore hEval
  rcases hCpsify e sCore hCore rCore hEval with ⟨rCps, hEvalCps, hCompR⟩
  rcases hCpsToClosedFullLoose e (hWf e) rCore rCps hCompR hEvalCps with
    ⟨rClosed, hEvalClosed, hCompCc⟩
  exact ⟨rCps, rClosed, hCompR, hEvalClosed, hCompCc⟩

theorem cpsCc_full_loose_of_cpsify_wf_spec
    (hCpsify : CPSifyCorrect.CpsExpCorrectWfSpec)
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e)
    (hCpsToClosedFullLoose : CCCorrect.CpsToClosedFullNilBridgeLooseSpec)
    (hWf : ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat)) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
          CPSifyCorrect.CompRLoose rCore rCps ∧
          Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) (hWf e) Closed.Val) rClosed ∧
          CCCorrect.CompRLoose rCps rClosed := by
  exact cpsCc_full_loose_of_nil_specs
    (cpsExpCorrectNil_of_wf_spec hCpsify core_wf)
    hCpsToClosedFullLoose
    hWf

theorem cpsCc_correct_strict_of_ported_nil_placeholders :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult rCore) := by
  exact cpsCc_correct_strict_of_nil_specs_via_cc
    CPSifyCorrect.CpsExp_correct_nil_strict
    CCCorrect.CcProg_correct_nil_strict

theorem cpsCc_full_correct_of_ported_nil_placeholders
    (hWf : ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat)) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) (hWf e) Closed.Val) (coreToClosedResult rCore) := by
  exact cpsCc_full_correct_of_nil_specs_via_cc
    CPSifyCorrect.CpsExp_correct_nil_strict
    CCCorrect.CcProgFull_correct_nil_strict
    hWf

theorem cpsCc_loose_of_ported_nil_placeholders :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
          CPSifyCorrect.CompRLoose rCore rCps ∧
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
          CCCorrect.CompRLoose rCps rClosed := by
  exact cpsCc_loose_of_nil_specs
    CPSifyCorrect.CpsExp_correct_nil
    (CCCorrect.cpsToClosedNilBridgeLoose_of_specs CCCorrect.CcProg_correct_nil_loose)

theorem cpsCc_correct_of_nil_specs
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilSpec)
    (hCpsToClosedLoose : CCCorrect.CpsToClosedNilBridgeLooseSpec) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
          CPSifyCorrect.CompRLoose rCore rCps ∧
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
          CCCorrect.CompRLoose rCps rClosed := by
  exact cpsCc_loose_of_nil_specs hCpsify hCpsToClosedLoose

theorem cpsCc_correct_of_nil_specs_via_cc
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilSpec)
    (hCc : CCCorrect.CcProgCorrectNilLooseSpec) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
          CPSifyCorrect.CompRLoose rCore rCps ∧
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
          CCCorrect.CompRLoose rCps rClosed := by
  exact cpsCc_correct_of_nil_specs hCpsify
    (CCCorrect.cpsToClosedNilBridgeLoose_of_specs hCc)

theorem cpsCc_correct_of_ported_nil_placeholders :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
          CPSifyCorrect.CompRLoose rCore rCps ∧
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
          CCCorrect.CompRLoose rCps rClosed := by
  exact cpsCc_correct_of_nil_specs_via_cc
    CPSifyCorrect.CpsExp_correct_nil
    CCCorrect.CcProg_correct_nil_loose

theorem cpsCc_full_loose_of_ported_nil_placeholders
    (hWf : ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat)) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
          CPSifyCorrect.CompRLoose rCore rCps ∧
          Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) (hWf e) Closed.Val) rClosed ∧
          CCCorrect.CompRLoose rCps rClosed := by
  exact cpsCc_full_loose_of_nil_specs
    CPSifyCorrect.CpsExp_correct_nil
    (CCCorrect.cpsToClosedFullNilBridgeLoose_of_specs CCCorrect.CcProgFull_correct_nil_loose)
    hWf

theorem cpsCc_loose_of_CpsExp_correct_of_core_wf
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
          CPSifyCorrect.CompRLoose rCore rCps ∧
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
          CCCorrect.CompRLoose rCps rClosed := by
  exact cpsCc_loose_of_cpsify_wf_spec
    CPSifyCorrect.CpsExp_correct
    core_wf
    (CCCorrect.cpsToClosedNilBridgeLoose_of_specs CCCorrect.CcProg_correct_nil_loose)

theorem cpsCc_full_loose_of_CpsExp_correct_of_core_wf
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e)
    (hWf : ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat)) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
          CPSifyCorrect.CompRLoose rCore rCps ∧
          Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) (hWf e) Closed.Val) rClosed ∧
          CCCorrect.CompRLoose rCps rClosed := by
  exact cpsCc_full_loose_of_cpsify_wf_spec
    CPSifyCorrect.CpsExp_correct
    core_wf
    (CCCorrect.cpsToClosedFullNilBridgeLoose_of_specs CCCorrect.CcProgFull_correct_nil_loose)
    hWf

theorem compileFull_correct_aux
    (hWf : ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat))
    (cpsCc_full_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) (hWf e) Closed.Val) (coreToClosedResult r1))
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CC.Full.CcProgFull (CpsExp e) (hWf e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlatFull e (hWf e)) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlatFull e (hWf e))) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (CompileFull nRegs e (hWf e)) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  have hCc :
      Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) (hWf e) Closed.Val) (coreToClosedResult r1) :=
    cpsCc_full_correct e s h1 r1 hEval
  have hCse :
      Closed.EvalPr [] (CseProg (CC.Full.CcProgFull (CpsExp e) (hWf e)) Closed.Val) (coreToClosedResult r1) := by
    exact CseProg_correct
      (Pr := CC.Full.CcProgFull (CpsExp e) (hWf e))
      (r := coreToClosedResult r1)
      (ccFull_wf e)
      hCc
  have hFlatClosed :
      Flat.evalPr (FlattenProg (CseProg (CC.Full.CcProgFull (CpsExp e) (hWf e))))
        (toFlatResult (coreToClosedResult r1)) := by
    exact flatten_correct
      (P := CseProg (CC.Full.CcProgFull (CpsExp e) (hWf e)))
      (r := coreToClosedResult r1)
      hCse
  have hFlat :
      Flat.evalPr (compileFlatFull e (hWf e)) (coreToFlatResult r1) := by
    simpa [compileFlatFull] using hFlatClosed
  have hAlloc :
      Flat.evalPr (allocProg (compileFlatFull e (hWf e))) (coreToFlatResult r1) := by
    exact regAlloc_correct e r1 hFlat
  simpa [CompileFull] using codegen_correct
    (nRegs := nRegs)
    (pr := allocProg (compileFlatFull e (hWf e)))
    (r1 := r1)
    hAlloc

theorem compileFull_correct_aux_loose
    (hWf : ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat))
    (cpsCc_full_loose :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 rCore →
          ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
            CPSifyCorrect.CompRLoose rCore rCps ∧
            Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) (hWf e) Closed.Val) rClosed ∧
            CCCorrect.CompRLoose rCps rClosed)
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CC.Full.CcProgFull (CpsExp e) (hWf e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlatFull e (hWf e)) r →
          Flat.evalPr (allocProg (compileFlatFull e (hWf e))) r)
    (codegen_correct_rel :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 rCore →
      ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
        Asm.evalPr (CompileFull nRegs e (hWf e)) = (h2, rAsm) ∧ CompR h2 rCore rAsm := by
  intro hEval
  rcases cpsCc_full_loose e s h1 rCore hEval with ⟨rCps, rClosed, hCompRLoose, hCc, hCompCc⟩
  have hCse :
      Closed.EvalPr [] (CseProg (CC.Full.CcProgFull (CpsExp e) (hWf e)) Closed.Val) rClosed := by
    exact CseProg_correct
      (Pr := CC.Full.CcProgFull (CpsExp e) (hWf e))
      (r := rClosed)
      (ccFull_wf e)
      hCc
  have hFlat :
      Flat.evalPr (compileFlatFull e (hWf e)) (toFlatResult rClosed) := by
    simpa [compileFlatFull] using
      (flatten_correct (P := CseProg (CC.Full.CcProgFull (CpsExp e) (hWf e))) (r := rClosed) hCse)
  have hAlloc :
      Flat.evalPr (allocProg (compileFlatFull e (hWf e))) (toFlatResult rClosed) := by
    exact regAlloc_correct_any e (toFlatResult rClosed) hFlat
  rcases codegen_correct_rel nRegs (allocProg (compileFlatFull e (hWf e))) (toFlatResult rClosed) hAlloc with
    ⟨h2, rAsm, hAsm, hCompCodegen⟩
  have hCompFlat : Flatten.CompRLoose rClosed (toFlatResult rClosed) :=
    Flatten.compRLoose_toFlatResult rClosed
  have hCompCoreAsm : CompR h2 rCore rAsm :=
    compRLoose_ccRLoose_flattenRLoose_codegenR_to_compR
      (h := h2) hCompRLoose hCompCc hCompFlat hCompCodegen
  exact ⟨h2, rAsm, by simpa [CompileFull] using hAsm, hCompCoreAsm⟩

theorem CompileFull_correct_loose_of_ported_nil_placeholders
    (hWf : ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat))
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CC.Full.CcProgFull (CpsExp e) (hWf e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlatFull e (hWf e)) r →
          Flat.evalPr (allocProg (compileFlatFull e (hWf e))) r)
    (codegen_correct_rel :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 rCore →
      ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
        Asm.evalPr (CompileFull nRegs e (hWf e)) = (h2, rAsm) ∧ CompR h2 rCore rAsm := by
  intro hEval
  exact compileFull_correct_aux_loose
    hWf
    (cpsCc_full_loose_of_ported_nil_placeholders hWf)
    ccFull_wf
    flatten_correct
    regAlloc_correct_any
    codegen_correct_rel
    nRegs e s h1 rCore hEval

theorem CompileFull_correct_of_ported_nil_placeholders
    (hWf : ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat))
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CC.Full.CcProgFull (CpsExp e) (hWf e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlatFull e (hWf e)) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlatFull e (hWf e))) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (CompileFull nRegs e (hWf e)) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact compileFull_correct_aux
    hWf
    (cpsCc_full_correct_of_ported_nil_placeholders hWf)
    ccFull_wf
    flatten_correct
    regAlloc_correct
    codegen_correct
    nRegs e s h1 r1 hEval

theorem ccFull_wf_of_cps_wf
    (cps_wf : ∀ (e : Core.ExpClosed), CPS.ExpWf (CpsExp e)) :
    ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat) := by
  intro e
  exact CC.Full.WfE (E := CpsExp e) (cps_wf e)

theorem ccFull_wf_of_core_wf
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e) :
    ∀ (e : Core.ExpClosed), CC.Full.wfE 0 (CpsExp e Nat) := by
  intro e
  exact CC.Full.WfE (E := CpsExp e) (CpsExp_wf (E := e) (core_wf e))

theorem CompileFull_correct_of_ported_nil_placeholders_of_cps_wf
    (cps_wf : ∀ (e : Core.ExpClosed), CPS.ExpWf (CpsExp e))
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CC.Full.CcProgFull (CpsExp e) ((ccFull_wf_of_cps_wf cps_wf) e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlatFull e ((ccFull_wf_of_cps_wf cps_wf) e)) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlatFull e ((ccFull_wf_of_cps_wf cps_wf) e))) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (CompileFull nRegs e ((ccFull_wf_of_cps_wf cps_wf) e)) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact CompileFull_correct_of_ported_nil_placeholders
    (ccFull_wf_of_cps_wf cps_wf)
    ccFull_wf
    flatten_correct
    regAlloc_correct
    codegen_correct
    nRegs e s h1 r1 hEval

theorem CompileFull_correct_of_ported_nil_placeholders_of_core_wf
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e)
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CC.Full.CcProgFull (CpsExp e) ((ccFull_wf_of_core_wf core_wf) e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlatFull e ((ccFull_wf_of_core_wf core_wf) e)) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlatFull e ((ccFull_wf_of_core_wf core_wf) e))) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (CompileFull nRegs e ((ccFull_wf_of_core_wf core_wf) e)) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact CompileFull_correct_of_ported_nil_placeholders_of_cps_wf
    (fun e => CpsExp_wf (E := e) (core_wf e))
    ccFull_wf
    flatten_correct
    regAlloc_correct
    codegen_correct
    nRegs e s h1 r1 hEval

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

theorem compile_correct_aux_loose
    (cpsCc_loose :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 rCore →
          ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
            CPSifyCorrect.CompRLoose rCore rCps ∧
            Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
            CCCorrect.CompRLoose rCps rClosed)
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlat e) r →
          Flat.evalPr (allocProg (compileFlat e)) r)
    (codegen_correct_rel :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 rCore →
      ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
        Asm.evalPr (Compile nRegs e) = (h2, rAsm) ∧ CompR h2 rCore rAsm := by
  intro hEval
  rcases cpsCc_loose e s h1 rCore hEval with ⟨rCps, rClosed, hCompRLoose, hCc, hCompCc⟩
  have hCse :
      Closed.EvalPr [] (CseProg (CcProg (CpsExp e)) Closed.Val) rClosed := by
    exact CseProg_correct (Pr := CcProg (CpsExp e)) (r := rClosed) (ccCps_wf e) hCc
  have hFlat :
      Flat.evalPr (compileFlat e) (toFlatResult rClosed) := by
    exact flatten_correct (P := CseProg (CcProg (CpsExp e))) (r := rClosed) hCse
  have hAlloc :
      Flat.evalPr (allocProg (compileFlat e)) (toFlatResult rClosed) := by
    exact regAlloc_correct_any e (toFlatResult rClosed) hFlat
  rcases codegen_correct_rel nRegs (allocProg (compileFlat e)) (toFlatResult rClosed) hAlloc with
    ⟨h2, rAsm, hAsm, hCompCodegen⟩
  have hCompFlat : Flatten.CompRLoose rClosed (toFlatResult rClosed) :=
    Flatten.compRLoose_toFlatResult rClosed
  have hCompCoreAsm : CompR h2 rCore rAsm :=
    compRLoose_ccRLoose_flattenRLoose_codegenR_to_compR
      (h := h2) hCompRLoose hCompCc hCompFlat hCompCodegen
  exact ⟨h2, rAsm, by simpa [Compile] using hAsm, hCompCoreAsm⟩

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

theorem regAlloc_correct_of_compileFlat_assumptions_noFuncs
    (compileFlat_regAlloc_assumptions :
      ∀ (e : Core.ExpClosed),
        (compileFlat e).nslots ≤ 1 ∧
        noEraseExp (compileFlat e).body = true) :
    ∀ (e : Core.ExpClosed) (r : Core.Result),
      Flat.evalPr (compileFlat e) (coreToFlatResult r) →
        Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r) := by
  intro e r hEval
  rcases compileFlat_regAlloc_assumptions e with ⟨hSmall, hNoErase⟩
  exact allocProg_correct_checked_emptyFuncs_smallSlots
    (pr := compileFlat e) (r := coreToFlatResult r)
    (compileFlat_funcs_nil e) hSmall hNoErase hEval

theorem regAlloc_correct_any_of_compileFlat_assumptions
    (compileFlat_regAlloc_assumptions :
      ∀ (e : Core.ExpClosed),
        (compileFlat e).funcs = [] ∧
        (compileFlat e).nslots ≤ 1 ∧
        noEraseExp (compileFlat e).body = true) :
    ∀ (e : Core.ExpClosed) (r : Flat.Result),
      Flat.evalPr (compileFlat e) r →
        Flat.evalPr (allocProg (compileFlat e)) r := by
  intro e r hEval
  rcases compileFlat_regAlloc_assumptions e with ⟨hFuncs, hSmall, hNoErase⟩
  exact allocProg_correct_checked_emptyFuncs_smallSlots
    (pr := compileFlat e) (r := r)
    hFuncs hSmall hNoErase hEval

theorem regAlloc_correct_any_of_compileFlat_assumptions_noFuncs
    (compileFlat_regAlloc_assumptions :
      ∀ (e : Core.ExpClosed),
        (compileFlat e).nslots ≤ 1 ∧
        noEraseExp (compileFlat e).body = true) :
    ∀ (e : Core.ExpClosed) (r : Flat.Result),
      Flat.evalPr (compileFlat e) r →
        Flat.evalPr (allocProg (compileFlat e)) r := by
  intro e r hEval
  rcases compileFlat_regAlloc_assumptions e with ⟨hSmall, hNoErase⟩
  exact allocProg_correct_checked_emptyFuncs_smallSlots
    (pr := compileFlat e) (r := r)
    (compileFlat_funcs_nil e) hSmall hNoErase hEval

def compileFlatCounterexampleExp : Core.ExpClosed :=
  fun _ => Core.Exp.ELet
    (Core.Exp.Pair Core.Exp.Unit Core.Exp.Unit)
    (fun _ => Core.Exp.Unit)

theorem compileFlat_counterexample_noErase :
    noEraseExp (compileFlat compileFlatCounterexampleExp).body = false := by
  native_decide

theorem compileFlat_regAlloc_noFuncs_not_universal :
    ¬ (∀ (e : Core.ExpClosed),
      (compileFlat e).nslots ≤ 1 ∧
      noEraseExp (compileFlat e).body = true) := by
  intro h
  have hCtr : noEraseExp (compileFlat compileFlatCounterexampleExp).body = true :=
    (h compileFlatCounterexampleExp).2
  simp [compileFlat_counterexample_noErase] at hCtr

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

theorem Compile_correct_loose_of_regAlloc_assumptions
    (cpsCc_loose :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 rCore →
          ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
            CPSifyCorrect.CompRLoose rCore rCps ∧
            Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
            CCCorrect.CompRLoose rCps rClosed)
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
    (codegen_correct_rel :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 rCore →
      ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
        Asm.evalPr (Compile nRegs e) = (h2, rAsm) ∧ CompR h2 rCore rAsm := by
  intro hEval
  exact compile_correct_aux_loose
    cpsCc_loose
    ccCps_wf
    flatten_correct
    (regAlloc_correct_any_of_compileFlat_assumptions compileFlat_regAlloc_assumptions)
    codegen_correct_rel
    nRegs e s h1 rCore hEval

theorem Compile_correct_loose_of_regAlloc_assumptions_of_ported_nil_and_codegen_placeholders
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
    (nRegs : Nat) (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result) :
    Core.Eval [] [] (e Core.Val) sCore hCore rCore →
      ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
        Asm.evalPr (Compile nRegs e) = (h2, rAsm) ∧ CompR h2 rCore rAsm := by
  intro hEval
  exact Compile_correct_loose_of_regAlloc_assumptions
    cpsCc_loose_of_ported_nil_placeholders
    ccCps_wf
    flatten_correct
    compileFlat_regAlloc_assumptions
    codegen_correct_rel_of_ported_placeholder
    nRegs e sCore hCore rCore hEval

theorem Compile_correct_strict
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

theorem Compile_correct_loose
    (cpsCc_loose :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 rCore →
          ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
            CPSifyCorrect.CompRLoose rCore rCps ∧
            Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
            CCCorrect.CompRLoose rCps rClosed)
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlat e) r →
          Flat.evalPr (allocProg (compileFlat e)) r)
    (codegen_correct_rel :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 rCore →
        ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, rAsm) ∧ CompR h2 rCore rAsm := by
  intro hEval
  exact compile_correct_aux_loose
    cpsCc_loose
    ccCps_wf
    flatten_correct
    regAlloc_correct_any
    codegen_correct_rel
    nRegs e s h1 rCore hEval

theorem Compile_correct
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 rCore →
          ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
            CPSifyCorrect.CompRLoose rCore rCps ∧
            Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
            CCCorrect.CompRLoose rCps rClosed)
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlat e) r →
          Flat.evalPr (allocProg (compileFlat e)) r)
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 rCore →
        ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, rAsm) ∧ CompR h2 rCore rAsm := by
  intro hEval
  exact Compile_correct_loose
    cpsCc_correct
    ccCps_wf
    flatten_correct
    regAlloc_correct
    codegen_correct
    nRegs e s h1 rCore hEval

theorem Compile_correct_loose_of_cpsify_nil_spec
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilSpec)
    (hCpsToClosedLoose : CCCorrect.CpsToClosedNilBridgeLooseSpec)
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlat e) r →
          Flat.evalPr (allocProg (compileFlat e)) r)
    (codegen_correct_rel :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result) :
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, rAsm) ∧ CompR h2 rCore rAsm := by
  intro hEval
  exact Compile_correct_loose
    (cpsCc_loose_of_nil_specs hCpsify hCpsToClosedLoose)
    ccCps_wf flatten_correct regAlloc_correct_any codegen_correct_rel
    nRegs e sCore hCore rCore hEval

theorem Compile_correct_loose_of_cps_cc_specs
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilSpec)
    (hCcLoose : CCCorrect.CcProgCorrectNilLooseSpec)
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlat e) r →
          Flat.evalPr (allocProg (compileFlat e)) r)
    (codegen_correct_rel :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result) :
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, rAsm) ∧ CompR h2 rCore rAsm := by
  intro hEval
  exact Compile_correct_loose_of_cpsify_nil_spec
    hCpsify
    (CCCorrect.cpsToClosedNilBridgeLoose_of_specs hCcLoose)
    ccCps_wf flatten_correct regAlloc_correct_any codegen_correct_rel
    nRegs e sCore hCore rCore hEval

theorem Compile_correct_loose_of_ported_nil_placeholders
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlat e) r →
          Flat.evalPr (allocProg (compileFlat e)) r)
    (codegen_correct_rel :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result) :
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, rAsm) ∧ CompR h2 rCore rAsm := by
  intro hEval
  exact Compile_correct_loose
    cpsCc_loose_of_ported_nil_placeholders
    ccCps_wf flatten_correct regAlloc_correct_any codegen_correct_rel
    nRegs e sCore hCore rCore hEval

theorem Compile_correct_of_cpsify_spec
    (hCpsify : CPSifyCorrect.CpsExpCorrectSpec)
    (hCpsToClosed : CCCorrect.CpsToClosedBridgeSpec coreToClosedResult)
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
    (nRegs : Nat) (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result) :
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 rCore r2 := by
  intro hEval
  exact Compile_correct_strict
    (cpsCc_correct_strict_of_cpsify_spec hCpsify hCpsToClosed)
    ccCps_wf flatten_correct regAlloc_correct codegen_correct
    nRegs e sCore hCore rCore hEval

theorem Compile_correct_of_cpsify_nil_spec
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilStrictSpec)
    (hCpsToClosed : CCCorrect.CpsToClosedNilBridgeSpec coreToClosedResult)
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
    (nRegs : Nat) (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result) :
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 rCore r2 := by
  intro hEval
  exact Compile_correct_strict
    (cpsCc_correct_strict_of_nil_specs hCpsify hCpsToClosed)
    ccCps_wf flatten_correct regAlloc_correct codegen_correct
    nRegs e sCore hCore rCore hEval

theorem Compile_correct_of_cps_cc_specs
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilStrictSpec)
    (hCc : CCCorrect.CcProgCorrectNilStrictSpec)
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
    (nRegs : Nat) (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result) :
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 rCore r2 := by
  intro hEval
  exact Compile_correct_strict
    (cpsCc_correct_strict_of_nil_specs_via_cc hCpsify hCc)
    ccCps_wf flatten_correct regAlloc_correct codegen_correct
    nRegs e sCore hCore rCore hEval

theorem Compile_correct_of_ported_nil_placeholders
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
    (nRegs : Nat) (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result) :
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 rCore r2 := by
  intro hEval
  exact Compile_correct_strict
    cpsCc_correct_strict_of_ported_nil_placeholders
    ccCps_wf flatten_correct regAlloc_correct codegen_correct
    nRegs e sCore hCore rCore hEval

theorem CompileSource_correct_strict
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
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  rcases Phoasify_correct e hOut r1 hEval hSource with ⟨s, hCore, rCore, hCoreEval, hCompSrcCore⟩
  rcases (Compile_correct_strict cpsCc_correct ccCps_wf flatten_correct regAlloc_correct codegen_correct
      nRegs (Phoasify e) s hCore rCore hCoreEval) with ⟨h2, r2, hAsm, hCompCoreAsm⟩
  refine ⟨h2, r2, ?_, ?_⟩
  · simpa [CompileSource] using hAsm
  · exact compR_trans (h := h2) hCompSrcCore hCompCoreAsm

theorem CompileSource_correct_loose
    (cpsCc_loose :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 rCore →
          ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
            CPSifyCorrect.CompRLoose rCore rCps ∧
            Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
            CCCorrect.CompRLoose rCps rClosed)
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlat e) r →
          Flat.evalPr (allocProg (compileFlat e)) r)
    (codegen_correct_rel :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  rcases Phoasify_correct e hOut r1 hEval hSource with ⟨s, hCore, rCore, hCoreEval, hCompSrcCore⟩
  rcases (Compile_correct_loose cpsCc_loose ccCps_wf flatten_correct regAlloc_correct_any codegen_correct_rel
      nRegs (Phoasify e) s hCore rCore hCoreEval) with ⟨h2, r2, hAsm, hCompCoreAsm⟩
  refine ⟨h2, r2, ?_, ?_⟩
  · simpa [CompileSource] using hAsm
  · exact compR_trans (h := h2) hCompSrcCore hCompCoreAsm

theorem CompileSource_correct
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (rCore : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 rCore →
          ∃ (rCps : CPS.Result) (rClosed : Closed.Result),
            CPSifyCorrect.CompRLoose rCore rCps ∧
            Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
            CCCorrect.CompRLoose rCps rClosed)
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlat e) r →
          Flat.evalPr (allocProg (compileFlat e)) r)
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_loose
    cpsCc_correct
    ccCps_wf
    flatten_correct
    regAlloc_correct
    codegen_correct
    nRegs e hOut r1 hEval hSource

theorem CompileSource_correct_of_cpsify_spec
    (hCpsify : CPSifyCorrect.CpsExpCorrectSpec)
    (hCpsToClosed : CCCorrect.CpsToClosedBridgeSpec coreToClosedResult)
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
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_strict
    (cpsCc_correct_strict_of_cpsify_spec hCpsify hCpsToClosed)
    ccCps_wf flatten_correct regAlloc_correct codegen_correct
    nRegs e hOut r1 hEval hSource

theorem CompileSource_correct_of_cpsify_nil_spec
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilStrictSpec)
    (hCpsToClosed : CCCorrect.CpsToClosedNilBridgeSpec coreToClosedResult)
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
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_strict
    (cpsCc_correct_strict_of_nil_specs hCpsify hCpsToClosed)
    ccCps_wf flatten_correct regAlloc_correct codegen_correct
    nRegs e hOut r1 hEval hSource

theorem CompileSource_correct_of_cps_cc_specs
    (hCpsify : CPSifyCorrect.CpsExpCorrectNilStrictSpec)
    (hCc : CCCorrect.CcProgCorrectNilStrictSpec)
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
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_strict
    (cpsCc_correct_strict_of_nil_specs_via_cc hCpsify hCc)
    ccCps_wf flatten_correct regAlloc_correct codegen_correct
    nRegs e hOut r1 hEval hSource

theorem CompileSource_correct_of_ported_nil_placeholders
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
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_strict
    cpsCc_correct_strict_of_ported_nil_placeholders
    ccCps_wf flatten_correct regAlloc_correct codegen_correct
    nRegs e hOut r1 hEval hSource

theorem CompileSourceFull_correct_of_ported_nil_placeholders_of_core_wf
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e)
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CC.Full.CcProgFull (CpsExp e) ((ccFull_wf_of_core_wf core_wf) e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlatFull e ((ccFull_wf_of_core_wf core_wf) e)) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlatFull e ((ccFull_wf_of_core_wf core_wf) e))) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (rSrc : Source.Result) :
    Source.Eval [] e hOut rSrc →
    Source.isSource e →
      ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
        Asm.evalPr (CompileSourceFull nRegs e ((ccFull_wf_of_core_wf core_wf) (Phoasify e))) = (h2, rAsm) ∧
        CompRS h2 rSrc rAsm := by
  intro hEval hSource
  rcases Phoasify_correct e hOut rSrc hEval hSource with
    ⟨sCore, hCore, rCore, hCoreEval, hCompSrcCore⟩
  rcases
      (CompileFull_correct_of_ported_nil_placeholders_of_core_wf
        (core_wf := core_wf)
        (ccFull_wf := ccFull_wf)
        (flatten_correct := flatten_correct)
        (regAlloc_correct := regAlloc_correct)
        (codegen_correct := codegen_correct)
        (nRegs := nRegs)
        (e := Phoasify e)
        (s := sCore) (h1 := hCore) (r1 := rCore)
        hCoreEval) with
    ⟨h2, rAsm, hAsm, hCompCoreAsm⟩
  refine ⟨h2, rAsm, ?_, ?_⟩
  · simpa [CompileSourceFull] using hAsm
  · exact compR_trans (h := h2) hCompSrcCore hCompCoreAsm

theorem CompileSourceFull_correct_loose_of_ported_nil_placeholders_of_core_wf
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e)
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CC.Full.CcProgFull (CpsExp e) ((ccFull_wf_of_core_wf core_wf) e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlatFull e ((ccFull_wf_of_core_wf core_wf) e)) r →
          Flat.evalPr (allocProg (compileFlatFull e ((ccFull_wf_of_core_wf core_wf) e))) r)
    (codegen_correct_rel :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (rSrc : Source.Result) :
    Source.Eval [] e hOut rSrc →
    Source.isSource e →
      ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
        Asm.evalPr (CompileSourceFull nRegs e ((ccFull_wf_of_core_wf core_wf) (Phoasify e))) = (h2, rAsm) ∧
        CompRS h2 rSrc rAsm := by
  intro hEval hSource
  rcases Phoasify_correct e hOut rSrc hEval hSource with
    ⟨sCore, hCore, rCore, hCoreEval, hCompSrcCore⟩
  rcases
      (compileFull_correct_aux_loose
        (hWf := ccFull_wf_of_core_wf core_wf)
        (cpsCc_full_loose := cpsCc_full_loose_of_CpsExp_correct_of_core_wf
          (core_wf := core_wf)
          (hWf := ccFull_wf_of_core_wf core_wf))
        (ccFull_wf := ccFull_wf)
        (flatten_correct := flatten_correct)
        (regAlloc_correct_any := regAlloc_correct_any)
        (codegen_correct_rel := codegen_correct_rel)
        (nRegs := nRegs)
        (e := Phoasify e)
        (s := sCore) (h1 := hCore) (rCore := rCore)
        hCoreEval) with
    ⟨h2, rAsm, hAsm, hCompCoreAsm⟩
  refine ⟨h2, rAsm, ?_, ?_⟩
  · simpa [CompileSourceFull] using hAsm
  · exact compR_trans (h := h2) hCompSrcCore hCompCoreAsm

theorem CompileSourceAligned_correct_of_ported_nil_placeholders_of_core_wf
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e)
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CC.Full.CcProgFull (CpsExp e) ((ccFull_wf_of_core_wf core_wf) e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlatFull e ((ccFull_wf_of_core_wf core_wf) e)) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlatFull e ((ccFull_wf_of_core_wf core_wf) e))) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (rSrc : Source.Result) :
    Source.Eval [] e hOut rSrc →
    Source.isSource e →
      ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
        Asm.evalPr (CompileSourceAligned nRegs e) = (h2, rAsm) ∧
        CompRS h2 rSrc rAsm := by
  intro hEval hSource
  rcases
      (CompileSourceFull_correct_of_ported_nil_placeholders_of_core_wf
        (core_wf := core_wf)
        (ccFull_wf := ccFull_wf)
        (flatten_correct := flatten_correct)
        (regAlloc_correct := regAlloc_correct)
        (codegen_correct := codegen_correct)
        (nRegs := nRegs)
        (e := e)
        (hOut := hOut)
        (rSrc := rSrc)
        hEval hSource) with
    ⟨h2, rAsm, hAsm, hComp⟩
  refine ⟨h2, rAsm, ?_, hComp⟩
  simpa [CompileSourceAligned, compileFlatSourceAligned, CompileSourceFull, CompileFull, compileFlatFull] using hAsm

theorem CompileSourceAligned_correct_loose_of_ported_nil_placeholders_of_core_wf
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e)
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CC.Full.CcProgFull (CpsExp e) ((ccFull_wf_of_core_wf core_wf) e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlatFull e ((ccFull_wf_of_core_wf core_wf) e)) r →
          Flat.evalPr (allocProg (compileFlatFull e ((ccFull_wf_of_core_wf core_wf) e))) r)
    (codegen_correct_rel :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (rFlat : Flat.Result),
        Flat.evalPr pr rFlat →
          ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, rAsm) ∧
            CodegenCorrect.CompR h2 rFlat rAsm)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (rSrc : Source.Result) :
    Source.Eval [] e hOut rSrc →
    Source.isSource e →
      ∃ (h2 : Asm.Heap nRegs) (rAsm : Asm.Result),
        Asm.evalPr (CompileSourceAligned nRegs e) = (h2, rAsm) ∧
        CompRS h2 rSrc rAsm := by
  intro hEval hSource
  rcases
      (CompileSourceFull_correct_loose_of_ported_nil_placeholders_of_core_wf
        (core_wf := core_wf)
        (ccFull_wf := ccFull_wf)
        (flatten_correct := flatten_correct)
        (regAlloc_correct_any := regAlloc_correct_any)
        (codegen_correct_rel := codegen_correct_rel)
        (nRegs := nRegs)
        (e := e)
        (hOut := hOut)
        (rSrc := rSrc)
        hEval hSource) with
    ⟨h2, rAsm, hAsm, hComp⟩
  refine ⟨h2, rAsm, ?_, hComp⟩
  simpa [CompileSourceAligned, compileFlatSourceAligned, CompileSourceFull, CompileFull, compileFlatFull] using hAsm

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

theorem coreWf_of_parametricity
    [Core.ExpParametricity] :
    ∀ (e : Core.ExpClosed), Core.ExpWf e := by
  intro e var1 var2
  exact Core.expEquivClosed e var1 var2

theorem Compile_correct_of_core_parametricity
    [Core.ExpParametricity]
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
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
  exact Compile_correct_of_core_wf
    cpsCc_correct coreWf_of_parametricity regAlloc_correct codegen_correct
    nRegs e s h1 r1 hEval

theorem CompileSource_correct_of_core_parametricity
    [Core.ExpParametricity]
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  rcases Phoasify_correct e hOut r1 hEval hSource with ⟨s, hCore, rCore, hCoreEval, hCompSrcCore⟩
  rcases (Compile_correct_of_core_parametricity
      cpsCc_correct regAlloc_correct codegen_correct
      nRegs (Phoasify e) s hCore rCore hCoreEval) with ⟨h2, r2, hAsm, hCompCoreAsm⟩
  refine ⟨h2, r2, ?_, ?_⟩
  · simpa [CompileSource] using hAsm
  · exact compR_trans (h := h2) hCompSrcCore hCompCoreAsm

theorem Compile_correct_of_core_parametricity_of_ported_nil_placeholders
    [Core.ExpParametricity]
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
  exact Compile_correct_of_core_parametricity
    cpsCc_correct_strict_of_ported_nil_placeholders
    regAlloc_correct
    codegen_correct
    nRegs e s h1 r1 hEval

theorem CompileSource_correct_of_core_parametricity_of_ported_nil_placeholders
    [Core.ExpParametricity]
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_of_core_parametricity
    cpsCc_correct_strict_of_ported_nil_placeholders
    regAlloc_correct
    codegen_correct
    nRegs e hOut r1 hEval hSource

theorem CompileFull_correct_of_core_parametricity_of_ported_nil_placeholders
    [Core.ExpParametricity]
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf
          (CC.Full.CcProgFull (CpsExp e) ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlatFull e ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlatFull e ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)))
            (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
    Core.Eval [] [] (e Core.Val) s h1 r1 →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (CompileFull nRegs e ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)) = (h2, r2) ∧
        CompR h2 r1 r2 := by
  intro hEval
  exact CompileFull_correct_of_ported_nil_placeholders_of_core_wf
    coreWf_of_parametricity
    ccFull_wf
    flatten_correct
    regAlloc_correct
    codegen_correct
    nRegs e s h1 r1 hEval

theorem CompileSourceFull_correct_of_core_parametricity_of_ported_nil_placeholders
    [Core.ExpParametricity]
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf
          (CC.Full.CcProgFull (CpsExp e) ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlatFull e ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlatFull e ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)))
            (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
    Source.Eval [] e hOut r1 →
    Source.isSource e →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr
          (CompileSourceFull nRegs e ((ccFull_wf_of_core_wf coreWf_of_parametricity) (Phoasify e))) =
          (h2, r2) ∧
        CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSourceFull_correct_of_ported_nil_placeholders_of_core_wf
    coreWf_of_parametricity
    ccFull_wf
    flatten_correct
    regAlloc_correct
    codegen_correct
    nRegs e hOut r1 hEval hSource

theorem CompileSourceAligned_correct_of_core_parametricity_of_ported_nil_placeholders
    [Core.ExpParametricity]
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf
          (CC.Full.CcProgFull (CpsExp e) ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlatFull e ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlatFull e ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)))
            (coreToFlatResult r))
    (codegen_correct :
      ∀ (nRegs : Nat) (pr : Flat.Prog) (r1 : Core.Result),
        Flat.evalPr pr (coreToFlatResult r1) →
          ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
            Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
    Source.Eval [] e hOut r1 →
    Source.isSource e →
      ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
        Asm.evalPr (CompileSourceAligned nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSourceAligned_correct_of_ported_nil_placeholders_of_core_wf
    coreWf_of_parametricity
    ccFull_wf
    flatten_correct
    regAlloc_correct
    codegen_correct
    nRegs e hOut r1 hEval hSource

theorem Compile_correct_of_core_parametricity_of_regAlloc_assumptions
    [Core.ExpParametricity]
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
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
  exact Compile_correct_of_core_parametricity
    cpsCc_correct
    (regAlloc_correct_of_compileFlat_assumptions compileFlat_regAlloc_assumptions)
    codegen_correct
    nRegs e s h1 r1 hEval

theorem Compile_correct_of_core_parametricity_of_regAlloc_assumptions_of_ported_nil_placeholders
    [Core.ExpParametricity]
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
  exact Compile_correct_of_core_parametricity
    cpsCc_correct_strict_of_ported_nil_placeholders
    (regAlloc_correct_of_compileFlat_assumptions compileFlat_regAlloc_assumptions)
    codegen_correct
    nRegs e s h1 r1 hEval

theorem CompileSource_correct_of_core_parametricity_of_regAlloc_assumptions
    [Core.ExpParametricity]
    (cpsCc_correct :
      ∀ (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result),
        Core.Eval [] [] (e Core.Val) s h1 r1 →
          Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (coreToClosedResult r1))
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
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_of_core_parametricity
    cpsCc_correct
    (regAlloc_correct_of_compileFlat_assumptions compileFlat_regAlloc_assumptions)
    codegen_correct
    nRegs e hOut r1 hEval hSource

theorem CompileSource_correct_of_core_parametricity_of_regAlloc_assumptions_of_ported_nil_placeholders
    [Core.ExpParametricity]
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
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_of_core_parametricity
    cpsCc_correct_strict_of_ported_nil_placeholders
    (regAlloc_correct_of_compileFlat_assumptions compileFlat_regAlloc_assumptions)
    codegen_correct
    nRegs e hOut r1 hEval hSource

theorem Compile_correct_of_regAlloc_assumptions_of_ported_nil_placeholders
    [Core.ExpParametricity]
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
  exact Compile_correct_of_core_parametricity_of_regAlloc_assumptions_of_ported_nil_placeholders
    compileFlat_regAlloc_assumptions
    codegen_correct
    nRegs e s h1 r1 hEval

theorem CompileSource_correct_of_regAlloc_assumptions_of_ported_nil_placeholders
    [Core.ExpParametricity]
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
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_of_core_parametricity_of_regAlloc_assumptions_of_ported_nil_placeholders
    compileFlat_regAlloc_assumptions
    codegen_correct
    nRegs e hOut r1 hEval hSource

theorem Compile_correct_of_regAlloc_assumptions_of_ported_nil_and_codegen_placeholders
    [Core.ExpParametricity]
    (compileFlat_regAlloc_assumptions :
      ∀ (e : Core.ExpClosed),
        (compileFlat e).funcs = [] ∧
        (compileFlat e).nslots ≤ 1 ∧
        noEraseExp (compileFlat e).body = true)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact Compile_correct_of_regAlloc_assumptions_of_ported_nil_placeholders
    compileFlat_regAlloc_assumptions
    codegen_correct_of_ported_placeholder
    nRegs e s h1 r1 hEval

theorem CompileSource_correct_of_regAlloc_assumptions_of_ported_nil_and_codegen_placeholders
    [Core.ExpParametricity]
    (compileFlat_regAlloc_assumptions :
      ∀ (e : Core.ExpClosed),
        (compileFlat e).funcs = [] ∧
        (compileFlat e).nslots ≤ 1 ∧
        noEraseExp (compileFlat e).body = true)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_of_regAlloc_assumptions_of_ported_nil_placeholders
    compileFlat_regAlloc_assumptions
    codegen_correct_of_ported_placeholder
    nRegs e hOut r1 hEval hSource

theorem Compile_correct_of_regAlloc_noFuncs_assumptions_of_ported_nil_and_codegen_placeholders
    [Core.ExpParametricity]
    (compileFlat_regAlloc_assumptions :
      ∀ (e : Core.ExpClosed),
        (compileFlat e).nslots ≤ 1 ∧
        noEraseExp (compileFlat e).body = true)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact Compile_correct_of_core_parametricity
    cpsCc_correct_strict_of_ported_nil_placeholders
    (regAlloc_correct_of_compileFlat_assumptions_noFuncs compileFlat_regAlloc_assumptions)
    codegen_correct_of_ported_placeholder
    nRegs e s h1 r1 hEval

theorem CompileSource_correct_of_regAlloc_noFuncs_assumptions_of_ported_nil_and_codegen_placeholders
    [Core.ExpParametricity]
    (compileFlat_regAlloc_assumptions :
      ∀ (e : Core.ExpClosed),
        (compileFlat e).nslots ≤ 1 ∧
        noEraseExp (compileFlat e).body = true)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_of_core_parametricity
    cpsCc_correct_strict_of_ported_nil_placeholders
    (regAlloc_correct_of_compileFlat_assumptions_noFuncs compileFlat_regAlloc_assumptions)
    codegen_correct_of_ported_placeholder
    nRegs e hOut r1 hEval hSource

theorem Compile_correct_of_all_ported_placeholders
    [Core.ExpParametricity]
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact Compile_correct_of_core_parametricity_of_ported_nil_placeholders
    regAlloc_correct
    codegen_correct_of_ported_placeholder
    nRegs e s h1 r1 hEval

theorem CompileSource_correct_of_all_ported_placeholders
    [Core.ExpParametricity]
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlat e) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlat e)) (coreToFlatResult r))
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_of_core_parametricity_of_ported_nil_placeholders
    regAlloc_correct
    codegen_correct_of_ported_placeholder
    nRegs e hOut r1 hEval hSource

theorem CompileSourceAligned_correct_of_all_ported_placeholders
    [Core.ExpParametricity]
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf
          (CC.Full.CcProgFull (CpsExp e) ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct :
      ∀ (e : Core.ExpClosed) (r : Core.Result),
        Flat.evalPr (compileFlatFull e ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)) (coreToFlatResult r) →
          Flat.evalPr (allocProg (compileFlatFull e ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)))
            (coreToFlatResult r))
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSourceAligned nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSourceAligned_correct_of_core_parametricity_of_ported_nil_placeholders
    ccFull_wf
    flatten_correct
    regAlloc_correct
    codegen_correct_of_ported_placeholder
    nRegs e hOut r1 hEval hSource

theorem Compile_correct_loose_of_regAlloc_noFuncs_assumptions_of_ported_nil_and_codegen_placeholders
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (compileFlat_regAlloc_assumptions :
      ∀ (e : Core.ExpClosed),
        (compileFlat e).nslots ≤ 1 ∧
        noEraseExp (compileFlat e).body = true)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact Compile_correct_loose
    cpsCc_loose_of_ported_nil_placeholders
    ccCps_wf
    flatten_correct
    (regAlloc_correct_any_of_compileFlat_assumptions_noFuncs compileFlat_regAlloc_assumptions)
    codegen_correct_rel_of_ported_placeholder
    nRegs e s h1 r1 hEval

theorem CompileSource_correct_loose_of_regAlloc_noFuncs_assumptions_of_ported_nil_and_codegen_placeholders
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (compileFlat_regAlloc_assumptions :
      ∀ (e : Core.ExpClosed),
        (compileFlat e).nslots ≤ 1 ∧
        noEraseExp (compileFlat e).body = true)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_loose
    cpsCc_loose_of_ported_nil_placeholders
    ccCps_wf
    flatten_correct
    (regAlloc_correct_any_of_compileFlat_assumptions_noFuncs compileFlat_regAlloc_assumptions)
    codegen_correct_rel_of_ported_placeholder
    nRegs e hOut r1 hEval hSource

theorem Compile_correct_loose_of_all_ported_placeholders
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlat e) r →
          Flat.evalPr (allocProg (compileFlat e)) r)
    (nRegs : Nat) (e : Core.ExpClosed) (s : Core.Closures) (h1 : Core.Heap) (r1 : Core.Result) :
      Core.Eval [] [] (e Core.Val) s h1 r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (Compile nRegs e) = (h2, r2) ∧ CompR h2 r1 r2 := by
  intro hEval
  exact Compile_correct_loose
    cpsCc_loose_of_ported_nil_placeholders
    ccCps_wf
    flatten_correct
    regAlloc_correct_any
    codegen_correct_rel_of_ported_placeholder
    nRegs e s h1 r1 hEval

theorem CompileSource_correct_loose_of_all_ported_placeholders
    (ccCps_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf (CcProg (CpsExp e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlat e) r →
          Flat.evalPr (allocProg (compileFlat e)) r)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSource nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSource_correct_loose
    cpsCc_loose_of_ported_nil_placeholders
    ccCps_wf
    flatten_correct
    regAlloc_correct_any
    codegen_correct_rel_of_ported_placeholder
    nRegs e hOut r1 hEval hSource

theorem CompileSourceAligned_correct_loose_of_all_ported_placeholders
    [Core.ExpParametricity]
    (ccFull_wf :
      ∀ (e : Core.ExpClosed),
        Closed.ProgWf
          (CC.Full.CcProgFull (CpsExp e) ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)))
    (flatten_correct :
      ∀ (P : Closed.ProgClosed) (r : Closed.Result),
        Closed.EvalPr [] (P Closed.Val) r →
          Flat.evalPr (FlattenProg P) (toFlatResult r))
    (regAlloc_correct_any :
      ∀ (e : Core.ExpClosed) (r : Flat.Result),
        Flat.evalPr (compileFlatFull e ((ccFull_wf_of_core_wf coreWf_of_parametricity) e)) r →
          Flat.evalPr (allocProg (compileFlatFull e ((ccFull_wf_of_core_wf coreWf_of_parametricity) e))) r)
    (nRegs : Nat) (e : Source.ExpClosed) (hOut : Source.Heap) (r1 : Source.Result) :
      Source.Eval [] e hOut r1 →
      Source.isSource e →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (CompileSourceAligned nRegs e) = (h2, r2) ∧ CompRS h2 r1 r2 := by
  intro hEval hSource
  exact CompileSourceAligned_correct_loose_of_ported_nil_placeholders_of_core_wf
    coreWf_of_parametricity
    ccFull_wf
    flatten_correct
    regAlloc_correct_any
    codegen_correct_rel_of_ported_placeholder
    nRegs e hOut r1 hEval hSource

end Correctness

end LeanCompiler.Untyped.Compiler
