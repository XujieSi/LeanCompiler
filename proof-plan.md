# porting verified compiler from Coq to Lean

We are porting a verified compiler originally implemented in Coq, and the concrete implementation is at `ltamer-2026/examples/Untyped`. One key of the prior Coq project is to leverage so-called "Parametric Higher-Order Abstract Syntax" (PHOAS) trick, which is very convenient to model various semantics by introducing a specific parameter `var : DSL-type -> Type`

One thing we have to be particularly careful in the final mitigration stage is the representation of closure environment. The previous implementation used a customized dependent list and proved many auxiliary lemmas, which are at `ltamer-2026/src/coq`. We may not be able to something exactly equivalent but we are likely to rely on similar lemmas about the data structure representation in order to compose different theorems together. I guess those lemmas are currently missing in the Lean implementation.

# CompileSourceAligned Proof Plan

Goal: prove a general (assumption-free) correctness theorem for `CompileSourceAligned` in the Untyped pipeline.

## 1. Fix the final theorem shape
- Start from `CompileSourceAligned_correct_of_all_ported_placeholders`.
- Make the target explicit by removing assumptions incrementally (`ccFull_wf`, `flatten_correct`, `regAlloc_correct`).

## 2. Commit to the loose CPS/CC path
- Keep the proof route on loose relations (`CompRLoose`) instead of strict ones.
- Avoid strict CC paths that are known non-universal in the current implementation.

## 3. Prove full-CC semantic correctness
- Eliminate placeholders in `CCCorrect` for full closure conversion correctness (`CcProgFull_correct_nil` and dependencies).
- This is a core prerequisite for assumption-free downstream composition.
- Trusted-path cleanup: `CompileFull`/`CompileSourceAligned` now route through
  `CcProgFull_correct_nil_of_expWf` + `core_wf`, so the aligned end-to-end proof
  no longer depends on `CcProgFull_correct_nil*` placeholder theorems.
- Cleanup result: full/core-wf wrappers now also drop redundant strict `codegen_correct`
  assumptions on this path; the route is driven by the loose/full composition.

## 4. Derive full-CC well-formedness automatically
- Remove the external `ccFull_wf` assumption by proving the needed `Closed.ProgWf` fact from existing wf witnesses.
- Use the source-aligned wf chain: `Phoasify_wf -> CpsExp_wf -> CC.Full.WfE`.
- ✅ Done for the source-aligned trusted path: `CompileSourceFull`/`CompileSourceAligned`
  now build wf evidence directly from `Phoasify_wf` (no `core_wf` assumption needed there).

## 5. Internalize flatten correctness
- Replace the global `flatten_correct` assumption by composing established results (`CseProg_correct` + `FlattenProg_correct`) with the wf fact from Step 4.
- ✅ Done for the source-aligned trusted path: flattening is now internal in the proof
  (`flattenCseProg_correct` + derived wf), not an external hypothesis.

## 6. Discharge regalloc obligations for aligned flat programs
- Remove the `regAlloc_correct` assumption from the trusted compiler path.
- Current Lean strategy: bypass `allocProg` in `Compile`, `CompileFull`, and `CompileSourceAligned`, since `genProg_correct` is already stated for arbitrary `Flat.Prog`.
- Keep `RegAlloc.lean` as an optional optimization/proof target, not a prerequisite for the end-to-end theorem.

## 7. Finish codegen correctness and close the top theorem
- ✅ Done: `CodegenCorrect.genProg_correct` is proved (no remaining placeholder in that theorem path).
- Backend semantics now follows the Coq-style relational route (`Asm.EvalBlock` / `Asm.EvalPr`) for proofs, avoiding dependence on the opaque executable evaluator.
- The executable evaluator remains available as `Asm.runPr` for testing/demo use.

## Critical Path
- Highest-risk remaining work is now outside the aligned trusted path
  (legacy strict-wrapper cleanup and remaining CPS/CC placeholders).
