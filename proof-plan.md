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

## 4. Derive full-CC well-formedness automatically
- Remove the external `ccFull_wf` assumption by proving the needed `Closed.ProgWf` fact from existing wf witnesses.
- Use the source-aligned wf chain: `Phoasify_wf -> CpsExp_wf -> CC.Full.WfE`.

## 5. Internalize flatten correctness
- Replace the global `flatten_correct` assumption by composing established results (`CseProg_correct` + `FlattenProg_correct`) with the wf fact from Step 4.

## 6. Discharge regalloc obligations for aligned flat programs
- Remove the `regAlloc_correct` assumption by proving allocator side conditions for `compileFlatFull` outputs (or strengthening allocator theorems to derive them internally).
- This is expected to be one of the hardest steps.

## 7. Finish codegen correctness and close the top theorem
- Eliminate placeholder(s) in `CodegenCorrect` (`genProg_correct`).
- Use existing composition lemmas to complete the end-to-end `CompileSourceAligned` theorem without assumptions.

## Critical Path
- Highest-risk steps are 3, 6, and 7.
- Steps 4 and 5 are mostly integration once Step 3 is established.
