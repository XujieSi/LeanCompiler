# Proof Composition Plan: Top-Level Compiler Correctness

With the major theorems `regAlloc_correct` and `genProg_correct` approaching completion, the next stage of the project is to compose these results into the top-level compiler correctness theorems in `Compiler.lean`, structurally aligning with the `compile_correct` theorem from the original Coq implementation.

The primary target is to prove an assumption-free version of `CompileSourceAligned_correct` (or a similar top-level entry point). 

## 1. Eliminate `codegen_correct` Assumption
Currently, top-level theorems like `CompileSourceAligned_correct_of_ported_nil_placeholders_of_core_wf` take a `codegen_correct` hypothesis.
- **Action**: Once `genProg_correct` (and its dependencies like `genPrimop_correct`, `genLet_correct`, etc.) are fully `sorry`-free in `CodegenCorrect.lean` and `test_primop.lean`, use `genProg_correct` to directly instantiate and eliminate the `codegen_correct` hypothesis in `Compiler.lean`.

## 2. Eliminate `regAlloc_correct` Assumption
The theorems also take a `regAlloc_correct` hypothesis.
- **Action**: Use the verified `allocProg_correct` theorem from the Register Allocation phase to instantiate and remove the `regAlloc_correct` hypothesis. This may require proving that the outputs of `compileFlat` satisfy the allocator's preconditions (e.g., bounds constraints and `noEraseExp`).

## 3. Address `ported_nil_placeholders` (CPS / CC Correctness)
The name `_of_ported_nil_placeholders` indicates ongoing reliance on assumptions regarding the correctness of the frontend passes (CPS translation and Closure Conversion) when empty environments/contexts are used.
- **Action**: Finish the remaining semantic correctness proofs for `CPSify` and `CC` so that `cpsCc_correct_strict_of_ported_nil_placeholders` can be replaced with a fully verified composition of `CpsExpCorrect` and `CcProgCorrect`.

## 4. Unify Well-Formedness (`core_wf`)
Currently, `core_wf` is threaded as an assumption.
- **Action**: As demonstrated in `CompileSourceAligned_correct_of_core_parametricity_of_ported_nil_placeholders`, use `Core.ExpParametricity` to automatically discharge the `core_wf` obligations. Ensure this parametricity is proven or axiomatically accepted as per the Coq original.

## 5. Finalize `CompileSourceAligned_correct`
- **Action**: Roll all the above eliminated assumptions into a single, unconditional theorem `CompileSourceAligned_correct` (or `CompileSource_correct`). 
- **Verification**: The file `Compiler.lean` should compile with zero `sorry`s in the primary verification path, matching the structural guarantees of Coq's `compile_correct`.
