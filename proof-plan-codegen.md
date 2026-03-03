# Implementation Plan: genProg_correct

## Context
The goal is to prove `CodegenCorrect.genProg_correct`. In the Coq development, this is proved by generalizing to `genExp_correct` via an evaluation relation `evalB`, which relies on `cr` (correctness relation) that tracks mutability domains. The Lean port's `Comp` relation currently only tracks `Heap` and lacks the layout environment `top`, `refs`, and `scratch` boundaries that Coq uses to ensure pointers aren't overwritten.

## Proposed Strategy

1. **Update `Comp` Definition (Lean's `cr`)**
   The current Lean `Comp` needs parameters for `top` (the frontier of allocation) and `refs` (a mapping for `VRef`s), and potentially `scratch`.
   - Add `scratch` to `Comp`.
   - Add `top` and `refs : List Nat` to track the allocation pointer offset and reference addresses.
   - Define `Immutable a` as `scratch <= a < top ∧ ∀ a' ∈ refs, a' ≠ a`.
   - Wait: If `Comp` is used in `Compiler.lean`, any changes to `Comp` will require fixing `Compiler.lean` invocations.

2. **Analyze `Compiler.lean` usage**
   In `Compiler.lean`, `Comp` is used without `top`, `scratch` or `refs`. If we change `Comp`, `Compiler.lean` proofs will break.
   Alternatively, we can define a *new* internal relation `CompFull` in `CodegenCorrect.lean` that matches Coq's `cr`, prove `genProg_correct` using `CompFull`, and then prove `CompFull` implies `Comp` when appropriately instantiated (e.g. `refs = []`, `top = 0`).

3. **Define Evaluation Relations for `Asm`**
   - Coq defines `evalB` (inductive proposition) because reasoning about step-indexed engines or partial functions directly is hard. Lean defines `Asm.evalIs` and `Asm.evalBlock` natively as functional evaluators `partial def`. Since it's partial, we can map `Asm.evalBlock` to a newly defined inductive relation `Asm.EvalB`.
   - Define `EvalIs` and `EvalB` inductively in `Asm.lean` or `CodegenCorrect.lean`, and prove that if `EvalB` holds, then `evalBlock` termination/result matches. Wait, since `evalBlock` is `partial def`, it does not unfold well for proofs. A standard workaround is to define fuel-based evaluation or directly use the inductive `EvalPr`. 
   Wait... The user's code only has `partial def evalBlock` without a fuel variant. We will define an inductive semantic `EvalB` and assume/prove an equivalence, OR maybe we can just reason about `evalBlock` by unfolding. Actually, Lean 4's `partial def` cannot be easily reasoned about. We will need an inductive relation `EvalB` and prove `Asm.evalPr p = (h, r)` is modeled by it, or just state `EvalB` as the correctness. Let's look at `CodegenCorrect.lean` - it asserts `Asm.evalPr (genProg nRegs pr) = (h2, r2)`. If `Asm.evalPr` is partial, we can't prove this equality directly without an `unfold` lemma which Lean doesn't generate for `partial def`. Let's check if Lean can unfold `evalBlock`.

4. **Detailed Steps**
   - Translate Coq's `cr` to `CompFull (scratch top : Nat) (refs : List Nat) (h : Asm.Heap nRegs) : Flat.Val -> Nat -> Prop`
   - Translate Coq's `slotOk` and `refOk`.
   - Translate Coq's `evalB` to `EvalB` inductive prop.
   - Translate `genExp_correct` over `EvalB`.
   - Deduce `Asm.evalPr (genProg ..) = (h2, r2)` by providing an `evalBlock_of_EvalB` theorem, assuming Lean allows `partial def` reasoning, or by changing `Asm.evalPr` to a fueled def/inductive, or maybe there's a trick. Let's check `Asm.lean` again.
