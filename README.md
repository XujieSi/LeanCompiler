# LeanCompiler

LeanCompiler is a Lean 4 project for building and proving a compiler pipeline.

This work is inspired by:
- the original Lambda Tamer project: [https://ltamer.sourceforge.net](https://ltamer.sourceforge.net)
- Anthropic's compiler-engineering writeup: [https://www.anthropic.com/engineering/building-c-compiler](https://www.anthropic.com/engineering/building-c-compiler)

In that Anthropic post, they used vibe coding to implement a C compiler with GCC as a behavioral reference. LeanCompiler takes a different route: we still implement a practical compiler pipeline, but we also formalize semantics and correctness statements in Lean.

## What This Repository Teaches

LeanCompiler is designed as an educational codebase for:
- representing languages with binders (de Bruijn and PHOAS styles)
- defining executable compiler passes
- writing relational semantics
- proving pass-level and end-to-end correctness statements
- keeping implementation and proof development moving together

## High-Level Architecture

The untyped path (the current main focus) is:

`Source` -> `PHOASify` -> `Core` -> `CPSify` -> `CC` -> `CSE` -> `Flatten` -> `RegAlloc` -> `Codegen` -> `Asm`

Key distinction:
- `Source` is first-order de Bruijn syntax.
- `Core` is PHOAS syntax for easier semantic reasoning.
- `Compile` is the source-level compiler entrypoint.
- `CompileCore` is the core-level entrypoint (useful for internal testing/proofs).

## Source Language Features

`Source` is best described as an untyped, call-by-value functional language with imperative effects.

- Functional core: variables, lambdas, application, and let-binding.
- Recursion: function values carry a self binder (the basis for `Fix`-style recursion).
- Algebraic data: unit, pairs (`Pair/Fst/Snd`), sums (`Inl/Inr/Case`).
- Imperative state: mutable references (`New`, `Read`, `Write`).
- Exceptions: `Throw` and `Catch`.
- Base values: natural-number constants and equality test.
- Binding style: de Bruijn indices (`Fin n`) in `Source`; PHOAS is introduced later in `Core`.
- Not object-oriented: no classes, objects, methods, inheritance, or dynamic dispatch features.

## Repository Tour

### Untyped compiler and proofs

- `LeanCompiler/Untyped/Source.lean`
  - de Bruijn source language, substitution/renaming, source semantics.
- `LeanCompiler/Untyped/PHOASify.lean`
  - bridge from `Source` to `Core`, with semantic preservation lemmas.
- `LeanCompiler/Untyped/Core.lean`
  - PHOAS language and semantics.
  - includes optional surface syntax via:
    - `open scoped LeanCompiler.Untyped.Core.Syntax`
- `LeanCompiler/Untyped/CPS.lean`, `CPSify.lean`, `CPSifyCorrect.lean`
  - CPS IR, transformation, and correctness lemmas.
- `LeanCompiler/Untyped/CC.lean`, `CCWf.lean`, `CCCorrect.lean`
  - closure conversion and related correctness/well-formedness results.
- `LeanCompiler/Untyped/CSE.lean`
  - common subexpression elimination.
- `LeanCompiler/Untyped/Flat.lean`, `Flatten.lean`
  - flattened IR and translation from closed terms.
- `LeanCompiler/Untyped/RegAlloc.lean`
  - register-allocation dataflow and transformation logic.
- `LeanCompiler/Untyped/Codegen.lean`, `CodegenCorrect.lean`, `Asm.lean`
  - assembly generation, machine semantics, and correctness relation.
- `LeanCompiler/Untyped/Compiler.lean`
  - full pipeline composition and top-level correctness theorem (`Compile_correct`).
- `LeanCompiler/Untyped/Examples.lean`
  - executable sanity examples.

### Typed track (STLC / SysF / STLCPlus / Compose)

These directories provide additional formal-language and compiler experiments in Lean:
- `LeanCompiler/STLC`
- `LeanCompiler/SysF`
- `LeanCompiler/STLCPlus`
- `LeanCompiler/Compose`

## Build and Run

Build everything:

```bash
lake build
```

Build untyped examples only:

```bash
lake build LeanCompiler.Untyped.Examples
```

## Current Status

The implementation pipeline is largely complete and executable. Some proof surfaces still contain placeholders in parts of the development, so treat this as an actively maintained verified-compiler project rather than a fully closed proof artifact.

## Known Proof Gaps

Remaining admitted obligations are currently only termination proofs (`decreasing_by`) for recursive transformation definitions:
- `LeanCompiler/Untyped/CPSify.lean` (`cpsExp`)
- `LeanCompiler/Untyped/CC.lean` (`ccExp`, `ccPrimop`)
- `LeanCompiler/Untyped/CSE.lean` (`cseExp`, `cseProg`)

No `sorry` remains in the top-level compiler-correctness theorems themselves. In particular, `Compile_correct` in `LeanCompiler/Untyped/Compiler.lean` proves semantic preservation from source evaluation to assembly evaluation, assuming the above termination obligations.
