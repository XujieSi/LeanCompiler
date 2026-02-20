# LeanCompiler

Lean 4 port scaffold of `ltamer-2026/examples/STLC` with PHOAS-style embeddings.

## Repository setup

- Main repo: this directory (`LeanCompiler`)
- Coq reference repo as submodule: `ltamer-2026` at commit `bd3c01b0a209eef439d6e765a4efb5defdb33735`

## Implemented Lean modules

- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/STLC/Source.lean`
  - Source STLC PHOAS syntax (`var : Ty -> Type`), denotation, and term-equivalence interface.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/STLC/CPS.lean`
  - CPS language, denotation, and equivalence interface.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/STLC/CC.lean`
  - Closure-converted target language and denotation.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/STLC/CPSify.lean`
  - CPS type/term translation and logical relation (`LR`).
  - Correctness theorems currently declared as `axiom` placeholders.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/STLC/CCify.lean`
  - Closure conversion computation pass (`CcTerm`) with environment packing/unpacking and function hoisting utilities (`splice*`, `inside`, `mapFuncs`).
  - Uses typed de Bruijn-style reification (`NatVar`) and well-formedness witnesses (`WfTerm`, `WfPrimop`).
  - `ptermWf` and `CcTerm_correct` are currently axioms (proof work deferred).
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/STLC/Compile.lean`
  - `compile` pipeline and `compile_correct` theorem based on `CpsTerm` and `CcTerm`.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/STLC/Examples.lean`
  - Ported STLC examples (`fals`, `tru`, `ident`, `first`, `second`, etc.), CPS artifacts, and compile-level sanity lemmas.

## Build

```bash
lake build
```
