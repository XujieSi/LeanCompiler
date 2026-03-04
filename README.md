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
  - `splice_correct`, `CpsTerm_correct`, and `CpsTerm_correct_bool` are proved.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/STLC/CCify.lean`
  - Closure conversion computation pass (`CcTerm`) with environment packing/unpacking and function hoisting utilities (`splice*`, `inside`, `mapFuncs`).
  - Uses typed de Bruijn-style reification (`NatVar`) and well-formedness witnesses (`WfTerm`, `WfPrimop`).
  - Includes proved semantic lemmas for splicing and env pack/unpack helpers (`splicePrim_correct`, `spliceTerm_correct`, `spliceFuncs*_correct`, `inside_correct`, `packTerm_correct`, `unpackTerm_correct`).
  - `ptermWf` is derived from CPS term equivalence.
  - `CcTerm_correct` remains an axiom placeholder.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/STLC/Compile.lean`
  - `compile` pipeline and `compile_correct` theorem based on `CpsTerm` and `CcTerm`.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/STLC/Examples.lean`
  - Ported STLC examples (`fals`, `tru`, `ident`, `first`, `second`, etc.), CPS artifacts, and compile-level sanity lemmas.

### Untyped pipeline (work in progress)

- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/Untyped/Core.lean`
  - Untyped source-like PHOAS core syntax and big-step relational semantics.
  - Includes an optional scoped surface syntax layer:
    - enable with `open scoped LeanCompiler.Untyped.Core.Syntax`
    - provides forms like `Fun x => e`, `Fix F, x => e`, `Let x := e1 in e2`,
      `Case e Of x => e1 | y => e2`, `Throw e`, `e Catch x => h`, `^^n`, `e1 == e2`, etc.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/Untyped/CPS.lean`
  - CPS language and relational semantics.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/Untyped/CPSify.lean`
  - Computational CPS translation.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/Untyped/CC.lean`
  - Initial closure-conversion pass scaffold with executable transformation.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/Untyped/CSE.lean`
  - Common-subexpression elimination computation over symbolic values.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/Untyped/Flatten.lean`
  - Conversion from closed CPS to flat slot-based IR.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/Untyped/RegAlloc.lean`
  - Liveness/interference-driven register allocation computation.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/Untyped/Codegen.lean`
  - Flat-to-assembly code generation.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/Untyped/Compiler.lean`
  - End-to-end compile pipeline wiring.
- `/Users/six/Projects/lean-repos/LeanCompiler/LeanCompiler/Untyped/Examples.lean`
  - Untyped example terms, compiled artifacts, and executable smoke outputs.

Current caveats:
- Some semantic-correctness theorems are still placeholders.
- Closure conversion is still an initial executable scaffold, not yet proof-level faithful to the original Coq development.

## Build

```bash
lake build
```
