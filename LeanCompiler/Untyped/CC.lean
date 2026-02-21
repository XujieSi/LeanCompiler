import LeanCompiler.Untyped.CPS
import LeanCompiler.Untyped.Closed

namespace LeanCompiler.Untyped.CC

open LeanCompiler.Untyped.CPS
open LeanCompiler.Untyped.Closed

-- Closure conversion is the heaviest dependent part of the original Coq development.
-- Keep the interface stable and fill this implementation in incrementally.
axiom CcProg : CPS.ExpClosed → Closed.ProgClosed

-- Placeholder correctness surface.
axiom CcProg_correct :
  ∀ (E : CPS.ExpClosed) (r : Closed.Result),
    Closed.EvalPr [] (CcProg E Closed.Val) r →
      True

end LeanCompiler.Untyped.CC
