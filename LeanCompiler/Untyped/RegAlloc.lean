import LeanCompiler.Untyped.Flat

namespace LeanCompiler.Untyped.RegAlloc

open LeanCompiler.Untyped.Flat

def allocProg (pr : Flat.Prog) : Flat.Prog :=
  pr

-- Placeholder theorem surface.
axiom allocProg_correct :
  ∀ (pr : Flat.Prog) (r : Flat.Result),
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r

end LeanCompiler.Untyped.RegAlloc
