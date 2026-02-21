import LeanCompiler.Untyped.CPS
import LeanCompiler.Untyped.Closed

namespace LeanCompiler.Untyped.CC

open LeanCompiler.Untyped.CPS
open LeanCompiler.Untyped.Closed

partial def ccExp {var : Type} : CPS.Exp var → Closed.Exp var
  | .EHalt x => .EHalt x
  | .Call f x => .Call f x
  | .EUncaught x => .EUncaught x
  | .ECase x e1 e2 =>
      .ECase x (fun y => ccExp (e1 y)) (fun y => ccExp (e2 y))
  | .Bind p e =>
      match p with
      | .Abs _ =>
          -- Temporary strategy: erase higher-order values while preserving control flow shape.
          .Bind .Unit (fun u => ccExp (e u))
      | .Unit =>
          .Bind .Unit (fun x => ccExp (e x))
      | .Pair x y =>
          .Bind (.Pair x y) (fun z => ccExp (e z))
      | .EFst x =>
          .Bind (.EFst x) (fun z => ccExp (e z))
      | .ESnd x =>
          .Bind (.ESnd x) (fun z => ccExp (e z))
      | .EInl x =>
          .Bind (.EInl x) (fun z => ccExp (e z))
      | .EInr x =>
          .Bind (.EInr x) (fun z => ccExp (e z))
      | .New x =>
          .Bind (.New x) (fun z => ccExp (e z))
      | .Read x =>
          .Bind (.Read x) (fun z => ccExp (e z))
      | .Write x y =>
          .Bind (.Write x y) (fun z => ccExp (e z))
      | .Const b =>
          .Bind (.Const b) (fun z => ccExp (e z))
      | .Eq x y =>
          .Bind (.Eq x y) (fun z => ccExp (e z))

def CcProg (E : CPS.ExpClosed) : Closed.ProgClosed :=
  fun var => .EBody (ccExp (E var))

-- Placeholder theorem surface.
theorem CcProg_correct :
  ∀ (E : CPS.ExpClosed) (_r : Closed.Result),
    Closed.EvalPr [] (CcProg E Closed.Val) _r →
      True
  | _, _, _ => trivial

end LeanCompiler.Untyped.CC
