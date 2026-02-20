import LeanCompiler.Compose.CPSifySpec

namespace LeanCompiler.Compose.Ident

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPS
open LeanCompiler.Compose.CPSifySpec

def comp : Compilation :=
  { compExp := fun G e1 k _ke e2 =>
      ∃ F1 F2 x1 x2 kx,
        G = [(x1, x2), (F1, F2)] ∧
          e1 = .Var x1 ∧
          e2 = .Call kx x2 ∧
          k = (fun x => .Call kx x)
    compFunc := fun G f1 f2 =>
      G = [] ∧
        f1 = (fun _F x => .Var x) ∧
        f2 = (fun _F p =>
          .Bind (.EFst p) (fun x =>
            .Bind (.ESnd p) (fun p' =>
              .Bind (.EFst p') (fun k =>
                .Call k x)))) }

abbrev self : Compilation := comp

theorem compExp_intro
    (F1 : Core.Val) (F2 : CPS.Val) (x1 : Core.Val) (x2 kx : CPS.Val) :
    comp.compExp [(x1, x2), (F1, F2)]
      (.Var x1)
      (fun x => .Call kx x)
      (fun _ => .EUncaught)
      (.Call kx x2) := by
  refine ⟨F1, F2, x1, x2, kx, ?_⟩
  simp

theorem compFunc_intro :
    comp.compFunc []
      (fun _F x => (.Var x : Core.Exp Core.Val))
      (fun _F p =>
        (.Bind (.EFst p) (fun x =>
          .Bind (.ESnd p) (fun p' =>
            .Bind (.EFst p') (fun k =>
              .Call k x))) : CPS.Exp CPS.Val)) := by
  simp [comp]

end LeanCompiler.Compose.Ident
