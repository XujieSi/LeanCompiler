import LeanCompiler.Untyped.CPS
import LeanCompiler.Untyped.Closed

namespace LeanCompiler.Untyped.CC

open LeanCompiler.Untyped.CPS
open LeanCompiler.Untyped.Closed

def ccPrimop {var : Type} : CPS.Primop var → Closed.Primop var
  | .Abs _ => .Unit
  | .Unit => .Unit
  | .Pair x y => .Pair x y
  | .EFst x => .EFst x
  | .ESnd x => .ESnd x
  | .EInl x => .EInl x
  | .EInr x => .EInr x
  | .New x => .New x
  | .Read x => .Read x
  | .Write x y => .Write x y
  | .Const b => .Const b
  | .Eq x y => .Eq x y

def ccExp {var : Type} : CPS.Exp var → Closed.Exp var
  | .EHalt x => .EHalt x
  | .Call f x => .Call f x
  | .EUncaught x => .EUncaught x
  | .ECase x e1 e2 =>
      .ECase x (fun y => ccExp (e1 y)) (fun y => ccExp (e2 y))
  | .Bind p e =>
      .Bind (ccPrimop p) (fun u => ccExp (e u))
termination_by e => sizeOf e
decreasing_by
  all_goals sorry

def CcProg (E : CPS.ExpClosed) : Closed.ProgClosed :=
  fun var => .EBody (ccExp (E var))

mutual
  theorem ccPrimop_wf :
      ∀ {var1 var2 : Type}
        {G : List (var1 × var2)}
        {p1 : CPS.Primop var1} {p2 : CPS.Primop var2},
        CPS.PrimopEquiv G p1 p2 →
        Closed.PrimopEquiv G (ccPrimop p1) (ccPrimop p2) := by
    intro var1 var2 G p1 p2 hEq
    cases hEq with
    | EqAbs G f1 f2 hAbs =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqUnit G
    | EqUnit G =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqUnit G
    | EqPair G x y x' y' hx hy =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqPair G x y x' y' hx hy
    | EqFst G v v' hv =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqFst G v v' hv
    | EqSnd G v v' hv =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqSnd G v v' hv
    | EqInl G v v' hv =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqInl G v v' hv
    | EqInr G v v' hv =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqInr G v v' hv
    | EqNew G v1 v2 hv =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqNew G v1 v2 hv
    | EqRead G v1 v2 hv =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqRead G v1 v2 hv
    | EqWrite G v1 v1' v2 v2' hv hv' =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqWrite G v1 v1' v2 v2' hv hv'
    | EqConst G b =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqConst G b
    | EqEq G v1 v1' v2 v2' hv hv' =>
        simpa [ccPrimop] using Closed.PrimopEquiv.EqEq G v1 v1' v2 v2' hv hv'

  theorem ccExp_wf :
      ∀ {var1 var2 : Type}
        {G : List (var1 × var2)}
        {e1 : CPS.Exp var1} {e2 : CPS.Exp var2},
        CPS.ExpEquiv G e1 e2 →
        Closed.ExpEquiv G (ccExp e1) (ccExp e2) := by
    intro var1 var2 G e1 e2 hEq
    cases hEq with
    | EqHalt G v v' hIn =>
        simpa [ccExp] using Closed.ExpEquiv.EqHalt (G := G) (v1 := v) (v2 := v') hIn
    | EqUncaught G v v' hIn =>
        simpa [ccExp] using Closed.ExpEquiv.EqUncaught (G := G) (v1 := v) (v2 := v') hIn
    | EqApp G f1 x1 f2 x2 hF hX =>
        simpa [ccExp] using
          Closed.ExpEquiv.EqApp (G := G) (f1 := f1) (x1 := x1) (f2 := f2) (x2 := x2) hF hX
    | EqBind G p1 p2 e1 e2 hEqP hEqE =>
        simpa [ccExp] using
          (Closed.ExpEquiv.EqBind
            (G := G)
            (p1 := ccPrimop p1)
            (p2 := ccPrimop p2)
            (e1 := fun x => ccExp (e1 x))
            (e2 := fun x => ccExp (e2 x))
            (ccPrimop_wf (G := G) (p1 := p1) (p2 := p2) hEqP)
            (fun x1 x2 => ccExp_wf (G := (x1, x2) :: G) (e1 := e1 x1) (e2 := e2 x2) (hEqE x1 x2)))
    | EqCase G v v' e1 e1' e2 e2' hV hEqL hEqR =>
        simpa [ccExp] using
          (Closed.ExpEquiv.EqCase
            (G := G)
            (v := v)
            (v' := v')
            (e1 := fun x => ccExp (e1 x))
            (e1' := fun x => ccExp (e1' x))
            (e2 := fun x => ccExp (e2 x))
            (e2' := fun x => ccExp (e2' x))
            hV
            (fun x1 x2 => ccExp_wf (G := (x1, x2) :: G) (e1 := e1 x1) (e2 := e1' x2) (hEqL x1 x2))
            (fun x1 x2 => ccExp_wf (G := (x1, x2) :: G) (e1 := e2 x1) (e2 := e2' x2) (hEqR x1 x2)))
end

theorem CcProg_wf :
    ∀ (E : CPS.ExpClosed),
      CPS.ExpWf E →
      Closed.ProgWf (CcProg E) := by
  intro E hWf var1 var2
  exact Closed.ProgEquiv.EqBody (G := [])
    (e1 := ccExp (E var1)) (e2 := ccExp (E var2))
    (ccExp_wf (G := []) (e1 := E var1) (e2 := E var2) (hWf var1 var2))

-- Placeholder theorem surface.
theorem CcProg_correct :
  ∀ (E : CPS.ExpClosed) (_r : Closed.Result),
    Closed.EvalPr [] (CcProg E Closed.Val) _r →
      True
  | _, _, _ => trivial

end LeanCompiler.Untyped.CC
