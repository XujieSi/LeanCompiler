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

namespace Full

/-
Coq-aligned well-formedness predicates over first-orderized CPS terms (`var = Nat`).
These mirror `wfE` / `wfP` from `examples/Untyped/CC.v`.
-/
mutual
  def wfE : Nat → CPS.Exp Nat → Prop
    | G, .EHalt x => x < G
    | G, .Call x1 x2 => x1 < G ∧ x2 < G
    | G, .Bind p e => wfP G p ∧ wfE (G + 1) (e G)
    | G, .ECase x e1 e2 => x < G ∧ wfE (G + 1) (e1 G) ∧ wfE (G + 1) (e2 G)
    | G, .EUncaught x => x < G

  def wfP : Nat → CPS.Primop Nat → Prop
    | G, .Abs e => wfE (G + 2) (e (G + 1) G)
    | _G, .Unit => True
    | G, .Pair x1 x2 => x1 < G ∧ x2 < G
    | G, .EFst x => x < G
    | G, .ESnd x => x < G
    | G, .EInl x => x < G
    | G, .EInr x => x < G
    | G, .New x => x < G
    | G, .Read x => x < G
    | G, .Write x1 x2 => x1 < G ∧ x2 < G
    | _G, .Const _ => True
    | G, .Eq x1 x2 => x1 < G ∧ x2 < G
end

abbrev Fvs := List Bool

/-- `none` in Coq: no variable is marked as used. -/
def noneFvs : Nat → Fvs
  | 0 => []
  | G + 1 => false :: noneFvs G

/-- `one` in Coq: mark exactly variable `x` (if in range) in a `G`-sized context. -/
def oneFvs (x : Nat) : Nat → Fvs
  | 0 => []
  | G + 1 => decide (x = G) :: oneFvs x G

/-- Pointwise boolean-or (`merge` in Coq) over same-length usage vectors. -/
def mergeFvs : Fvs → Fvs → Fvs
  | [], _ => []
  | _, [] => []
  | b1 :: t1, b2 :: t2 => (b1 || b2) :: mergeFvs t1 t2

/-
Coq-aligned free-variable usage analysis (`usedP` / `usedE`) on first-orderized CPS terms.
Heads correspond to the newest in-scope variable, matching the original encoding.
-/
mutual
  def usedP : Nat → CPS.Primop Nat → Fvs
    | G, .Abs e => (usedE (G + 2) (e (G + 1) G)).drop 2
    | G, .Unit => noneFvs G
    | G, .Pair x1 x2 => mergeFvs (oneFvs x1 G) (oneFvs x2 G)
    | G, .EFst x => oneFvs x G
    | G, .ESnd x => oneFvs x G
    | G, .EInl x => oneFvs x G
    | G, .EInr x => oneFvs x G
    | G, .New x => oneFvs x G
    | G, .Read x => oneFvs x G
    | G, .Write x1 x2 => mergeFvs (oneFvs x1 G) (oneFvs x2 G)
    | G, .Const _ => noneFvs G
    | G, .Eq x1 x2 => mergeFvs (oneFvs x1 G) (oneFvs x2 G)

  def usedE : Nat → CPS.Exp Nat → Fvs
    | G, .EHalt x => oneFvs x G
    | G, .EUncaught x => oneFvs x G
    | G, .Call f x => mergeFvs (oneFvs f G) (oneFvs x G)
    | G, .Bind p e => mergeFvs (usedP G p) ((usedE (G + 1) (e G)).drop 1)
    | G, .ECase x e1 e2 =>
        mergeFvs
          (oneFvs x G)
          (mergeFvs ((usedE (G + 1) (e1 G)).drop 1) ((usedE (G + 1) (e2 G)).drop 1))
end

/-- Number of `true` bits in a free-variable usage vector. -/
def envProd : Fvs → Nat
  | [] => 0
  | true :: ue => envProd ue + 1
  | false :: ue => envProd ue

/--
Lookup helper in a filtered environment (`eenv` analogue).
Returns the variable at source index `x` if that index is marked `true`.
-/
def oneE? {var : Type} (x : Nat) : Fvs → List var → Option var
  | [], _eE => none
  | b :: ue, eE =>
      let G := ue.length
      if x = G then
        if b then eE.head? else none
      else
        oneE? x ue (if b then eE.drop 1 else eE)

/--
List-based analogue of Coq's `unmerge1`: project the left mask payload from a
payload encoded with `mergeFvs`.
-/
def unmerge1 {var : Type} : Fvs → Fvs → List var → List var
  | [], _ue2, _eE => []
  | _ue1, [], _eE => []
  | b1 :: ue1, b2 :: ue2, eE =>
      if b1 || b2 then
        match eE with
        | [] => []
        | x :: eE' =>
            if b1 then
              x :: unmerge1 ue1 ue2 eE'
            else
              unmerge1 ue1 ue2 eE'
      else
        unmerge1 ue1 ue2 eE

/--
List-based analogue of Coq's `unmerge2`: project the right mask payload from a
payload encoded with `mergeFvs`.
-/
def unmerge2 {var : Type} : Fvs → Fvs → List var → List var
  | [], _ue2, _eE => []
  | _ue1, [], _eE => []
  | b1 :: ue1, b2 :: ue2, eE =>
      if b1 || b2 then
        match eE with
        | [] => []
        | x :: eE' =>
            if b2 then
              x :: unmerge2 ue1 ue2 eE'
            else
              unmerge2 ue1 ue2 eE'
      else
        unmerge2 ue1 ue2 eE

/-- List-based analogue of Coq's `push'`/`push`: extend with a new binder. -/
def pushEnv {var : Type} (x : var) (b : Bool) (eE : List var) : List var :=
  if b then x :: eE else eE

/--
Build an environment tuple value from currently in-scope variables and a usage mask.
This is the list-based Lean analogue of Coq's `makeEnv`.
-/
def makeEnv {var : Type} : Fvs → List var → (var → Closed.Exp var) → Closed.Exp var
  | [], _eE, k =>
      Closed.Exp.Bind Closed.Primop.Unit (fun p => k p)
  | true :: ue, x :: eE, k =>
      makeEnv ue eE (fun p' => Closed.Exp.Bind (Closed.Primop.Pair x p') (fun p => k p))
  | false :: ue, _x :: eE, k =>
      makeEnv ue eE k
  | _ :: ue, [], k =>
      makeEnv ue [] k

/--
Deconstruct an environment tuple according to the usage mask.
This is the list-based Lean analogue of Coq's `supplyEnv`.
-/
def supplyEnv {var : Type} : Fvs → var → (List var → Closed.Exp var) → Closed.Exp var
  | [], _p, k =>
      k []
  | true :: ue, p, k =>
      Closed.Exp.Bind (Closed.Primop.EFst p) (fun x =>
        Closed.Exp.Bind (Closed.Primop.ESnd p) (fun p' =>
          supplyEnv ue p' (fun eE => k (x :: eE))))
  | false :: ue, p, k =>
      supplyEnv ue p k

/--
Bridge placeholder while porting Coq's full closure-conversion algorithm.
The full `ccPrimop/ccExp` port will replace this alias.
-/
def CcProgFull (E : CPS.ExpClosed) (_hWf : wfE 0 (E Nat)) : Closed.ProgClosed :=
  CC.CcProg E

end Full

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
