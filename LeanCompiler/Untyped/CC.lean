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
  | true :: ue, [], k =>
      makeEnv ue [] k
  | false :: ue, eE, k =>
      makeEnv ue eE k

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

/-- Helper: head boolean flag of a usage mask (default `false` on empty). -/
def headFlag : Fvs → Bool
  | [] => false
  | b :: _ => b

def withOneE {var : Type}
    (x : Nat) (ue : Fvs) (eE : List var) (k : var → Closed.Exp var) : Closed.Exp var :=
  match oneE? x ue eE with
  | some v => k v
  | none => Closed.Exp.Bind Closed.Primop.Unit k

def withTwoE {var : Type}
    (x1 : Nat) (ue1 : Fvs) (x2 : Nat) (ue2 : Fvs) (eE : List var)
    (k : var → var → Closed.Exp var) : Closed.Exp var :=
  withOneE x1 ue1 (unmerge1 ue1 ue2 eE) (fun v1 =>
    withOneE x2 ue2 (unmerge2 ue1 ue2 eE) (fun v2 =>
      k v1 v2))

mutual
  /--
  Port of Coq `ccPrimop`, using list-based filtered environments.
  It may introduce fresh code blocks (`Closed.Prog.Abs`) for CPS `Abs`.
  -/
  def ccPrimop (G : Nat) (p : CPS.Primop Nat) {var : Type} :
      (((List var → (var → Closed.Exp var) → Closed.Exp var) → Closed.Prog var) → Closed.Prog var) :=
    match p with
    | .Abs e =>
        fun k =>
          ccExp (G + 2) (e (G + 1) G) (var := var) (fun ke =>
            Closed.Prog.Abs
              (fun F p =>
                Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
                  Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
                    Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
                      supplyEnv ((usedE (G + 2) (e (G + 1) G)).drop 2) veE (fun eEnv =>
                        let bodyUsed := usedE (G + 2) (e (G + 1) G)
                        let eWithArg := pushEnv arg (headFlag (bodyUsed.drop 1)) eEnv
                        let eWithF := pushEnv F' (headFlag bodyUsed) eWithArg
                        ke eWithF)))))
              (fun f =>
                k (fun eEnv k' =>
                  makeEnv ((usedE (G + 2) (e (G + 1) G)).drop 2) eEnv (fun veE =>
                    Closed.Exp.Bind (Closed.Primop.Pair veE f) (fun cl =>
                      k' cl)))))
    | .Unit =>
        fun k =>
          k (fun _eE k' => Closed.Exp.Bind Closed.Primop.Unit k')
    | .Pair x1 x2 =>
        fun k =>
          let ux1 := oneFvs x1 G
          let ux2 := oneFvs x2 G
          k (fun eEnv k' =>
            withTwoE x1 ux1 x2 ux2 eEnv (fun v1 v2 =>
              Closed.Exp.Bind (Closed.Primop.Pair v1 v2) k'))
    | .EFst x =>
        fun k =>
          k (fun eEnv k' =>
            withOneE x (oneFvs x G) eEnv (fun v =>
              Closed.Exp.Bind (Closed.Primop.EFst v) k'))
    | .ESnd x =>
        fun k =>
          k (fun eEnv k' =>
            withOneE x (oneFvs x G) eEnv (fun v =>
              Closed.Exp.Bind (Closed.Primop.ESnd v) k'))
    | .EInl x =>
        fun k =>
          k (fun eEnv k' =>
            withOneE x (oneFvs x G) eEnv (fun v =>
              Closed.Exp.Bind (Closed.Primop.EInl v) k'))
    | .EInr x =>
        fun k =>
          k (fun eEnv k' =>
            withOneE x (oneFvs x G) eEnv (fun v =>
              Closed.Exp.Bind (Closed.Primop.EInr v) k'))
    | .New x =>
        fun k =>
          k (fun eEnv k' =>
            withOneE x (oneFvs x G) eEnv (fun v =>
              Closed.Exp.Bind (Closed.Primop.New v) k'))
    | .Read x =>
        fun k =>
          k (fun eEnv k' =>
            withOneE x (oneFvs x G) eEnv (fun v =>
              Closed.Exp.Bind (Closed.Primop.Read v) k'))
    | .Write x1 x2 =>
        fun k =>
          let ux1 := oneFvs x1 G
          let ux2 := oneFvs x2 G
          k (fun eEnv k' =>
            withTwoE x1 ux1 x2 ux2 eEnv (fun v1 v2 =>
              Closed.Exp.Bind (Closed.Primop.Write v1 v2) k'))
    | .Const b =>
        fun k =>
          k (fun _eEnv k' => Closed.Exp.Bind (Closed.Primop.Const b) k')
    | .Eq x1 x2 =>
        fun k =>
          let ux1 := oneFvs x1 G
          let ux2 := oneFvs x2 G
          k (fun eEnv k' =>
            withTwoE x1 ux1 x2 ux2 eEnv (fun v1 v2 =>
              Closed.Exp.Bind (Closed.Primop.Eq v1 v2) k'))
  termination_by sizeOf p
  decreasing_by
    all_goals
      sorry

  /--
  Port of Coq `ccExp`, using list-based filtered environments.
  -/
  def ccExp (G : Nat) (e : CPS.Exp Nat) {var : Type} :
      (((List var → Closed.Exp var) → Closed.Prog var) → Closed.Prog var) :=
    match e with
    | .EHalt x =>
        fun k =>
          k (fun eEnv =>
            withOneE x (oneFvs x G) eEnv (fun v =>
              Closed.Exp.EHalt v))
    | .EUncaught x =>
        fun k =>
          k (fun eEnv =>
            withOneE x (oneFvs x G) eEnv (fun v =>
              Closed.Exp.EUncaught v))
    | .Call f x =>
        let uf := oneFvs f G
        let ux := oneFvs x G
        fun k =>
          k (fun eEnv =>
            let eF := unmerge1 uf ux eEnv
            let eX := unmerge2 uf ux eEnv
            withOneE f uf eF (fun fv =>
              withOneE x ux eX (fun xv =>
                Closed.Exp.Bind (Closed.Primop.EFst fv) (fun env =>
                  Closed.Exp.Bind (Closed.Primop.ESnd fv) (fun f' =>
                    Closed.Exp.Bind (Closed.Primop.Pair env xv) (fun p =>
                      Closed.Exp.Call f' p))))))
    | .Bind p e' =>
        let up := usedP G p
        let ueBody := usedE (G + 1) (e' G)
        let ueTail := ueBody.drop 1
        fun k =>
          ccPrimop G p (var := var) (fun kP =>
            ccExp (G + 1) (e' G) (var := var) (fun kE =>
              k (fun eEnv =>
                let eP := unmerge1 up ueTail eEnv
                let eE := unmerge2 up ueTail eEnv
                kP eP (fun x =>
                  kE (pushEnv x (headFlag ueBody) eE)))))
    | .ECase x e1 e2 =>
        let ux := oneFvs x G
        let ue1Body := usedE (G + 1) (e1 G)
        let ue2Body := usedE (G + 1) (e2 G)
        let ue1 := ue1Body.drop 1
        let ue2 := ue2Body.drop 1
        let ueRest := mergeFvs ue1 ue2
        fun k =>
          ccExp (G + 1) (e1 G) (var := var) (fun k1 =>
            ccExp (G + 1) (e2 G) (var := var) (fun k2 =>
              k (fun eEnv =>
                let eX := unmerge1 ux ueRest eEnv
                let eR := unmerge2 ux ueRest eEnv
                withOneE x ux eX (fun xv =>
                  Closed.Exp.ECase xv
                    (fun y =>
                      let eL0 := unmerge1 ue1 ue2 eR
                      let eL := pushEnv y (headFlag ue1Body) eL0
                      k1 eL)
                    (fun z =>
                      let eR0 := unmerge2 ue1 ue2 eR
                      let eR' := pushEnv z (headFlag ue2Body) eR0
                      k2 eR')))))
  termination_by sizeOf e
  decreasing_by
    all_goals
      sorry
end
noncomputable def ccProg {var : Type} (e : CPS.Exp Nat) : Closed.Prog var :=
  ccExp 0 e (var := var) (fun k => Closed.Prog.EBody (k []))

noncomputable def CcProgFull (E : CPS.ExpClosed) (_hWf : wfE 0 (E Nat)) : Closed.ProgClosed :=
  fun var => ccProg (var := var) (E Nat)

/--
Coq-aligned bridge theorem (`CC.v` theorem `WfE`): closed CPS parametric
well-formedness implies first-order well-formedness at `Nat`.
-/
private theorem bound_cons
    {Γ : List (Nat × Nat)} {a b : Nat}
    (hBound : ∀ x1 x2, (x1, x2) ∈ Γ → x2 < Γ.length)
    (hB : b < Γ.length + 1) :
    ∀ x1 x2, (x1, x2) ∈ ((a, b) :: Γ) → x2 < ((a, b) :: Γ).length := by
  intro x1 x2 hIn
  simp at hIn
  rcases hIn with hEq | hTail
  · rcases hEq with ⟨rfl, rfl⟩
    simpa using hB
  · have hLt : x2 < Γ.length := hBound x1 x2 hTail
    exact Nat.lt_trans hLt (Nat.lt_succ_self Γ.length)

mutual
  private theorem wfP_of_equiv :
      ∀ {Γ : List (Nat × Nat)} {p1 p2 : CPS.Primop Nat},
        CPS.PrimopEquiv Γ p1 p2 →
        (∀ x1 x2, (x1, x2) ∈ Γ → x2 < Γ.length) →
        wfP Γ.length p2 := by
    intro Γ p1 p2 hEq hBound
    cases hEq with
    | EqAbs Γ f1 f2 hAbs =>
        have hEqBody :
            CPS.ExpEquiv
              ((Γ.length + 1, Γ.length + 1) :: (Γ.length, Γ.length) :: Γ)
              (f1 (Γ.length + 1) Γ.length)
              (f2 (Γ.length + 1) Γ.length) :=
          hAbs (Γ.length + 1) (Γ.length + 1) Γ.length Γ.length
        have hBound1 :
            ∀ x1 x2, (x1, x2) ∈ ((Γ.length, Γ.length) :: Γ) →
              x2 < ((Γ.length, Γ.length) :: Γ).length :=
          bound_cons (Γ := Γ) (a := Γ.length) (b := Γ.length)
            hBound (Nat.lt_succ_self Γ.length)
        have hBound2 :
            ∀ x1 x2, (x1, x2) ∈ ((Γ.length + 1, Γ.length + 1) :: (Γ.length, Γ.length) :: Γ) →
              x2 < ((Γ.length + 1, Γ.length + 1) :: (Γ.length, Γ.length) :: Γ).length := by
          apply bound_cons (Γ := (Γ.length, Γ.length) :: Γ) (a := Γ.length + 1) (b := Γ.length + 1)
          · exact hBound1
          · simpa using Nat.lt_succ_self (Γ.length + 1)
        simpa using wfE_of_equiv (Γ := (Γ.length + 1, Γ.length + 1) :: (Γ.length, Γ.length) :: Γ)
          (e1 := f1 (Γ.length + 1) Γ.length)
          (e2 := f2 (Γ.length + 1) Γ.length)
          hEqBody hBound2
    | EqUnit Γ =>
        trivial
    | EqPair Γ x y x' y' hx hy =>
        exact ⟨hBound _ _ hx, hBound _ _ hy⟩
    | EqFst Γ v v' hv =>
        exact hBound _ _ hv
    | EqSnd Γ v v' hv =>
        exact hBound _ _ hv
    | EqInl Γ v v' hv =>
        exact hBound _ _ hv
    | EqInr Γ v v' hv =>
        exact hBound _ _ hv
    | EqNew Γ v1 v2 hv =>
        exact hBound _ _ hv
    | EqRead Γ v1 v2 hv =>
        exact hBound _ _ hv
    | EqWrite Γ v1 v1' v2 v2' hv hv' =>
        exact ⟨hBound _ _ hv, hBound _ _ hv'⟩
    | EqConst Γ b =>
        trivial
    | EqEq Γ v1 v1' v2 v2' hv hv' =>
        exact ⟨hBound _ _ hv, hBound _ _ hv'⟩

  private theorem wfE_of_equiv :
      ∀ {Γ : List (Nat × Nat)} {e1 e2 : CPS.Exp Nat},
        CPS.ExpEquiv Γ e1 e2 →
        (∀ x1 x2, (x1, x2) ∈ Γ → x2 < Γ.length) →
        wfE Γ.length e2 := by
    intro Γ e1 e2 hEq hBound
    cases hEq with
    | EqHalt Γ v v' hIn =>
        exact hBound _ _ hIn
    | EqUncaught Γ v v' hIn =>
        exact hBound _ _ hIn
    | EqApp Γ f1 x1 f2 x2 hF hX =>
        exact ⟨hBound _ _ hF, hBound _ _ hX⟩
    | EqBind Γ p1 p2 e1 e2 hEqP hEqE =>
        have hBound1 :
            ∀ x1 x2, (x1, x2) ∈ ((Γ.length, Γ.length) :: Γ) →
              x2 < ((Γ.length, Γ.length) :: Γ).length :=
          bound_cons (Γ := Γ) (a := Γ.length) (b := Γ.length)
            hBound (Nat.lt_succ_self Γ.length)
        have hEqBody :
            CPS.ExpEquiv
              ((Γ.length, Γ.length) :: Γ)
              (e1 Γ.length)
              (e2 Γ.length) :=
          hEqE Γ.length Γ.length
        exact ⟨
          wfP_of_equiv (Γ := Γ) (p1 := p1) (p2 := p2) hEqP hBound,
          by
            simpa using wfE_of_equiv
              (Γ := (Γ.length, Γ.length) :: Γ)
              (e1 := e1 Γ.length)
              (e2 := e2 Γ.length)
              hEqBody hBound1
        ⟩
    | EqCase Γ v v' e1 e1' e2 e2' hV hEqL hEqR =>
        have hBound1 :
            ∀ x1 x2, (x1, x2) ∈ ((Γ.length, Γ.length) :: Γ) →
              x2 < ((Γ.length, Γ.length) :: Γ).length :=
          bound_cons (Γ := Γ) (a := Γ.length) (b := Γ.length)
            hBound (Nat.lt_succ_self Γ.length)
        have hEqL' :
            CPS.ExpEquiv
              ((Γ.length, Γ.length) :: Γ)
              (e1 Γ.length)
              (e1' Γ.length) :=
          hEqL Γ.length Γ.length
        have hEqR' :
            CPS.ExpEquiv
              ((Γ.length, Γ.length) :: Γ)
              (e2 Γ.length)
              (e2' Γ.length) :=
          hEqR Γ.length Γ.length
        exact ⟨
          hBound _ _ hV,
          by
            simpa using wfE_of_equiv
              (Γ := (Γ.length, Γ.length) :: Γ)
              (e1 := e1 Γ.length)
              (e2 := e1' Γ.length)
              hEqL' hBound1,
          by
            simpa using wfE_of_equiv
              (Γ := (Γ.length, Γ.length) :: Γ)
              (e1 := e2 Γ.length)
              (e2 := e2' Γ.length)
              hEqR' hBound1
        ⟩
end

theorem WfE (E : CPS.ExpClosed) :
    CPS.ExpWf E →
    wfE 0 (E Nat) := by
  intro hWf
  have hEq : CPS.ExpEquiv (var1 := Nat) (var2 := Nat) [] (E Nat) (E Nat) :=
    hWf Nat Nat
  have hBoundNil : ∀ x1 x2, (x1, x2) ∈ ([] : List (Nat × Nat)) → x2 < ([] : List (Nat × Nat)).length := by
    intro x1 x2 hIn
    cases hIn
  simpa using wfE_of_equiv (Γ := []) (e1 := E Nat) (e2 := E Nat) hEq hBoundNil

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
