import LeanCompiler.Untyped.Core
import LeanCompiler.Untyped.CPS
import LeanCompiler.Untyped.CPSify
import LeanCompiler.Untyped.CPSifyCorrect
import LeanCompiler.Untyped.Closed
import LeanCompiler.Untyped.CC
import LeanCompiler.Untyped.CCWf

namespace LeanCompiler.Untyped.CCCorrect

open LeanCompiler.Untyped.Core
open LeanCompiler.Untyped.CPS
open LeanCompiler.Untyped.CPSify
open LeanCompiler.Untyped.CPSifyCorrect
open LeanCompiler.Untyped.Closed
open LeanCompiler.Untyped.CC

/-- Value-level projection from CPS runtime domain into Closed runtime domain. -/
@[simp] def toClosedVal : CPS.Val → Closed.Val
  | .VCont l => .VCont l
  | .VUnit => .VUnit
  | .VPair x y => .VPair (toClosedVal x) (toClosedVal y)
  | .VInl v => .VInl (toClosedVal v)
  | .VInr v => .VInr (toClosedVal v)
  | .VRef l => .VRef l
  | .VBase b => .VBase b

@[simp] def toClosedResult : CPS.Result → Closed.Result
  | .Ans v => .Ans (toClosedVal v)
  | .Ex v => .Ex (toClosedVal v)

@[simp] def toClosedHeap : CPS.Heap → Closed.Heap :=
  List.map toClosedVal

@[simp] def toClosedPrimop : CPS.PrimopV → Closed.PrimopV
  | .Abs _ => .Unit
  | .Unit => .Unit
  | .Pair x y => .Pair (toClosedVal x) (toClosedVal y)
  | .EFst x => .EFst (toClosedVal x)
  | .ESnd x => .ESnd (toClosedVal x)
  | .EInl x => .EInl (toClosedVal x)
  | .EInr x => .EInr (toClosedVal x)
  | .New x => .New (toClosedVal x)
  | .Read x => .Read (toClosedVal x)
  | .Write x y => .Write (toClosedVal x) (toClosedVal y)
  | .Const b => .Const b
  | .Eq x y => .Eq (toClosedVal x) (toClosedVal y)

theorem lookup_toClosedHeap
    {h : CPS.Heap} {n : Nat} {v : CPS.Val} :
    CPS.lookup? h n = some v →
      Closed.lookup? (toClosedHeap h) n = some (toClosedVal v) := by
  intro hLookup
  induction h generalizing n v with
  | nil =>
      simp [CPS.lookup?, toClosedHeap] at hLookup
  | cons x xs ih =>
      by_cases hTop : n = xs.length
      · rw [show CPS.lookup? (x :: xs) n = some x by simp [CPS.lookup?, hTop]] at hLookup
        cases hLookup
        simp [Closed.lookup?, toClosedHeap, hTop]
      · have hLookupTail : CPS.lookup? xs n = some v := by
          simpa [CPS.lookup?, hTop] using hLookup
        have hClosedTail : Closed.lookup? (toClosedHeap xs) n = some (toClosedVal v) := ih hLookupTail
        simpa [Closed.lookup?, toClosedHeap, hTop] using hClosedTail

@[simp] theorem updateAt_toClosedHeap
    (h : CPS.Heap) (n : Nat) (v : CPS.Val) :
    toClosedHeap (CPS.updateAt h n v) =
      Closed.updateAt (toClosedHeap h) n (toClosedVal v) := by
  induction h generalizing n with
  | nil =>
      simp [CPS.updateAt, Closed.updateAt, toClosedHeap]
  | cons x xs ih =>
      by_cases hTop : n = xs.length
      · simp [CPS.updateAt, Closed.updateAt, toClosedHeap, hTop]
      · simpa [CPS.updateAt, Closed.updateAt, toClosedHeap, hTop] using ih n

/--
First-order-ish closure conversion payloads from Coq `CCCorrect.v`.
These are scaffolding objects for proving full closure-conversion correctness.
-/
structure Pcl' where
  sP : Closed.Closures
  payloadP' : List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV
deriving Nonempty

structure Ecl' where
  sE : Closed.Closures
  payloadE' : List Closed.Val → Closed.ExpV
deriving Nonempty

mutual
  def ccPrimop'
      (fuel : Nat)
      (G : Nat) (p : CPS.Primop Nat) (s : Closed.Closures) :
      CC.Full.wfP G p → Pcl' :=
    fun hWf =>
      match fuel with
      | 0 =>
          {
            sP := s
            payloadP' := fun _eE k =>
              Closed.Exp.Bind Closed.Primop.Unit k
          }
      | fuel + 1 =>
          match p with
          | .Abs e =>
              let er := ccExp' fuel (G + 2) (e (G + 1) G) s hWf
              {
                sP := (fun F p =>
                  Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
                    Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
                      Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
                        CC.Full.supplyEnv ((CC.Full.usedE (G + 2) (e (G + 1) G)).drop 2) veE (fun eEnv =>
                          let bodyUsed := CC.Full.usedE (G + 2) (e (G + 1) G)
                          let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                          let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                          er.payloadE' eWithF))))
                ) :: er.sE
                payloadP' := fun eE k =>
                  CC.Full.makeEnv ((CC.Full.usedE (G + 2) (e (G + 1) G)).drop 2) eE (fun veE =>
                    Closed.Exp.Bind
                      (Closed.Primop.Pair veE (Closed.Val.VCont er.sE.length))
                      (fun cl => k cl))
              }
          | .Unit =>
              {
                sP := s
                payloadP' := fun _eE k =>
                  Closed.Exp.Bind Closed.Primop.Unit k
              }
          | .Pair x1 x2 =>
              {
                sP := s
                payloadP' := fun eE k =>
                  let ux1 := CC.Full.oneFvs x1 G
                  let ux2 := CC.Full.oneFvs x2 G
                  CC.Full.withTwoE x1 ux1 x2 ux2 eE (fun v1 v2 =>
                    Closed.Exp.Bind (Closed.Primop.Pair v1 v2) k)
              }
          | .EFst x =>
              {
                sP := s
                payloadP' := fun eE k =>
                  CC.Full.withOneE x (CC.Full.oneFvs x G) eE (fun v =>
                    Closed.Exp.Bind (Closed.Primop.EFst v) k)
              }
          | .ESnd x =>
              {
                sP := s
                payloadP' := fun eE k =>
                  CC.Full.withOneE x (CC.Full.oneFvs x G) eE (fun v =>
                    Closed.Exp.Bind (Closed.Primop.ESnd v) k)
              }
          | .EInl x =>
              {
                sP := s
                payloadP' := fun eE k =>
                  CC.Full.withOneE x (CC.Full.oneFvs x G) eE (fun v =>
                    Closed.Exp.Bind (Closed.Primop.EInl v) k)
              }
          | .EInr x =>
              {
                sP := s
                payloadP' := fun eE k =>
                  CC.Full.withOneE x (CC.Full.oneFvs x G) eE (fun v =>
                    Closed.Exp.Bind (Closed.Primop.EInr v) k)
              }
          | .New x =>
              {
                sP := s
                payloadP' := fun eE k =>
                  CC.Full.withOneE x (CC.Full.oneFvs x G) eE (fun v =>
                    Closed.Exp.Bind (Closed.Primop.New v) k)
              }
          | .Read x =>
              {
                sP := s
                payloadP' := fun eE k =>
                  CC.Full.withOneE x (CC.Full.oneFvs x G) eE (fun v =>
                    Closed.Exp.Bind (Closed.Primop.Read v) k)
              }
          | .Write x1 x2 =>
              {
                sP := s
                payloadP' := fun eE k =>
                  let ux1 := CC.Full.oneFvs x1 G
                  let ux2 := CC.Full.oneFvs x2 G
                  CC.Full.withTwoE x1 ux1 x2 ux2 eE (fun v1 v2 =>
                    Closed.Exp.Bind (Closed.Primop.Write v1 v2) k)
              }
          | .Const b =>
              {
                sP := s
                payloadP' := fun _eE k =>
                  Closed.Exp.Bind (Closed.Primop.Const b) k
              }
          | .Eq x1 x2 =>
              {
                sP := s
                payloadP' := fun eE k =>
                  let ux1 := CC.Full.oneFvs x1 G
                  let ux2 := CC.Full.oneFvs x2 G
                  CC.Full.withTwoE x1 ux1 x2 ux2 eE (fun v1 v2 =>
                    Closed.Exp.Bind (Closed.Primop.Eq v1 v2) k)
              }

  def ccExp'
      (fuel : Nat)
      (G : Nat) (e : CPS.Exp Nat) (s : Closed.Closures) :
      CC.Full.wfE G e → Ecl' :=
    fun hWf =>
      match fuel with
      | 0 =>
          {
            sE := s
            payloadE' := fun _ => Closed.Exp.EHalt Closed.Val.VUnit
          }
      | fuel + 1 =>
          match e with
          | .EHalt x =>
              {
                sE := s
                payloadE' := fun eE =>
                  CC.Full.withOneE x (CC.Full.oneFvs x G) eE (fun v =>
                    Closed.Exp.EHalt v)
              }
          | .EUncaught x =>
              {
                sE := s
                payloadE' := fun eE =>
                  CC.Full.withOneE x (CC.Full.oneFvs x G) eE (fun v =>
                    Closed.Exp.EUncaught v)
              }
          | .Call f x =>
              {
                sE := s
                payloadE' := fun eE =>
                  let uf := CC.Full.oneFvs f G
                  let ux := CC.Full.oneFvs x G
                  let eF := CC.Full.unmerge1 uf ux eE
                  let eX := CC.Full.unmerge2 uf ux eE
                  CC.Full.withOneE f uf eF (fun fv =>
                    CC.Full.withOneE x ux eX (fun xv =>
                      Closed.Exp.Bind (Closed.Primop.EFst fv) (fun env =>
                        Closed.Exp.Bind (Closed.Primop.ESnd fv) (fun f' =>
                          Closed.Exp.Bind (Closed.Primop.Pair env xv) (fun p =>
                            Closed.Exp.Call f' p)))))
              }
          | .Bind p e' =>
              let pr := ccPrimop' fuel G p s hWf.1
              let er := ccExp' fuel (G + 1) (e' G) pr.sP hWf.2
              {
                sE := er.sE
                payloadE' := fun eE =>
                  let up := CC.Full.usedP G p
                  let ueBody := CC.Full.usedE (G + 1) (e' G)
                  let ueTail := ueBody.drop 1
                  let eP := CC.Full.unmerge1 up ueTail eE
                  let eRest := CC.Full.unmerge2 up ueTail eE
                  pr.payloadP' eP (fun x =>
                    er.payloadE' (CC.Full.pushEnv x (CC.Full.headFlag ueBody) eRest))
              }
          | .ECase x e1 e2 =>
              let er1 := ccExp' fuel (G + 1) (e1 G) s hWf.2.1
              let er2 := ccExp' fuel (G + 1) (e2 G) er1.sE hWf.2.2
              {
                sE := er2.sE
                payloadE' := fun eE =>
                  let ux := CC.Full.oneFvs x G
                  let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                  let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                  let ue1 := ue1Body.drop 1
                  let ue2 := ue2Body.drop 1
                  let ueRest := CC.Full.mergeFvs ue1 ue2
                  let eX := CC.Full.unmerge1 ux ueRest eE
                  let eRest := CC.Full.unmerge2 ux ueRest eE
                  CC.Full.withOneE x ux eX (fun xv =>
                    Closed.Exp.ECase xv
                      (fun y =>
                        let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                        let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                        er1.payloadE' eL)
                      (fun z =>
                        let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                        let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                        er2.payloadE' eR))
              }
end

/--
List-based analogue of Coq `envTuple` from `CCCorrect.v`.
Build a nested pair carrying exactly the variables selected by usage mask `ue`.
-/
def envTuple : CC.Full.Fvs → List Closed.Val → Closed.Val
  | [], _ => .VUnit
  | true :: ue, x :: eE => .VPair x (envTuple ue eE)
  | true :: _, [] => .VUnit
  | false :: ue, eE => envTuple ue eE

theorem envTuple_nil :
    ∀ ue : CC.Full.Fvs, envTuple ue [] = Closed.Val.VUnit := by
  intro ue
  induction ue with
  | nil =>
      simp [envTuple]
  | cons b ue ih =>
      cases b with
      | false =>
          simpa [envTuple] using ih
      | true =>
          simp [envTuple]

/--
Coq-aligned helper (`supplyEnv_correct`): if `k` evaluates under a selected
environment list `eE`, then deconstructing `envTuple ue eE` with `supplyEnv`
and continuing with `k` also evaluates to the same result.
-/
theorem supplyEnv_correct :
    ∀ (s : Closed.Closures) (h : Closed.Heap) (r : Closed.Result)
      (ue : CC.Full.Fvs) (eE : List Closed.Val) (k : List Closed.Val → Closed.ExpV),
      eE.length = CC.Full.envProd ue →
      Closed.Eval s h (k eE) r →
      Closed.Eval s h (CC.Full.supplyEnv ue (envTuple ue eE) k) r := by
  intro s h r ue
  induction ue generalizing h r with
  | nil =>
      intro eE k hLen hEval
      have hNil : eE = [] := by
        cases eE with
        | nil => rfl
        | cons x xs =>
            simp [CC.Full.envProd] at hLen
      subst hNil
      simpa [CC.Full.supplyEnv, envTuple] using hEval
  | cons b ue ih =>
      cases b with
      | false =>
          intro eE k hLen hEval
          simpa [CC.Full.supplyEnv, envTuple, CC.Full.envProd] using
            (ih (h := h) (r := r) eE k hLen hEval)
      | true =>
          intro eE k hLen hEval
          cases eE with
          | nil =>
              simp [CC.Full.envProd] at hLen
          | cons x eE =>
              have hSucc : Nat.succ eE.length = Nat.succ (CC.Full.envProd ue) := by
                simpa [CC.Full.envProd, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm,
                  Nat.add_comm] using hLen
              have hLenTail : eE.length = CC.Full.envProd ue := Nat.succ.inj hSucc
              have hRec :
                  Closed.Eval s h
                    (CC.Full.supplyEnv ue (envTuple ue eE) (fun eE' => k (x :: eE'))) r := by
                exact ih (h := h) (r := r) eE (fun eE' => k (x :: eE')) hLenTail (by simpa using hEval)
              have hSnd :
                  Closed.Eval s h
                    (Closed.Exp.Bind (Closed.Primop.ESnd (Closed.Val.VPair x (envTuple ue eE)))
                      (fun p' => CC.Full.supplyEnv ue p' (fun eE' => k (x :: eE')))) r := by
                exact Closed.Eval.EvalBind
                  (s := s)
                  (h1 := h)
                  (p := Closed.Primop.ESnd (Closed.Val.VPair x (envTuple ue eE)))
                  (e := fun p' => CC.Full.supplyEnv ue p' (fun eE' => k (x :: eE')))
                  (h2 := h)
                  (v1 := envTuple ue eE)
                  (v2 := r)
                  (Closed.EvalP.EvalSnd (h := h) x (envTuple ue eE))
                  hRec
              exact Closed.Eval.EvalBind
                (s := s)
                (h1 := h)
                (p := Closed.Primop.EFst (Closed.Val.VPair x (envTuple ue eE)))
                (e := fun x' =>
                  Closed.Exp.Bind (Closed.Primop.ESnd (Closed.Val.VPair x (envTuple ue eE)))
                    (fun p' => CC.Full.supplyEnv ue p' (fun eE' => k (x' :: eE'))))
                (h2 := h)
                (v1 := x)
                (v2 := r)
                (Closed.EvalP.EvalFst (h := h) x (envTuple ue eE))
                hSnd

/--
Coq-aligned helper (`makeEnv_correct`): if `k` evaluates when fed the tuple
`envTuple ue eE`, then building that tuple with `makeEnv` and continuing with
`k` also evaluates to the same result.
-/
theorem makeEnv_correct :
    ∀ (s : Closed.Closures) (h : Closed.Heap) (r : Closed.Result)
      (ue : CC.Full.Fvs) (eE : List Closed.Val) (k : Closed.Val → Closed.ExpV),
      Closed.Eval s h (k (envTuple ue eE)) r →
      Closed.Eval s h (CC.Full.makeEnv ue eE k) r := by
  intro s h r ue
  induction ue generalizing h r with
  | nil =>
      intro eE k hEval
      exact Closed.Eval.EvalBind
        (s := s)
        (h1 := h)
        (p := Closed.Primop.Unit)
        (e := fun p => k p)
        (h2 := h)
        (v1 := Closed.Val.VUnit)
        (v2 := r)
        (Closed.EvalP.EvalUnit (h := h))
        (by simpa [envTuple] using hEval)
  | cons b ue ih =>
      cases b with
      | false =>
          intro eE k hEval
          simpa [CC.Full.makeEnv, envTuple] using
            (ih (h := h) (r := r) eE k hEval)
      | true =>
          intro eE k hEval
          cases eE with
          | nil =>
              have hEvalUnit : Closed.Eval s h (k Closed.Val.VUnit) r := by
                simpa [envTuple] using hEval
              have hTupleNil : envTuple ue [] = Closed.Val.VUnit := envTuple_nil ue
              have hEvalNil : Closed.Eval s h (k (envTuple ue [])) r := by
                simpa [hTupleNil] using hEvalUnit
              simpa [CC.Full.makeEnv, envTuple] using
                (ih (h := h) (r := r) [] k hEvalNil)
          | cons x eE =>
              have hBind :
                  Closed.Eval s h
                    (Closed.Exp.Bind (Closed.Primop.Pair x (envTuple ue eE))
                      (fun p => k p)) r := by
                exact Closed.Eval.EvalBind
                  (s := s)
                  (h1 := h)
                  (p := Closed.Primop.Pair x (envTuple ue eE))
                  (e := fun p => k p)
                  (h2 := h)
                  (v1 := Closed.Val.VPair x (envTuple ue eE))
                  (v2 := r)
                  (Closed.EvalP.EvalPair (h := h) x (envTuple ue eE))
                  (by simpa [envTuple] using hEval)
              simpa [CC.Full.makeEnv, envTuple] using
                (ih (h := h) (r := r) eE
                  (fun p' =>
                    Closed.Exp.Bind (Closed.Primop.Pair x p') (fun p => k p))
                  hBind)

theorem makeEnv_supplyEnv_correct :
    ∀ (s : Closed.Closures) (h : Closed.Heap) (r : Closed.Result)
      (ue : CC.Full.Fvs) (eE : List Closed.Val) (k : List Closed.Val → Closed.ExpV),
      eE.length = CC.Full.envProd ue →
      Closed.Eval s h (k eE) r →
      Closed.Eval s h
        (CC.Full.makeEnv ue eE (fun veE => CC.Full.supplyEnv ue veE k)) r := by
  intro s h r ue eE k hLen hEval
  have hSupply :
      Closed.Eval s h (CC.Full.supplyEnv ue (envTuple ue eE) k) r :=
    supplyEnv_correct s h r ue eE k hLen hEval
  exact makeEnv_correct s h r ue eE
    (fun veE => CC.Full.supplyEnv ue veE k) hSupply

theorem ccPrimop'_abs_payload_correct
    (fuel G : Nat)
    (e : Nat → Nat → CPS.Exp Nat)
    (sAbs : Closed.Closures)
    (hWfAbs : CC.Full.wfP G (CPS.Primop.Abs e))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result) :
    let er := ccExp' fuel (G + 2) (e (G + 1) G) sAbs hWfAbs
    let ue := (CC.Full.usedE (G + 2) (e (G + 1) G)).drop 2
    Closed.Eval
      ((fun F p =>
        Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
          Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
            Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
              CC.Full.supplyEnv ue veE (fun eEnv =>
                let bodyUsed := CC.Full.usedE (G + 2) (e (G + 1) G)
                let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                er.payloadE' eWithF))))) :: er.sE)
      h
      (k (Closed.Val.VPair (envTuple ue eE) (Closed.Val.VCont er.sE.length)))
      r →
    Closed.Eval
      ((ccPrimop' (fuel + 1) G (CPS.Primop.Abs e) sAbs hWfAbs).sP)
      h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.Abs e) sAbs hWfAbs).payloadP' eE k)
      r := by
  intro er ue hEvalK
  have hPair :
      Closed.Eval
        ((fun F p =>
          Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
            Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
              Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
                CC.Full.supplyEnv ue veE (fun eEnv =>
                  let bodyUsed := CC.Full.usedE (G + 2) (e (G + 1) G)
                  let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                  let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                  er.payloadE' eWithF))))) :: er.sE)
        h
        (Closed.Exp.Bind
          (Closed.Primop.Pair (envTuple ue eE) (Closed.Val.VCont er.sE.length))
          k)
        r := by
    exact Closed.Eval.EvalBind
      (s := (fun F p =>
        Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
          Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
            Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
              CC.Full.supplyEnv ue veE (fun eEnv =>
                let bodyUsed := CC.Full.usedE (G + 2) (e (G + 1) G)
                let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                er.payloadE' eWithF))))) :: er.sE)
      (h1 := h)
      (p := Closed.Primop.Pair (envTuple ue eE) (Closed.Val.VCont er.sE.length))
      (e := k)
      (h2 := h)
      (v1 := Closed.Val.VPair (envTuple ue eE) (Closed.Val.VCont er.sE.length))
      (v2 := r)
      (Closed.EvalP.EvalPair (h := h) (envTuple ue eE) (Closed.Val.VCont er.sE.length))
      hEvalK
  have hMake :
      Closed.Eval
        ((fun F p =>
          Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
            Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
              Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
                CC.Full.supplyEnv ue veE (fun eEnv =>
                  let bodyUsed := CC.Full.usedE (G + 2) (e (G + 1) G)
                  let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                  let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                  er.payloadE' eWithF))))) :: er.sE)
        h
        (CC.Full.makeEnv ue eE (fun veE =>
          Closed.Exp.Bind
            (Closed.Primop.Pair veE (Closed.Val.VCont er.sE.length))
            k))
        r := by
    exact makeEnv_correct
      ((fun F p =>
        Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
          Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
            Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
              CC.Full.supplyEnv ue veE (fun eEnv =>
                let bodyUsed := CC.Full.usedE (G + 2) (e (G + 1) G)
                let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                er.payloadE' eWithF))))) :: er.sE)
      h
      r
      ue
      eE
      (fun veE =>
        Closed.Exp.Bind
          (Closed.Primop.Pair veE (Closed.Val.VCont er.sE.length))
          k)
      hPair
  simpa [ccPrimop'] using hMake

theorem ccPrimop'_abs_payload_correct_at
    (fuel G : Nat)
    (e : Nat → Nat → CPS.Exp Nat)
    (sAbs sEval : Closed.Closures)
    (hWfAbs : CC.Full.wfP G (CPS.Primop.Abs e))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result) :
    let er := ccExp' fuel (G + 2) (e (G + 1) G) sAbs hWfAbs
    let ue := (CC.Full.usedE (G + 2) (e (G + 1) G)).drop 2
    Closed.Eval
      sEval
      h
      (k (Closed.Val.VPair (envTuple ue eE) (Closed.Val.VCont er.sE.length)))
      r →
    Closed.Eval
      sEval
      h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.Abs e) sAbs hWfAbs).payloadP' eE k)
      r := by
  intro er ue hEvalK
  have hPair :
      Closed.Eval
        sEval
        h
        (Closed.Exp.Bind
          (Closed.Primop.Pair (envTuple ue eE) (Closed.Val.VCont er.sE.length))
          k)
        r := by
    exact Closed.Eval.EvalBind
      (s := sEval)
      (h1 := h)
      (p := Closed.Primop.Pair (envTuple ue eE) (Closed.Val.VCont er.sE.length))
      (e := k)
      (h2 := h)
      (v1 := Closed.Val.VPair (envTuple ue eE) (Closed.Val.VCont er.sE.length))
      (v2 := r)
      (Closed.EvalP.EvalPair (h := h) (envTuple ue eE) (Closed.Val.VCont er.sE.length))
      hEvalK
  have hMake :
      Closed.Eval
        sEval
        h
        (CC.Full.makeEnv ue eE (fun veE =>
          Closed.Exp.Bind
            (Closed.Primop.Pair veE (Closed.Val.VCont er.sE.length))
            k))
        r := by
    exact makeEnv_correct
      sEval
      h
      r
      ue
      eE
      (fun veE =>
        Closed.Exp.Bind
          (Closed.Primop.Pair veE (Closed.Val.VCont er.sE.length))
          k)
      hPair
  simpa [ccPrimop'] using hMake

theorem withOneE_eval_of_some
    {s : Closed.Closures} {h : Closed.Heap} {r : Closed.Result}
    {x : Nat} {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {k : Closed.Val → Closed.ExpV} {v : Closed.Val} :
    CC.Full.oneE? x ue eE = some v →
    Closed.Eval s h (k v) r →
    Closed.Eval s h (CC.Full.withOneE x ue eE k) r := by
  intro hLookup hEval
  simp [CC.Full.withOneE, hLookup, hEval]

theorem withOneE_eval_of_none
    {s : Closed.Closures} {h : Closed.Heap} {r : Closed.Result}
    {x : Nat} {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {k : Closed.Val → Closed.ExpV} :
    CC.Full.oneE? x ue eE = none →
    Closed.Eval s h (k Closed.Val.VUnit) r →
    Closed.Eval s h (CC.Full.withOneE x ue eE k) r := by
  intro hLookup hEval
  simpa [CC.Full.withOneE, hLookup] using
    (Closed.Eval.EvalBind
      (s := s)
      (h1 := h)
      (p := Closed.Primop.Unit)
      (e := k)
      (h2 := h)
      (v1 := Closed.Val.VUnit)
      (v2 := r)
      (Closed.EvalP.EvalUnit (h := h))
      hEval)

theorem withTwoE_eval_of_some
    {s : Closed.Closures} {h : Closed.Heap} {r : Closed.Result}
    {x1 x2 : Nat} {ue1 ue2 : CC.Full.Fvs} {eE : List Closed.Val}
    {k : Closed.Val → Closed.Val → Closed.ExpV}
    {v1 v2 : Closed.Val} :
    CC.Full.oneE? x1 ue1 (CC.Full.unmerge1 ue1 ue2 eE) = some v1 →
    CC.Full.oneE? x2 ue2 (CC.Full.unmerge2 ue1 ue2 eE) = some v2 →
    Closed.Eval s h (k v1 v2) r →
    Closed.Eval s h (CC.Full.withTwoE x1 ue1 x2 ue2 eE k) r := by
  intro h1 h2 hEval
  unfold CC.Full.withTwoE
  exact withOneE_eval_of_some h1 (withOneE_eval_of_some h2 hEval)

theorem withOneE_bind_correct_of_some
    {s : Closed.Closures} {h h' : Closed.Heap} {r : Closed.Result}
    {x : Nat} {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {p : Closed.Val → Closed.PrimopV}
    {k : Closed.Val → Closed.ExpV}
    {vx vy : Closed.Val} :
    CC.Full.oneE? x ue eE = some vx →
    Closed.EvalP h (p vx) h' vy →
    Closed.Eval s h' (k vy) r →
    Closed.Eval s h (CC.Full.withOneE x ue eE (fun v => Closed.Exp.Bind (p v) k)) r := by
  intro hLookup hPrim hCont
  exact withOneE_eval_of_some hLookup
    (Closed.Eval.EvalBind
      (s := s)
      (h1 := h)
      (p := p vx)
      (e := k)
      (h2 := h')
      (v1 := vy)
      (v2 := r)
      hPrim
      hCont)

theorem withTwoE_bind_correct_of_some
    {s : Closed.Closures} {h h' : Closed.Heap} {r : Closed.Result}
    {x1 x2 : Nat} {ue1 ue2 : CC.Full.Fvs} {eE : List Closed.Val}
    {p : Closed.Val → Closed.Val → Closed.PrimopV}
    {k : Closed.Val → Closed.ExpV}
    {vx1 vx2 vy : Closed.Val} :
    CC.Full.oneE? x1 ue1 (CC.Full.unmerge1 ue1 ue2 eE) = some vx1 →
    CC.Full.oneE? x2 ue2 (CC.Full.unmerge2 ue1 ue2 eE) = some vx2 →
    Closed.EvalP h (p vx1 vx2) h' vy →
    Closed.Eval s h' (k vy) r →
    Closed.Eval s h (CC.Full.withTwoE x1 ue1 x2 ue2 eE
      (fun v1 v2 => Closed.Exp.Bind (p v1 v2) k)) r := by
  intro h1 h2 hPrim hCont
  exact withTwoE_eval_of_some h1 h2
    (Closed.Eval.EvalBind
      (s := s)
      (h1 := h)
      (p := p vx1 vx2)
      (e := k)
      (h2 := h')
      (v1 := vy)
      (v2 := r)
      hPrim
      hCont)

@[simp] theorem oneFvs_length (x G : Nat) :
    (CC.Full.oneFvs x G).length = G := by
  induction G with
  | zero =>
      simp [CC.Full.oneFvs]
  | succ G ih =>
      simpa [CC.Full.oneFvs, ih]

@[simp] theorem envProd_oneFvs_of_ge
    {x G : Nat} (hLe : G ≤ x) :
    CC.Full.envProd (CC.Full.oneFvs x G) = 0 := by
  induction G generalizing x with
  | zero =>
      simp [CC.Full.oneFvs, CC.Full.envProd]
  | succ G ih =>
      have hNe : x ≠ G := by
        have hGt : G < x := Nat.lt_of_lt_of_le (Nat.lt_succ_self G) hLe
        exact fun hEq => Nat.lt_irrefl _ (hEq ▸ hGt)
      have hLe' : G ≤ x := Nat.le_trans (Nat.le_succ G) hLe
      simp [CC.Full.oneFvs, CC.Full.envProd, hNe, ih hLe']

@[simp] theorem envProd_oneFvs_self (x : Nat) :
    CC.Full.envProd (CC.Full.oneFvs x x) = 0 :=
  envProd_oneFvs_of_ge (x := x) (G := x) (Nat.le_refl x)

@[simp] theorem envProd_oneFvs_of_lt
    {x G : Nat} (hLt : x < G) :
    CC.Full.envProd (CC.Full.oneFvs x G) = 1 := by
  induction G generalizing x with
  | zero =>
      cases Nat.not_lt_zero x hLt
  | succ G ih =>
      by_cases hEq : x = G
      · subst hEq
        simp [CC.Full.oneFvs, CC.Full.envProd]
      · have hLtG : x < G := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hLt) hEq
        simp [CC.Full.oneFvs, CC.Full.envProd, hEq, ih hLtG]

theorem mergeFvs_length_eq :
    ∀ {ue1 ue2 : CC.Full.Fvs},
      ue1.length = ue2.length →
      (CC.Full.mergeFvs ue1 ue2).length = ue1.length := by
  intro ue1 ue2 hLen
  induction ue1 generalizing ue2 with
  | nil =>
      cases ue2 with
      | nil =>
          simp [CC.Full.mergeFvs]
      | cons b ue2 =>
          simp at hLen
  | cons b1 ue1 ih =>
      cases ue2 with
      | nil =>
          simp at hLen
      | cons b2 ue2 =>
          have hLenTail : ue1.length = ue2.length := Nat.succ.inj hLen
          simpa [CC.Full.mergeFvs, ih hLenTail]

@[simp] theorem unmerge1_nil {var : Type} (ue1 ue2 : CC.Full.Fvs) :
    CC.Full.unmerge1 (var := var) ue1 ue2 [] = [] := by
  induction ue1 generalizing ue2 with
  | nil =>
      simp [CC.Full.unmerge1]
  | cons b1 ue1 ih =>
      cases ue2 with
      | nil =>
          simp [CC.Full.unmerge1]
      | cons b2 ue2 =>
          cases b1 <;> cases b2 <;> simp [CC.Full.unmerge1, ih]

@[simp] theorem unmerge2_nil {var : Type} (ue1 ue2 : CC.Full.Fvs) :
    CC.Full.unmerge2 (var := var) ue1 ue2 [] = [] := by
  induction ue1 generalizing ue2 with
  | nil =>
      simp [CC.Full.unmerge2]
  | cons b1 ue1 ih =>
      cases ue2 with
      | nil =>
          simp [CC.Full.unmerge2]
      | cons b2 ue2 =>
          cases b1 <;> cases b2 <;> simp [CC.Full.unmerge2, ih]

theorem unmerge1_length_of_envProd_merge
    {α : Type} {ue1 ue2 : CC.Full.Fvs} {eE : List α} :
    ue1.length = ue2.length →
    eE.length = CC.Full.envProd (CC.Full.mergeFvs ue1 ue2) →
    (CC.Full.unmerge1 (var := α) ue1 ue2 eE).length = CC.Full.envProd ue1 := by
  intro hLen
  induction ue1 generalizing ue2 eE with
  | nil =>
      cases ue2 with
      | nil =>
          intro hEnv
          simp [CC.Full.unmerge1, CC.Full.envProd]
      | cons b ue2 =>
          simp at hLen
  | cons b1 ue1 ih =>
      cases ue2 with
      | nil =>
          simp at hLen
      | cons b2 ue2 =>
          have hLenTail : ue1.length = ue2.length := Nat.succ.inj hLen
          intro hEnv
          cases b1 <;> cases b2
          · simpa [CC.Full.unmerge1, CC.Full.mergeFvs, CC.Full.envProd] using
              ih hLenTail hEnv
          · cases eE with
            | nil =>
                simp [CC.Full.mergeFvs, CC.Full.envProd] at hEnv
            | cons x eE =>
                have hEnvTail :
                    eE.length = CC.Full.envProd (CC.Full.mergeFvs ue1 ue2) := by
                  simpa [CC.Full.mergeFvs, CC.Full.envProd] using Nat.succ.inj hEnv
                simpa [CC.Full.unmerge1, CC.Full.mergeFvs, CC.Full.envProd] using
                  ih hLenTail hEnvTail
          · cases eE with
            | nil =>
                simp [CC.Full.mergeFvs, CC.Full.envProd] at hEnv
            | cons x eE =>
                have hEnvTail :
                    eE.length = CC.Full.envProd (CC.Full.mergeFvs ue1 ue2) := by
                  simpa [CC.Full.mergeFvs, CC.Full.envProd] using Nat.succ.inj hEnv
                simpa [CC.Full.unmerge1, CC.Full.mergeFvs, CC.Full.envProd] using
                  ih hLenTail hEnvTail
          · cases eE with
            | nil =>
                simp [CC.Full.mergeFvs, CC.Full.envProd] at hEnv
            | cons x eE =>
                have hEnvTail :
                    eE.length = CC.Full.envProd (CC.Full.mergeFvs ue1 ue2) := by
                  simpa [CC.Full.mergeFvs, CC.Full.envProd] using Nat.succ.inj hEnv
                simpa [CC.Full.unmerge1, CC.Full.mergeFvs, CC.Full.envProd] using
                  ih hLenTail hEnvTail

theorem unmerge2_length_of_envProd_merge
    {α : Type} {ue1 ue2 : CC.Full.Fvs} {eE : List α} :
    ue1.length = ue2.length →
    eE.length = CC.Full.envProd (CC.Full.mergeFvs ue1 ue2) →
    (CC.Full.unmerge2 (var := α) ue1 ue2 eE).length = CC.Full.envProd ue2 := by
  intro hLen
  induction ue1 generalizing ue2 eE with
  | nil =>
      cases ue2 with
      | nil =>
          intro hEnv
          simp [CC.Full.unmerge2, CC.Full.envProd]
      | cons b ue2 =>
          simp at hLen
  | cons b1 ue1 ih =>
      cases ue2 with
      | nil =>
          simp at hLen
      | cons b2 ue2 =>
          have hLenTail : ue1.length = ue2.length := Nat.succ.inj hLen
          intro hEnv
          cases b1 <;> cases b2
          · simpa [CC.Full.unmerge2, CC.Full.mergeFvs, CC.Full.envProd] using
              ih hLenTail hEnv
          · cases eE with
            | nil =>
                simp [CC.Full.mergeFvs, CC.Full.envProd] at hEnv
            | cons x eE =>
                have hEnvTail :
                    eE.length = CC.Full.envProd (CC.Full.mergeFvs ue1 ue2) := by
                  simpa [CC.Full.mergeFvs, CC.Full.envProd] using Nat.succ.inj hEnv
                simpa [CC.Full.unmerge2, CC.Full.mergeFvs, CC.Full.envProd] using
                  ih hLenTail hEnvTail
          · cases eE with
            | nil =>
                simp [CC.Full.mergeFvs, CC.Full.envProd] at hEnv
            | cons x eE =>
                have hEnvTail :
                    eE.length = CC.Full.envProd (CC.Full.mergeFvs ue1 ue2) := by
                  simpa [CC.Full.mergeFvs, CC.Full.envProd] using Nat.succ.inj hEnv
                simpa [CC.Full.unmerge2, CC.Full.mergeFvs, CC.Full.envProd] using
                  ih hLenTail hEnvTail
          · cases eE with
            | nil =>
                simp [CC.Full.mergeFvs, CC.Full.envProd] at hEnv
            | cons x eE =>
                have hEnvTail :
                    eE.length = CC.Full.envProd (CC.Full.mergeFvs ue1 ue2) := by
                  simpa [CC.Full.mergeFvs, CC.Full.envProd] using Nat.succ.inj hEnv
                simpa [CC.Full.unmerge2, CC.Full.mergeFvs, CC.Full.envProd] using
                  ih hLenTail hEnvTail

theorem oneE?_oneFvs_unmerge1_of_merge
    {x G : Nat} {ue2 : CC.Full.Fvs} {eE : List Closed.Val} {v : Closed.Val} :
    x < G →
    ue2.length = G →
    CC.Full.oneE? x (CC.Full.mergeFvs (CC.Full.oneFvs x G) ue2) eE = some v →
    CC.Full.oneE? x (CC.Full.oneFvs x G)
      (CC.Full.unmerge1 (CC.Full.oneFvs x G) ue2 eE) = some v := by
  intro hLt hLen hLookup
  induction G generalizing x ue2 eE with
  | zero =>
      cases Nat.not_lt_zero x hLt
  | succ G ih =>
      cases ue2 with
      | nil =>
          simp at hLen
      | cons b ue2 =>
          have hLenTail : ue2.length = G := Nat.succ.inj hLen
          by_cases hEq : x = G
          · subst hEq
            have hMergeLen :
                (CC.Full.mergeFvs (CC.Full.oneFvs x x) ue2).length = x := by
              have hLenEq : (CC.Full.oneFvs x x).length = ue2.length := by
                simpa [oneFvs_length] using hLenTail.symm
              have hLenMerge :
                  (CC.Full.mergeFvs (CC.Full.oneFvs x x) ue2).length =
                    (CC.Full.oneFvs x x).length :=
                mergeFvs_length_eq (ue1 := CC.Full.oneFvs x x) (ue2 := ue2) hLenEq
              simpa [oneFvs_length] using hLenMerge
            cases eE with
            | nil =>
                simp [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.mergeFvs, hMergeLen] at hLookup
            | cons y eE =>
                have hHead : y = v := by
                  simpa [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.mergeFvs, hMergeLen] using hLookup
                subst hHead
                simp [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.unmerge1, oneFvs_length]
          · have hLtG : x < G := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hLt) hEq
            have hMergeLen :
                (CC.Full.mergeFvs (CC.Full.oneFvs x G) ue2).length = G := by
              have hLenEq : (CC.Full.oneFvs x G).length = ue2.length := by
                simpa [oneFvs_length] using hLenTail.symm
              have hLenMerge :
                  (CC.Full.mergeFvs (CC.Full.oneFvs x G) ue2).length =
                    (CC.Full.oneFvs x G).length :=
                mergeFvs_length_eq (ue1 := CC.Full.oneFvs x G) (ue2 := ue2) hLenEq
              simpa [oneFvs_length] using hLenMerge
            have hNeMergeLen :
                x ≠ (CC.Full.mergeFvs (CC.Full.oneFvs x G) ue2).length := by
              simpa [hMergeLen] using hEq
            have hRecLookup :
                CC.Full.oneE? x (CC.Full.mergeFvs (CC.Full.oneFvs x G) ue2)
                    (if b then eE.drop 1 else eE) = some v := by
              simpa [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.mergeFvs, hEq, hNeMergeLen] using hLookup
            have hRec :
                CC.Full.oneE? x (CC.Full.oneFvs x G)
                    (CC.Full.unmerge1 (CC.Full.oneFvs x G) ue2
                      (if b then eE.drop 1 else eE)) = some v :=
              ih hLtG hLenTail hRecLookup
            cases b with
            | false =>
                simpa [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.unmerge1, hEq] using hRec
            | true =>
                cases eE with
                | nil =>
                    simpa [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.unmerge1, hEq, unmerge1_nil] using hRec
                | cons y eE =>
                    simpa [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.unmerge1, hEq] using hRec

theorem oneE?_oneFvs_unmerge2_of_merge
    {x G : Nat} {ue1 : CC.Full.Fvs} {eE : List Closed.Val} {v : Closed.Val} :
    x < G →
    ue1.length = G →
    CC.Full.oneE? x (CC.Full.mergeFvs ue1 (CC.Full.oneFvs x G)) eE = some v →
    CC.Full.oneE? x (CC.Full.oneFvs x G)
      (CC.Full.unmerge2 ue1 (CC.Full.oneFvs x G) eE) = some v := by
  intro hLt hLen hLookup
  induction G generalizing x ue1 eE with
  | zero =>
      cases Nat.not_lt_zero x hLt
  | succ G ih =>
      cases ue1 with
      | nil =>
          simp at hLen
      | cons b ue1 =>
          have hLenTail : ue1.length = G := Nat.succ.inj hLen
          by_cases hEq : x = G
          · subst hEq
            have hMergeLen :
                (CC.Full.mergeFvs ue1 (CC.Full.oneFvs x x)).length = x := by
              have hLenEq : ue1.length = (CC.Full.oneFvs x x).length := by
                simpa [oneFvs_length] using hLenTail
              have hLenMerge :
                  (CC.Full.mergeFvs ue1 (CC.Full.oneFvs x x)).length = ue1.length :=
                mergeFvs_length_eq (ue1 := ue1) (ue2 := CC.Full.oneFvs x x) hLenEq
              simpa [hLenTail] using hLenMerge
            cases eE with
            | nil =>
                simp [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.mergeFvs, hMergeLen] at hLookup
            | cons y eE =>
                have hHead : y = v := by
                  simpa [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.mergeFvs, hMergeLen] using hLookup
                subst hHead
                simp [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.unmerge2, oneFvs_length]
          · have hLtG : x < G := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hLt) hEq
            have hMergeLen :
                (CC.Full.mergeFvs ue1 (CC.Full.oneFvs x G)).length = G := by
              have hLenEq : ue1.length = (CC.Full.oneFvs x G).length := by
                simpa [oneFvs_length] using hLenTail
              have hLenMerge :
                  (CC.Full.mergeFvs ue1 (CC.Full.oneFvs x G)).length = ue1.length :=
                mergeFvs_length_eq (ue1 := ue1) (ue2 := CC.Full.oneFvs x G) hLenEq
              simpa [hLenTail] using hLenMerge
            have hNeMergeLen :
                x ≠ (CC.Full.mergeFvs ue1 (CC.Full.oneFvs x G)).length := by
              simpa [hMergeLen] using hEq
            have hRecLookup :
                CC.Full.oneE? x (CC.Full.mergeFvs ue1 (CC.Full.oneFvs x G))
                    (if b then eE.drop 1 else eE) = some v := by
              simpa [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.mergeFvs, hEq, hNeMergeLen] using hLookup
            have hRec :
                CC.Full.oneE? x (CC.Full.oneFvs x G)
                    (CC.Full.unmerge2 ue1 (CC.Full.oneFvs x G)
                      (if b then eE.drop 1 else eE)) = some v :=
              ih hLtG hLenTail hRecLookup
            cases b with
            | false =>
                simpa [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.unmerge2, hEq] using hRec
            | true =>
                cases eE with
                | nil =>
                    simpa [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.unmerge2, hEq, unmerge2_nil] using hRec
                | cons y eE =>
                    simpa [CC.Full.oneE?, CC.Full.oneFvs, CC.Full.unmerge2, hEq] using hRec

theorem oneE?_merge_of_unmerge1
    {α : Type}
    {ue1 ue2 : CC.Full.Fvs} {eE : List α} {x : Nat} {v : α} :
    ue1.length = ue2.length →
    CC.Full.oneE? x ue1 (CC.Full.unmerge1 ue1 ue2 eE) = some v →
    CC.Full.oneE? x (CC.Full.mergeFvs ue1 ue2) eE = some v := by
  intro hLen
  induction ue1 generalizing ue2 x eE with
  | nil =>
      cases ue2 with
      | nil =>
          intro hLookup
          simp [CC.Full.oneE?] at hLookup
      | cons b ue2 =>
          simp at hLen
  | cons b1 ue1 ih =>
      cases ue2 with
      | nil =>
          simp at hLen
      | cons b2 ue2 =>
          have hLenTail : ue1.length = ue2.length := Nat.succ.inj hLen
          have hMergeLen :
              (CC.Full.mergeFvs ue1 ue2).length = ue1.length :=
            mergeFvs_length_eq (ue1 := ue1) (ue2 := ue2) hLenTail
          intro hLookup
          by_cases hEq : x = ue1.length
          · cases b1 with
            | false =>
                simp [CC.Full.oneE?, hEq] at hLookup
            | true =>
                subst x
                cases b2 <;> cases eE with
                | nil =>
                    simp [CC.Full.oneE?, CC.Full.unmerge1, CC.Full.mergeFvs, hMergeLen] at hLookup
                | cons y eE =>
                    simpa [CC.Full.oneE?, CC.Full.unmerge1, CC.Full.mergeFvs, hMergeLen] using hLookup
          · have hRecLookup :
                CC.Full.oneE? x ue1
                  (CC.Full.unmerge1 ue1 ue2 (if b1 || b2 then eE.drop 1 else eE)) = some v := by
              cases b1 <;> cases b2 <;> cases eE <;>
                simpa [CC.Full.oneE?, CC.Full.unmerge1, hEq] using hLookup
            have hRec :
                CC.Full.oneE? x (CC.Full.mergeFvs ue1 ue2)
                  (if b1 || b2 then eE.drop 1 else eE) = some v :=
              ih hLenTail hRecLookup
            have hNeMerge : x ≠ (CC.Full.mergeFvs ue1 ue2).length := by
              rw [hMergeLen]
              exact hEq
            cases b1 <;> cases b2 <;> cases eE <;>
              simpa [CC.Full.oneE?, CC.Full.mergeFvs, hNeMerge] using hRec

theorem oneE?_merge_of_unmerge2
    {α : Type}
    {ue1 ue2 : CC.Full.Fvs} {eE : List α} {x : Nat} {v : α} :
    ue1.length = ue2.length →
    CC.Full.oneE? x ue2 (CC.Full.unmerge2 ue1 ue2 eE) = some v →
    CC.Full.oneE? x (CC.Full.mergeFvs ue1 ue2) eE = some v := by
  intro hLen
  induction ue1 generalizing ue2 x eE with
  | nil =>
      cases ue2 with
      | nil =>
          intro hLookup
          simp [CC.Full.oneE?] at hLookup
      | cons b ue2 =>
          simp at hLen
  | cons b1 ue1 ih =>
      cases ue2 with
      | nil =>
          simp at hLen
      | cons b2 ue2 =>
          have hLenTail : ue1.length = ue2.length := Nat.succ.inj hLen
          have hMergeLen :
              (CC.Full.mergeFvs ue1 ue2).length = ue1.length :=
            mergeFvs_length_eq (ue1 := ue1) (ue2 := ue2) hLenTail
          intro hLookup
          by_cases hEq : x = ue2.length
          · cases b2 with
            | false =>
                simp [CC.Full.oneE?, hEq] at hLookup
            | true =>
                subst x
                cases b1 <;> cases eE with
                | nil =>
                    simp [CC.Full.oneE?, CC.Full.unmerge2, CC.Full.mergeFvs, hMergeLen, hLenTail] at hLookup
                | cons y eE =>
                    simpa [CC.Full.oneE?, CC.Full.unmerge2, CC.Full.mergeFvs, hMergeLen, hLenTail] using hLookup
          · have hRecLookup :
                CC.Full.oneE? x ue2
                  (CC.Full.unmerge2 ue1 ue2 (if b1 || b2 then eE.drop 1 else eE)) = some v := by
              cases b1 <;> cases b2 <;> cases eE <;>
                simpa [CC.Full.oneE?, CC.Full.unmerge2, hEq] using hLookup
            have hRec :
                CC.Full.oneE? x (CC.Full.mergeFvs ue1 ue2)
                  (if b1 || b2 then eE.drop 1 else eE) = some v :=
              ih hLenTail hRecLookup
            have hNeMerge : x ≠ (CC.Full.mergeFvs ue1 ue2).length := by
              rw [hMergeLen, hLenTail]
              exact hEq
            cases b1 <;> cases b2 <;> cases eE <;>
              simpa [CC.Full.oneE?, CC.Full.mergeFvs, hNeMerge] using hRec

theorem oneE?_oneFvs_self
    {x G : Nat} {v : Closed.Val} :
    x < G →
    CC.Full.oneE? x (CC.Full.oneFvs x G) [v] = some v := by
  intro hLt
  induction G with
  | zero =>
      cases Nat.not_lt_zero x hLt
  | succ G ih =>
      by_cases hEq : x = G
      · subst hEq
        simp [CC.Full.oneE?, CC.Full.oneFvs, oneFvs_length]
      · have hLtG : x < G := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hLt) hEq
        have hRec : CC.Full.oneE? x (CC.Full.oneFvs x G) [v] = some v := ih hLtG
        have hNeLen : x ≠ (CC.Full.oneFvs x G).length := by
          simpa [oneFvs_length] using hEq
        simp [CC.Full.oneE?, CC.Full.oneFvs, hEq, hNeLen, hRec]

theorem oneE?_oneFvs_self_cons
    {x G : Nat} {v : Closed.Val} {eE : List Closed.Val} :
    x < G →
    CC.Full.oneE? x (CC.Full.oneFvs x G) (v :: eE) = some v := by
  intro hLt
  induction G with
  | zero =>
      cases Nat.not_lt_zero x hLt
  | succ G ih =>
      by_cases hEq : x = G
      · subst hEq
        simp [CC.Full.oneE?, CC.Full.oneFvs, oneFvs_length]
      · have hLtG : x < G := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hLt) hEq
        have hNeLen : x ≠ (CC.Full.oneFvs x G).length := by
          simpa [oneFvs_length] using hEq
        have hRec :
            CC.Full.oneE? x (CC.Full.oneFvs x G) (v :: eE) = some v :=
          ih hLtG
        simp [CC.Full.oneE?, CC.Full.oneFvs, hEq, hNeLen, hRec]

theorem oneE?_oneFvs_exists_of_env_length
    {x G : Nat} {eE : List Closed.Val} :
    x < G →
    eE.length = CC.Full.envProd (CC.Full.oneFvs x G) →
    ∃ w, CC.Full.oneE? x (CC.Full.oneFvs x G) eE = some w := by
  intro hLt hLen
  have hEnvOne : eE.length = 1 := by
    simpa [envProd_oneFvs_of_lt hLt] using hLen
  cases eE with
  | nil =>
      simp at hEnvOne
  | cons w eTail =>
      refine ⟨w, ?_⟩
      simpa [List.length] using oneE?_oneFvs_self_cons (x := x) (G := G) (v := w) (eE := eTail) hLt

theorem oneE?_merge_left_exists_of_env_length
    {x1 x2 G : Nat} {eE : List Closed.Val} :
    x1 < G →
    eE.length =
      CC.Full.envProd (CC.Full.mergeFvs (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G)) →
    ∃ w,
      CC.Full.oneE? x1
        (CC.Full.mergeFvs (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G))
        eE = some w := by
  intro hLt1 hLen
  let e1 := CC.Full.unmerge1 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE
  have hLen1 : e1.length = CC.Full.envProd (CC.Full.oneFvs x1 G) := by
    dsimp [e1]
    exact unmerge1_length_of_envProd_merge
      (ue1 := CC.Full.oneFvs x1 G)
      (ue2 := CC.Full.oneFvs x2 G)
      (eE := eE)
      (by simp [oneFvs_length])
      hLen
  rcases oneE?_oneFvs_exists_of_env_length (x := x1) (G := G) (eE := e1) hLt1 hLen1 with
    ⟨w, hLookup⟩
  exact ⟨w, oneE?_merge_of_unmerge1 (ue1 := CC.Full.oneFvs x1 G)
    (ue2 := CC.Full.oneFvs x2 G) (eE := eE) (x := x1) (v := w)
    (by simp [oneFvs_length]) hLookup⟩

theorem oneE?_merge_right_exists_of_env_length
    {x1 x2 G : Nat} {eE : List Closed.Val} :
    x2 < G →
    eE.length =
      CC.Full.envProd (CC.Full.mergeFvs (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G)) →
    ∃ w,
      CC.Full.oneE? x2
        (CC.Full.mergeFvs (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G))
        eE = some w := by
  intro hLt2 hLen
  let e2 := CC.Full.unmerge2 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE
  have hLen2 : e2.length = CC.Full.envProd (CC.Full.oneFvs x2 G) := by
    dsimp [e2]
    exact unmerge2_length_of_envProd_merge
      (ue1 := CC.Full.oneFvs x1 G)
      (ue2 := CC.Full.oneFvs x2 G)
      (eE := eE)
      (by simp [oneFvs_length])
      hLen
  rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := e2) hLt2 hLen2 with
    ⟨w, hLookup⟩
  exact ⟨w, oneE?_merge_of_unmerge2 (ue1 := CC.Full.oneFvs x1 G)
    (ue2 := CC.Full.oneFvs x2 G) (eE := eE) (x := x2) (v := w)
    (by simp [oneFvs_length]) hLookup⟩

theorem oneE?_merge_left_exists_of_env_length_general
    {x G : Nat} {ue2 : CC.Full.Fvs} {eE : List Closed.Val} :
    x < G →
    ue2.length = G →
    eE.length =
      CC.Full.envProd (CC.Full.mergeFvs (CC.Full.oneFvs x G) ue2) →
    ∃ w,
      CC.Full.oneE? x
        (CC.Full.mergeFvs (CC.Full.oneFvs x G) ue2)
        eE = some w := by
  intro hLt hLen2 hLen
  let e1 := CC.Full.unmerge1 (CC.Full.oneFvs x G) ue2 eE
  have hLen1 : e1.length = CC.Full.envProd (CC.Full.oneFvs x G) := by
    dsimp [e1]
    exact unmerge1_length_of_envProd_merge
      (ue1 := CC.Full.oneFvs x G)
      (ue2 := ue2)
      (eE := eE)
      (by simpa [oneFvs_length] using hLen2.symm)
      hLen
  rcases oneE?_oneFvs_exists_of_env_length (x := x) (G := G) (eE := e1) hLt hLen1 with
    ⟨w, hLookup⟩
  exact ⟨w, oneE?_merge_of_unmerge1
    (ue1 := CC.Full.oneFvs x G)
    (ue2 := ue2)
    (eE := eE)
    (x := x)
    (v := w)
    (by simpa [oneFvs_length] using hLen2.symm)
    hLookup⟩

theorem oneE?_merge_right_exists_of_env_length_general
    {x G : Nat} {ue1 : CC.Full.Fvs} {eE : List Closed.Val} :
    x < G →
    ue1.length = G →
    eE.length =
      CC.Full.envProd (CC.Full.mergeFvs ue1 (CC.Full.oneFvs x G)) →
    ∃ w,
      CC.Full.oneE? x
        (CC.Full.mergeFvs ue1 (CC.Full.oneFvs x G))
        eE = some w := by
  intro hLt hLen1 hLen
  let e2 := CC.Full.unmerge2 ue1 (CC.Full.oneFvs x G) eE
  have hLen2 : e2.length = CC.Full.envProd (CC.Full.oneFvs x G) := by
    dsimp [e2]
    exact unmerge2_length_of_envProd_merge
      (ue1 := ue1)
      (ue2 := CC.Full.oneFvs x G)
      (eE := eE)
      (by simpa [oneFvs_length] using hLen1)
      hLen
  rcases oneE?_oneFvs_exists_of_env_length (x := x) (G := G) (eE := e2) hLt hLen2 with
    ⟨w, hLookup⟩
  exact ⟨w, oneE?_merge_of_unmerge2
    (ue1 := ue1)
    (ue2 := CC.Full.oneFvs x G)
    (eE := eE)
    (x := x)
    (v := w)
    (by simpa [oneFvs_length] using hLen1)
    hLookup⟩

theorem ccPrimop'_unit_payload_correct
    (fuel G : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G CPS.Primop.Unit)
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result) :
    Closed.Eval s h (k Closed.Val.VUnit) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G CPS.Primop.Unit s hWf).payloadP' eE k)
      r := by
  intro hEval
  simpa [ccPrimop'] using
    (Closed.Eval.EvalBind
      (s := s)
      (h1 := h)
      (p := Closed.Primop.Unit)
      (e := k)
      (h2 := h)
      (v1 := Closed.Val.VUnit)
      (v2 := r)
      (Closed.EvalP.EvalUnit (h := h))
      hEval)

theorem ccPrimop'_const_payload_correct
    (fuel G : Nat)
    (b : LeanCompiler.Untyped.Base.Base)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Const b))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result) :
    Closed.Eval s h (k (Closed.Val.VBase b)) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.Const b) s hWf).payloadP' eE k)
      r := by
  intro hEval
  simpa [ccPrimop'] using
    (Closed.Eval.EvalBind
      (s := s)
      (h1 := h)
      (p := Closed.Primop.Const b)
      (e := k)
      (h2 := h)
      (v1 := Closed.Val.VBase b)
      (v2 := r)
      (Closed.EvalP.EvalConst (h := h) b)
      hEval)

theorem ccPrimop'_pair_payload_correct
    (fuel G : Nat)
    (x1 x2 : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Pair x1 x2))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (v1 v2 : Closed.Val) :
    CC.Full.oneE? x1 (CC.Full.oneFvs x1 G)
      (CC.Full.unmerge1 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) = some v1 →
    CC.Full.oneE? x2 (CC.Full.oneFvs x2 G)
      (CC.Full.unmerge2 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) = some v2 →
    Closed.Eval s h (k (Closed.Val.VPair v1 v2)) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.Pair x1 x2) s hWf).payloadP' eE k)
      r := by
  intro h1 h2 hEval
  have hBind :
      Closed.Eval s h (Closed.Exp.Bind (Closed.Primop.Pair v1 v2) k) r := by
    exact Closed.Eval.EvalBind
      (s := s)
      (h1 := h)
      (p := Closed.Primop.Pair v1 v2)
      (e := k)
      (h2 := h)
      (v1 := Closed.Val.VPair v1 v2)
      (v2 := r)
      (Closed.EvalP.EvalPair (h := h) v1 v2)
      hEval
  simpa [ccPrimop'] using
    (withTwoE_eval_of_some (s := s) (h := h) (r := r)
      (x1 := x1) (ue1 := CC.Full.oneFvs x1 G)
      (x2 := x2) (ue2 := CC.Full.oneFvs x2 G)
      (eE := eE)
      (k := fun v1' v2' => Closed.Exp.Bind (Closed.Primop.Pair v1' v2') k)
      (v1 := v1) (v2 := v2)
      h1 h2 hBind)

theorem ccPrimop'_pair_payload_correct_of_merge
    (fuel G : Nat)
    (x1 x2 : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Pair x1 x2))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (v1 v2 : Closed.Val) :
    x1 < G →
    x2 < G →
    CC.Full.oneE? x1 (CC.Full.mergeFvs (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G)) eE = some v1 →
    CC.Full.oneE? x2 (CC.Full.mergeFvs (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G)) eE = some v2 →
    Closed.Eval s h (k (Closed.Val.VPair v1 v2)) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.Pair x1 x2) s hWf).payloadP' eE k)
      r := by
  intro hLt1 hLt2 hLookup1 hLookup2 hEval
  have h1 :
      CC.Full.oneE? x1 (CC.Full.oneFvs x1 G)
        (CC.Full.unmerge1 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) = some v1 :=
    oneE?_oneFvs_unmerge1_of_merge
      (x := x1) (G := G) (ue2 := CC.Full.oneFvs x2 G) (eE := eE) (v := v1)
      hLt1
      (by simpa [oneFvs_length])
      hLookup1
  have h2 :
      CC.Full.oneE? x2 (CC.Full.oneFvs x2 G)
        (CC.Full.unmerge2 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) = some v2 :=
    oneE?_oneFvs_unmerge2_of_merge
      (x := x2) (G := G) (ue1 := CC.Full.oneFvs x1 G) (eE := eE) (v := v2)
      hLt2
      (by simpa [oneFvs_length])
      hLookup2
  exact ccPrimop'_pair_payload_correct fuel G x1 x2 s hWf h eE k r v1 v2 h1 h2 hEval

theorem ccPrimop'_fst_payload_correct
    (fuel G : Nat)
    (x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.EFst x))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (v1 v2 : Closed.Val) :
    CC.Full.oneE? x (CC.Full.oneFvs x G) eE = some (Closed.Val.VPair v1 v2) →
    Closed.Eval s h (k v1) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.EFst x) s hWf).payloadP' eE k)
      r := by
  intro hLookup hEval
  simpa [ccPrimop'] using
    (withOneE_bind_correct_of_some
      (s := s) (h := h) (h' := h) (r := r)
      (x := x) (ue := CC.Full.oneFvs x G) (eE := eE)
      (p := fun v => Closed.Primop.EFst v)
      (k := k)
      (vx := Closed.Val.VPair v1 v2)
      (vy := v1)
      hLookup
      (Closed.EvalP.EvalFst (h := h) v1 v2)
      hEval)

theorem ccPrimop'_snd_payload_correct
    (fuel G : Nat)
    (x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.ESnd x))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (v1 v2 : Closed.Val) :
    CC.Full.oneE? x (CC.Full.oneFvs x G) eE = some (Closed.Val.VPair v1 v2) →
    Closed.Eval s h (k v2) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.ESnd x) s hWf).payloadP' eE k)
      r := by
  intro hLookup hEval
  simpa [ccPrimop'] using
    (withOneE_bind_correct_of_some
      (s := s) (h := h) (h' := h) (r := r)
      (x := x) (ue := CC.Full.oneFvs x G) (eE := eE)
      (p := fun v => Closed.Primop.ESnd v)
      (k := k)
      (vx := Closed.Val.VPair v1 v2)
      (vy := v2)
      hLookup
      (Closed.EvalP.EvalSnd (h := h) v1 v2)
      hEval)

theorem ccPrimop'_inl_payload_correct
    (fuel G : Nat)
    (x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.EInl x))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (v : Closed.Val) :
    CC.Full.oneE? x (CC.Full.oneFvs x G) eE = some v →
    Closed.Eval s h (k (Closed.Val.VInl v)) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.EInl x) s hWf).payloadP' eE k)
      r := by
  intro hLookup hEval
  simpa [ccPrimop'] using
    (withOneE_bind_correct_of_some
      (s := s) (h := h) (h' := h) (r := r)
      (x := x) (ue := CC.Full.oneFvs x G) (eE := eE)
      (p := fun v' => Closed.Primop.EInl v')
      (k := k)
      (vx := v)
      (vy := Closed.Val.VInl v)
      hLookup
      (Closed.EvalP.EvalInl (h := h) v)
      hEval)

theorem ccPrimop'_inr_payload_correct
    (fuel G : Nat)
    (x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.EInr x))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (v : Closed.Val) :
    CC.Full.oneE? x (CC.Full.oneFvs x G) eE = some v →
    Closed.Eval s h (k (Closed.Val.VInr v)) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.EInr x) s hWf).payloadP' eE k)
      r := by
  intro hLookup hEval
  simpa [ccPrimop'] using
    (withOneE_bind_correct_of_some
      (s := s) (h := h) (h' := h) (r := r)
      (x := x) (ue := CC.Full.oneFvs x G) (eE := eE)
      (p := fun v' => Closed.Primop.EInr v')
      (k := k)
      (vx := v)
      (vy := Closed.Val.VInr v)
      hLookup
      (Closed.EvalP.EvalInr (h := h) v)
      hEval)

theorem ccPrimop'_new_payload_correct
    (fuel G : Nat)
    (x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.New x))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (v : Closed.Val) :
    CC.Full.oneE? x (CC.Full.oneFvs x G) eE = some v →
    Closed.Eval s (v :: h) (k (Closed.Val.VRef h.length)) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.New x) s hWf).payloadP' eE k)
      r := by
  intro hLookup hEval
  simpa [ccPrimop'] using
    (withOneE_bind_correct_of_some
      (s := s) (h := h) (h' := v :: h) (r := r)
      (x := x) (ue := CC.Full.oneFvs x G) (eE := eE)
      (p := fun v' => Closed.Primop.New v')
      (k := k)
      (vx := v)
      (vy := Closed.Val.VRef h.length)
      hLookup
      (Closed.EvalP.EvalNew (h := h) v)
      hEval)

theorem ccPrimop'_read_payload_correct
    (fuel G : Nat)
    (x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Read x))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (loc : Nat)
    (v : Closed.Val) :
    CC.Full.oneE? x (CC.Full.oneFvs x G) eE = some (Closed.Val.VRef loc) →
    Closed.lookup? h loc = some v →
    Closed.Eval s h (k v) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.Read x) s hWf).payloadP' eE k)
      r := by
  intro hLookup hRead hEval
  simpa [ccPrimop'] using
    (withOneE_bind_correct_of_some
      (s := s) (h := h) (h' := h) (r := r)
      (x := x) (ue := CC.Full.oneFvs x G) (eE := eE)
      (p := fun v' => Closed.Primop.Read v')
      (k := k)
      (vx := Closed.Val.VRef loc)
      (vy := v)
      hLookup
      (Closed.EvalP.EvalRead (h := h) (r := loc) (v := v) hRead)
      hEval)

theorem ccPrimop'_write_payload_correct
    (fuel G : Nat)
    (x1 x2 : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Write x1 x2))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (loc : Nat)
    (v : Closed.Val) :
    CC.Full.oneE? x1 (CC.Full.oneFvs x1 G)
      (CC.Full.unmerge1 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) = some (Closed.Val.VRef loc) →
    CC.Full.oneE? x2 (CC.Full.oneFvs x2 G)
      (CC.Full.unmerge2 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) = some v →
    Closed.Eval s (Closed.updateAt h loc v) (k Closed.Val.VUnit) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.Write x1 x2) s hWf).payloadP' eE k)
      r := by
  intro h1 h2 hEval
  simpa [ccPrimop'] using
    (withTwoE_bind_correct_of_some
      (s := s) (h := h) (h' := Closed.updateAt h loc v) (r := r)
      (x1 := x1) (ue1 := CC.Full.oneFvs x1 G)
      (x2 := x2) (ue2 := CC.Full.oneFvs x2 G)
      (eE := eE)
      (p := fun v1 v2 => Closed.Primop.Write v1 v2)
      (k := k)
      (vx1 := Closed.Val.VRef loc) (vx2 := v)
      (vy := Closed.Val.VUnit)
      h1 h2
      (Closed.EvalP.EvalWrite (h := h) (r := loc) (v := v))
      hEval)

theorem ccPrimop'_write_payload_correct_of_merge
    (fuel G : Nat)
    (x1 x2 : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Write x1 x2))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (loc : Nat)
    (v : Closed.Val) :
    x1 < G →
    x2 < G →
    CC.Full.oneE? x1 (CC.Full.mergeFvs (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G)) eE =
      some (Closed.Val.VRef loc) →
    CC.Full.oneE? x2 (CC.Full.mergeFvs (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G)) eE =
      some v →
    Closed.Eval s (Closed.updateAt h loc v) (k Closed.Val.VUnit) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.Write x1 x2) s hWf).payloadP' eE k)
      r := by
  intro hLt1 hLt2 hLookup1 hLookup2 hEval
  have h1 :
      CC.Full.oneE? x1 (CC.Full.oneFvs x1 G)
        (CC.Full.unmerge1 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) =
          some (Closed.Val.VRef loc) :=
    oneE?_oneFvs_unmerge1_of_merge
      (x := x1) (G := G) (ue2 := CC.Full.oneFvs x2 G)
      (eE := eE) (v := Closed.Val.VRef loc)
      hLt1
      (by simpa [oneFvs_length])
      hLookup1
  have h2 :
      CC.Full.oneE? x2 (CC.Full.oneFvs x2 G)
        (CC.Full.unmerge2 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) = some v :=
    oneE?_oneFvs_unmerge2_of_merge
      (x := x2) (G := G) (ue1 := CC.Full.oneFvs x1 G)
      (eE := eE) (v := v)
      hLt2
      (by simpa [oneFvs_length])
      hLookup2
  exact ccPrimop'_write_payload_correct fuel G x1 x2 s hWf h eE k r loc v h1 h2 hEval

theorem ccPrimop'_eq_payload_correct
    (fuel G : Nat)
    (x1 x2 : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Eq x1 x2))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (v1 v2 vy : Closed.Val) :
    CC.Full.oneE? x1 (CC.Full.oneFvs x1 G)
      (CC.Full.unmerge1 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) = some v1 →
    CC.Full.oneE? x2 (CC.Full.oneFvs x2 G)
      (CC.Full.unmerge2 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) = some v2 →
    Closed.EvalP h (Closed.Primop.Eq v1 v2) h vy →
    Closed.Eval s h (k vy) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.Eq x1 x2) s hWf).payloadP' eE k)
      r := by
  intro h1 h2 hPrim hCont
  simpa [ccPrimop'] using
    (withTwoE_bind_correct_of_some
      (s := s) (h := h) (h' := h) (r := r)
      (x1 := x1) (ue1 := CC.Full.oneFvs x1 G)
      (x2 := x2) (ue2 := CC.Full.oneFvs x2 G)
      (eE := eE)
      (p := fun v1' v2' => Closed.Primop.Eq v1' v2')
      (k := k)
      (vx1 := v1) (vx2 := v2) (vy := vy)
      h1 h2 hPrim hCont)

theorem ccPrimop'_eq_payload_correct_of_merge
    (fuel G : Nat)
    (x1 x2 : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Eq x1 x2))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (k : Closed.Val → Closed.ExpV)
    (r : Closed.Result)
    (v1 v2 vy : Closed.Val) :
    x1 < G →
    x2 < G →
    CC.Full.oneE? x1 (CC.Full.mergeFvs (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G)) eE = some v1 →
    CC.Full.oneE? x2 (CC.Full.mergeFvs (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G)) eE = some v2 →
    Closed.EvalP h (Closed.Primop.Eq v1 v2) h vy →
    Closed.Eval s h (k vy) r →
    Closed.Eval s h
      ((ccPrimop' (fuel + 1) G (CPS.Primop.Eq x1 x2) s hWf).payloadP' eE k)
      r := by
  intro hLt1 hLt2 hLookup1 hLookup2 hPrim hCont
  have h1 :
      CC.Full.oneE? x1 (CC.Full.oneFvs x1 G)
        (CC.Full.unmerge1 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) = some v1 :=
    oneE?_oneFvs_unmerge1_of_merge
      (x := x1) (G := G) (ue2 := CC.Full.oneFvs x2 G) (eE := eE) (v := v1)
      hLt1
      (by simpa [oneFvs_length])
      hLookup1
  have h2 :
      CC.Full.oneE? x2 (CC.Full.oneFvs x2 G)
        (CC.Full.unmerge2 (CC.Full.oneFvs x1 G) (CC.Full.oneFvs x2 G) eE) = some v2 :=
    oneE?_oneFvs_unmerge2_of_merge
      (x := x2) (G := G) (ue1 := CC.Full.oneFvs x1 G) (eE := eE) (v := v2)
      hLt2
      (by simpa [oneFvs_length])
      hLookup2
  exact ccPrimop'_eq_payload_correct fuel G x1 x2 s hWf h eE k r v1 v2 vy h1 h2 hPrim hCont

theorem ccExp'_call_payload_correct_of_merge
    (fuel G : Nat)
    (f x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfE G (CPS.Exp.Call f x))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (r : Closed.Result)
    (env xv : Closed.Val)
    (l : Nat) :
    f < G →
    x < G →
    CC.Full.oneE? f (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G)) eE =
      some (Closed.Val.VPair env (Closed.Val.VCont l)) →
    CC.Full.oneE? x (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G)) eE = some xv →
    Closed.Eval s h (Closed.Exp.Call (Closed.Val.VCont l) (Closed.Val.VPair env xv)) r →
    Closed.Eval s h ((ccExp' (fuel + 1) G (CPS.Exp.Call f x) s hWf).payloadE' eE) r := by
  intro hLtF hLtX hLookupF hLookupX hCall
  have hF :
      CC.Full.oneE? f (CC.Full.oneFvs f G)
        (CC.Full.unmerge1 (CC.Full.oneFvs f G) (CC.Full.oneFvs x G) eE) =
          some (Closed.Val.VPair env (Closed.Val.VCont l)) :=
    oneE?_oneFvs_unmerge1_of_merge
      (x := f) (G := G) (ue2 := CC.Full.oneFvs x G)
      (eE := eE) (v := Closed.Val.VPair env (Closed.Val.VCont l))
      hLtF
      (by simpa [oneFvs_length])
      hLookupF
  have hX :
      CC.Full.oneE? x (CC.Full.oneFvs x G)
        (CC.Full.unmerge2 (CC.Full.oneFvs f G) (CC.Full.oneFvs x G) eE) = some xv :=
    oneE?_oneFvs_unmerge2_of_merge
      (x := x) (G := G) (ue1 := CC.Full.oneFvs f G)
      (eE := eE) (v := xv)
      hLtX
      (by simpa [oneFvs_length])
      hLookupX
  have hPair :
      Closed.Eval s h
        (Closed.Exp.Bind (Closed.Primop.Pair env xv) (fun p =>
          Closed.Exp.Call (Closed.Val.VCont l) p))
        r := by
    exact Closed.Eval.EvalBind
      (s := s)
      (h1 := h)
      (p := Closed.Primop.Pair env xv)
      (e := fun p => Closed.Exp.Call (Closed.Val.VCont l) p)
      (h2 := h)
      (v1 := Closed.Val.VPair env xv)
      (v2 := r)
      (Closed.EvalP.EvalPair (h := h) env xv)
      hCall
  have hSnd :
      Closed.Eval s h
        (Closed.Exp.Bind (Closed.Primop.ESnd (Closed.Val.VPair env (Closed.Val.VCont l))) (fun f' =>
          Closed.Exp.Bind (Closed.Primop.Pair env xv) (fun p =>
            Closed.Exp.Call f' p)))
        r := by
    exact Closed.Eval.EvalBind
      (s := s)
      (h1 := h)
      (p := Closed.Primop.ESnd (Closed.Val.VPair env (Closed.Val.VCont l)))
      (e := fun f' =>
        Closed.Exp.Bind (Closed.Primop.Pair env xv) (fun p =>
          Closed.Exp.Call f' p))
      (h2 := h)
      (v1 := Closed.Val.VCont l)
      (v2 := r)
      (Closed.EvalP.EvalSnd (h := h) env (Closed.Val.VCont l))
      (by simpa using hPair)
  have hBody :
      Closed.Eval s h
        (Closed.Exp.Bind (Closed.Primop.EFst (Closed.Val.VPair env (Closed.Val.VCont l))) (fun env' =>
          Closed.Exp.Bind (Closed.Primop.ESnd (Closed.Val.VPair env (Closed.Val.VCont l))) (fun f' =>
            Closed.Exp.Bind (Closed.Primop.Pair env' xv) (fun p =>
              Closed.Exp.Call f' p))))
        r := by
    exact Closed.Eval.EvalBind
      (s := s)
      (h1 := h)
      (p := Closed.Primop.EFst (Closed.Val.VPair env (Closed.Val.VCont l)))
      (e := fun env' =>
        Closed.Exp.Bind (Closed.Primop.ESnd (Closed.Val.VPair env (Closed.Val.VCont l))) (fun f' =>
          Closed.Exp.Bind (Closed.Primop.Pair env' xv) (fun p =>
            Closed.Exp.Call f' p)))
      (h2 := h)
      (v1 := env)
      (v2 := r)
      (Closed.EvalP.EvalFst (h := h) env (Closed.Val.VCont l))
      (by simpa using hSnd)
  have hWithX :
      Closed.Eval s h
        (CC.Full.withOneE x (CC.Full.oneFvs x G)
          (CC.Full.unmerge2 (CC.Full.oneFvs f G) (CC.Full.oneFvs x G) eE)
          (fun xv' =>
            Closed.Exp.Bind (Closed.Primop.EFst (Closed.Val.VPair env (Closed.Val.VCont l))) (fun env' =>
              Closed.Exp.Bind (Closed.Primop.ESnd (Closed.Val.VPair env (Closed.Val.VCont l))) (fun f' =>
                Closed.Exp.Bind (Closed.Primop.Pair env' xv') (fun p =>
                  Closed.Exp.Call f' p)))))
        r :=
    withOneE_eval_of_some (s := s) (h := h) (r := r)
      (x := x) (ue := CC.Full.oneFvs x G) (eE := CC.Full.unmerge2 (CC.Full.oneFvs f G) (CC.Full.oneFvs x G) eE)
      (k := fun xv' =>
        Closed.Exp.Bind (Closed.Primop.EFst (Closed.Val.VPair env (Closed.Val.VCont l))) (fun env' =>
          Closed.Exp.Bind (Closed.Primop.ESnd (Closed.Val.VPair env (Closed.Val.VCont l))) (fun f' =>
            Closed.Exp.Bind (Closed.Primop.Pair env' xv') (fun p =>
              Closed.Exp.Call f' p))))
      (v := xv)
      hX
      hBody
  have hWithF :
      Closed.Eval s h
        (CC.Full.withOneE f (CC.Full.oneFvs f G)
          (CC.Full.unmerge1 (CC.Full.oneFvs f G) (CC.Full.oneFvs x G) eE)
          (fun fv =>
            CC.Full.withOneE x (CC.Full.oneFvs x G)
              (CC.Full.unmerge2 (CC.Full.oneFvs f G) (CC.Full.oneFvs x G) eE)
              (fun xv' =>
                Closed.Exp.Bind (Closed.Primop.EFst fv) (fun env' =>
                  Closed.Exp.Bind (Closed.Primop.ESnd fv) (fun f' =>
                    Closed.Exp.Bind (Closed.Primop.Pair env' xv') (fun p =>
                      Closed.Exp.Call f' p))))))
        r :=
    withOneE_eval_of_some (s := s) (h := h) (r := r)
      (x := f) (ue := CC.Full.oneFvs f G) (eE := CC.Full.unmerge1 (CC.Full.oneFvs f G) (CC.Full.oneFvs x G) eE)
      (k := fun fv =>
        CC.Full.withOneE x (CC.Full.oneFvs x G)
          (CC.Full.unmerge2 (CC.Full.oneFvs f G) (CC.Full.oneFvs x G) eE)
          (fun xv' =>
            Closed.Exp.Bind (Closed.Primop.EFst fv) (fun env' =>
              Closed.Exp.Bind (Closed.Primop.ESnd fv) (fun f' =>
                Closed.Exp.Bind (Closed.Primop.Pair env' xv') (fun p =>
                  Closed.Exp.Call f' p)))))
      (v := Closed.Val.VPair env (Closed.Val.VCont l))
      hF
      hWithX
  simpa [ccExp'] using hWithF

theorem ccExp'_call_payload_correct
    (fuel G : Nat)
    (f x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfE G (CPS.Exp.Call f x))
    (h : Closed.Heap)
    (eE : List Closed.Val)
    (r : Closed.Result)
    (env xv : Closed.Val)
    (l : Nat) :
    CC.Full.oneE? f (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G)) eE =
      some (Closed.Val.VPair env (Closed.Val.VCont l)) →
    CC.Full.oneE? x (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G)) eE = some xv →
    Closed.Eval s h (Closed.Exp.Call (Closed.Val.VCont l) (Closed.Val.VPair env xv)) r →
    Closed.Eval s h ((ccExp' (fuel + 1) G (CPS.Exp.Call f x) s hWf).payloadE' eE) r := by
  intro hLookupF hLookupX hCall
  exact ccExp'_call_payload_correct_of_merge fuel G f x s hWf h eE r env xv l
    hWf.1 hWf.2 hLookupF hLookupX hCall

theorem cpsEvalP_extends
    {s1 s1' : CPS.Closures} {h1 h1' : CPS.Heap}
    {p : CPS.PrimopV} {v : CPS.Val} :
    CPS.EvalP s1 h1 p s1' h1' v →
    CpsExtends s1 s1' := by
  intro hEval
  cases hEval <;> first
    | exact cpsExtends_refl _
    | simpa using (cpsExtends_cons _ _)

/--
Closure-store extension relation for Closed semantics:
every label valid in `s1` keeps pointing to the same closure in `s2`.
-/
def Extends (s1 s2 : Closed.Closures) : Prop :=
  ∀ l f, Closed.lookupRev? s1 l = some f → Closed.lookupRev? s2 l = some f

theorem extends_refl (s : Closed.Closures) : Extends s s := by
  intro l f hLookup
  exact hLookup

theorem extends_trans {s1 s2 s3 : Closed.Closures} :
    Extends s1 s2 → Extends s2 s3 → Extends s1 s3 := by
  intro h12 h23 l f hLookup
  exact h23 l f (h12 l f hLookup)

theorem extends_cons (f : Closed.Closure) (s : Closed.Closures) :
    Extends s (f :: s) := by
  intro l g hLookup
  have hLt : l < s.length := Closed.lookupRev?_some_lt hLookup
  have hNe : l ≠ s.length := Nat.ne_of_lt hLt
  simpa [Closed.lookupRev?, hNe] using hLookup

theorem extends_length_le {s1 s2 : Closed.Closures} :
    Extends s1 s2 →
    s1.length ≤ s2.length := by
  intro hExt
  cases s1 with
  | nil =>
      simp
  | cons f s =>
      have hLookup : Closed.lookupRev? (f :: s) s.length = some f := by
        simp [Closed.lookupRev?]
      have hLookup' : Closed.lookupRev? s2 s.length = some f := hExt s.length f hLookup
      have hLt : s.length < s2.length := Closed.lookupRev?_some_lt hLookup'
      simpa using Nat.succ_le_of_lt hLt

theorem eval_monotone :
    ∀ {s1 s2 : Closed.Closures} {h : Closed.Heap} {e : Closed.ExpV} {r : Closed.Result},
      Extends s1 s2 →
      Closed.Eval s1 h e r →
      Closed.Eval s2 h e r := by
  intro s1 s2 h e r hExt hEval
  induction hEval generalizing s2 with
  | EvalHalt h v =>
      exact Closed.Eval.EvalHalt (s := s2) (h := h) (v := v)
  | EvalApp h1 l v f r hLookup hBody ih =>
      have hLookup' : Closed.lookupRev? s2 l = some f := hExt l f hLookup
      exact Closed.Eval.EvalApp
        (s := s2)
        (h1 := h1)
        (l := l)
        (v := v)
        (f := f)
        (r := r)
        hLookup'
        (ih hExt)
  | EvalBind h1 p e h2 v1 v2 hPrim hCont ih =>
      exact Closed.Eval.EvalBind
        (s := s2)
        (h1 := h1)
        (p := p)
        (e := e)
        (h2 := h2)
        (v1 := v1)
        (v2 := v2)
        hPrim
        (ih hExt)
  | EvalCaseL h1 v e1 e2 r hCase ih =>
      exact Closed.Eval.EvalCaseL
        (s := s2)
        (h1 := h1)
        (v := v)
        (e1 := e1)
        (e2 := e2)
        (r := r)
        (ih hExt)
  | EvalCaseR h1 v e1 e2 r hCase ih =>
      exact Closed.Eval.EvalCaseR
        (s := s2)
        (h1 := h1)
        (v := v)
        (e1 := e1)
        (e2 := e2)
        (r := r)
        (ih hExt)
  | EvalUncaught h v =>
      exact Closed.Eval.EvalUncaught (s := s2) (h := h) (v := v)

theorem extends_cons_of_eqLen
    {s1 s2 : Closed.Closures}
    {f : Closed.Closure} :
    Extends s1 s2 →
    s1.length = s2.length →
    Extends (f :: s1) (f :: s2) := by
  intro hExt hLen l g hLookup
  by_cases hTop : l = s1.length
  · subst hTop
    have hg : f = g := by
      simpa [Closed.lookupRev?] using hLookup
    subst hg
    simpa [Closed.lookupRev?, hLen]
  · have hLookupOld : Closed.lookupRev? s1 l = some g := by
      simpa [Closed.lookupRev?, hTop] using hLookup
    have hLookupOld' : Closed.lookupRev? s2 l = some g := hExt l g hLookupOld
    have hTop' : l ≠ s2.length := by
      intro hEq
      exact hTop (hEq.trans hLen.symm)
    simpa [Closed.lookupRev?, hTop'] using hLookupOld'

theorem evalPr_monotone :
    ∀ {s1 s2 : Closed.Closures} {pr : Closed.ProgV} {r : Closed.Result},
      Extends s1 s2 →
      s1.length = s2.length →
      Closed.EvalPr s1 pr r →
      Closed.EvalPr s2 pr r := by
  intro s1 s2 pr r hExt hLen hEval
  induction hEval generalizing s2 with
  | EvalBody s e r hEval =>
      exact Closed.EvalPr.EvalBody
        (s := s2)
        (e := e)
        (r := r)
        (eval_monotone (s1 := s) (s2 := s2) (h := []) (e := e) (r := r) hExt hEval)
  | EvalAbs s f pr r hEval ih =>
      have hExt' : Extends (f :: s) (f :: s2) :=
        extends_cons_of_eqLen (s1 := s) (s2 := s2) (f := f) hExt hLen
      have hLen' : (f :: s).length = (f :: s2).length := by
        simpa [hLen]
      have hRec :
          Closed.EvalPr (f :: s2) (pr (Closed.Val.VCont s2.length)) r := by
        simpa [hLen] using ih (s2 := f :: s2) hExt' hLen'
      exact Closed.EvalPr.EvalAbs
        (s := s2)
        (f := f)
        (pr := pr)
        (r := r)
        hRec

mutual
  theorem ccPrimop'_monotone :
      ∀ (fuel : Nat) (G : Nat) (p : CPS.Primop Nat) (s : Closed.Closures)
        (hWf : CC.Full.wfP G p),
        Extends s (ccPrimop' fuel G p s hWf).sP := by
    intro fuel G p s hWf
    cases fuel with
    | zero =>
        simp [ccPrimop', extends_refl]
    | succ fuel =>
        cases p with
        | Abs e =>
            simpa [ccPrimop'] using
              extends_trans
                (ccExp'_monotone fuel (G + 2) (e (G + 1) G) s hWf)
                (extends_cons
                  (f := (fun F p =>
                    Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
                      Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
                        Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
                          CC.Full.supplyEnv ((CC.Full.usedE (G + 2) (e (G + 1) G)).drop 2) veE (fun eEnv =>
                            let bodyUsed := CC.Full.usedE (G + 2) (e (G + 1) G)
                            let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                            let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                            (ccExp' fuel (G + 2) (e (G + 1) G) s hWf).payloadE' eWithF))))))
                  (s := (ccExp' fuel (G + 2) (e (G + 1) G) s hWf).sE))
        | Unit =>
            simp [ccPrimop', extends_refl]
        | Pair x1 x2 =>
            simp [ccPrimop', extends_refl]
        | EFst x =>
            simp [ccPrimop', extends_refl]
        | ESnd x =>
            simp [ccPrimop', extends_refl]
        | EInl x =>
            simp [ccPrimop', extends_refl]
        | EInr x =>
            simp [ccPrimop', extends_refl]
        | New x =>
            simp [ccPrimop', extends_refl]
        | Read x =>
            simp [ccPrimop', extends_refl]
        | Write x1 x2 =>
            simp [ccPrimop', extends_refl]
        | Const b =>
            simp [ccPrimop', extends_refl]
        | Eq x1 x2 =>
            simp [ccPrimop', extends_refl]

  theorem ccExp'_monotone :
      ∀ (fuel : Nat) (G : Nat) (e : CPS.Exp Nat) (s : Closed.Closures)
        (hWf : CC.Full.wfE G e),
        Extends s (ccExp' fuel G e s hWf).sE := by
    intro fuel G e s hWf
    cases fuel with
    | zero =>
        simp [ccExp', extends_refl]
    | succ fuel =>
        cases e with
        | EHalt x =>
            simp [ccExp', extends_refl]
        | EUncaught x =>
            simp [ccExp', extends_refl]
        | Call f x =>
            simp [ccExp', extends_refl]
        | Bind p e' =>
            have hP : Extends s (ccPrimop' fuel G p s hWf.1).sP :=
              ccPrimop'_monotone fuel G p s hWf.1
            have hE :
                Extends (ccPrimop' fuel G p s hWf.1).sP
                  (ccExp' fuel (G + 1) (e' G) (ccPrimop' fuel G p s hWf.1).sP hWf.2).sE :=
              ccExp'_monotone fuel (G + 1) (e' G) (ccPrimop' fuel G p s hWf.1).sP hWf.2
            exact extends_trans hP hE
        | ECase x e1 e2 =>
            have h1 :
                Extends s (ccExp' fuel (G + 1) (e1 G) s hWf.2.1).sE :=
              ccExp'_monotone fuel (G + 1) (e1 G) s hWf.2.1
            have h2 :
                Extends (ccExp' fuel (G + 1) (e1 G) s hWf.2.1).sE
                  (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s hWf.2.1).sE hWf.2.2).sE :=
              ccExp'_monotone fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s hWf.2.1).sE hWf.2.2
            exact extends_trans h1 h2
end

theorem ccExp'_monotone_trans
    (fuel : Nat) (G : Nat) (e : CPS.Exp Nat)
    (s1 s2 : Closed.Closures) (hWf : CC.Full.wfE G e) :
    Extends (ccExp' fuel G e s1 hWf).sE s2 →
    Extends s1 s2 := by
  intro hExt
  exact extends_trans (ccExp'_monotone fuel G e s1 hWf) hExt

theorem ccPrimop'_monotone_trans
    (fuel : Nat) (G : Nat) (p : CPS.Primop Nat)
    (s1 s2 : Closed.Closures) (hWf : CC.Full.wfP G p) :
    Extends (ccPrimop' fuel G p s1 hWf).sP s2 →
    Extends s1 s2 := by
  intro hExt
  exact extends_trans (ccPrimop'_monotone fuel G p s1 hWf) hExt

theorem ccPrimop'_lift_unit
    (fuel G : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G CPS.Primop.Unit)
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (fuel + 1) G CPS.Primop.Unit s hWf).sP
      (k (ccPrimop' (fuel + 1) G CPS.Primop.Unit s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G CPS.Primop.Unit (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccPrimop', CC.Full.ccPrimop] using hEval

theorem ccPrimop'_lift_const
    (fuel G : Nat)
    (b : LeanCompiler.Untyped.Base.Base)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Const b))
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (fuel + 1) G (CPS.Primop.Const b) s hWf).sP
      (k (ccPrimop' (fuel + 1) G (CPS.Primop.Const b) s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G (CPS.Primop.Const b) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccPrimop', CC.Full.ccPrimop] using hEval

theorem ccPrimop'_lift_pair
    (fuel G x1 x2 : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Pair x1 x2))
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (fuel + 1) G (CPS.Primop.Pair x1 x2) s hWf).sP
      (k (ccPrimop' (fuel + 1) G (CPS.Primop.Pair x1 x2) s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G (CPS.Primop.Pair x1 x2) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccPrimop', CC.Full.ccPrimop] using hEval

theorem ccPrimop'_lift_fst
    (fuel G x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.EFst x))
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (fuel + 1) G (CPS.Primop.EFst x) s hWf).sP
      (k (ccPrimop' (fuel + 1) G (CPS.Primop.EFst x) s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G (CPS.Primop.EFst x) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccPrimop', CC.Full.ccPrimop] using hEval

theorem ccPrimop'_lift_snd
    (fuel G x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.ESnd x))
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (fuel + 1) G (CPS.Primop.ESnd x) s hWf).sP
      (k (ccPrimop' (fuel + 1) G (CPS.Primop.ESnd x) s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G (CPS.Primop.ESnd x) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccPrimop', CC.Full.ccPrimop] using hEval

theorem ccPrimop'_lift_inl
    (fuel G x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.EInl x))
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (fuel + 1) G (CPS.Primop.EInl x) s hWf).sP
      (k (ccPrimop' (fuel + 1) G (CPS.Primop.EInl x) s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G (CPS.Primop.EInl x) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccPrimop', CC.Full.ccPrimop] using hEval

theorem ccPrimop'_lift_inr
    (fuel G x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.EInr x))
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (fuel + 1) G (CPS.Primop.EInr x) s hWf).sP
      (k (ccPrimop' (fuel + 1) G (CPS.Primop.EInr x) s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G (CPS.Primop.EInr x) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccPrimop', CC.Full.ccPrimop] using hEval

theorem ccPrimop'_lift_new
    (fuel G x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.New x))
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (fuel + 1) G (CPS.Primop.New x) s hWf).sP
      (k (ccPrimop' (fuel + 1) G (CPS.Primop.New x) s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G (CPS.Primop.New x) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccPrimop', CC.Full.ccPrimop] using hEval

theorem ccPrimop'_lift_read
    (fuel G x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Read x))
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (fuel + 1) G (CPS.Primop.Read x) s hWf).sP
      (k (ccPrimop' (fuel + 1) G (CPS.Primop.Read x) s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G (CPS.Primop.Read x) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccPrimop', CC.Full.ccPrimop] using hEval

theorem ccPrimop'_lift_write
    (fuel G x1 x2 : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Write x1 x2))
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (fuel + 1) G (CPS.Primop.Write x1 x2) s hWf).sP
      (k (ccPrimop' (fuel + 1) G (CPS.Primop.Write x1 x2) s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G (CPS.Primop.Write x1 x2) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccPrimop', CC.Full.ccPrimop] using hEval

theorem ccPrimop'_lift_eq
    (fuel G x1 x2 : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfP G (CPS.Primop.Eq x1 x2))
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (fuel + 1) G (CPS.Primop.Eq x1 x2) s hWf).sP
      (k (ccPrimop' (fuel + 1) G (CPS.Primop.Eq x1 x2) s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G (CPS.Primop.Eq x1 x2) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccPrimop', CC.Full.ccPrimop] using hEval

theorem ccExp'_lift_halt
    (fuel G x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfE G (CPS.Exp.EHalt x))
    (k : (List Closed.Val → Closed.ExpV) → Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccExp' (fuel + 1) G (CPS.Exp.EHalt x) s hWf).sE
      (k (ccExp' (fuel + 1) G (CPS.Exp.EHalt x) s hWf).payloadE')
      r →
      Closed.EvalPr s (CC.Full.ccExp G (CPS.Exp.EHalt x) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccExp', CC.Full.ccExp] using hEval

theorem ccExp'_lift_uncaught
    (fuel G x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfE G (CPS.Exp.EUncaught x))
    (k : (List Closed.Val → Closed.ExpV) → Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccExp' (fuel + 1) G (CPS.Exp.EUncaught x) s hWf).sE
      (k (ccExp' (fuel + 1) G (CPS.Exp.EUncaught x) s hWf).payloadE')
      r →
      Closed.EvalPr s (CC.Full.ccExp G (CPS.Exp.EUncaught x) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccExp', CC.Full.ccExp] using hEval

theorem ccExp'_lift_call
    (fuel G f x : Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfE G (CPS.Exp.Call f x))
    (k : (List Closed.Val → Closed.ExpV) → Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccExp' (fuel + 1) G (CPS.Exp.Call f x) s hWf).sE
      (k (ccExp' (fuel + 1) G (CPS.Exp.Call f x) s hWf).payloadE')
      r →
      Closed.EvalPr s (CC.Full.ccExp G (CPS.Exp.Call f x) (var := Closed.Val) k) r := by
  intro hEval
  simpa [ccExp', CC.Full.ccExp] using hEval

mutual
  inductive EnoughPrimopFuel : Nat → Nat → CPS.Primop Nat → Prop where
    | abs {G fuel : Nat} {e : Nat → Nat → CPS.Exp Nat} :
        EnoughExpFuel (G + 2) fuel (e (G + 1) G) →
        EnoughPrimopFuel G (fuel + 1) (.Abs e)
    | unit {G fuel : Nat} :
        EnoughPrimopFuel G (fuel + 1) .Unit
    | pair {G fuel x1 x2 : Nat} :
        EnoughPrimopFuel G (fuel + 1) (.Pair x1 x2)
    | fst {G fuel x : Nat} :
        EnoughPrimopFuel G (fuel + 1) (.EFst x)
    | snd {G fuel x : Nat} :
        EnoughPrimopFuel G (fuel + 1) (.ESnd x)
    | inl {G fuel x : Nat} :
        EnoughPrimopFuel G (fuel + 1) (.EInl x)
    | inr {G fuel x : Nat} :
        EnoughPrimopFuel G (fuel + 1) (.EInr x)
    | new {G fuel x : Nat} :
        EnoughPrimopFuel G (fuel + 1) (.New x)
    | read {G fuel x : Nat} :
        EnoughPrimopFuel G (fuel + 1) (.Read x)
    | write {G fuel x1 x2 : Nat} :
        EnoughPrimopFuel G (fuel + 1) (.Write x1 x2)
    | const {G fuel : Nat} {b : LeanCompiler.Untyped.Base.Base} :
        EnoughPrimopFuel G (fuel + 1) (.Const b)
    | eq {G fuel x1 x2 : Nat} :
        EnoughPrimopFuel G (fuel + 1) (.Eq x1 x2)

  inductive EnoughExpFuel : Nat → Nat → CPS.Exp Nat → Prop where
    | halt {G fuel x : Nat} :
        EnoughExpFuel G (fuel + 1) (.EHalt x)
    | uncaught {G fuel x : Nat} :
        EnoughExpFuel G (fuel + 1) (.EUncaught x)
    | call {G fuel f x : Nat} :
        EnoughExpFuel G (fuel + 1) (.Call f x)
    | bind {G fuel : Nat} {p : CPS.Primop Nat} {e : Nat → CPS.Exp Nat} :
        EnoughPrimopFuel G fuel p →
        EnoughExpFuel (G + 1) fuel (e G) →
        EnoughExpFuel G (fuel + 1) (.Bind p e)
    | ecase {G fuel x : Nat} {e1 e2 : Nat → CPS.Exp Nat} :
        EnoughExpFuel (G + 1) fuel (e1 G) →
        EnoughExpFuel (G + 1) fuel (e2 G) →
        EnoughExpFuel G (fuel + 1) (.ECase x e1 e2)
end

mutual
  theorem enoughPrimopFuel_succ :
      ∀ {G fuel : Nat} {p : CPS.Primop Nat},
        EnoughPrimopFuel G fuel p →
        EnoughPrimopFuel G (fuel + 1) p := by
    intro G fuel p hFuel
    cases hFuel with
    | abs hBody =>
        simpa [Nat.add_assoc] using
          (EnoughPrimopFuel.abs (enoughExpFuel_succ hBody))
    | unit =>
        exact EnoughPrimopFuel.unit
    | pair =>
        exact EnoughPrimopFuel.pair
    | fst =>
        exact EnoughPrimopFuel.fst
    | snd =>
        exact EnoughPrimopFuel.snd
    | inl =>
        exact EnoughPrimopFuel.inl
    | inr =>
        exact EnoughPrimopFuel.inr
    | new =>
        exact EnoughPrimopFuel.new
    | read =>
        exact EnoughPrimopFuel.read
    | write =>
        exact EnoughPrimopFuel.write
    | const =>
        exact EnoughPrimopFuel.const
    | eq =>
        exact EnoughPrimopFuel.eq

  theorem enoughExpFuel_succ :
      ∀ {G fuel : Nat} {e : CPS.Exp Nat},
        EnoughExpFuel G fuel e →
        EnoughExpFuel G (fuel + 1) e := by
    intro G fuel e hFuel
    cases hFuel with
    | halt =>
        exact EnoughExpFuel.halt
    | uncaught =>
        exact EnoughExpFuel.uncaught
    | call =>
        exact EnoughExpFuel.call
    | bind hP hE =>
        simpa [Nat.add_assoc] using
          (EnoughExpFuel.bind (enoughPrimopFuel_succ hP) (enoughExpFuel_succ hE))
    | ecase hL hR =>
        simpa [Nat.add_assoc] using
          (EnoughExpFuel.ecase (enoughExpFuel_succ hL) (enoughExpFuel_succ hR))
end

mutual
  theorem enoughPrimopFuel_mono :
      ∀ {G fuel fuel' : Nat} {p : CPS.Primop Nat},
        EnoughPrimopFuel G fuel p →
        fuel ≤ fuel' →
        EnoughPrimopFuel G fuel' p := by
    intro G fuel fuel' p hFuel hLe
    induction hLe generalizing p with
    | refl =>
        exact hFuel
    | @step fuel' hLe ih =>
        exact enoughPrimopFuel_succ (ih hFuel)

  theorem enoughExpFuel_mono :
      ∀ {G fuel fuel' : Nat} {e : CPS.Exp Nat},
        EnoughExpFuel G fuel e →
        fuel ≤ fuel' →
        EnoughExpFuel G fuel' e := by
    intro G fuel fuel' e hFuel hLe
    induction hLe generalizing e with
    | refl =>
        exact hFuel
    | @step fuel' hLe ih =>
        exact enoughExpFuel_succ (ih hFuel)
end

mutual
  theorem enoughPrimopFuel_exists :
      ∀ (G : Nat) (p : CPS.Primop Nat),
        ∃ fuel, EnoughPrimopFuel G fuel p := by
    intro G p
    exact (CPS.Primop.rec
      (motive_1 := fun e => ∀ G, ∃ fuel, EnoughExpFuel G fuel e)
      (motive_2 := fun p => ∀ G, ∃ fuel, EnoughPrimopFuel G fuel p)
      (fun x G => ⟨1, EnoughExpFuel.halt⟩)
      (fun f x G => ⟨1, EnoughExpFuel.call⟩)
      (fun p e ihP ihE G => by
        rcases ihP G with ⟨fP, hP⟩
        rcases ihE G (G + 1) with ⟨fE, hE⟩
        let f := Nat.max fP fE
        have hP' : EnoughPrimopFuel G f p :=
          enoughPrimopFuel_mono hP (Nat.le_max_left _ _)
        have hE' : EnoughExpFuel (G + 1) f (e G) :=
          enoughExpFuel_mono hE (Nat.le_max_right _ _)
        exact ⟨f + 1, EnoughExpFuel.bind hP' hE'⟩
      )
      (fun x e1 e2 ihL ihR G => by
        rcases ihL G (G + 1) with ⟨fL, hL⟩
        rcases ihR G (G + 1) with ⟨fR, hR⟩
        let f := Nat.max fL fR
        have hL' : EnoughExpFuel (G + 1) f (e1 G) :=
          enoughExpFuel_mono hL (Nat.le_max_left _ _)
        have hR' : EnoughExpFuel (G + 1) f (e2 G) :=
          enoughExpFuel_mono hR (Nat.le_max_right _ _)
        exact ⟨f + 1, EnoughExpFuel.ecase hL' hR'⟩
      )
      (fun x G => ⟨1, EnoughExpFuel.uncaught⟩)
      (fun e ih G => by
        rcases ih (G + 1) G (G + 2) with ⟨f, h⟩
        exact ⟨f + 1, EnoughPrimopFuel.abs h⟩
      )
      (fun G => ⟨1, EnoughPrimopFuel.unit⟩)
      (fun x1 x2 G => ⟨1, EnoughPrimopFuel.pair⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.fst⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.snd⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.inl⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.inr⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.new⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.read⟩)
      (fun x1 x2 G => ⟨1, EnoughPrimopFuel.write⟩)
      (fun b G => ⟨1, EnoughPrimopFuel.const⟩)
      (fun x1 x2 G => ⟨1, EnoughPrimopFuel.eq⟩)
      p) G

  theorem enoughExpFuel_exists :
      ∀ (G : Nat) (e : CPS.Exp Nat),
        ∃ fuel, EnoughExpFuel G fuel e := by
    intro G e
    exact (CPS.Exp.rec
      (motive_1 := fun e => ∀ G, ∃ fuel, EnoughExpFuel G fuel e)
      (motive_2 := fun p => ∀ G, ∃ fuel, EnoughPrimopFuel G fuel p)
      (fun x G => ⟨1, EnoughExpFuel.halt⟩)
      (fun f x G => ⟨1, EnoughExpFuel.call⟩)
      (fun p e ihP ihE G => by
        rcases ihP G with ⟨fP, hP⟩
        rcases ihE G (G + 1) with ⟨fE, hE⟩
        let f := Nat.max fP fE
        have hP' : EnoughPrimopFuel G f p :=
          enoughPrimopFuel_mono hP (Nat.le_max_left _ _)
        have hE' : EnoughExpFuel (G + 1) f (e G) :=
          enoughExpFuel_mono hE (Nat.le_max_right _ _)
        exact ⟨f + 1, EnoughExpFuel.bind hP' hE'⟩
      )
      (fun x e1 e2 ihL ihR G => by
        rcases ihL G (G + 1) with ⟨fL, hL⟩
        rcases ihR G (G + 1) with ⟨fR, hR⟩
        let f := Nat.max fL fR
        have hL' : EnoughExpFuel (G + 1) f (e1 G) :=
          enoughExpFuel_mono hL (Nat.le_max_left _ _)
        have hR' : EnoughExpFuel (G + 1) f (e2 G) :=
          enoughExpFuel_mono hR (Nat.le_max_right _ _)
        exact ⟨f + 1, EnoughExpFuel.ecase hL' hR'⟩
      )
      (fun x G => ⟨1, EnoughExpFuel.uncaught⟩)
      (fun e ih G => by
        rcases ih (G + 1) G (G + 2) with ⟨f, h⟩
        exact ⟨f + 1, EnoughPrimopFuel.abs h⟩
      )
      (fun G => ⟨1, EnoughPrimopFuel.unit⟩)
      (fun x1 x2 G => ⟨1, EnoughPrimopFuel.pair⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.fst⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.snd⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.inl⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.inr⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.new⟩)
      (fun x G => ⟨1, EnoughPrimopFuel.read⟩)
      (fun x1 x2 G => ⟨1, EnoughPrimopFuel.write⟩)
      (fun b G => ⟨1, EnoughPrimopFuel.const⟩)
      (fun x1 x2 G => ⟨1, EnoughPrimopFuel.eq⟩)
      e) G
end

mutual
  def ccPrimop'_lift_bounded :
      ∀ (p : CPS.Primop Nat) (fuel G : Nat) (s : Closed.Closures)
        (hWf : CC.Full.wfP G p)
        (k :
          (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
            Closed.Prog Closed.Val)
        (r : Closed.Result),
        EnoughPrimopFuel G fuel p →
        Closed.EvalPr
          (ccPrimop' fuel G p s hWf).sP
          (k (ccPrimop' fuel G p s hWf).payloadP')
          r →
          Closed.EvalPr s (CC.Full.ccPrimop G p (var := Closed.Val) k) r := by
    intro p fuel G s hWf k r hFuel hEval
    cases hFuel with
    | @abs G fuel e hFuelBody =>
        let er := ccExp' fuel (G + 2) (e (G + 1) G) s hWf
        have hAbs :
            Closed.EvalPr er.sE
              (Closed.Prog.Abs
                (fun F p =>
                  Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
                    Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
                      Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
                        CC.Full.supplyEnv ((CC.Full.usedE (G + 2) (e (G + 1) G)).drop 2) veE (fun eEnv =>
                          let bodyUsed := CC.Full.usedE (G + 2) (e (G + 1) G)
                          let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                          let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                          er.payloadE' eWithF)))))
                (fun f =>
                  k (fun eE k' =>
                    CC.Full.makeEnv ((CC.Full.usedE (G + 2) (e (G + 1) G)).drop 2) eE (fun veE =>
                      Closed.Exp.Bind (Closed.Primop.Pair veE f) (fun cl =>
                        k' cl)))))
              r := by
          exact Closed.EvalPr.EvalAbs
            (s := er.sE)
            (f := fun F p =>
              Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
                Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
                  Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
                    CC.Full.supplyEnv ((CC.Full.usedE (G + 2) (e (G + 1) G)).drop 2) veE (fun eEnv =>
                      let bodyUsed := CC.Full.usedE (G + 2) (e (G + 1) G)
                      let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                      let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                      er.payloadE' eWithF)))))
            (pr := fun f =>
              k (fun eE k' =>
                CC.Full.makeEnv ((CC.Full.usedE (G + 2) (e (G + 1) G)).drop 2) eE (fun veE =>
                  Closed.Exp.Bind (Closed.Primop.Pair veE f) (fun cl =>
                    k' cl))))
            (r := r)
            (by simpa [er, ccPrimop'] using hEval)
        simpa [er, CC.Full.ccPrimop] using
          ccExp'_lift_bounded (e (G + 1) G) fuel (G + 2) s hWf
            (fun ke =>
              Closed.Prog.Abs
                (fun F p =>
                  Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
                    Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
                      Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
                        CC.Full.supplyEnv ((CC.Full.usedE (G + 2) (e (G + 1) G)).drop 2) veE (fun eEnv =>
                          let bodyUsed := CC.Full.usedE (G + 2) (e (G + 1) G)
                          let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                          let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                          ke eWithF)))))
                (fun f =>
                  k (fun eE k' =>
                    CC.Full.makeEnv ((CC.Full.usedE (G + 2) (e (G + 1) G)).drop 2) eE (fun veE =>
                      Closed.Exp.Bind (Closed.Primop.Pair veE f) (fun cl =>
                        k' cl)))))
            r
            hFuelBody
            hAbs
    | @unit G fuel =>
        exact ccPrimop'_lift_unit fuel G s hWf k r hEval
    | @pair G fuel x1 x2 =>
        exact ccPrimop'_lift_pair fuel G x1 x2 s hWf k r hEval
    | @fst G fuel x =>
        exact ccPrimop'_lift_fst fuel G x s hWf k r hEval
    | @snd G fuel x =>
        exact ccPrimop'_lift_snd fuel G x s hWf k r hEval
    | @inl G fuel x =>
        exact ccPrimop'_lift_inl fuel G x s hWf k r hEval
    | @inr G fuel x =>
        exact ccPrimop'_lift_inr fuel G x s hWf k r hEval
    | @new G fuel x =>
        exact ccPrimop'_lift_new fuel G x s hWf k r hEval
    | @read G fuel x =>
        exact ccPrimop'_lift_read fuel G x s hWf k r hEval
    | @write G fuel x1 x2 =>
        exact ccPrimop'_lift_write fuel G x1 x2 s hWf k r hEval
    | @const G fuel b =>
        exact ccPrimop'_lift_const fuel G b s hWf k r hEval
    | @eq G fuel x1 x2 =>
        exact ccPrimop'_lift_eq fuel G x1 x2 s hWf k r hEval
  termination_by p fuel G s hWf k r _hFuel _hEval => fuel
  decreasing_by
    all_goals
      subst_vars
      simp_wf

  def ccExp'_lift_bounded :
      ∀ (e : CPS.Exp Nat) (fuel G : Nat) (s : Closed.Closures)
        (hWf : CC.Full.wfE G e)
        (k : (List Closed.Val → Closed.ExpV) → Closed.Prog Closed.Val)
        (r : Closed.Result),
        EnoughExpFuel G fuel e →
        Closed.EvalPr
          (ccExp' fuel G e s hWf).sE
          (k (ccExp' fuel G e s hWf).payloadE')
          r →
          Closed.EvalPr s (CC.Full.ccExp G e (var := Closed.Val) k) r := by
    intro e fuel G s hWf k r hFuel hEval
    cases hFuel with
    | @halt G fuel x =>
        exact ccExp'_lift_halt fuel G x s hWf k r hEval
    | @call G fuel f x =>
        exact ccExp'_lift_call fuel G f x s hWf k r hEval
    | @bind G fuel p e hFuelP hFuelE =>
        let hP : CC.Full.wfP G p := hWf.1
        let hE : CC.Full.wfE (G + 1) (e G) := hWf.2
        let pr := ccPrimop' fuel G p s hP
        let er := ccExp' fuel (G + 1) (e G) pr.sP hE
        have hInner :
            Closed.EvalPr pr.sP
              (CC.Full.ccExp (G + 1) (e G) (var := Closed.Val) (fun kE =>
                k (fun eEnv =>
                  let up := CC.Full.usedP G p
                  let ueBody := CC.Full.usedE (G + 1) (e G)
                  let ueTail := ueBody.drop 1
                  let eP := CC.Full.unmerge1 up ueTail eEnv
                  let eRest := CC.Full.unmerge2 up ueTail eEnv
                  pr.payloadP' eP (fun x => kE (CC.Full.pushEnv x (CC.Full.headFlag ueBody) eRest)))))
              r := by
          exact ccExp'_lift_bounded (e G) fuel (G + 1) pr.sP hE
            (fun kE =>
              k (fun eEnv =>
                let up := CC.Full.usedP G p
                let ueBody := CC.Full.usedE (G + 1) (e G)
                let ueTail := ueBody.drop 1
                let eP := CC.Full.unmerge1 up ueTail eEnv
                let eRest := CC.Full.unmerge2 up ueTail eEnv
                pr.payloadP' eP (fun x => kE (CC.Full.pushEnv x (CC.Full.headFlag ueBody) eRest))))
            r
            hFuelE
            (by simpa [pr, er, ccExp'] using hEval)
        simpa [CC.Full.ccExp] using
          (ccPrimop'_lift_bounded p fuel G s hP
            (fun kP =>
              CC.Full.ccExp (G + 1) (e G) (var := Closed.Val) (fun kE =>
                k (fun eEnv =>
                  let up := CC.Full.usedP G p
                  let ueBody := CC.Full.usedE (G + 1) (e G)
                  let ueTail := ueBody.drop 1
                  let eP := CC.Full.unmerge1 up ueTail eEnv
                  let eRest := CC.Full.unmerge2 up ueTail eEnv
                  kP eP (fun x => kE (CC.Full.pushEnv x (CC.Full.headFlag ueBody) eRest)))))
            r
            hFuelP
            hInner)
    | @ecase G fuel x e1 e2 hFuelL hFuelR =>
        let hL : CC.Full.wfE (G + 1) (e1 G) := hWf.2.1
        let hR : CC.Full.wfE (G + 1) (e2 G) := hWf.2.2
        let er1 := ccExp' fuel (G + 1) (e1 G) s hL
        let er2 := ccExp' fuel (G + 1) (e2 G) er1.sE hR
        have hRight :
            Closed.EvalPr er1.sE
              (CC.Full.ccExp (G + 1) (e2 G) (var := Closed.Val) (fun kR =>
                k (fun eEnv =>
                  let ux := CC.Full.oneFvs x G
                  let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                  let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                  let ue1 := ue1Body.drop 1
                  let ue2 := ue2Body.drop 1
                  let ueRest := CC.Full.mergeFvs ue1 ue2
                  let eX := CC.Full.unmerge1 ux ueRest eEnv
                  let eRest := CC.Full.unmerge2 ux ueRest eEnv
                  CC.Full.withOneE x ux eX (fun xv =>
                    Closed.Exp.ECase xv
                      (fun y =>
                        let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                        let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                        er1.payloadE' eL)
                      (fun z =>
                        let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                        let eR' := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                        kR eR')))))
              r := by
          exact ccExp'_lift_bounded (e2 G) fuel (G + 1) er1.sE hR
            (fun kR =>
              k (fun eEnv =>
                let ux := CC.Full.oneFvs x G
                let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                let ue1 := ue1Body.drop 1
                let ue2 := ue2Body.drop 1
                let ueRest := CC.Full.mergeFvs ue1 ue2
                let eX := CC.Full.unmerge1 ux ueRest eEnv
                let eRest := CC.Full.unmerge2 ux ueRest eEnv
                CC.Full.withOneE x ux eX (fun xv =>
                  Closed.Exp.ECase xv
                    (fun y =>
                      let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                      let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                      er1.payloadE' eL)
                    (fun z =>
                      let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                      let eR' := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                      kR eR'))))
            r
            hFuelR
            (by simpa [er1, er2, ccExp'] using hEval)
        simpa [CC.Full.ccExp] using
          (ccExp'_lift_bounded (e1 G) fuel (G + 1) s hL
            (fun kL =>
              CC.Full.ccExp (G + 1) (e2 G) (var := Closed.Val) (fun kR =>
                k (fun eEnv =>
                  let ux := CC.Full.oneFvs x G
                  let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                  let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                  let ue1 := ue1Body.drop 1
                  let ue2 := ue2Body.drop 1
                  let ueRest := CC.Full.mergeFvs ue1 ue2
                  let eX := CC.Full.unmerge1 ux ueRest eEnv
                  let eRest := CC.Full.unmerge2 ux ueRest eEnv
                  CC.Full.withOneE x ux eX (fun xv =>
                    Closed.Exp.ECase xv
                      (fun y =>
                        let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                        let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                        kL eL)
                      (fun z =>
                        let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                        let eR' := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                        kR eR')))))
            r
            hFuelL
            hRight)
    | @uncaught G fuel x =>
        exact ccExp'_lift_uncaught fuel G x s hWf k r hEval
  termination_by e fuel G s hWf k r _hFuel _hEval => fuel
  decreasing_by
    all_goals
      subst_vars
      simp_wf
end

noncomputable def enoughPrimopFuelWitness (G : Nat) (p : CPS.Primop Nat) : Nat :=
  Classical.choose (enoughPrimopFuel_exists (G := G) p)

theorem enoughPrimopFuelWitness_spec (G : Nat) (p : CPS.Primop Nat) :
    EnoughPrimopFuel G (enoughPrimopFuelWitness G p) p :=
  Classical.choose_spec (enoughPrimopFuel_exists (G := G) p)

noncomputable def enoughExpFuelWitness (G : Nat) (e : CPS.Exp Nat) : Nat :=
  Classical.choose (enoughExpFuel_exists (G := G) e)

theorem enoughExpFuelWitness_spec (G : Nat) (e : CPS.Exp Nat) :
    EnoughExpFuel G (enoughExpFuelWitness G e) e :=
  Classical.choose_spec (enoughExpFuel_exists (G := G) e)

theorem ccPrimop'_lift_enough
    (p : CPS.Primop Nat) (G : Nat) (s : Closed.Closures)
    (hWf : CC.Full.wfP G p)
    (k :
      (List Closed.Val → (Closed.Val → Closed.ExpV) → Closed.ExpV) →
        Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccPrimop' (enoughPrimopFuelWitness G p) G p s hWf).sP
      (k (ccPrimop' (enoughPrimopFuelWitness G p) G p s hWf).payloadP')
      r →
      Closed.EvalPr s (CC.Full.ccPrimop G p (var := Closed.Val) k) r := by
  intro hEval
  exact ccPrimop'_lift_bounded p (enoughPrimopFuelWitness G p) G s hWf k r
    (enoughPrimopFuelWitness_spec G p)
    hEval

theorem ccExp'_lift_enough
    (e : CPS.Exp Nat) (G : Nat) (s : Closed.Closures)
    (hWf : CC.Full.wfE G e)
    (k : (List Closed.Val → Closed.ExpV) → Closed.Prog Closed.Val)
    (r : Closed.Result) :
    Closed.EvalPr
      (ccExp' (enoughExpFuelWitness G e) G e s hWf).sE
      (k (ccExp' (enoughExpFuelWitness G e) G e s hWf).payloadE')
      r →
      Closed.EvalPr s (CC.Full.ccExp G e (var := Closed.Val) k) r := by
  intro hEval
  exact ccExp'_lift_bounded e (enoughExpFuelWitness G e) G s hWf k r
    (enoughExpFuelWitness_spec G e)
    hEval

theorem ccProgFull_lift_enough
    (E : CPS.ExpClosed) (hWf : CC.Full.wfE 0 (E Nat)) (r : Closed.Result) :
    Closed.EvalPr
      (ccExp' (enoughExpFuelWitness 0 (E Nat)) 0 (E Nat) [] hWf).sE
      (Closed.Prog.EBody ((ccExp' (enoughExpFuelWitness 0 (E Nat)) 0 (E Nat) [] hWf).payloadE' []))
      r →
      Closed.EvalPr [] (CC.Full.CcProgFull E hWf Closed.Val) r := by
  intro hEval
  simpa [CC.Full.CcProgFull, CC.Full.ccProg] using
    (ccExp'_lift_enough (E Nat) 0 [] hWf
      (fun payload => Closed.Prog.EBody (payload []))
      r
      hEval)


inductive NoAbsPrimop {var : Type} : CPS.Primop var → Prop where
  | unit : NoAbsPrimop .Unit
  | pair : ∀ x y, NoAbsPrimop (.Pair x y)
  | fst : ∀ x, NoAbsPrimop (.EFst x)
  | snd : ∀ x, NoAbsPrimop (.ESnd x)
  | inl : ∀ x, NoAbsPrimop (.EInl x)
  | inr : ∀ x, NoAbsPrimop (.EInr x)
  | new : ∀ x, NoAbsPrimop (.New x)
  | read : ∀ x, NoAbsPrimop (.Read x)
  | write : ∀ x y, NoAbsPrimop (.Write x y)
  | const : ∀ b, NoAbsPrimop (.Const b)
  | eq : ∀ x y, NoAbsPrimop (.Eq x y)

theorem evalP_toClosed_of_noAbsPrimop
    {s : CPS.Closures}
    {h1 h2 : CPS.Heap}
    {p : CPS.PrimopV}
    {s2 : CPS.Closures}
    {v : CPS.Val} :
    CPS.EvalP s h1 p s2 h2 v →
    NoAbsPrimop p →
      s2 = s ∧ Closed.EvalP (toClosedHeap h1) (toClosedPrimop p) (toClosedHeap h2) (toClosedVal v) := by
  intro hEval hNoAbs
  cases hEval <;> cases hNoAbs
  case EvalUnit.unit =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalUnit (h := toClosedHeap h1))
  case EvalPair.pair =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalPair (h := toClosedHeap h1) _ _)
  case EvalFst.fst =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalFst (h := toClosedHeap h1) _ _)
  case EvalSnd.snd =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalSnd (h := toClosedHeap h1) _ _)
  case EvalInl.inl =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalInl (h := toClosedHeap h1) _)
  case EvalInr.inr =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalInr (h := toClosedHeap h1) _)
  case EvalNew.new =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop, toClosedHeap] using (Closed.EvalP.EvalNew (h := toClosedHeap h1) _)
  case EvalRead.read =>
    refine ⟨rfl, ?_⟩
    apply Closed.EvalP.EvalRead (h := toClosedHeap h1)
    exact lookup_toClosedHeap (by assumption)
  case EvalWrite.write =>
    refine ⟨rfl, ?_⟩
    rw [updateAt_toClosedHeap]
    simpa [toClosedPrimop] using (Closed.EvalP.EvalWrite (h := toClosedHeap h1) _ _)
  case EvalConst.const =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalConst (h := toClosedHeap h1) _)
  case EvalEqT.eq =>
    refine ⟨rfl, ?_⟩
    simpa [toClosedPrimop] using (Closed.EvalP.EvalEqT (h := toClosedHeap h1) _)
  case EvalEqF.eq =>
    refine ⟨rfl, ?_⟩
    apply Closed.EvalP.EvalEqF (h := toClosedHeap h1)
    assumption

/--
CPS→Closed value relation used by the `nil/nil` bridge.
It is shape-preserving on continuations/refs to support deterministic
result projection.
-/
inductive Comp : CPS.Val → Closed.Val → Prop where
  | CompCont : ∀ (l : Nat),
      Comp (.VCont l) (.VCont l)
  | CompUnit :
      Comp .VUnit .VUnit
  | CompPair : ∀ v1 v2 w1 w2,
      Comp v1 w1 →
      Comp v2 w2 →
      Comp (.VPair v1 v2) (.VPair w1 w2)
  | CompInl : ∀ v w,
      Comp v w →
      Comp (.VInl v) (.VInl w)
  | CompInr : ∀ v w,
      Comp v w →
      Comp (.VInr v) (.VInr w)
  | CompRef : ∀ (l : Nat),
      Comp (.VRef l) (.VRef l)
  | CompBase : ∀ (b : LeanCompiler.Untyped.Base.Base),
      Comp (.VBase b) (.VBase b)

inductive CompR : CPS.Result → Closed.Result → Prop where
  | CompAns : ∀ v w,
      Comp v w →
      CompR (.Ans v) (.Ans w)
  | CompEx : ∀ v w,
      Comp v w →
      CompR (.Ex v) (.Ex w)

/--
Coq-style weak CPS→Closed value relation:
continuations and refs are related to any Closed value.
This is the relation used by `examples/Untyped/CCCorrect.v`.
-/
inductive CompLoose : CPS.Val → Closed.Val → Prop where
  | CompCont : ∀ (l : Nat) (v : Closed.Val),
      CompLoose (.VCont l) v
  | CompUnit :
      CompLoose .VUnit .VUnit
  | CompPair : ∀ v1 v2 w1 w2,
      CompLoose v1 w1 →
      CompLoose v2 w2 →
      CompLoose (.VPair v1 v2) (.VPair w1 w2)
  | CompInl : ∀ v w,
      CompLoose v w →
      CompLoose (.VInl v) (.VInl w)
  | CompInr : ∀ v w,
      CompLoose v w →
      CompLoose (.VInr v) (.VInr w)
  | CompRef : ∀ (l : Nat) (v : Closed.Val),
      CompLoose (.VRef l) v
  | CompBase : ∀ (b : LeanCompiler.Untyped.Base.Base),
      CompLoose (.VBase b) (.VBase b)

inductive CompRLoose : CPS.Result → Closed.Result → Prop where
  | CompAns : ∀ v w,
      CompLoose v w →
      CompRLoose (.Ans v) (.Ans w)
  | CompEx : ∀ v w,
      CompLoose v w →
      CompRLoose (.Ex v) (.Ex w)

theorem compLoose_toClosedVal :
    ∀ v : CPS.Val, CompLoose v (toClosedVal v) := by
  intro v
  induction v with
  | VCont l =>
      simpa [toClosedVal] using (CompLoose.CompCont l (Closed.Val.VCont l))
  | VUnit =>
      simpa [toClosedVal] using CompLoose.CompUnit
  | VPair v1 v2 ih1 ih2 =>
      simpa [toClosedVal] using CompLoose.CompPair v1 v2 (toClosedVal v1) (toClosedVal v2) ih1 ih2
  | VInl v ih =>
      simpa [toClosedVal] using CompLoose.CompInl v (toClosedVal v) ih
  | VInr v ih =>
      simpa [toClosedVal] using CompLoose.CompInr v (toClosedVal v) ih
  | VRef l =>
      simpa [toClosedVal] using (CompLoose.CompRef l (Closed.Val.VRef l))
  | VBase b =>
      simpa [toClosedVal] using (CompLoose.CompBase b)

theorem compRLoose_toClosedResult :
    ∀ r : CPS.Result, CompRLoose r (toClosedResult r) := by
  intro r
  cases r with
  | Ans v =>
      exact CompRLoose.CompAns v (toClosedVal v) (compLoose_toClosedVal v)
  | Ex v =>
      exact CompRLoose.CompEx v (toClosedVal v) (compLoose_toClosedVal v)

/--
List-based heap compatibility for the closure-conversion simulation layer.
This is the heap analogue of `CompLoose`.
-/
inductive HeapCompLoose : CPS.Heap → Closed.Heap → Prop where
  | nil :
      HeapCompLoose [] []
  | cons : ∀ v w h1 h2,
      CompLoose v w →
      HeapCompLoose h1 h2 →
      HeapCompLoose (v :: h1) (w :: h2)

theorem heapCompLoose_length :
    ∀ {h1 : CPS.Heap} {h2 : Closed.Heap},
      HeapCompLoose h1 h2 →
      h1.length = h2.length := by
  intro h1 h2 hRel
  induction hRel with
  | nil =>
      rfl
  | cons _ _ _ _ _ _ ih =>
      simp [ih]

theorem heapCompLoose_lookup :
    ∀ {h1 : CPS.Heap} {h2 : Closed.Heap} {n : Nat} {v : CPS.Val},
      HeapCompLoose h1 h2 →
      CPS.lookup? h1 n = some v →
      ∃ w, Closed.lookup? h2 n = some w ∧ CompLoose v w := by
  intro h1 h2 n v hRel
  induction hRel generalizing n with
  | nil =>
      intro hLookup
      simp [CPS.lookup?] at hLookup
  | cons vHead wHead h1 h2 hCompHead hRel ih =>
      intro hLookup
      have hLen : h1.length = h2.length := heapCompLoose_length hRel
      by_cases hTop : n = h1.length
      · rw [show CPS.lookup? (vHead :: h1) n = some vHead by simp [CPS.lookup?, hTop]] at hLookup
        cases hLookup
        have hTop2 : n = h2.length := by simpa [hLen] using hTop
        exact ⟨wHead, by simp [Closed.lookup?, hTop2], hCompHead⟩
      · have hLookup' : CPS.lookup? h1 n = some v := by
          simpa [CPS.lookup?, hTop] using hLookup
        rcases ih hLookup' with ⟨w, hLookupClosed, hComp⟩
        have hTop2 : n ≠ h2.length := by simpa [hLen] using hTop
        exact ⟨w, by simpa [Closed.lookup?, hTop2] using hLookupClosed, hComp⟩

theorem heapCompLoose_updateAt :
    ∀ {h1 : CPS.Heap} {h2 : Closed.Heap} {n : Nat} {v : CPS.Val} {w : Closed.Val},
      HeapCompLoose h1 h2 →
      CompLoose v w →
      HeapCompLoose (CPS.updateAt h1 n v) (Closed.updateAt h2 n w) := by
  intro h1 h2 n v w hRel hComp
  induction hRel generalizing n with
  | nil =>
      simp [CPS.updateAt, Closed.updateAt, HeapCompLoose.nil]
  | cons vHead wHead h1 h2 hCompHead hRel ih =>
      have hLen : h1.length = h2.length := heapCompLoose_length hRel
      by_cases hTop : n = h1.length
      · simpa [CPS.updateAt, Closed.updateAt, hTop, hLen] using
          (HeapCompLoose.cons v w h1 h2 hComp hRel)
      · have hTop2 : n ≠ h2.length := by simpa [hLen] using hTop
        simpa [CPS.updateAt, Closed.updateAt, hTop, hTop2] using
          (HeapCompLoose.cons vHead wHead (CPS.updateAt h1 n v) (Closed.updateAt h2 n w)
            hCompHead ih)

theorem heapCompLoose_toClosedHeap :
    ∀ h : CPS.Heap, HeapCompLoose h (toClosedHeap h) := by
  intro h
  induction h with
  | nil =>
      exact HeapCompLoose.nil
  | cons v h ih =>
      simpa [toClosedHeap] using
        (HeapCompLoose.cons v (toClosedVal v) h (toClosedHeap h) (compLoose_toClosedVal v) ih)

/--
Masked environment lookup relation, parameterized by a CPS→Closed value relation.
This is the list-based replacement for Coq's dependent `varOk`.
-/
def VarRel
    (R : CPS.Val → Closed.Val → Prop)
    (ue : CC.Full.Fvs) (eE : List Closed.Val)
    (v : CPS.Val) (n : Nat) : Prop :=
  match CC.Full.oneE? n ue eE with
  | some w => R v w
  | none => False

abbrev VarOkLoose (ue : CC.Full.Fvs) (eE : List Closed.Val) (v : CPS.Val) (n : Nat) : Prop :=
  VarRel CompLoose ue eE v n

/--
Lookup-conditional masked environment relation: unlike `VarRel`, this only
requires the relation to hold when the masked lookup actually succeeds.
-/
abbrev VarRelIfPresent
    (R : CPS.Val → Closed.Val → Prop)
    (ue : CC.Full.Fvs) (eE : List Closed.Val)
    (v : CPS.Val) (n : Nat) : Prop :=
  ∀ w, CC.Full.oneE? n ue eE = some w → R v w

theorem varRel_of_some
    {R : CPS.Val → Closed.Val → Prop}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {v : CPS.Val} {n : Nat} {w : Closed.Val} :
    CC.Full.oneE? n ue eE = some w →
    R v w →
    VarRel R ue eE v n := by
  intro hLookup hRel
  simpa [VarRel, hLookup] using hRel

theorem varRel_closure
    {R : CPS.Val → Closed.Val → Prop}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {v : CPS.Val} {n : Nat} {w : Closed.Val} :
    VarRel R ue eE v n →
    CC.Full.oneE? n ue eE = some w →
    R v w := by
  intro hRel hLookup
  simpa [VarRel, hLookup] using hRel

theorem varRel_contra_of_none
    {R : CPS.Val → Closed.Val → Prop}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {v : CPS.Val} {n : Nat} :
    VarRel R ue eE v n →
    CC.Full.oneE? n ue eE = none →
    False := by
  intro hRel hLookup
  simpa [VarRel, hLookup] using hRel

theorem varRel_mono
    {R S : CPS.Val → Closed.Val → Prop}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {v : CPS.Val} {n : Nat}
    (hRS : ∀ v w, R v w → S v w) :
    VarRel R ue eE v n →
    VarRel S ue eE v n := by
  intro hRel
  cases hLookup : CC.Full.oneE? n ue eE with
  | none =>
      exact False.elim (varRel_contra_of_none hRel hLookup)
  | some w =>
      exact varRel_of_some hLookup (hRS _ _ (varRel_closure hRel hLookup))

theorem varRel_oneFvs_unmerge1_of_merge
    {R : CPS.Val → Closed.Val → Prop}
    {v : CPS.Val} {x G : Nat} {ue2 : CC.Full.Fvs} {eE : List Closed.Val} :
    x < G →
    ue2.length = G →
    VarRel R (CC.Full.mergeFvs (CC.Full.oneFvs x G) ue2) eE v x →
    VarRel R (CC.Full.oneFvs x G)
      (CC.Full.unmerge1 (CC.Full.oneFvs x G) ue2 eE) v x := by
  intro hLt hLen hRel
  cases hLookup : CC.Full.oneE? x (CC.Full.mergeFvs (CC.Full.oneFvs x G) ue2) eE with
  | none =>
      exact False.elim (varRel_contra_of_none hRel hLookup)
  | some w =>
      have hLookup' :
          CC.Full.oneE? x (CC.Full.oneFvs x G)
            (CC.Full.unmerge1 (CC.Full.oneFvs x G) ue2 eE) = some w :=
        oneE?_oneFvs_unmerge1_of_merge (ue2 := ue2) (eE := eE) hLt hLen hLookup
      exact varRel_of_some hLookup' (varRel_closure hRel hLookup)

theorem varRel_oneFvs_unmerge2_of_merge
    {R : CPS.Val → Closed.Val → Prop}
    {v : CPS.Val} {x G : Nat} {ue1 : CC.Full.Fvs} {eE : List Closed.Val} :
    x < G →
    ue1.length = G →
    VarRel R (CC.Full.mergeFvs ue1 (CC.Full.oneFvs x G)) eE v x →
    VarRel R (CC.Full.oneFvs x G)
      (CC.Full.unmerge2 ue1 (CC.Full.oneFvs x G) eE) v x := by
  intro hLt hLen hRel
  cases hLookup : CC.Full.oneE? x (CC.Full.mergeFvs ue1 (CC.Full.oneFvs x G)) eE with
  | none =>
      exact False.elim (varRel_contra_of_none hRel hLookup)
  | some w =>
      have hLookup' :
          CC.Full.oneE? x (CC.Full.oneFvs x G)
            (CC.Full.unmerge2 ue1 (CC.Full.oneFvs x G) eE) = some w :=
        oneE?_oneFvs_unmerge2_of_merge (ue1 := ue1) (eE := eE) hLt hLen hLookup
      exact varRel_of_some hLookup' (varRel_closure hRel hLookup)

theorem varRel_ifPresent
    {R : CPS.Val → Closed.Val → Prop}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {v : CPS.Val} {n : Nat} :
    VarRel R ue eE v n →
    VarRelIfPresent R ue eE v n := by
  intro hRel w hLookup
  exact varRel_closure hRel hLookup

theorem varRelIfPresent_mono
    {R S : CPS.Val → Closed.Val → Prop}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {v : CPS.Val} {n : Nat}
    (hRS : ∀ v w, R v w → S v w) :
    VarRelIfPresent R ue eE v n →
    VarRelIfPresent S ue eE v n := by
  intro hRel w hLookup
  exact hRS _ _ (hRel w hLookup)

theorem varRelIfPresent_unmerge1_of_merge
    {R : CPS.Val → Closed.Val → Prop}
    {ue1 ue2 : CC.Full.Fvs} {eE : List Closed.Val}
    {v : CPS.Val} {n : Nat} :
    ue1.length = ue2.length →
    VarRelIfPresent R (CC.Full.mergeFvs ue1 ue2) eE v n →
    VarRelIfPresent R ue1 (CC.Full.unmerge1 ue1 ue2 eE) v n := by
  intro hLen hRel w hLookup
  exact hRel w (oneE?_merge_of_unmerge1 (ue1 := ue1) (ue2 := ue2) (eE := eE) (x := n) (v := w) hLen hLookup)

theorem varRelIfPresent_unmerge2_of_merge
    {R : CPS.Val → Closed.Val → Prop}
    {ue1 ue2 : CC.Full.Fvs} {eE : List Closed.Val}
    {v : CPS.Val} {n : Nat} :
    ue1.length = ue2.length →
    VarRelIfPresent R (CC.Full.mergeFvs ue1 ue2) eE v n →
    VarRelIfPresent R ue2 (CC.Full.unmerge2 ue1 ue2 eE) v n := by
  intro hLen hRel w hLookup
  exact hRel w (oneE?_merge_of_unmerge2 (ue1 := ue1) (ue2 := ue2) (eE := eE) (x := n) (v := w) hLen hLookup)

theorem oneE?_pushEnv_head
    {α : Type} (ue : CC.Full.Fvs) (x : α) (b : Bool) (eE : List α) :
    CC.Full.oneE? ue.length (b :: ue) (CC.Full.pushEnv x b eE) =
      if b then some x else none := by
  cases b <;> simp [CC.Full.oneE?, CC.Full.pushEnv]

theorem oneE?_pushEnv_tail
    {α : Type} {ue : CC.Full.Fvs} {x : α} {b : Bool} {eE : List α} {n : Nat}
    (hNe : n ≠ ue.length) :
    CC.Full.oneE? n (b :: ue) (CC.Full.pushEnv x b eE) =
      CC.Full.oneE? n ue eE := by
  cases b <;> simp [CC.Full.oneE?, CC.Full.pushEnv, hNe]

@[simp] theorem pushEnv_length
    {α : Type} (x : α) (b : Bool) (eE : List α) :
    (CC.Full.pushEnv x b eE).length = eE.length + (if b then 1 else 0) := by
  cases b <;> simp [CC.Full.pushEnv]

theorem fvs_eq_headFlag_cons_drop
    {ue : CC.Full.Fvs}
    (hLen : 0 < ue.length) :
    ue = CC.Full.headFlag ue :: ue.drop 1 := by
  cases ue with
  | nil =>
      cases hLen
  | cons b ue =>
      simp [CC.Full.headFlag]

theorem fvs_drop1_eq_headFlag_cons_drop2
    {ue : CC.Full.Fvs}
    (hLen : 1 < ue.length) :
    ue.drop 1 = CC.Full.headFlag (ue.drop 1) :: ue.drop 2 := by
  cases ue with
  | nil =>
      cases hLen
  | cons b ue =>
      have hTail : 0 < ue.length := by
        simpa using hLen
      simpa using (fvs_eq_headFlag_cons_drop (ue := ue) hTail)

theorem varRelIfPresent_pushMember
    {R : CPS.Val → Closed.Val → Prop}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {Γ : List (CPS.Val × Nat)}
    {x1 : CPS.Val} {x2 : Closed.Val}
    {v : CPS.Val} {n : Nat} {b : Bool}
    (hNew : R x1 x2)
    (hOld : ∀ v n, (v, n) ∈ Γ → VarRelIfPresent R ue eE v n)
    (hBound : ∀ v n, (v, n) ∈ Γ → n < ue.length)
    (hIn : (v, n) ∈ (x1, ue.length) :: Γ) :
    VarRelIfPresent R (b :: ue) (CC.Full.pushEnv x2 b eE) v n := by
  intro w hLookup
  simp at hIn
  rcases hIn with hEq | hIn
  · rcases hEq with ⟨rfl, rfl⟩
    rw [oneE?_pushEnv_head ue x2 b eE] at hLookup
    cases b <;> simp at hLookup
    cases hLookup
    exact hNew
  · have hLt : n < ue.length := hBound _ _ hIn
    have hNe : n ≠ ue.length := Nat.ne_of_lt hLt
    have hLookup' : CC.Full.oneE? n ue eE = some w := by
      simpa [oneE?_pushEnv_tail (ue := ue) (x := x2) (b := b) (eE := eE) (n := n) hNe] using hLookup
    exact hOld _ _ hIn _ hLookup'

/--
The body expression for a continuation-related source closure under a `Γ`-sized
context. This mirrors the `f2 (S G) G` shape from the Coq proof.
-/
def ccContBody (G : Nat) (f : Nat → Nat → CPS.Exp Nat) : CPS.Exp Nat :=
  f (G + 1) G

/--
The captured-environment mask for a closure translated from a CPS `Abs` body.
-/
def ccContMask (G : Nat) (f : Nat → Nat → CPS.Exp Nat) : CC.Full.Fvs :=
  (CC.Full.usedE (G + 2) (ccContBody G f)).drop 2

/--
Fuel-parametric `ccExp'` witness for translated continuation bodies.
-/
noncomputable def ccContErAt
    (fuel G : Nat) (f : Nat → Nat → CPS.Exp Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfE (G + 2) (ccContBody G f)) : Ecl' :=
  ccExp' fuel (G + 2) (ccContBody G f) s hWf

/--
Canonical enough-fuel `ccExp'` witness used by the closure-sensitive simulation
relation for translated continuations.
-/
noncomputable def ccContEr
    (G : Nat) (f : Nat → Nat → CPS.Exp Nat)
    (s : Closed.Closures)
    (hWf : CC.Full.wfE (G + 2) (ccContBody G f)) : Ecl' :=
  ccContErAt (enoughExpFuelWitness (G + 2) (ccContBody G f)) G f s hWf

/--
The runtime Closed closure inserted for a CPS `Abs`, factored out for the
closure-sensitive simulation relation.
-/
def ccContClosure
    (G : Nat) (f : Nat → Nat → CPS.Exp Nat) (er : Ecl') : Closed.Closure :=
  fun F p =>
    Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
      Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
        Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' =>
          CC.Full.supplyEnv (ccContMask G f) veE (fun eEnv =>
            let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f)
            let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
            let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
            er.payloadE' eWithF))))

/--
The runtime Closed value corresponding to a CPS continuation closure plus its
captured environment.
-/
def ccContVal
    (G : Nat) (f : Nat → Nat → CPS.Exp Nat) (er : Ecl') (eE : List Closed.Val) :
    Closed.Val :=
  Closed.Val.VPair
    (envTuple (ccContMask G f) eE)
    (Closed.Val.VCont er.sE.length)

/-
Closure-sensitive CPS→Closed value relation (Coq `cr`-aligned) used inside the
eventual `ccExp'_correct` proof. Unlike `CompLoose`, continuation values are
tracked as concrete closure pairs produced by `ccExp'`.
`CrEnv` is the positivity-safe recursive environment relation needed for
captured continuation environments.
-/
mutual
  inductive Cr (s1 : CPS.Closures) : Closed.Closures → CPS.Val → Closed.Val → Prop where
    | cont :
        ∀ {l1 G fuel : Nat}
          {Γ : List (CPS.Val × Nat)}
          {f1 : CPS.Closure} {f2 : Nat → Nat → CPS.Exp Nat}
          {sBase : Closed.Closures}
          {hWf : CC.Full.wfE (G + 2) (ccContBody G f2)}
          {eE : List Closed.Val},
          CPS.lookupClosure? s1 l1 = some f1 →
          EnoughExpFuel (G + 2) fuel (ccContBody G f2) →
          (∀ F1 F2 x1 x2,
            CPS.ExpEquiv ((F1, F2) :: (x1, x2) :: Γ) (f1 F1 x1) (f2 F2 x2)) →
          CrEnv s1 s2 (ccContMask G f2) eE Γ →
          eE.length = CC.Full.envProd (ccContMask G f2) →
          (∀ v n, (v, n) ∈ Γ → n < G) →
          Extends
            (ccContClosure G f2 (ccContErAt fuel G f2 sBase hWf) ::
              (ccContErAt fuel G f2 sBase hWf).sE)
            s2 →
          Cr s1 s2 (.VCont l1) (ccContVal G f2 (ccContErAt fuel G f2 sBase hWf) eE)
    | unit :
        Cr s1 s2 .VUnit .VUnit
    | pair :
        ∀ v1 v2 w1 w2,
        Cr s1 s2 v1 w1 →
        Cr s1 s2 v2 w2 →
        Cr s1 s2 (.VPair v1 v2) (.VPair w1 w2)
    | inl :
        ∀ v w,
        Cr s1 s2 v w →
        Cr s1 s2 (.VInl v) (.VInl w)
    | inr :
        ∀ v w,
        Cr s1 s2 v w →
        Cr s1 s2 (.VInr v) (.VInr w)
    | ref :
        ∀ l,
        Cr s1 s2 (.VRef l) (.VRef l)
    | base :
        ∀ b,
        Cr s1 s2 (.VBase b) (.VBase b)

  inductive CrEnv
      (s1 : CPS.Closures) :
      Closed.Closures →
      CC.Full.Fvs → List Closed.Val → List (CPS.Val × Nat) → Prop where
    | nil :
        CrEnv s1 s2 ue eE []
    | cons :
        ∀ {v : CPS.Val} {n : Nat} {Γ : List (CPS.Val × Nat)},
        (∀ w, CC.Full.oneE? n ue eE = some w → Cr s1 s2 v w) →
        CrEnv s1 s2 ue eE Γ →
        CrEnv s1 s2 ue eE ((v, n) :: Γ)
end

inductive CrR (s1 : CPS.Closures) (s2 : Closed.Closures) : CPS.Result → Closed.Result → Prop where
  | ans :
      ∀ v w,
      Cr s1 s2 v w →
      CrR s1 s2 (.Ans v) (.Ans w)
  | ex :
      ∀ v w,
      Cr s1 s2 v w →
      CrR s1 s2 (.Ex v) (.Ex w)

abbrev VarOkCr
    (s1 : CPS.Closures) (s2 : Closed.Closures)
    (ue : CC.Full.Fvs) (eE : List Closed.Val) (v : CPS.Val) (n : Nat) : Prop :=
  VarRel (Cr s1 s2) ue eE v n

abbrev VarOkCrIfPresent
    (s1 : CPS.Closures) (s2 : Closed.Closures)
    (ue : CC.Full.Fvs) (eE : List Closed.Val) (v : CPS.Val) (n : Nat) : Prop :=
  VarRelIfPresent (Cr s1 s2) ue eE v n

theorem crEnv_mem
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {Γ : List (CPS.Val × Nat)} {v : CPS.Val} {n : Nat} :
    (hEnv : CrEnv s1 s2 ue eE Γ) →
    (hIn : (v, n) ∈ Γ) →
    VarOkCrIfPresent s1 s2 ue eE v n
  | .nil, hIn => by
      cases hIn
  | @CrEnv.cons _ _ _ _ v' n' Γ' hRel hTail, hIn => by
      simp at hIn
      rcases hIn with hEq | hIn
      · rcases hEq with ⟨rfl, rfl⟩
        exact hRel
      · exact crEnv_mem hTail hIn

theorem crEnv_mem_ifPresent
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {Γ : List (CPS.Val × Nat)} {v : CPS.Val} {n : Nat} :
    (hEnv : CrEnv s1 s2 ue eE Γ) →
    (hIn : (v, n) ∈ Γ) →
    VarOkCrIfPresent s1 s2 ue eE v n :=
  crEnv_mem

theorem compLoose_of_cr
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {v : CPS.Val} {w : Closed.Val} :
    (hCr : Cr s1 s2 v w) →
    CompLoose v w
  | .cont .. => by
      exact CompLoose.CompCont _ _
  | .unit => by
      exact CompLoose.CompUnit
  | .pair _ _ _ _ h1 h2 => by
      exact CompLoose.CompPair _ _ _ _ (compLoose_of_cr h1) (compLoose_of_cr h2)
  | .inl _ _ h => by
      exact CompLoose.CompInl _ _ (compLoose_of_cr h)
  | .inr _ _ h => by
      exact CompLoose.CompInr _ _ (compLoose_of_cr h)
  | .ref l => by
      exact CompLoose.CompRef l _
  | .base b => by
      exact CompLoose.CompBase b

theorem compRLoose_of_crR
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {r1 : CPS.Result} {r2 : Closed.Result} :
    CrR s1 s2 r1 r2 →
    CompRLoose r1 r2 := by
  intro hCr
  cases hCr with
  | ans _ _ h =>
      exact CompRLoose.CompAns _ _ (compLoose_of_cr h)
  | ex _ _ h =>
      exact CompRLoose.CompEx _ _ (compLoose_of_cr h)

mutual
  theorem cr_extends
      {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
      {v : CPS.Val} {w : Closed.Val} :
      (hCr : Cr s1 s2 v w) →
      Extends s2 s2' →
      Cr s1 s2' v w := by
    intro hCr hExt
    match hCr with
    | .cont hLookup hEnough hEq hEnv hLen hBound hStore =>
        exact .cont hLookup hEnough hEq (crEnv_extends hEnv hExt) hLen hBound
          (extends_trans hStore hExt)
    | .unit =>
        exact .unit
    | .pair _ _ _ _ h1 h2 =>
        exact Cr.pair _ _ _ _ (cr_extends h1 hExt) (cr_extends h2 hExt)
    | .inl _ _ h =>
        exact Cr.inl _ _ (cr_extends h hExt)
    | .inr _ _ h =>
        exact Cr.inr _ _ (cr_extends h hExt)
    | .ref l =>
        exact .ref l
    | .base b =>
        exact .base b

  theorem crEnv_extends
      {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
      {ue : CC.Full.Fvs} {eE : List Closed.Val} {Γ : List (CPS.Val × Nat)} :
      (hEnv : CrEnv s1 s2 ue eE Γ) →
      Extends s2 s2' →
      CrEnv s1 s2' ue eE Γ := by
    intro hEnv hExt
    match hEnv with
    | .nil =>
        exact .nil
    | .cons hRel hTail =>
        exact .cons (fun _ hLookup => cr_extends (hRel _ hLookup) hExt) (crEnv_extends hTail hExt)
end

theorem crr_extends
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {r1 : CPS.Result} {r2 : Closed.Result} :
    CrR s1 s2 r1 r2 →
    Extends s2 s2' →
    CrR s1 s2' r1 r2 := by
  intro hCr hExt
  cases hCr with
  | ans _ _ h =>
      exact CrR.ans _ _ (cr_extends h hExt)
  | ex _ _ h =>
      exact CrR.ex _ _ (cr_extends h hExt)

mutual
  theorem cr_extend
      {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
      {v : CPS.Val} {w : Closed.Val} :
      (hCr : Cr s1 s2 v w) →
      CpsExtends s1 s1' →
      Extends s2 s2' →
      Cr s1' s2' v w := by
    intro hCr hExt1 hExt2
    match hCr with
    | .cont hLookup hEnough hEq hEnv hLen hBound hStore =>
        exact .cont (hExt1 _ _ hLookup) hEnough hEq
          (crEnv_extend hEnv hExt1 hExt2) hLen hBound
          (extends_trans hStore hExt2)
    | .unit =>
        exact .unit
    | .pair _ _ _ _ h1 h2 =>
        exact Cr.pair _ _ _ _ (cr_extend h1 hExt1 hExt2) (cr_extend h2 hExt1 hExt2)
    | .inl _ _ h =>
        exact Cr.inl _ _ (cr_extend h hExt1 hExt2)
    | .inr _ _ h =>
        exact Cr.inr _ _ (cr_extend h hExt1 hExt2)
    | .ref l =>
        exact .ref l
    | .base b =>
        exact .base b

  theorem crEnv_extend
      {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
      {ue : CC.Full.Fvs} {eE : List Closed.Val} {Γ : List (CPS.Val × Nat)} :
      (hEnv : CrEnv s1 s2 ue eE Γ) →
      CpsExtends s1 s1' →
      Extends s2 s2' →
      CrEnv s1' s2' ue eE Γ := by
    intro hEnv hExt1 hExt2
    match hEnv with
    | .nil =>
        exact .nil
    | .cons hRel hTail =>
        exact .cons
          (fun _ hLookup => cr_extend (hRel _ hLookup) hExt1 hExt2)
          (crEnv_extend hTail hExt1 hExt2)
end

theorem crr_extend
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {r1 : CPS.Result} {r2 : Closed.Result} :
    CrR s1 s2 r1 r2 →
    CpsExtends s1 s1' →
    Extends s2 s2' →
    CrR s1' s2' r1 r2 := by
  intro hCr hExt1 hExt2
  cases hCr with
  | ans _ _ h =>
      exact CrR.ans _ _ (cr_extend h hExt1 hExt2)
  | ex _ _ h =>
      exact CrR.ex _ _ (cr_extend h hExt1 hExt2)

/--
Closure-sensitive heap relation used by the eventual `ccPrimop'_correct` /
`ccExp'_correct` port. This is the list-based analogue of Coq's
`sall (cr s1 s2)`.
-/
inductive HeapCr (s1 : CPS.Closures) (s2 : Closed.Closures) :
    CPS.Heap → Closed.Heap → Prop where
  | nil :
      HeapCr s1 s2 [] []
  | cons : ∀ v w h1 h2,
      Cr s1 s2 v w →
      HeapCr s1 s2 h1 h2 →
      HeapCr s1 s2 (v :: h1) (w :: h2)

theorem heapCr_length :
    ∀ {s1 : CPS.Closures} {s2 : Closed.Closures}
      {h1 : CPS.Heap} {h2 : Closed.Heap},
      HeapCr s1 s2 h1 h2 →
      h1.length = h2.length := by
  intro s1 s2 h1 h2 hRel
  induction hRel with
  | nil =>
      rfl
  | cons _ _ _ _ _ _ ih =>
      simp [ih]

theorem heapCr_lookup :
    ∀ {s1 : CPS.Closures} {s2 : Closed.Closures}
      {h1 : CPS.Heap} {h2 : Closed.Heap} {n : Nat} {v : CPS.Val},
      HeapCr s1 s2 h1 h2 →
      CPS.lookup? h1 n = some v →
      ∃ w, Closed.lookup? h2 n = some w ∧ Cr s1 s2 v w := by
  intro s1 s2 h1 h2 n v hRel
  induction hRel generalizing n with
  | nil =>
      intro hLookup
      simp [CPS.lookup?] at hLookup
  | cons vHead wHead h1 h2 hCrHead hRel ih =>
      intro hLookup
      have hLen : h1.length = h2.length := heapCr_length hRel
      by_cases hTop : n = h1.length
      · rw [show CPS.lookup? (vHead :: h1) n = some vHead by simp [CPS.lookup?, hTop]] at hLookup
        cases hLookup
        have hTop2 : n = h2.length := by simpa [hLen] using hTop
        exact ⟨wHead, by simp [Closed.lookup?, hTop2], hCrHead⟩
      · have hLookup' : CPS.lookup? h1 n = some v := by
          simpa [CPS.lookup?, hTop] using hLookup
        rcases ih hLookup' with ⟨w, hLookupClosed, hCr⟩
        have hTop2 : n ≠ h2.length := by simpa [hLen] using hTop
        exact ⟨w, by simpa [Closed.lookup?, hTop2] using hLookupClosed, hCr⟩

theorem heapCr_extends
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap} :
    HeapCr s1 s2 h1 h2 →
    Extends s2 s2' →
    HeapCr s1 s2' h1 h2 := by
  intro hRel hExt
  induction hRel with
  | nil =>
      exact .nil
  | cons v w h1 h2 hCr hRel ih =>
      exact HeapCr.cons v w h1 h2 (cr_extends hCr hExt) ih

theorem heapCr_extend
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap} :
    HeapCr s1 s2 h1 h2 →
    CpsExtends s1 s1' →
    Extends s2 s2' →
    HeapCr s1' s2' h1 h2 := by
  intro hRel hExt1 hExt2
  induction hRel with
  | nil =>
      exact .nil
  | cons v w h1 h2 hCr hRel ih =>
      exact HeapCr.cons v w h1 h2 (cr_extend hCr hExt1 hExt2) ih

theorem heapCr_updateAt :
    ∀ {s1 : CPS.Closures} {s2 : Closed.Closures}
      {h1 : CPS.Heap} {h2 : Closed.Heap}
      {n : Nat} {v : CPS.Val} {w : Closed.Val},
      HeapCr s1 s2 h1 h2 →
      Cr s1 s2 v w →
      HeapCr s1 s2 (CPS.updateAt h1 n v) (Closed.updateAt h2 n w) := by
  intro s1 s2 h1 h2 n v w hRel hCr
  induction hRel generalizing n with
  | nil =>
      simp [CPS.updateAt, Closed.updateAt, HeapCr.nil]
  | cons vHead wHead h1 h2 hCrHead hRel ih =>
      have hLen : h1.length = h2.length := heapCr_length hRel
      by_cases hTop : n = h1.length
      · simpa [CPS.updateAt, Closed.updateAt, hTop, hLen] using
          (HeapCr.cons v w h1 h2 hCr hRel)
      · have hTop2 : n ≠ h2.length := by simpa [hLen] using hTop
        simpa [CPS.updateAt, Closed.updateAt, hTop, hTop2] using
          (HeapCr.cons vHead wHead (CPS.updateAt h1 n v) (Closed.updateAt h2 n w)
            hCrHead ih)

theorem cr_ref_of_heapCr
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap} :
    HeapCr s1 s2 h1 h2 →
    Cr s1 s2 (.VRef h1.length) (.VRef h2.length) := by
  intro hHeap
  have hLen : h1.length = h2.length := heapCr_length hHeap
  simpa [hLen] using (Cr.ref (s1 := s1) (s2 := s2) h1.length)

theorem varOkCr_lookup
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {v : CPS.Val} {n : Nat} :
    VarOkCr s1 s2 ue eE v n →
    ∃ w, CC.Full.oneE? n ue eE = some w ∧ Cr s1 s2 v w := by
  intro hRel
  cases hLookup : CC.Full.oneE? n ue eE with
  | none =>
      exact False.elim (by simpa [VarOkCr, VarRel, hLookup] using hRel)
  | some w =>
      exact ⟨w, by simp, by simpa [VarOkCr, VarRel, hLookup] using hRel⟩

theorem crEnv_of_forall
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    (Γ : List (CPS.Val × Nat)) :
    (∀ v n, (v, n) ∈ Γ → VarOkCrIfPresent s1 s2 ue eE v n) →
    CrEnv s1 s2 ue eE Γ := by
  intro hVar
  induction Γ with
  | nil =>
      exact .nil
  | cons p Γ ih =>
      rcases p with ⟨v, n⟩
      refine CrEnv.cons (hVar v n (by simp)) ?_
      apply ih
      intro v' n' hIn
      exact hVar v' n' (by simp [hIn])

theorem cr_cont_inv
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {l1 : Nat} {w : Closed.Val} :
    Cr s1 s2 (.VCont l1) w →
    ∃ G fuel Γ f1 f2 sBase hWf eE,
      w = ccContVal G f2 (ccContErAt fuel G f2 sBase hWf) eE ∧
      CPS.lookupClosure? s1 l1 = some f1 ∧
      EnoughExpFuel (G + 2) fuel (ccContBody G f2) ∧
      (∀ F1 F2 x1 x2,
        CPS.ExpEquiv ((F1, F2) :: (x1, x2) :: Γ) (f1 F1 x1) (f2 F2 x2)) ∧
      CrEnv s1 s2 (ccContMask G f2) eE Γ ∧
      eE.length = CC.Full.envProd (ccContMask G f2) ∧
      (∀ v n, (v, n) ∈ Γ → n < G) ∧
      Extends
        (ccContClosure G f2 (ccContErAt fuel G f2 sBase hWf) ::
          (ccContErAt fuel G f2 sBase hWf).sE)
        s2 := by
  intro hCr
  cases hCr with
  | cont hLookup hEnough hEq hEnv hLen hBound hStore =>
      exact ⟨_, _, _, _, _, _, _, _, rfl, hLookup, hEnough, hEq, hEnv, hLen, hBound, hStore⟩

theorem cr_pair_inv
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {v1 v2 : CPS.Val} {w : Closed.Val} :
    Cr s1 s2 (.VPair v1 v2) w →
    ∃ w1 w2, w = .VPair w1 w2 ∧ Cr s1 s2 v1 w1 ∧ Cr s1 s2 v2 w2 := by
  intro hCr
  cases hCr with
  | pair _ _ w1 w2 h1 h2 =>
      exact ⟨w1, w2, rfl, h1, h2⟩

theorem cr_inl_inv
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {v : CPS.Val} {w : Closed.Val} :
    Cr s1 s2 (.VInl v) w →
    ∃ w', w = .VInl w' ∧ Cr s1 s2 v w' := by
  intro hCr
  cases hCr with
  | inl _ w' h =>
      exact ⟨w', rfl, h⟩

theorem cr_inr_inv
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {v : CPS.Val} {w : Closed.Val} :
    Cr s1 s2 (.VInr v) w →
    ∃ w', w = .VInr w' ∧ Cr s1 s2 v w' := by
  intro hCr
  cases hCr with
  | inr _ w' h =>
      exact ⟨w', rfl, h⟩

theorem cr_ref_inv
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {l : Nat} {w : Closed.Val} :
    Cr s1 s2 (.VRef l) w →
    w = .VRef l := by
  intro hCr
  cases hCr with
  | ref _ =>
      rfl

theorem cr_base_inv
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {b : LeanCompiler.Untyped.Base.Base} {w : Closed.Val} :
    Cr s1 s2 (.VBase b) w →
    w = .VBase b := by
  intro hCr
  cases hCr with
  | base _ =>
      rfl

abbrev PrimopExactPost
    (s1 : CPS.Closures) (h1 : CPS.Heap) (v1 : CPS.Val)
    (pr : Pcl') (h2 : Closed.Heap) (eE : List Closed.Val) : Prop :=
  ∃ h2' xv,
    (∀ {k : Closed.Val → Closed.ExpV} {r : Closed.Result},
      Closed.Eval pr.sP h2' (k xv) r →
      Closed.Eval pr.sP h2 (pr.payloadP' eE k) r) ∧
    Cr s1 pr.sP v1 xv ∧
    HeapCr s1 pr.sP h1 h2'

abbrev PrimopPost
    (s1 : CPS.Closures) (s2 : Closed.Closures)
    (h1 : CPS.Heap) (v1 : CPS.Val)
    (pr : Pcl') (h2 : Closed.Heap) (eE : List Closed.Val) : Prop :=
  ∃ h2' xv,
    (∀ {k : Closed.Val → Closed.ExpV} {r : Closed.Result},
      Closed.Eval s2 h2' (k xv) r →
      Closed.Eval s2 h2 (pr.payloadP' eE k) r) ∧
    Cr s1 s2 v1 xv ∧
    HeapCr s1 s2 h1 h2'

theorem varOkCr_cont_inv
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {ue : CC.Full.Fvs} {eE : List Closed.Val}
    {l1 n : Nat} :
    VarOkCr s1 s2 ue eE (.VCont l1) n →
    ∃ G fuel Γ f1 f2 sBase hWf eE',
      CC.Full.oneE? n ue eE = some (ccContVal G f2 (ccContErAt fuel G f2 sBase hWf) eE') ∧
      CPS.lookupClosure? s1 l1 = some f1 ∧
      EnoughExpFuel (G + 2) fuel (ccContBody G f2) ∧
      (∀ F1 F2 x1 x2,
        CPS.ExpEquiv ((F1, F2) :: (x1, x2) :: Γ) (f1 F1 x1) (f2 F2 x2)) ∧
      CrEnv s1 s2 (ccContMask G f2) eE' Γ ∧
      eE'.length = CC.Full.envProd (ccContMask G f2) ∧
      (∀ v n, (v, n) ∈ Γ → n < G) ∧
      Extends
        (ccContClosure G f2 (ccContErAt fuel G f2 sBase hWf) ::
          (ccContErAt fuel G f2 sBase hWf).sE)
        s2 := by
  intro hRel
  rcases varOkCr_lookup hRel with ⟨w, hLookup, hCr⟩
  rcases cr_cont_inv hCr with
    ⟨G, fuel, Γ, f1, f2, sBase, hWf, eE', hEqVal, hFun, hEnough, hEq, hEnv, hLen, hBound, hStore⟩
  cases hEqVal
  exact ⟨G, fuel, Γ, f1, f2, sBase, hWf, eE', hLookup, hFun, hEnough, hEq, hEnv, hLen, hBound, hStore⟩

theorem ccBind_body_varOkIfPresent
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {p : CPS.Primop Nat} {e : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {xv : Closed.Val}
    (hCpsExt : CpsExtends s1 s1')
    (hExt : Extends s2 s2')
    (hCrX : Cr s1' s2' x1 xv)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p) ((CC.Full.usedE (G + 1) (e G)).drop 1))
            eE
            v
            n)
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G) :
    ∀ v n,
      (v, n) ∈ ((x1, G) :: Γ) →
      VarOkCrIfPresent s1' s2'
        (CC.Full.usedE (G + 1) (e G))
        (let ueBody := CC.Full.usedE (G + 1) (e G)
         let eRest := CC.Full.unmerge2 (CC.Full.usedP G p) (ueBody.drop 1) eE
         CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
        v
        n := by
  let ueBody := CC.Full.usedE (G + 1) (e G)
  let ueTail := ueBody.drop 1
  let eRest := CC.Full.unmerge2 (CC.Full.usedP G p) ueTail eE
  have hLenBody : ueBody.length = G + 1 := by
    simpa [ueBody] using (CC.Full.usedE_length (G + 1) (e G))
  have hLenTail : ueTail.length = G := by
    simpa [ueTail, hLenBody] using List.length_drop 1 ueBody
  have hLenMasks : (CC.Full.usedP G p).length = ueTail.length := by
    calc
      (CC.Full.usedP G p).length = G := CC.Full.usedP_length G p
      _ = ueTail.length := hLenTail.symm
  have hMask :
      ueBody = CC.Full.headFlag ueBody :: ueTail := by
    apply fvs_eq_headFlag_cons_drop
    simpa [hLenBody]
  have hTailVar :
      ∀ v n,
        (v, n) ∈ Γ →
        VarOkCrIfPresent s1' s2' ueTail eRest v n := by
    intro v n hIn
    have hMerged :
        VarOkCrIfPresent s1' s2' (CC.Full.mergeFvs (CC.Full.usedP G p) ueTail) eE v n :=
      varRelIfPresent_mono
        (R := Cr s1 s2)
        (S := Cr s1' s2')
        (fun _ _ hCr => cr_extend hCr hCpsExt hExt)
        (by simpa [ueBody, ueTail] using hVar v n hIn)
    exact varRelIfPresent_unmerge2_of_merge
      (ue1 := CC.Full.usedP G p)
      (ue2 := ueTail)
      (eE := eE)
      (v := v)
      (n := n)
      hLenMasks
      hMerged
  intro v n hIn
  have hIn' : (v, n) ∈ ((x1, ueTail.length) :: Γ) := by
    simpa [hLenTail] using hIn
  have hPush :
      VarOkCrIfPresent s1' s2'
        (CC.Full.headFlag ueBody :: ueTail)
        (CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
        v
        n :=
    varRelIfPresent_pushMember
      (R := Cr s1' s2')
      (ue := ueTail)
      (eE := eRest)
      (Γ := Γ)
      (x1 := x1)
      (x2 := xv)
      hCrX
      hTailVar
      (by
        intro v n hMem
        simpa [hLenTail] using hBound v n hMem)
      hIn'
  have hMask' :
      CC.Full.usedE (G + 1) (e G) =
        CC.Full.headFlag (CC.Full.usedE (G + 1) (e G)) ::
          (CC.Full.usedE (G + 1) (e G)).drop 1 := by
    simpa [ueBody, ueTail] using hMask
  dsimp [ueBody, ueTail, eRest] at hPush ⊢
  rw [hMask']
  exact hPush

theorem ccBind_body_bound
    {G : Nat} {Γ : List (CPS.Val × Nat)} {x1 : CPS.Val}
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G) :
    ∀ v n,
      (v, n) ∈ ((x1, G) :: Γ) →
      n < G + 1 := by
  intro v n hIn
  simp at hIn
  rcases hIn with hEq | hIn
  · rcases hEq with ⟨rfl, rfl⟩
    simpa using (Nat.lt_succ_self G)
  · exact Nat.lt_trans (hBound _ _ hIn) (Nat.lt_succ_self G)

theorem ccBind_body_env_length
    {G : Nat} {p : CPS.Primop Nat} {e : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {xv : Closed.Val}
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs (CC.Full.usedP G p) ((CC.Full.usedE (G + 1) (e G)).drop 1))) :
    (let ueBody := CC.Full.usedE (G + 1) (e G)
     let eRest := CC.Full.unmerge2 (CC.Full.usedP G p) (ueBody.drop 1) eE
     CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest).length =
      CC.Full.envProd (CC.Full.usedE (G + 1) (e G)) := by
  let ueBody := CC.Full.usedE (G + 1) (e G)
  let ueTail := ueBody.drop 1
  have hLenBody : ueBody.length = G + 1 := by
    simpa [ueBody] using (CC.Full.usedE_length (G + 1) (e G))
  have hLenTail : ueTail.length = G := by
    simpa [ueTail, hLenBody] using List.length_drop 1 ueBody
  have hLenMasks : (CC.Full.usedP G p).length = ueTail.length := by
    calc
      (CC.Full.usedP G p).length = G := CC.Full.usedP_length G p
      _ = ueTail.length := hLenTail.symm
  have hMask :
      ueBody = CC.Full.headFlag ueBody :: ueTail := by
    apply fvs_eq_headFlag_cons_drop
    simpa [hLenBody]
  have hRestLen :
      (CC.Full.unmerge2 (CC.Full.usedP G p) ueTail eE).length =
        CC.Full.envProd ueTail :=
    unmerge2_length_of_envProd_merge
      (ue1 := CC.Full.usedP G p)
      (ue2 := ueTail)
      (eE := eE)
      hLenMasks
      hLen
  change
    (CC.Full.pushEnv xv (CC.Full.headFlag ueBody)
      (CC.Full.unmerge2 (CC.Full.usedP G p) ueTail eE)).length =
      CC.Full.envProd ueBody
  rw [hMask]
  cases hHead : CC.Full.headFlag ueBody <;>
    simp [pushEnv_length, CC.Full.envProd, CC.Full.headFlag, hHead, hRestLen]

theorem ccBind_primop_varOkIfPresent
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {p : CPS.Primop Nat} {e : Nat → CPS.Exp Nat}
    {eE : List Closed.Val}
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p) ((CC.Full.usedE (G + 1) (e G)).drop 1))
            eE
            v
            n) :
    ∀ v n,
      (v, n) ∈ Γ →
      VarOkCrIfPresent s1 s2
        (CC.Full.usedP G p)
        (CC.Full.unmerge1 (CC.Full.usedP G p) ((CC.Full.usedE (G + 1) (e G)).drop 1) eE)
        v
        n := by
  let up := CC.Full.usedP G p
  let ueTail := (CC.Full.usedE (G + 1) (e G)).drop 1
  have hLenMasks : up.length = ueTail.length := by
    have hLenBody : (CC.Full.usedE (G + 1) (e G)).length = G + 1 := CC.Full.usedE_length (G + 1) (e G)
    have hLenTail : ueTail.length = G := by
      simpa [ueTail, hLenBody] using List.length_drop 1 (CC.Full.usedE (G + 1) (e G))
    calc
      up.length = G := CC.Full.usedP_length G p
      _ = ueTail.length := hLenTail.symm
  intro v n hIn
  exact varRelIfPresent_unmerge1_of_merge
    (ue1 := up)
    (ue2 := ueTail)
    (eE := eE)
    hLenMasks
    (hVar v n hIn)

theorem ccBind_primop_env_length
    {G : Nat} {p : CPS.Primop Nat} {e : Nat → CPS.Exp Nat}
    {eE : List Closed.Val}
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs (CC.Full.usedP G p) ((CC.Full.usedE (G + 1) (e G)).drop 1))) :
    (CC.Full.unmerge1 (CC.Full.usedP G p) ((CC.Full.usedE (G + 1) (e G)).drop 1) eE).length =
      CC.Full.envProd (CC.Full.usedP G p) := by
  let up := CC.Full.usedP G p
  let ueTail := (CC.Full.usedE (G + 1) (e G)).drop 1
  have hLenMasks : up.length = ueTail.length := by
    have hLenBody : (CC.Full.usedE (G + 1) (e G)).length = G + 1 := CC.Full.usedE_length (G + 1) (e G)
    have hLenTail : ueTail.length = G := by
      simpa [ueTail, hLenBody] using List.length_drop 1 (CC.Full.usedE (G + 1) (e G))
    calc
      up.length = G := CC.Full.usedP_length G p
      _ = ueTail.length := hLenTail.symm
  exact unmerge1_length_of_envProd_merge
    (ue1 := up)
    (ue2 := ueTail)
    (eE := eE)
    hLenMasks
    hLen

theorem ccExp'_bind_sim
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h2 h2' : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p2 : CPS.Primop Nat} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {xv : Closed.Val} {r1 : CPS.Result}
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hCpsExt : CpsExtends s1 s1')
    (hExt : Extends s2 s2')
    (hCrX : Cr s1' s2' x1 xv)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hPrim :
      ∀ {r2 : Closed.Result},
        Closed.Eval s2' h2'
          ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
          r2 →
        Closed.Eval s2' h2
          ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
          r2)
    (hBody :
      (∀ v n,
        (v, n) ∈ ((x1, G) :: Γ) →
          VarOkCrIfPresent s1' s2'
            (CC.Full.usedE (G + 1) (e2 G))
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
            v n) →
      (∀ v n,
        (v, n) ∈ ((x1, G) :: Γ) →
          n < G + 1) →
      ∃ r2,
        Closed.Eval s2' h2'
          ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
          r2 ∧
        CrR s1' s2' r1 r2) :
    ∃ r2,
      Closed.Eval s2' h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1' s2' r1 r2 := by
  have hVarBody :
      ∀ v n,
        (v, n) ∈ ((x1, G) :: Γ) →
          VarOkCrIfPresent s1' s2'
            (CC.Full.usedE (G + 1) (e2 G))
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
            v n :=
    ccBind_body_varOkIfPresent hCpsExt hExt hCrX hVar hBound
  have hBoundBody :
      ∀ v n,
        (v, n) ∈ ((x1, G) :: Γ) →
          n < G + 1 :=
    ccBind_body_bound hBound
  rcases hBody hVarBody hBoundBody with ⟨r2, hEvalBody, hCrR⟩
  refine ⟨r2, hPrim hEvalBody, hCrR⟩

theorem ccExp'_bind_case_sim
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 h2' : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e1 : CPS.Val → CPS.Exp CPS.Val} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {xv : Closed.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Bind p1 e1) (.Bind p2 e2))
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' x1)
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hExt : Extends s2 s2')
    (hCrX : Cr s1' s2' x1 xv)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hPrim :
      ∀ {r2 : Closed.Result},
        Closed.Eval s2' h2'
          ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
          r2 →
        Closed.Eval s2' h2
          ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
          r2)
    (hBody :
      CPS.ExpEquiv ((x1, G) :: Γ) (e1 x1) (e2 G) →
      (∀ v n,
        (v, n) ∈ ((x1, G) :: Γ) →
          VarOkCrIfPresent s1' s2'
            (CC.Full.usedE (G + 1) (e2 G))
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
            v n) →
      (∀ v n,
        (v, n) ∈ ((x1, G) :: Γ) →
          n < G + 1) →
      ∃ r2,
        Closed.Eval s2' h2'
          ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
          r2 ∧
        CrR s1' s2' r1 r2) :
    ∃ r2,
      Closed.Eval s2' h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1' s2' r1 r2 := by
  cases hEq with
  | EqBind _ _ _ _ _ _ hEqBody =>
      exact ccExp'_bind_sim
        (hWf := hWf)
        (hCpsExt := cpsEvalP_extends hEvalP)
        (hExt := hExt)
        (hCrX := hCrX)
        (hVar := hVar)
        (hBound := hBound)
        (hPrim := hPrim)
        (hBody := fun hVarBody hBoundBody =>
          hBody (hEqBody x1 G) hVarBody hBoundBody)

theorem ccExp'_bind_case_sim_exact
    {s1 s1' : CPS.Closures} {s2 : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 h2' : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e1 : CPS.Val → CPS.Exp CPS.Val} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {xv : Closed.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Bind p1 e1) (.Bind p2 e2))
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' x1)
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hCrX : Cr s1' (ccPrimop' fuel G p2 s2 hWf.1).sP x1 xv)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hPrim :
      ∀ {r2 : Closed.Result},
        Closed.Eval (ccPrimop' fuel G p2 s2 hWf.1).sP h2'
          ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
          r2 →
        Closed.Eval (ccPrimop' fuel G p2 s2 hWf.1).sP h2
          ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
          r2)
    (hBody :
      CPS.ExpEquiv ((x1, G) :: Γ) (e1 x1) (e2 G) →
      (∀ v n,
        (v, n) ∈ ((x1, G) :: Γ) →
          VarOkCrIfPresent s1' (ccPrimop' fuel G p2 s2 hWf.1).sP
            (CC.Full.usedE (G + 1) (e2 G))
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
            v n) →
      (∀ v n,
        (v, n) ∈ ((x1, G) :: Γ) →
          n < G + 1) →
      ∃ r2,
        Closed.Eval (ccPrimop' fuel G p2 s2 hWf.1).sP h2'
          ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
          r2 ∧
        CrR s1' (ccPrimop' fuel G p2 s2 hWf.1).sP r1 r2) :
    ∃ r2,
      Closed.Eval (ccPrimop' fuel G p2 s2 hWf.1).sP h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1' (ccPrimop' fuel G p2 s2 hWf.1).sP r1 r2 := by
  exact ccExp'_bind_case_sim
    (hEq := hEq)
    (hEvalP := hEvalP)
    (hWf := hWf)
    (s2' := (ccPrimop' fuel G p2 s2 hWf.1).sP)
    (hExt := ccPrimop'_monotone fuel G p2 s2 hWf.1)
    (hCrX := hCrX)
    (hVar := hVar)
    (hBound := hBound)
    (hPrim := hPrim)
    (hBody := hBody)

theorem ccPrimop'_abs_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat}
    {Γ : List (CPS.Val × Nat)}
    {f1 : CPS.Closure} {f2 : Nat → Nat → CPS.Exp Nat}
    {eE : List Closed.Val}
    (hWf : CC.Full.wfP G (.Abs f2))
    (hEnough : EnoughExpFuel (G + 2) fuel (ccContBody G f2))
    (hEq :
      ∀ F1 F2 x1 x2,
        CPS.ExpEquiv ((F1, F2) :: (x1, x2) :: Γ) (f1 F1 x1) (f2 F2 x2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2 (ccContMask G f2) eE v n)
    (hLen : eE.length = CC.Full.envProd (ccContMask G f2))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    let pr := ccPrimop' (fuel + 1) G (.Abs f2) s2 hWf
    let xv := ccContVal G f2 (ccExp' fuel (G + 2) (f2 (G + 1) G) s2 hWf) eE
    (∀ {k : Closed.Val → Closed.ExpV} {r : Closed.Result},
      Closed.Eval pr.sP h2 (k xv) r →
      Closed.Eval pr.sP h2 (pr.payloadP' eE k) r) ∧
    Cr (f1 :: s1) pr.sP (.VCont s1.length) xv ∧
    HeapCr (f1 :: s1) pr.sP h1 h2 := by
  let er := ccExp' fuel (G + 2) (f2 (G + 1) G) s2 hWf
  let pr := ccPrimop' (fuel + 1) G (.Abs f2) s2 hWf
  let xv := ccContVal G f2 er eE
  have hExt : Extends s2 pr.sP := ccPrimop'_monotone (fuel + 1) G (.Abs f2) s2 hWf
  have hCpsExt : CpsExtends s1 (f1 :: s1) := cpsExtends_cons s1 f1
  have hVar' :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent (f1 :: s1) pr.sP (ccContMask G f2) eE v n := by
    intro v n hIn
    exact varRelIfPresent_mono
      (R := Cr s1 s2)
      (S := Cr (f1 :: s1) pr.sP)
      (fun _ _ hCr => cr_extend hCr hCpsExt hExt)
      (hVar v n hIn)
  have hEnv : CrEnv (f1 :: s1) pr.sP (ccContMask G f2) eE Γ :=
    crEnv_of_forall Γ hVar'
  have hLookup :
      CPS.lookupClosure? (f1 :: s1) s1.length = some f1 := by
    simp [CPS.lookupClosure?]
  have hLift :
      ∀ {k : Closed.Val → Closed.ExpV} {r : Closed.Result},
        Closed.Eval pr.sP h2 (k xv) r →
        Closed.Eval pr.sP h2 (pr.payloadP' eE k) r := by
    intro k r hEval
    simpa [pr, er, xv, ccContVal, ccContMask, ccContClosure] using
      (ccPrimop'_abs_payload_correct fuel G f2 s2 hWf h2 eE k r hEval)
  have hCr :
      Cr (f1 :: s1) pr.sP (.VCont s1.length) xv :=
    .cont hLookup hEnough hEq hEnv hLen hBound (extends_refl pr.sP)
  have hHeap' : HeapCr (f1 :: s1) pr.sP h1 h2 :=
    heapCr_extend hHeap hCpsExt hExt
  exact ⟨hLift, hCr, hHeap'⟩

theorem ccPrimop'_abs_sim_exact_post
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat}
    {Γ : List (CPS.Val × Nat)}
    {f1 : CPS.Closure} {f2 : Nat → Nat → CPS.Exp Nat}
    {eE : List Closed.Val}
    (hWf : CC.Full.wfP G (.Abs f2))
    (hEnough : EnoughExpFuel (G + 2) fuel (ccContBody G f2))
    (hEq :
      ∀ F1 F2 x1 x2,
        CPS.ExpEquiv ((F1, F2) :: (x1, x2) :: Γ) (f1 F1 x1) (f2 F2 x2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2 (ccContMask G f2) eE v n)
    (hLen : eE.length = CC.Full.envProd (ccContMask G f2))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost (f1 :: s1) h1 (.VCont s1.length)
      (ccPrimop' (fuel + 1) G (.Abs f2) s2 hWf)
      h2
      eE := by
  let xv := ccContVal G f2 (ccExp' fuel (G + 2) (f2 (G + 1) G) s2 hWf) eE
  rcases ccPrimop'_abs_sim_exact
      (s1 := s1)
      (s2 := s2)
      (h1 := h1)
      (h2 := h2)
      (G := G)
      (fuel := fuel)
      (Γ := Γ)
      (f1 := f1)
      (f2 := f2)
      (eE := eE)
      hWf
      hEnough
      hEq
      hVar
      hLen
      hBound
      hHeap with
    ⟨hLift, hCr, hHeap'⟩
  refine ⟨h2, xv, ?_, ?_, ?_⟩
  · intro k r hEval
    exact hLift hEval
  · exact hCr
  · exact hHeap'

theorem ccPrimop'_unit_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {eE : List Closed.Val}
    (hWf : CC.Full.wfP G CPS.Primop.Unit)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1 h1 .VUnit
      (ccPrimop' (fuel + 1) G CPS.Primop.Unit s2 hWf)
      h2
      eE := by
  refine ⟨h2, .VUnit, ?_, ?_, ?_⟩
  · intro k r hEval
    exact ccPrimop'_unit_payload_correct fuel G s2 hWf h2 eE k r hEval
  · simpa [ccPrimop'] using (Cr.unit (s1 := s1) (s2 := s2))
  · simpa [ccPrimop'] using hHeap

theorem ccPrimop'_const_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {eE : List Closed.Val}
    {b : LeanCompiler.Untyped.Base.Base}
    (hWf : CC.Full.wfP G (CPS.Primop.Const b))
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1 h1 (.VBase b)
      (ccPrimop' (fuel + 1) G (CPS.Primop.Const b) s2 hWf)
      h2
      eE := by
  refine ⟨h2, .VBase b, ?_, ?_, ?_⟩
  · intro k r hEval
    exact ccPrimop'_const_payload_correct fuel G b s2 hWf h2 eE k r hEval
  · simpa [ccPrimop'] using (Cr.base (s1 := s1) (s2 := s2) b)
  · simpa [ccPrimop'] using hHeap

theorem ccPrimop'_pair_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {x1 y1 : CPS.Val} {x2 y2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.PrimopEquiv Γ (.Pair x1 y1) (.Pair x2 y2))
    (hWf : CC.Full.wfP G (CPS.Primop.Pair x2 y2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.oneFvs x2 G) (CC.Full.oneFvs y2 G))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd (CC.Full.mergeFvs (CC.Full.oneFvs x2 G) (CC.Full.oneFvs y2 G)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1 h1 (.VPair x1 y1)
      (ccPrimop' (fuel + 1) G (CPS.Primop.Pair x2 y2) s2 hWf)
      h2
      eE := by
  cases hEq with
  | EqPair _ _ _ _ _ hIn1 hIn2 =>
      have hLt1 : x2 < G := hBound _ _ hIn1
      have hLt2 : y2 < G := hBound _ _ hIn2
      rcases oneE?_merge_left_exists_of_env_length (x1 := x2) (x2 := y2) (G := G) (eE := eE)
          hLt1 hLen with ⟨w1, hLookup1⟩
      rcases oneE?_merge_right_exists_of_env_length (x1 := x2) (x2 := y2) (G := G) (eE := eE)
          hLt2 hLen with ⟨w2, hLookup2⟩
      have hCr1 : Cr s1 s2 x1 w1 := hVar _ _ hIn1 w1 hLookup1
      have hCr2 : Cr s1 s2 y1 w2 := hVar _ _ hIn2 w2 hLookup2
      refine ⟨h2, .VPair w1 w2, ?_, ?_, ?_⟩
      · intro k r hEval
        exact ccPrimop'_pair_payload_correct_of_merge
          fuel G x2 y2 s2 hWf h2 eE k r w1 w2
          hWf.1 hWf.2 hLookup1 hLookup2 hEval
      · simpa [ccPrimop'] using (Cr.pair x1 y1 w1 w2 hCr1 hCr2)
      · simpa [ccPrimop'] using hHeap

theorem ccPrimop'_fst_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {x1 y1 : CPS.Val} {x2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.PrimopEquiv Γ (.EFst (.VPair x1 y1)) (.EFst x2))
    (hWf : CC.Full.wfP G (CPS.Primop.EFst x2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2 (CC.Full.oneFvs x2 G) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.oneFvs x2 G))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1 h1 x1
      (ccPrimop' (fuel + 1) G (CPS.Primop.EFst x2) s2 hWf)
      h2
      eE := by
  cases hEq with
  | EqFst _ _ _ hIn =>
      have hLt : x2 < G := hBound _ _ hIn
      rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
        ⟨w, hLookup⟩
      have hCr : Cr s1 s2 (.VPair x1 y1) w := hVar _ _ hIn w hLookup
      rcases cr_pair_inv hCr with ⟨w1, w2, rfl, hCr1, _hCr2⟩
      refine ⟨h2, w1, ?_, ?_, ?_⟩
      · intro k r hEval
        exact ccPrimop'_fst_payload_correct fuel G x2 s2 hWf h2 eE k r w1 w2 hLookup hEval
      · simpa [ccPrimop'] using hCr1
      · simpa [ccPrimop'] using hHeap

theorem ccPrimop'_snd_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {x1 y1 : CPS.Val} {x2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.PrimopEquiv Γ (.ESnd (.VPair x1 y1)) (.ESnd x2))
    (hWf : CC.Full.wfP G (CPS.Primop.ESnd x2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2 (CC.Full.oneFvs x2 G) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.oneFvs x2 G))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1 h1 y1
      (ccPrimop' (fuel + 1) G (CPS.Primop.ESnd x2) s2 hWf)
      h2
      eE := by
  cases hEq with
  | EqSnd _ _ _ hIn =>
      have hLt : x2 < G := hBound _ _ hIn
      rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
        ⟨w, hLookup⟩
      have hCr : Cr s1 s2 (.VPair x1 y1) w := hVar _ _ hIn w hLookup
      rcases cr_pair_inv hCr with ⟨w1, w2, rfl, _hCr1, hCr2⟩
      refine ⟨h2, w2, ?_, ?_, ?_⟩
      · intro k r hEval
        exact ccPrimop'_snd_payload_correct fuel G x2 s2 hWf h2 eE k r w1 w2 hLookup hEval
      · simpa [ccPrimop'] using hCr2
      · simpa [ccPrimop'] using hHeap

theorem ccPrimop'_inl_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {x1 : CPS.Val} {x2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.PrimopEquiv Γ (.EInl x1) (.EInl x2))
    (hWf : CC.Full.wfP G (CPS.Primop.EInl x2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2 (CC.Full.oneFvs x2 G) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.oneFvs x2 G))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1 h1 (.VInl x1)
      (ccPrimop' (fuel + 1) G (CPS.Primop.EInl x2) s2 hWf)
      h2
      eE := by
  cases hEq with
  | EqInl _ _ _ hIn =>
      have hLt : x2 < G := hBound _ _ hIn
      rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
        ⟨w, hLookup⟩
      have hCr : Cr s1 s2 x1 w := hVar _ _ hIn w hLookup
      refine ⟨h2, .VInl w, ?_, ?_, ?_⟩
      · intro k r hEval
        exact ccPrimop'_inl_payload_correct fuel G x2 s2 hWf h2 eE k r w hLookup hEval
      · simpa [ccPrimop'] using (Cr.inl x1 w hCr)
      · simpa [ccPrimop'] using hHeap

theorem ccPrimop'_inr_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {x1 : CPS.Val} {x2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.PrimopEquiv Γ (.EInr x1) (.EInr x2))
    (hWf : CC.Full.wfP G (CPS.Primop.EInr x2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2 (CC.Full.oneFvs x2 G) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.oneFvs x2 G))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1 h1 (.VInr x1)
      (ccPrimop' (fuel + 1) G (CPS.Primop.EInr x2) s2 hWf)
      h2
      eE := by
  cases hEq with
  | EqInr _ _ _ hIn =>
      have hLt : x2 < G := hBound _ _ hIn
      rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
        ⟨w, hLookup⟩
      have hCr : Cr s1 s2 x1 w := hVar _ _ hIn w hLookup
      refine ⟨h2, .VInr w, ?_, ?_, ?_⟩
      · intro k r hEval
        exact ccPrimop'_inr_payload_correct fuel G x2 s2 hWf h2 eE k r w hLookup hEval
      · simpa [ccPrimop'] using (Cr.inr x1 w hCr)
      · simpa [ccPrimop'] using hHeap

theorem ccPrimop'_new_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {x1 : CPS.Val} {x2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.PrimopEquiv Γ (.New x1) (.New x2))
    (hWf : CC.Full.wfP G (CPS.Primop.New x2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2 (CC.Full.oneFvs x2 G) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.oneFvs x2 G))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1 (x1 :: h1) (.VRef h1.length)
      (ccPrimop' (fuel + 1) G (CPS.Primop.New x2) s2 hWf)
      h2
      eE := by
  cases hEq with
  | EqNew _ _ _ hIn =>
      have hLt : x2 < G := hBound _ _ hIn
      rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
        ⟨w, hLookup⟩
      have hCr : Cr s1 s2 x1 w := hVar _ _ hIn w hLookup
      refine ⟨w :: h2, .VRef h2.length, ?_, ?_, ?_⟩
      · intro k r hEval
        exact ccPrimop'_new_payload_correct fuel G x2 s2 hWf h2 eE k r w hLookup hEval
      · simpa [ccPrimop'] using (cr_ref_of_heapCr hHeap)
      · simpa [ccPrimop'] using (HeapCr.cons x1 w h1 h2 hCr hHeap)

theorem ccPrimop'_read_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {r : Nat} {v : CPS.Val} {x2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.PrimopEquiv Γ (.Read (.VRef r)) (.Read x2))
    (hWf : CC.Full.wfP G (CPS.Primop.Read x2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2 (CC.Full.oneFvs x2 G) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.oneFvs x2 G))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2)
    (hRead : CPS.lookup? h1 r = some v) :
    PrimopExactPost s1 h1 v
      (ccPrimop' (fuel + 1) G (CPS.Primop.Read x2) s2 hWf)
      h2
      eE := by
  cases hEq with
  | EqRead _ _ _ hIn =>
      have hLt : x2 < G := hBound _ _ hIn
      rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
        ⟨wRef, hLookupRef⟩
      have hCrRef : Cr s1 s2 (.VRef r) wRef := hVar _ _ hIn wRef hLookupRef
      have hRefEq : wRef = .VRef r := cr_ref_inv hCrRef
      subst hRefEq
      rcases heapCr_lookup hHeap hRead with ⟨w, hClosedRead, hCr⟩
      refine ⟨h2, w, ?_, ?_, ?_⟩
      · intro k r' hEval
        exact ccPrimop'_read_payload_correct fuel G x2 s2 hWf h2 eE k r' r w
          hLookupRef hClosedRead hEval
      · simpa [ccPrimop'] using hCr
      · simpa [ccPrimop'] using hHeap

theorem ccPrimop'_write_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {r : Nat} {v1 : CPS.Val} {x2 y2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.PrimopEquiv Γ (.Write (.VRef r) v1) (.Write x2 y2))
    (hWf : CC.Full.wfP G (CPS.Primop.Write x2 y2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.oneFvs x2 G) (CC.Full.oneFvs y2 G))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd (CC.Full.mergeFvs (CC.Full.oneFvs x2 G) (CC.Full.oneFvs y2 G)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1 (CPS.updateAt h1 r v1) .VUnit
      (ccPrimop' (fuel + 1) G (CPS.Primop.Write x2 y2) s2 hWf)
      h2
      eE := by
  cases hEq with
  | EqWrite _ _ _ _ _ hInRef hInVal =>
      have hLtRef : x2 < G := hBound _ _ hInRef
      have hLtVal : y2 < G := hBound _ _ hInVal
      rcases oneE?_merge_left_exists_of_env_length (x1 := x2) (x2 := y2) (G := G) (eE := eE)
          hLtRef hLen with ⟨wRef, hLookupRef⟩
      have hCrRef : Cr s1 s2 (.VRef r) wRef := hVar _ _ hInRef wRef hLookupRef
      have hRefEq : wRef = .VRef r := cr_ref_inv hCrRef
      subst hRefEq
      rcases oneE?_merge_right_exists_of_env_length (x1 := x2) (x2 := y2) (G := G) (eE := eE)
          hLtVal hLen with ⟨w, hLookupVal⟩
      have hCr : Cr s1 s2 v1 w := hVar _ _ hInVal w hLookupVal
      refine ⟨Closed.updateAt h2 r w, .VUnit, ?_, ?_, ?_⟩
      · intro k r' hEval
        exact ccPrimop'_write_payload_correct_of_merge
          fuel G x2 y2 s2 hWf h2 eE k r' r w
          hWf.1 hWf.2 hLookupRef hLookupVal hEval
      · simpa [ccPrimop'] using (Cr.unit (s1 := s1) (s2 := s2))
      · simpa [ccPrimop'] using (heapCr_updateAt hHeap hCr)

theorem ccPrimop'_eq_true_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {b : LeanCompiler.Untyped.Base.Base} {x2 y2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.PrimopEquiv Γ (.Eq (.VBase b) (.VBase b)) (.Eq x2 y2))
    (hWf : CC.Full.wfP G (CPS.Primop.Eq x2 y2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.oneFvs x2 G) (CC.Full.oneFvs y2 G))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd (CC.Full.mergeFvs (CC.Full.oneFvs x2 G) (CC.Full.oneFvs y2 G)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1 h1 (.VInr .VUnit)
      (ccPrimop' (fuel + 1) G (CPS.Primop.Eq x2 y2) s2 hWf)
      h2
      eE := by
  cases hEq with
  | EqEq _ _ _ _ _ hIn1 hIn2 =>
      have hLt1 : x2 < G := hBound _ _ hIn1
      have hLt2 : y2 < G := hBound _ _ hIn2
      rcases oneE?_merge_left_exists_of_env_length (x1 := x2) (x2 := y2) (G := G) (eE := eE)
          hLt1 hLen with ⟨w1, hLookup1⟩
      rcases oneE?_merge_right_exists_of_env_length (x1 := x2) (x2 := y2) (G := G) (eE := eE)
          hLt2 hLen with ⟨w2, hLookup2⟩
      have hCr1 : Cr s1 s2 (.VBase b) w1 := hVar _ _ hIn1 w1 hLookup1
      have hCr2 : Cr s1 s2 (.VBase b) w2 := hVar _ _ hIn2 w2 hLookup2
      have hBase1 : w1 = .VBase b := cr_base_inv hCr1
      have hBase2 : w2 = .VBase b := cr_base_inv hCr2
      subst hBase1
      subst hBase2
      refine ⟨h2, .VInr .VUnit, ?_, ?_, ?_⟩
      · intro k r hEval
        exact ccPrimop'_eq_payload_correct_of_merge
          fuel G x2 y2 s2 hWf h2 eE k r
          (.VBase b) (.VBase b) (.VInr .VUnit)
          hWf.1 hWf.2 hLookup1 hLookup2
          (Closed.EvalP.EvalEqT (h := h2) b)
          hEval
      · simpa [ccPrimop'] using (Cr.inr (.VUnit) (.VUnit) (Cr.unit (s1 := s1) (s2 := s2)))
      · simpa [ccPrimop'] using hHeap

theorem ccPrimop'_eq_false_sim_exact
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {h1 : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {b1 b2 : LeanCompiler.Untyped.Base.Base} {x2 y2 : Nat}
    {eE : List Closed.Val}
    (hNe : b1 ≠ b2)
    (hEq : CPS.PrimopEquiv Γ (.Eq (.VBase b1) (.VBase b2)) (.Eq x2 y2))
    (hWf : CC.Full.wfP G (CPS.Primop.Eq x2 y2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.oneFvs x2 G) (CC.Full.oneFvs y2 G))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd (CC.Full.mergeFvs (CC.Full.oneFvs x2 G) (CC.Full.oneFvs y2 G)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1 h1 (.VInl .VUnit)
      (ccPrimop' (fuel + 1) G (CPS.Primop.Eq x2 y2) s2 hWf)
      h2
      eE := by
  cases hEq with
  | EqEq _ _ _ _ _ hIn1 hIn2 =>
      have hLt1 : x2 < G := hBound _ _ hIn1
      have hLt2 : y2 < G := hBound _ _ hIn2
      rcases oneE?_merge_left_exists_of_env_length (x1 := x2) (x2 := y2) (G := G) (eE := eE)
          hLt1 hLen with ⟨w1, hLookup1⟩
      rcases oneE?_merge_right_exists_of_env_length (x1 := x2) (x2 := y2) (G := G) (eE := eE)
          hLt2 hLen with ⟨w2, hLookup2⟩
      have hCr1 : Cr s1 s2 (.VBase b1) w1 := hVar _ _ hIn1 w1 hLookup1
      have hCr2 : Cr s1 s2 (.VBase b2) w2 := hVar _ _ hIn2 w2 hLookup2
      have hBase1 : w1 = .VBase b1 := cr_base_inv hCr1
      have hBase2 : w2 = .VBase b2 := cr_base_inv hCr2
      subst hBase1
      subst hBase2
      refine ⟨h2, .VInl .VUnit, ?_, ?_, ?_⟩
      · intro k r hEval
        exact ccPrimop'_eq_payload_correct_of_merge
          fuel G x2 y2 s2 hWf h2 eE k r
          (.VBase b1) (.VBase b2) (.VInl .VUnit)
          hWf.1 hWf.2 hLookup1 hLookup2
          (Closed.EvalP.EvalEqF (h := h2) b1 b2 hNe)
          hEval
      · simpa [ccPrimop'] using (Cr.inl (.VUnit) (.VUnit) (Cr.unit (s1 := s1) (s2 := s2)))
      · simpa [ccPrimop'] using hHeap

theorem ccPrimop'_correct_exact
    {s1 s1' : CPS.Closures} {s2 : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {eE : List Closed.Val} {v1 : CPS.Val}
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' v1)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hEq : CPS.PrimopEquiv Γ p1 p2)
    (hWf : CC.Full.wfP G p2)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2 (CC.Full.usedP G p2) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.usedP G p2))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1' h1' v1
      (ccPrimop' fuel G p2 s2 hWf)
      h2
      eE := by
  cases hEvalP with
  | EvalAbs f1 =>
      cases hEq with
      | EqAbs _ _ f2 hEqBody =>
          cases hEnough with
          | abs hEnoughBody =>
              exact ccPrimop'_abs_sim_exact_post
                (s1 := s1)
                (s2 := s2)
                (h1 := h1)
                (h2 := h2)
                (G := G)
                (Γ := Γ)
                (f1 := f1)
                (f2 := f2)
                (eE := eE)
                (hWf := hWf)
                (hEnough := hEnoughBody)
                (hEq := hEqBody)
                (hVar := by
                  simpa [CC.Full.usedP, ccContMask, ccContBody] using hVar)
                (hLen := by
                  simpa [CC.Full.usedP, ccContMask, ccContBody] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalUnit =>
      cases hEq with
      | EqUnit _ =>
          cases hEnough with
          | unit =>
              exact ccPrimop'_unit_sim_exact
                (s1 := s1)
                (s2 := s2)
                (h1 := h1)
                (h2 := h2)
                (G := G)
                (eE := eE)
                (hWf := hWf)
                (hHeap := hHeap)
  | EvalPair x1 y1 =>
      cases hEq with
      | EqPair _ _ _ x2 y2 hIn1 hIn2 =>
          cases hEnough with
          | pair =>
              exact ccPrimop'_pair_sim_exact
                (s1 := s1)
                (s2 := s2)
                (h1 := h1)
                (h2 := h2)
                (G := G)
                (Γ := Γ)
                (x1 := x1)
                (y1 := y1)
                (x2 := x2)
                (y2 := y2)
                (eE := eE)
                (hEq := .EqPair Γ x1 y1 x2 y2 hIn1 hIn2)
                (hWf := hWf)
                (hVar := by
                  intro v n hIn
                  simpa [CC.Full.usedP] using hVar v n hIn)
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalFst _ _ =>
      cases hEq with
      | EqFst _ _ x2 hIn =>
          cases hEnough with
          | fst =>
              simpa [CC.Full.usedP] using
                (ccPrimop'_fst_sim_exact
                  (s1 := s1)
                  (s2 := s2)
                  (h1 := h1)
                  (h2 := h2)
                  (G := G)
                  (Γ := Γ)
                  (x2 := x2)
                  (eE := eE)
                  (hEq := .EqFst Γ (.VPair _ _) x2 hIn)
                  (hWf := hWf)
                  (hVar := by
                    intro v n hIn
                    simpa [CC.Full.usedP] using hVar v n hIn)
                  (hLen := by
                    simpa [CC.Full.usedP] using hLen)
                  (hBound := hBound)
                  (hHeap := hHeap))
  | EvalSnd _ _ =>
      cases hEq with
      | EqSnd _ _ x2 hIn =>
          cases hEnough with
          | snd =>
              simpa [CC.Full.usedP] using
                (ccPrimop'_snd_sim_exact
                  (s1 := s1)
                  (s2 := s2)
                  (h1 := h1)
                  (h2 := h2)
                  (G := G)
                  (Γ := Γ)
                  (x2 := x2)
                  (eE := eE)
                  (hEq := .EqSnd Γ (.VPair _ _) x2 hIn)
                  (hWf := hWf)
                  (hVar := by
                    intro v n hIn
                    simpa [CC.Full.usedP] using hVar v n hIn)
                  (hLen := by
                    simpa [CC.Full.usedP] using hLen)
                  (hBound := hBound)
                  (hHeap := hHeap))
  | EvalInl x1 =>
      cases hEq with
      | EqInl _ _ x2 hIn =>
          cases hEnough with
          | inl =>
              exact ccPrimop'_inl_sim_exact
                (s1 := s1)
                (s2 := s2)
                (h1 := h1)
                (h2 := h2)
                (G := G)
                (Γ := Γ)
                (x1 := x1)
                (x2 := x2)
                (eE := eE)
                (hEq := .EqInl Γ x1 x2 hIn)
                (hWf := hWf)
                (hVar := by
                  intro v n hIn
                  simpa [CC.Full.usedP] using hVar v n hIn)
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalInr x1 =>
      cases hEq with
      | EqInr _ _ x2 hIn =>
          cases hEnough with
          | inr =>
              exact ccPrimop'_inr_sim_exact
                (s1 := s1)
                (s2 := s2)
                (h1 := h1)
                (h2 := h2)
                (G := G)
                (Γ := Γ)
                (x1 := x1)
                (x2 := x2)
                (eE := eE)
                (hEq := .EqInr Γ x1 x2 hIn)
                (hWf := hWf)
                (hVar := by
                  intro v n hIn
                  simpa [CC.Full.usedP] using hVar v n hIn)
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalNew x1 =>
      cases hEq with
      | EqNew _ _ x2 hIn =>
          cases hEnough with
          | new =>
              exact ccPrimop'_new_sim_exact
                (s1 := s1)
                (s2 := s2)
                (h1 := h1)
                (h2 := h2)
                (G := G)
                (Γ := Γ)
                (x1 := x1)
                (x2 := x2)
                (eE := eE)
                (hEq := .EqNew Γ x1 x2 hIn)
                (hWf := hWf)
                (hVar := by
                  intro v n hIn
                  simpa [CC.Full.usedP] using hVar v n hIn)
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalRead r v hRead =>
      cases hEq with
      | EqRead _ _ x2 hIn =>
          cases hEnough with
          | read =>
              exact ccPrimop'_read_sim_exact
                (s1 := s1)
                (s2 := s2)
                (h1 := h1)
                (h2 := h2)
                (G := G)
                (Γ := Γ)
                (r := r)
                (v := v1)
                (x2 := x2)
                (eE := eE)
                (hEq := .EqRead Γ (.VRef r) x2 hIn)
                (hWf := hWf)
                (hVar := by
                  intro v' n hIn
                  simpa [CC.Full.usedP] using hVar v' n hIn)
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
                (hRead := hRead)
  | EvalWrite r v =>
      cases hEq with
      | EqWrite _ _ _ x2 y2 hInRef hInVal =>
          cases hEnough with
          | write =>
              exact ccPrimop'_write_sim_exact
                (s1 := s1)
                (s2 := s2)
                (h1 := h1)
                (h2 := h2)
                (G := G)
                (Γ := Γ)
                (r := r)
                (v1 := v)
                (x2 := x2)
                (y2 := y2)
                (eE := eE)
                (hEq := .EqWrite Γ (.VRef r) v x2 y2 hInRef hInVal)
                (hWf := hWf)
                (hVar := by
                  intro v' n hIn
                  simpa [CC.Full.usedP] using hVar v' n hIn)
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalConst b =>
      cases hEq with
      | EqConst _ _ =>
          cases hEnough with
          | const =>
              exact ccPrimop'_const_sim_exact
                (s1 := s1)
                (s2 := s2)
                (h1 := h1)
                (h2 := h2)
                (G := G)
                (eE := eE)
                (b := b)
                (hWf := hWf)
                (hHeap := hHeap)
  | EvalEqT b =>
      cases hEq with
      | EqEq _ _ _ x2 y2 hIn1 hIn2 =>
          cases hEnough with
          | eq =>
              exact ccPrimop'_eq_true_sim_exact
                (s1 := s1)
                (s2 := s2)
                (h1 := h1)
                (h2 := h2)
                (G := G)
                (Γ := Γ)
                (b := b)
                (x2 := x2)
                (y2 := y2)
                (eE := eE)
                (hEq := .EqEq Γ (.VBase b) (.VBase b) x2 y2 hIn1 hIn2)
                (hWf := hWf)
                (hVar := by
                  intro v' n hIn
                  simpa [CC.Full.usedP] using hVar v' n hIn)
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalEqF b1 b2 hNe =>
      cases hEq with
      | EqEq _ _ _ x2 y2 hIn1 hIn2 =>
          cases hEnough with
          | eq =>
              exact ccPrimop'_eq_false_sim_exact
                (s1 := s1)
                (s2 := s2)
                (h1 := h1)
                (h2 := h2)
                (G := G)
                (Γ := Γ)
                (b1 := b1)
                (b2 := b2)
                (x2 := x2)
                (y2 := y2)
                (eE := eE)
                hNe
                (.EqEq Γ (.VBase b1) (.VBase b2) x2 y2 hIn1 hIn2)
                hWf
                (by
                  intro v' n hIn
                  simpa [CC.Full.usedP] using hVar v' n hIn)
                (by
                  simpa [CC.Full.usedP] using hLen)
                hBound
                hHeap

theorem ccPrimop'_correct
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {eE : List Closed.Val} {v1 : CPS.Val}
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' v1)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hEq : CPS.PrimopEquiv Γ p1 p2)
    (hWf : CC.Full.wfP G p2)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2 (CC.Full.usedP G p2) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.usedP G p2))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2)
    (hExt : Extends (ccPrimop' fuel G p2 s2 hWf).sP s2') :
    PrimopPost s1' s2' h1' v1
      (ccPrimop' fuel G p2 s2 hWf)
      h2
      eE := by
  cases hEvalP with
  | EvalAbs f1 =>
      cases hEq with
      | EqAbs _ _ f2 hEqBody =>
          cases hEnough with
          | @abs _ fuel0 _ hEnoughBody =>
              let pr := ccPrimop' (fuel0 + 1) G (.Abs f2) s2 hWf
              let er := ccExp' fuel0 (G + 2) (f2 (G + 1) G) s2 hWf
              let xv := ccContVal G f2 er eE
              have hLookup :
                  CPS.lookupClosure? (f1 :: s1) s1.length = some f1 := by
                simp [CPS.lookupClosure?]
              have hBaseExt :
                  Extends s2 pr.sP := by
                simpa [pr] using ccPrimop'_monotone (fuel0 + 1) G (.Abs f2) s2 hWf
              have hPrExt : Extends pr.sP s2' := by
                simpa [pr] using hExt
              have hFullExt :
                  Extends s2 s2' :=
                extends_trans hBaseExt hPrExt
              have hCpsExt : CpsExtends s1 (f1 :: s1) := cpsExtends_cons s1 f1
              have hVar' :
                  ∀ v n,
                    (v, n) ∈ Γ →
                      VarOkCrIfPresent (f1 :: s1) s2' (ccContMask G f2) eE v n := by
                intro v n hIn
                exact varRelIfPresent_mono
                  (R := Cr s1 s2)
                  (S := Cr (f1 :: s1) s2')
                  (fun _ _ hCr => cr_extend hCr hCpsExt hFullExt)
                  (by simpa [CC.Full.usedP, ccContMask, ccContBody] using hVar v n hIn)
              have hEnv : CrEnv (f1 :: s1) s2' (ccContMask G f2) eE Γ :=
                crEnv_of_forall Γ hVar'
              have hLift :
                  ∀ {k : Closed.Val → Closed.ExpV} {r : Closed.Result},
                    Closed.Eval s2' h2 (k xv) r →
                    Closed.Eval s2' h2 (pr.payloadP' eE k) r := by
                intro k r hEval
                simpa [pr, er, xv, ccContVal, ccContMask, ccContClosure] using
                  (ccPrimop'_abs_payload_correct_at fuel0 G f2 s2 s2' hWf h2 eE k r hEval)
              have hCr :
                  Cr (f1 :: s1) s2' (.VCont s1.length) xv :=
                .cont hLookup hEnoughBody hEqBody hEnv
                  (by simpa [CC.Full.usedP, ccContMask, ccContBody] using hLen)
                  hBound
                  hPrExt
              have hHeap' : HeapCr (f1 :: s1) s2' h1 h2 :=
                heapCr_extend hHeap hCpsExt hFullExt
              exact ⟨h2, xv, hLift, hCr, hHeap'⟩
  | EvalUnit =>
      cases hEq with
      | EqUnit _ =>
          cases hEnough with
          | @unit _ fuel0 =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              refine ⟨h2, .VUnit, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_unit_payload_correct fuel0 G s2' hWf h2 eE k r hEval
              · exact Cr.unit
              · exact heapCr_extends hHeap hExt'
  | EvalPair x1 y1 =>
      cases hEq with
      | EqPair _ _ _ x2 y2 hIn1 hIn2 =>
          cases hEnough with
          | @pair _ fuel0 _ _ =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              have hLt1 : x2 < G := hBound _ _ hIn1
              have hLt2 : y2 < G := hBound _ _ hIn2
              rcases oneE?_merge_left_exists_of_env_length
                  (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt1 hLen with
                ⟨w1, hLookup1⟩
              rcases oneE?_merge_right_exists_of_env_length
                  (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt2 hLen with
                ⟨w2, hLookup2⟩
              have hCr1 : Cr s1 s2 x1 w1 := hVar _ _ hIn1 _ hLookup1
              have hCr2 : Cr s1 s2 y1 w2 := hVar _ _ hIn2 _ hLookup2
              refine ⟨h2, .VPair w1 w2, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_pair_payload_correct_of_merge
                  fuel0 G x2 y2 s2' hWf h2 eE k r w1 w2
                  hLt1 hLt2 hLookup1 hLookup2 hEval
              · exact Cr.pair _ _ _ _ (cr_extends hCr1 hExt') (cr_extends hCr2 hExt')
              · exact heapCr_extends hHeap hExt'
  | EvalFst _ _ =>
      cases hEq with
      | EqFst _ _ x2 hIn =>
          cases hEnough with
          | @fst _ fuel0 _ =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              have hLt : x2 < G := hBound _ _ hIn
              rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                ⟨w, hLookup⟩
              have hCr := hVar _ _ hIn _ hLookup
              rcases cr_pair_inv hCr with ⟨w1, w2, rfl, hCr1, _⟩
              refine ⟨h2, w1, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_fst_payload_correct fuel0 G x2 s2' hWf h2 eE k r w1 w2 hLookup hEval
              · exact cr_extends hCr1 hExt'
              · exact heapCr_extends hHeap hExt'
  | EvalSnd _ _ =>
      cases hEq with
      | EqSnd _ _ x2 hIn =>
          cases hEnough with
          | @snd _ fuel0 _ =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              have hLt : x2 < G := hBound _ _ hIn
              rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                ⟨w, hLookup⟩
              have hCr := hVar _ _ hIn _ hLookup
              rcases cr_pair_inv hCr with ⟨w1, w2, rfl, _, hCr2⟩
              refine ⟨h2, w2, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_snd_payload_correct fuel0 G x2 s2' hWf h2 eE k r w1 w2 hLookup hEval
              · exact cr_extends hCr2 hExt'
              · exact heapCr_extends hHeap hExt'
  | EvalInl x1 =>
      cases hEq with
      | EqInl _ _ x2 hIn =>
          cases hEnough with
          | @inl _ fuel0 _ =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              have hLt : x2 < G := hBound _ _ hIn
              rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                ⟨w, hLookup⟩
              have hCr : Cr s1 s2 x1 w := hVar _ _ hIn _ hLookup
              refine ⟨h2, .VInl w, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_inl_payload_correct fuel0 G x2 s2' hWf h2 eE k r w hLookup hEval
              · exact Cr.inl _ _ (cr_extends hCr hExt')
              · exact heapCr_extends hHeap hExt'
  | EvalInr x1 =>
      cases hEq with
      | EqInr _ _ x2 hIn =>
          cases hEnough with
          | @inr _ fuel0 _ =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              have hLt : x2 < G := hBound _ _ hIn
              rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                ⟨w, hLookup⟩
              have hCr : Cr s1 s2 x1 w := hVar _ _ hIn _ hLookup
              refine ⟨h2, .VInr w, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_inr_payload_correct fuel0 G x2 s2' hWf h2 eE k r w hLookup hEval
              · exact Cr.inr _ _ (cr_extends hCr hExt')
              · exact heapCr_extends hHeap hExt'
  | EvalNew x1 =>
      cases hEq with
      | EqNew _ _ x2 hIn =>
          cases hEnough with
          | @new _ fuel0 _ =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              have hLt : x2 < G := hBound _ _ hIn
              rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                ⟨w, hLookup⟩
              have hCr : Cr s1 s2 x1 w := hVar _ _ hIn _ hLookup
              refine ⟨w :: h2, .VRef h2.length, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_new_payload_correct fuel0 G x2 s2' hWf h2 eE k r w hLookup hEval
              · exact cr_extends (cr_ref_of_heapCr hHeap) hExt'
              · exact heapCr_extends (HeapCr.cons x1 w h1 h2 hCr hHeap) hExt'
  | EvalRead r v hRead =>
      cases hEq with
      | EqRead _ _ x2 hIn =>
          cases hEnough with
          | @read _ fuel0 _ =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              have hLt : x2 < G := hBound _ _ hIn
              rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                ⟨wRef, hLookupRef⟩
              have hCrRef : Cr s1 s2 (.VRef r) wRef := hVar _ _ hIn _ hLookupRef
              have hRefEq : wRef = .VRef r := cr_ref_inv hCrRef
              subst hRefEq
              rcases heapCr_lookup hHeap hRead with ⟨w, hClosedRead, hCr⟩
              refine ⟨h2, w, ?_, ?_, ?_⟩
              · intro k r' hEval
                exact ccPrimop'_read_payload_correct fuel0 G x2 s2' hWf h2 eE k r' r w
                  hLookupRef hClosedRead hEval
              · exact cr_extends hCr hExt'
              · exact heapCr_extends hHeap hExt'
  | EvalWrite r v =>
      cases hEq with
      | EqWrite _ _ _ x2 y2 hInRef hInVal =>
          cases hEnough with
          | @write _ fuel0 _ _ =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              have hLtRef : x2 < G := hBound _ _ hInRef
              have hLtVal : y2 < G := hBound _ _ hInVal
              rcases oneE?_merge_left_exists_of_env_length
                  (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLtRef hLen with
                ⟨wRef, hLookupRef⟩
              have hCrRef : Cr s1 s2 (.VRef r) wRef := hVar _ _ hInRef _ hLookupRef
              have hRefEq : wRef = .VRef r := cr_ref_inv hCrRef
              subst hRefEq
              rcases oneE?_merge_right_exists_of_env_length
                  (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLtVal hLen with
                ⟨w, hLookupVal⟩
              have hCr : Cr s1 s2 v w := hVar _ _ hInVal _ hLookupVal
              refine ⟨Closed.updateAt h2 r w, .VUnit, ?_, ?_, ?_⟩
              · intro k r' hEval
                exact ccPrimop'_write_payload_correct_of_merge
                  fuel0 G x2 y2 s2' hWf h2 eE k r' r w
                  hLtRef hLtVal hLookupRef hLookupVal hEval
              · exact Cr.unit
              · exact heapCr_extends (heapCr_updateAt hHeap hCr) hExt'
  | EvalConst b =>
      cases hEq with
      | EqConst _ _ =>
          cases hEnough with
          | @const _ fuel0 _ =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              refine ⟨h2, .VBase b, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_const_payload_correct fuel0 G b s2' hWf h2 eE k r hEval
              · exact Cr.base b
              · exact heapCr_extends hHeap hExt'
  | EvalEqT b =>
      cases hEq with
      | EqEq _ _ _ x2 y2 hIn1 hIn2 =>
          cases hEnough with
          | @eq _ fuel0 _ _ =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              have hLt1 : x2 < G := hBound _ _ hIn1
              have hLt2 : y2 < G := hBound _ _ hIn2
              rcases oneE?_merge_left_exists_of_env_length
                  (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt1 hLen with
                ⟨w1, hLookup1⟩
              rcases oneE?_merge_right_exists_of_env_length
                  (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt2 hLen with
                ⟨w2, hLookup2⟩
              have hCr1 : Cr s1 s2 (.VBase b) w1 := hVar _ _ hIn1 _ hLookup1
              have hCr2 : Cr s1 s2 (.VBase b) w2 := hVar _ _ hIn2 _ hLookup2
              have hBase1 : w1 = .VBase b := cr_base_inv hCr1
              have hBase2 : w2 = .VBase b := cr_base_inv hCr2
              subst hBase1
              subst hBase2
              refine ⟨h2, .VInr .VUnit, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_eq_payload_correct_of_merge
                  fuel0 G x2 y2 s2' hWf h2 eE k r
                  (.VBase b) (.VBase b) (.VInr .VUnit)
                  hLt1 hLt2 hLookup1 hLookup2
                  (Closed.EvalP.EvalEqT (h := h2) b)
                  hEval
              · exact Cr.inr _ _ Cr.unit
              · exact heapCr_extends hHeap hExt'
  | EvalEqF b1 b2 hNe =>
      cases hEq with
      | EqEq _ _ _ x2 y2 hIn1 hIn2 =>
          cases hEnough with
          | @eq _ fuel0 _ _ =>
              have hExt' : Extends s2 s2' := by
                simpa [ccPrimop'] using hExt
              have hLt1 : x2 < G := hBound _ _ hIn1
              have hLt2 : y2 < G := hBound _ _ hIn2
              rcases oneE?_merge_left_exists_of_env_length
                  (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt1 hLen with
                ⟨w1, hLookup1⟩
              rcases oneE?_merge_right_exists_of_env_length
                  (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt2 hLen with
                ⟨w2, hLookup2⟩
              have hCr1 : Cr s1 s2 (.VBase b1) w1 := hVar _ _ hIn1 _ hLookup1
              have hCr2 : Cr s1 s2 (.VBase b2) w2 := hVar _ _ hIn2 _ hLookup2
              have hBase1 : w1 = .VBase b1 := cr_base_inv hCr1
              have hBase2 : w2 = .VBase b2 := cr_base_inv hCr2
              subst hBase1
              subst hBase2
              refine ⟨h2, .VInl .VUnit, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_eq_payload_correct_of_merge
                  fuel0 G x2 y2 s2' hWf h2 eE k r
                  (.VBase b1) (.VBase b2) (.VInl .VUnit)
                  hLt1 hLt2 hLookup1 hLookup2
                  (Closed.EvalP.EvalEqF (h := h2) b1 b2 hNe)
                  hEval
              · exact Cr.inl _ _ Cr.unit
              · exact heapCr_extends hHeap hExt'

theorem ccPrimop'_correct_final_noAbs
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {eE : List Closed.Val} {v1 : CPS.Val}
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' v1)
    (hNoAbs : NoAbsPrimop p2)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hEq : CPS.PrimopEquiv Γ p1 p2)
    (hWf : CC.Full.wfP G p2)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2' (CC.Full.usedP G p2) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.usedP G p2))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2' h1 h2) :
    PrimopPost s1' s2' h1' v1
      (ccPrimop' fuel G p2 s2 hWf)
      h2
      eE := by
  cases hEvalP with
  | EvalAbs =>
      cases hEq with
      | EqAbs _ _ _ _ =>
          cases hNoAbs
  | EvalUnit =>
      cases hEq with
      | EqUnit _ =>
          cases hNoAbs with
          | unit =>
              cases hEnough with
              | @unit _ fuel0 =>
                  refine ⟨h2, .VUnit, ?_, ?_, ?_⟩
                  · intro k r hEval
                    exact ccPrimop'_unit_payload_correct fuel0 G s2' hWf h2 eE k r hEval
                  · exact Cr.unit
                  · exact hHeap
  | EvalPair x1 y1 =>
      cases hEq with
      | EqPair _ _ _ x2 y2 hIn1 hIn2 =>
          cases hNoAbs with
          | pair =>
              cases hEnough with
              | @pair _ fuel0 _ _ =>
                  have hLt1 : x2 < G := hBound _ _ hIn1
                  have hLt2 : y2 < G := hBound _ _ hIn2
                  rcases oneE?_merge_left_exists_of_env_length
                      (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt1 hLen with
                    ⟨w1, hLookup1⟩
                  rcases oneE?_merge_right_exists_of_env_length
                      (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt2 hLen with
                    ⟨w2, hLookup2⟩
                  have hCr1 : Cr s1 s2' x1 w1 := hVar _ _ hIn1 _ hLookup1
                  have hCr2 : Cr s1 s2' y1 w2 := hVar _ _ hIn2 _ hLookup2
                  refine ⟨h2, .VPair w1 w2, ?_, ?_, ?_⟩
                  · intro k r hEval
                    exact ccPrimop'_pair_payload_correct_of_merge
                      fuel0 G x2 y2 s2' hWf h2 eE k r w1 w2
                      hLt1 hLt2 hLookup1 hLookup2 hEval
                  · exact Cr.pair _ _ _ _ hCr1 hCr2
                  · exact hHeap
  | EvalFst _ _ =>
      cases hEq with
      | EqFst _ _ x2 hIn =>
          cases hNoAbs with
          | fst =>
              cases hEnough with
              | @fst _ fuel0 _ =>
                  have hLt : x2 < G := hBound _ _ hIn
                  rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                    ⟨w, hLookup⟩
                  have hCr := hVar _ _ hIn _ hLookup
                  rcases cr_pair_inv hCr with ⟨w1, w2, rfl, hCr1, _⟩
                  refine ⟨h2, w1, ?_, ?_, ?_⟩
                  · intro k r hEval
                    exact ccPrimop'_fst_payload_correct fuel0 G x2 s2' hWf h2 eE k r w1 w2 hLookup hEval
                  · exact hCr1
                  · exact hHeap
  | EvalSnd _ _ =>
      cases hEq with
      | EqSnd _ _ x2 hIn =>
          cases hNoAbs with
          | snd =>
              cases hEnough with
              | @snd _ fuel0 _ =>
                  have hLt : x2 < G := hBound _ _ hIn
                  rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                    ⟨w, hLookup⟩
                  have hCr := hVar _ _ hIn _ hLookup
                  rcases cr_pair_inv hCr with ⟨w1, w2, rfl, _, hCr2⟩
                  refine ⟨h2, w2, ?_, ?_, ?_⟩
                  · intro k r hEval
                    exact ccPrimop'_snd_payload_correct fuel0 G x2 s2' hWf h2 eE k r w1 w2 hLookup hEval
                  · exact hCr2
                  · exact hHeap
  | EvalInl x1 =>
      cases hEq with
      | EqInl _ _ x2 hIn =>
          cases hNoAbs with
          | inl =>
              cases hEnough with
              | @inl _ fuel0 _ =>
                  have hLt : x2 < G := hBound _ _ hIn
                  rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                    ⟨w, hLookup⟩
                  have hCr : Cr s1 s2' x1 w := hVar _ _ hIn _ hLookup
                  refine ⟨h2, .VInl w, ?_, ?_, ?_⟩
                  · intro k r hEval
                    exact ccPrimop'_inl_payload_correct fuel0 G x2 s2' hWf h2 eE k r w hLookup hEval
                  · exact Cr.inl _ _ hCr
                  · exact hHeap
  | EvalInr x1 =>
      cases hEq with
      | EqInr _ _ x2 hIn =>
          cases hNoAbs with
          | inr =>
              cases hEnough with
              | @inr _ fuel0 _ =>
                  have hLt : x2 < G := hBound _ _ hIn
                  rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                    ⟨w, hLookup⟩
                  have hCr : Cr s1 s2' x1 w := hVar _ _ hIn _ hLookup
                  refine ⟨h2, .VInr w, ?_, ?_, ?_⟩
                  · intro k r hEval
                    exact ccPrimop'_inr_payload_correct fuel0 G x2 s2' hWf h2 eE k r w hLookup hEval
                  · exact Cr.inr _ _ hCr
                  · exact hHeap
  | EvalNew x1 =>
      cases hEq with
      | EqNew _ _ x2 hIn =>
          cases hNoAbs with
          | new =>
              cases hEnough with
              | @new _ fuel0 _ =>
                  have hLt : x2 < G := hBound _ _ hIn
                  rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                    ⟨w, hLookup⟩
                  have hCr : Cr s1 s2' x1 w := hVar _ _ hIn _ hLookup
                  refine ⟨w :: h2, .VRef h2.length, ?_, ?_, ?_⟩
                  · intro k r hEval
                    exact ccPrimop'_new_payload_correct fuel0 G x2 s2' hWf h2 eE k r w hLookup hEval
                  · exact cr_ref_of_heapCr hHeap
                  · exact HeapCr.cons x1 w h1 h2 hCr hHeap
  | EvalRead r v hRead =>
      cases hEq with
      | EqRead _ _ x2 hIn =>
          cases hNoAbs with
          | read =>
              cases hEnough with
              | @read _ fuel0 _ =>
                  have hLt : x2 < G := hBound _ _ hIn
                  rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                    ⟨wRef, hLookupRef⟩
                  have hCrRef : Cr s1 s2' (.VRef r) wRef := hVar _ _ hIn _ hLookupRef
                  have hRefEq : wRef = .VRef r := cr_ref_inv hCrRef
                  subst hRefEq
                  rcases heapCr_lookup hHeap hRead with ⟨w, hClosedRead, hCr⟩
                  refine ⟨h2, w, ?_, ?_, ?_⟩
                  · intro k r' hEval
                    exact ccPrimop'_read_payload_correct fuel0 G x2 s2' hWf h2 eE k r' r w
                      hLookupRef hClosedRead hEval
                  · exact hCr
                  · exact hHeap
  | EvalWrite r v =>
      cases hEq with
      | EqWrite _ _ _ x2 y2 hInRef hInVal =>
          cases hNoAbs with
          | write =>
              cases hEnough with
              | @write _ fuel0 _ _ =>
                  have hLtRef : x2 < G := hBound _ _ hInRef
                  have hLtVal : y2 < G := hBound _ _ hInVal
                  rcases oneE?_merge_left_exists_of_env_length
                      (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLtRef hLen with
                    ⟨wRef, hLookupRef⟩
                  have hCrRef : Cr s1 s2' (.VRef r) wRef := hVar _ _ hInRef _ hLookupRef
                  have hRefEq : wRef = .VRef r := cr_ref_inv hCrRef
                  subst hRefEq
                  rcases oneE?_merge_right_exists_of_env_length
                      (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLtVal hLen with
                    ⟨w, hLookupVal⟩
                  have hCr : Cr s1 s2' v w := hVar _ _ hInVal _ hLookupVal
                  refine ⟨Closed.updateAt h2 r w, .VUnit, ?_, ?_, ?_⟩
                  · intro k r' hEval
                    exact ccPrimop'_write_payload_correct_of_merge
                      fuel0 G x2 y2 s2' hWf h2 eE k r' r w
                      hLtRef hLtVal hLookupRef hLookupVal hEval
                  · exact Cr.unit
                  · exact heapCr_updateAt hHeap hCr
  | EvalConst b =>
      cases hEq with
      | EqConst _ _ =>
          cases hNoAbs with
          | const =>
              cases hEnough with
              | @const _ fuel0 _ =>
                  refine ⟨h2, .VBase b, ?_, ?_, ?_⟩
                  · intro k r hEval
                    exact ccPrimop'_const_payload_correct fuel0 G b s2' hWf h2 eE k r hEval
                  · exact Cr.base b
                  · exact hHeap
  | EvalEqT b =>
      cases hEq with
      | EqEq _ _ _ x2 y2 hIn1 hIn2 =>
          cases hNoAbs with
          | eq =>
              cases hEnough with
              | @eq _ fuel0 _ _ =>
                  have hLt1 : x2 < G := hBound _ _ hIn1
                  have hLt2 : y2 < G := hBound _ _ hIn2
                  rcases oneE?_merge_left_exists_of_env_length
                      (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt1 hLen with
                    ⟨w1, hLookup1⟩
                  rcases oneE?_merge_right_exists_of_env_length
                      (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt2 hLen with
                    ⟨w2, hLookup2⟩
                  have hCr1 : Cr s1 s2' (.VBase b) w1 := hVar _ _ hIn1 _ hLookup1
                  have hCr2 : Cr s1 s2' (.VBase b) w2 := hVar _ _ hIn2 _ hLookup2
                  have hBase1 : w1 = .VBase b := cr_base_inv hCr1
                  have hBase2 : w2 = .VBase b := cr_base_inv hCr2
                  subst hBase1
                  subst hBase2
                  refine ⟨h2, .VInr .VUnit, ?_, ?_, ?_⟩
                  · intro k r hEval
                    exact ccPrimop'_eq_payload_correct_of_merge
                      fuel0 G x2 y2 s2' hWf h2 eE k r
                      (.VBase b) (.VBase b) (.VInr .VUnit)
                      hLt1 hLt2 hLookup1 hLookup2
                      (Closed.EvalP.EvalEqT (h := h2) b)
                      hEval
                  · exact Cr.inr _ _ Cr.unit
                  · exact hHeap
  | EvalEqF b1 b2 hNe =>
      cases hEq with
      | EqEq _ _ _ x2 y2 hIn1 hIn2 =>
          cases hNoAbs with
          | eq =>
              cases hEnough with
              | @eq _ fuel0 _ _ =>
                  have hLt1 : x2 < G := hBound _ _ hIn1
                  have hLt2 : y2 < G := hBound _ _ hIn2
                  rcases oneE?_merge_left_exists_of_env_length
                      (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt1 hLen with
                    ⟨w1, hLookup1⟩
                  rcases oneE?_merge_right_exists_of_env_length
                      (x1 := x2) (x2 := y2) (G := G) (eE := eE) hLt2 hLen with
                    ⟨w2, hLookup2⟩
                  have hCr1 : Cr s1 s2' (.VBase b1) w1 := hVar _ _ hIn1 _ hLookup1
                  have hCr2 : Cr s1 s2' (.VBase b2) w2 := hVar _ _ hIn2 _ hLookup2
                  have hBase1 : w1 = .VBase b1 := cr_base_inv hCr1
                  have hBase2 : w2 = .VBase b2 := cr_base_inv hCr2
                  subst hBase1
                  subst hBase2
                  refine ⟨h2, .VInl .VUnit, ?_, ?_, ?_⟩
                  · intro k r hEval
                    exact ccPrimop'_eq_payload_correct_of_merge
                      fuel0 G x2 y2 s2' hWf h2 eE k r
                      (.VBase b1) (.VBase b2) (.VInl .VUnit)
                      hLt1 hLt2 hLookup1 hLookup2
                      (Closed.EvalP.EvalEqF (h := h2) b1 b2 hNe)
                      hEval
                  · exact Cr.inl _ _ Cr.unit
                  · exact hHeap

theorem ccPrimop'_correct_final
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G fuel : Nat} {Γ : List (CPS.Val × Nat)}
    {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {eE : List Closed.Val} {v1 : CPS.Val}
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' v1)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hEq : CPS.PrimopEquiv Γ p1 p2)
    (hWf : CC.Full.wfP G p2)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2' (CC.Full.usedP G p2) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.usedP G p2))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2' h1 h2)
    (hExt : Extends (ccPrimop' fuel G p2 s2 hWf).sP s2') :
    PrimopPost s1' s2' h1' v1
      (ccPrimop' fuel G p2 s2 hWf)
      h2
      eE := by
  cases hEvalP with
  | EvalAbs f1 =>
      cases hEq with
      | EqAbs _ _ f2 hEqBody =>
          cases hEnough with
          | @abs _ fuel0 _ hEnoughBody =>
              let pr := ccPrimop' (fuel0 + 1) G (.Abs f2) s2 hWf
              let er := ccExp' fuel0 (G + 2) (f2 (G + 1) G) s2 hWf
              let xv := ccContVal G f2 er eE
              have hLookup :
                  CPS.lookupClosure? (f1 :: s1) s1.length = some f1 := by
                simp [CPS.lookupClosure?]
              have hPrExt : Extends pr.sP s2' := by
                simpa [pr] using hExt
              have hCpsExt : CpsExtends s1 (f1 :: s1) := cpsExtends_cons s1 f1
              have hVar' :
                  ∀ v n,
                    (v, n) ∈ Γ →
                      VarOkCrIfPresent (f1 :: s1) s2' (ccContMask G f2) eE v n := by
                intro v n hIn
                exact varRelIfPresent_mono
                  (R := Cr s1 s2')
                  (S := Cr (f1 :: s1) s2')
                  (fun _ _ hCr => cr_extend hCr hCpsExt (extends_refl _))
                  (by simpa [CC.Full.usedP, ccContMask, ccContBody] using hVar v n hIn)
              have hEnv : CrEnv (f1 :: s1) s2' (ccContMask G f2) eE Γ :=
                crEnv_of_forall Γ hVar'
              have hLift :
                  ∀ {k : Closed.Val → Closed.ExpV} {r : Closed.Result},
                    Closed.Eval s2' h2 (k xv) r →
                    Closed.Eval s2' h2 (pr.payloadP' eE k) r := by
                intro k r hEval
                simpa [pr, er, xv, ccContVal, ccContMask, ccContClosure] using
                  (ccPrimop'_abs_payload_correct_at fuel0 G f2 s2 s2' hWf h2 eE k r hEval)
              have hCr :
                  Cr (f1 :: s1) s2' (.VCont s1.length) xv :=
                .cont hLookup hEnoughBody hEqBody hEnv
                  (by simpa [CC.Full.usedP, ccContMask, ccContBody] using hLen)
                  hBound
                  hPrExt
              have hHeap' : HeapCr (f1 :: s1) s2' h1 h2 :=
                heapCr_extend hHeap hCpsExt (extends_refl _)
              exact ⟨h2, xv, hLift, hCr, hHeap'⟩
  | EvalUnit =>
      cases hEq with
      | EqUnit _ =>
          cases hEnough with
          | unit =>
              exact ccPrimop'_correct_final_noAbs
                (p2 := .Unit)
                (hEvalP := CPS.EvalP.EvalUnit (s := s1) (h := h1))
                (hNoAbs := .unit)
                (hEnough := EnoughPrimopFuel.unit)
                (hEq := .EqUnit Γ)
                (hWf := hWf)
                (hVar := by
                  intro v n hIn
                  simpa [CC.Full.usedP] using hVar v n hIn)
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalPair x1 y1 =>
      cases hEq with
      | EqPair _ _ _ x2 y2 hIn1 hIn2 =>
          cases hEnough with
          | pair =>
              exact ccPrimop'_correct_final_noAbs
                (p2 := .Pair x2 y2)
                (hEvalP := CPS.EvalP.EvalPair (s := s1) (h := h1) (v1 := x1) (v2 := y1))
                (hNoAbs := .pair _ _)
                (hEnough := EnoughPrimopFuel.pair)
                (hEq := .EqPair Γ x1 y1 x2 y2 hIn1 hIn2)
                (hWf := hWf)
                (hVar := by
                  intro v n hIn
                  simpa [CC.Full.usedP] using hVar v n hIn)
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalFst _ _ =>
      cases hEq with
      | EqFst _ _ x2 hIn =>
          cases hEnough with
          | @fst _ fuel0 _ =>
              have hLt : x2 < G := hBound _ _ hIn
              rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                ⟨w, hLookup⟩
              have hCr := hVar _ _ hIn _ hLookup
              rcases cr_pair_inv hCr with ⟨w1, w2, rfl, hCr1, _⟩
              refine ⟨h2, w1, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_fst_payload_correct fuel0 G x2 s2' hWf h2 eE k r w1 w2 hLookup hEval
              · exact hCr1
              · exact hHeap
  | EvalSnd _ _ =>
      cases hEq with
      | EqSnd _ _ x2 hIn =>
          cases hEnough with
          | @snd _ fuel0 _ =>
              have hLt : x2 < G := hBound _ _ hIn
              rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                ⟨w, hLookup⟩
              have hCr := hVar _ _ hIn _ hLookup
              rcases cr_pair_inv hCr with ⟨w1, w2, rfl, _, hCr2⟩
              refine ⟨h2, w2, ?_, ?_, ?_⟩
              · intro k r hEval
                exact ccPrimop'_snd_payload_correct fuel0 G x2 s2' hWf h2 eE k r w1 w2 hLookup hEval
              · exact hCr2
              · exact hHeap
  | EvalInl x1 =>
      cases hEq with
      | EqInl _ _ x2 hIn =>
          cases hEnough with
          | inl =>
              exact ccPrimop'_correct_final_noAbs
                (p2 := .EInl x2)
                (hEvalP := CPS.EvalP.EvalInl (s := s1) (h := h1) (v := x1))
                (hNoAbs := .inl _)
                (hEnough := EnoughPrimopFuel.inl)
                (hEq := .EqInl Γ x1 x2 hIn)
                (hWf := hWf)
                (hVar := by
                  intro v n hIn'
                  simpa [CC.Full.usedP] using hVar v n hIn')
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalInr x1 =>
      cases hEq with
      | EqInr _ _ x2 hIn =>
          cases hEnough with
          | inr =>
              exact ccPrimop'_correct_final_noAbs
                (p2 := .EInr x2)
                (hEvalP := CPS.EvalP.EvalInr (s := s1) (h := h1) (v := x1))
                (hNoAbs := .inr _)
                (hEnough := EnoughPrimopFuel.inr)
                (hEq := .EqInr Γ x1 x2 hIn)
                (hWf := hWf)
                (hVar := by
                  intro v n hIn'
                  simpa [CC.Full.usedP] using hVar v n hIn')
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalNew x1 =>
      cases hEq with
      | EqNew _ _ x2 hIn =>
          cases hEnough with
          | new =>
              exact ccPrimop'_correct_final_noAbs
                (p2 := .New x2)
                (hEvalP := CPS.EvalP.EvalNew (s := s1) (h := h1) (v := x1))
                (hNoAbs := .new _)
                (hEnough := EnoughPrimopFuel.new)
                (hEq := .EqNew Γ x1 x2 hIn)
                (hWf := hWf)
                (hVar := by
                  intro v n hIn'
                  simpa [CC.Full.usedP] using hVar v n hIn')
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalRead r _ hRead =>
      cases hEq with
      | EqRead _ _ x2 hIn =>
          cases hEnough with
          | @read _ fuel0 _ =>
              have hLt : x2 < G := hBound _ _ hIn
              rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
                ⟨wRef, hLookupRef⟩
              have hCrRef : Cr s1 s2' (.VRef r) wRef := hVar _ _ hIn _ hLookupRef
              have hRefEq : wRef = .VRef r := cr_ref_inv hCrRef
              subst hRefEq
              rcases heapCr_lookup hHeap hRead with ⟨w, hClosedRead, hCr⟩
              refine ⟨h2, w, ?_, ?_, ?_⟩
              · intro k r' hEval
                exact ccPrimop'_read_payload_correct fuel0 G x2 s2' hWf h2 eE k r' r w
                  hLookupRef hClosedRead hEval
              · exact hCr
              · exact hHeap
  | EvalWrite r w =>
      cases hEq with
      | EqWrite _ _ _ x2 y2 hInRef hInVal =>
          cases hEnough with
          | write =>
              exact ccPrimop'_correct_final_noAbs
                (p2 := .Write x2 y2)
                (hEvalP := CPS.EvalP.EvalWrite (s := s1) (h := h1) (r := r) (v := w))
                (hNoAbs := .write _ _)
                (hEnough := EnoughPrimopFuel.write)
                (hEq := .EqWrite Γ (.VRef r) w x2 y2 hInRef hInVal)
                (hWf := hWf)
                (hVar := by
                  intro v' n hIn'
                  simpa [CC.Full.usedP] using hVar v' n hIn')
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalConst b =>
      cases hEq with
      | EqConst _ _ =>
          cases hEnough with
          | const =>
              exact ccPrimop'_correct_final_noAbs
                (p2 := .Const b)
                (hEvalP := CPS.EvalP.EvalConst (s := s1) (h := h1) (b := b))
                (hNoAbs := .const _)
                (hEnough := EnoughPrimopFuel.const)
                (hEq := .EqConst Γ b)
                (hWf := hWf)
                (hVar := by
                  intro v n hIn'
                  simpa [CC.Full.usedP] using hVar v n hIn')
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalEqT b =>
      cases hEq with
      | EqEq _ _ _ x2 y2 hIn1 hIn2 =>
          cases hEnough with
          | eq =>
              exact ccPrimop'_correct_final_noAbs
                (p2 := .Eq x2 y2)
                (hEvalP := CPS.EvalP.EvalEqT (s := s1) (h := h1) (b := b))
                (hNoAbs := .eq _ _)
                (hEnough := EnoughPrimopFuel.eq)
                (hEq := .EqEq Γ (.VBase b) (.VBase b) x2 y2 hIn1 hIn2)
                (hWf := hWf)
                (hVar := by
                  intro v' n hIn'
                  simpa [CC.Full.usedP] using hVar v' n hIn')
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
  | EvalEqF b1 b2 hNe =>
      cases hEq with
      | EqEq _ _ _ x2 y2 hIn1 hIn2 =>
          cases hEnough with
          | eq =>
              exact ccPrimop'_correct_final_noAbs
                (p2 := .Eq x2 y2)
                (hEvalP := CPS.EvalP.EvalEqF (s := s1) (h := h1) (b1 := b1) (b2 := b2) hNe)
                (hNoAbs := .eq _ _)
                (hEnough := EnoughPrimopFuel.eq)
                (hEq := .EqEq Γ (.VBase b1) (.VBase b2) x2 y2 hIn1 hIn2)
                (hWf := hWf)
                (hVar := by
                  intro v' n hIn'
                  simpa [CC.Full.usedP] using hVar v' n hIn')
                (hLen := by
                  simpa [CC.Full.usedP] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)

theorem ccBind_primop_correct
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e2 : Nat → CPS.Exp Nat} {eE : List Closed.Val} {v1 : CPS.Val}
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' v1)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hEq : CPS.PrimopEquiv Γ p1 p2)
    (hWf : CC.Full.wfP G p2)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2)
    (hExt : Extends (ccPrimop' fuel G p2 s2 hWf).sP s2') :
    PrimopPost s1' s2' h1' v1
      (ccPrimop' fuel G p2 s2 hWf)
      h2
      (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE) := by
  have hPrimVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.usedP G p2)
            (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE)
            v
            n :=
    ccBind_primop_varOkIfPresent (p := p2) (e := e2) hVar
  have hPrimLen :
      (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE).length =
        CC.Full.envProd (CC.Full.usedP G p2) :=
    ccBind_primop_env_length (p := p2) (e := e2) hLen
  exact ccPrimop'_correct
    (hEvalP := hEvalP)
    (hEnough := hEnough)
    (hEq := hEq)
    (hWf := hWf)
    (eE := CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE)
    (hVar := hPrimVar)
    (hLen := hPrimLen)
    (hBound := hBound)
    (hHeap := hHeap)
    (hExt := hExt)

theorem ccBind_primop_correct_exact
    {s1 s1' : CPS.Closures} {s2 : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e2 : Nat → CPS.Exp Nat} {eE : List Closed.Val} {v1 : CPS.Val}
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' v1)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hEq : CPS.PrimopEquiv Γ p1 p2)
    (hWf : CC.Full.wfP G p2)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2) :
    PrimopExactPost s1' h1' v1
      (ccPrimop' fuel G p2 s2 hWf)
      h2
      (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE) := by
  have hPrimVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.usedP G p2)
            (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE)
            v
            n :=
    ccBind_primop_varOkIfPresent (p := p2) (e := e2) hVar
  have hPrimLen :
      (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE).length =
        CC.Full.envProd (CC.Full.usedP G p2) :=
    ccBind_primop_env_length (p := p2) (e := e2) hLen
  exact ccPrimop'_correct_exact
    (hEvalP := hEvalP)
    (hEnough := hEnough)
    (hEq := hEq)
    (hWf := hWf)
    (eE := CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE)
    (hVar := hPrimVar)
    (hLen := hPrimLen)
    (hBound := hBound)
    (hHeap := hHeap)

theorem ccBind_primop_correct_final_noAbs
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e2 : Nat → CPS.Exp Nat} {eE : List Closed.Val} {v1 : CPS.Val}
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' v1)
    (hNoAbs : NoAbsPrimop p2)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hEq : CPS.PrimopEquiv Γ p1 p2)
    (hWf : CC.Full.wfP G p2)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2' h1 h2) :
    PrimopPost s1' s2' h1' v1
      (ccPrimop' fuel G p2 s2 hWf)
      h2
      (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE) := by
  have hPrimVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.usedP G p2)
            (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE)
            v
            n :=
    ccBind_primop_varOkIfPresent (p := p2) (e := e2) hVar
  have hPrimLen :
      (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE).length =
        CC.Full.envProd (CC.Full.usedP G p2) :=
    ccBind_primop_env_length (p := p2) (e := e2) hLen
  exact ccPrimop'_correct_final_noAbs
    (hEvalP := hEvalP)
    (hNoAbs := hNoAbs)
    (hEnough := hEnough)
    (hEq := hEq)
    (hWf := hWf)
    (eE := CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE)
    (hVar := hPrimVar)
    (hLen := hPrimLen)
    (hBound := hBound)
    (hHeap := hHeap)

theorem ccBind_primop_correct_final
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e2 : Nat → CPS.Exp Nat} {eE : List Closed.Val} {v1 : CPS.Val}
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' v1)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hEq : CPS.PrimopEquiv Γ p1 p2)
    (hWf : CC.Full.wfP G p2)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2' h1 h2)
    (hExt : Extends (ccPrimop' fuel G p2 s2 hWf).sP s2') :
    PrimopPost s1' s2' h1' v1
      (ccPrimop' fuel G p2 s2 hWf)
      h2
      (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE) := by
  have hPrimVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.usedP G p2)
            (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE)
            v
            n :=
    ccBind_primop_varOkIfPresent (p := p2) (e := e2) hVar
  have hPrimLen :
      (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE).length =
        CC.Full.envProd (CC.Full.usedP G p2) :=
    ccBind_primop_env_length (p := p2) (e := e2) hLen
  exact ccPrimop'_correct_final
    (hEvalP := hEvalP)
    (hEnough := hEnough)
    (hEq := hEq)
    (hWf := hWf)
    (eE := CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE)
    (hVar := hPrimVar)
    (hLen := hPrimLen)
    (hBound := hBound)
    (hHeap := hHeap)
    (hExt := hExt)

theorem ccExp'_bind_case_sim_of_post
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e1 : CPS.Val → CPS.Exp CPS.Val} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Bind p1 e1) (.Bind p2 e2))
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' x1)
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hExt : Extends (ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).sE s2')
    (hPost :
      PrimopPost s1' s2' h1' x1
        (ccPrimop' fuel G p2 s2 hWf.1)
        h2
        (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE))
    (hBody :
      ∀ {h2' : Closed.Heap} {xv : Closed.Val},
        Cr s1' s2' x1 xv →
        HeapCr s1' s2' h1' h2' →
        CPS.ExpEquiv ((x1, G) :: Γ) (e1 x1) (e2 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1' s2'
              (CC.Full.usedE (G + 1) (e2 G))
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
              v n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval s2' h2'
            ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
            r2 ∧
          CrR s1' s2' r1 r2) :
    ∃ r2,
      Closed.Eval s2' h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1' s2' r1 r2 := by
  rcases hPost with ⟨h2', xv, hLiftPrim, hCrX, hHeap'⟩
  have hBaseExt : Extends s2 s2' :=
    ccExp'_monotone_trans (fuel + 1) G (.Bind p2 e2) s2 s2' hWf hExt
  let pr := ccPrimop' fuel G p2 s2 hWf.1
  let er := ccExp' fuel (G + 1) (e2 G) pr.sP hWf.2
  have hPrim :
      ∀ {r2 : Closed.Result},
        Closed.Eval s2' h2'
          (er.payloadE'
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
          r2 →
        Closed.Eval s2' h2
          ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
          r2 := by
    intro r2 hEvalBody
    exact hLiftPrim
      (k := fun x =>
        er.payloadE'
          (let ueBody := CC.Full.usedE (G + 1) (e2 G)
           let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
           CC.Full.pushEnv x (CC.Full.headFlag ueBody) eRest))
      (r := r2)
      (by simpa using hEvalBody)
  exact ccExp'_bind_case_sim
    (hEq := hEq)
    (hEvalP := hEvalP)
    (hWf := hWf)
    (hExt := hBaseExt)
    (hCrX := hCrX)
    (hVar := hVar)
    (hBound := hBound)
    (hPrim := hPrim)
    (hBody := fun hEqBody hVarBody hBoundBody =>
      hBody hCrX hHeap' hEqBody hVarBody hBoundBody)

theorem ccExp'_bind_case_sim_of_post_final
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e1 : CPS.Val → CPS.Exp CPS.Val} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Bind p1 e1) (.Bind p2 e2))
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' x1)
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hPost :
      PrimopPost s1' s2' h1' x1
        (ccPrimop' fuel G p2 s2 hWf.1)
        h2
        (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE))
    (hBody :
      ∀ {h2' : Closed.Heap} {xv : Closed.Val},
        Cr s1' s2' x1 xv →
        HeapCr s1' s2' h1' h2' →
        CPS.ExpEquiv ((x1, G) :: Γ) (e1 x1) (e2 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1' s2'
              (CC.Full.usedE (G + 1) (e2 G))
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
              v n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval s2' h2'
            ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
            r2 ∧
          CrR s1' s2' r1 r2) :
    ∃ r2,
      Closed.Eval s2' h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1' s2' r1 r2 := by
  rcases hPost with ⟨h2', xv, hLiftPrim, hCrX, hHeap'⟩
  cases hEq with
  | EqBind _ _ _ _ _ _ hEqBody =>
      have hVarBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
              VarOkCrIfPresent s1' s2'
                (CC.Full.usedE (G + 1) (e2 G))
                (let ueBody := CC.Full.usedE (G + 1) (e2 G)
                 let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
                 CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
                v
                n :=
        ccBind_body_varOkIfPresent
          (hCpsExt := cpsEvalP_extends hEvalP)
          (hExt := extends_refl s2')
          (hCrX := hCrX)
          (hVar := hVar)
          (hBound := hBound)
      have hBoundBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
              n < G + 1 :=
        ccBind_body_bound hBound
      rcases hBody hCrX hHeap' (hEqBody x1 G) hVarBody hBoundBody with ⟨r2, hEvalBody, hCrR⟩
      refine ⟨r2, ?_, hCrR⟩
      exact hLiftPrim
        (k := fun x =>
          (ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv x (CC.Full.headFlag ueBody) eRest))
        (r := r2)
        (by simpa using hEvalBody)

theorem ccExp'_bind_case_sim_of_post_final_loose
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e1 : CPS.Val → CPS.Exp CPS.Val} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Bind p1 e1) (.Bind p2 e2))
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' x1)
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hPost :
      PrimopPost s1' s2' h1' x1
        (ccPrimop' fuel G p2 s2 hWf.1)
        h2
        (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE))
    (hBody :
      ∀ {h2' : Closed.Heap} {xv : Closed.Val},
        Cr s1' s2' x1 xv →
        HeapCr s1' s2' h1' h2' →
        CPS.ExpEquiv ((x1, G) :: Γ) (e1 x1) (e2 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1' s2'
              (CC.Full.usedE (G + 1) (e2 G))
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
              v n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval s2' h2'
            ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
            r2 ∧
          CompRLoose r1 r2) :
    ∃ r2,
      Closed.Eval s2' h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CompRLoose r1 r2 := by
  rcases hPost with ⟨h2', xv, hLiftPrim, hCrX, hHeap'⟩
  cases hEq with
  | EqBind _ _ _ _ _ _ hEqBody =>
      have hVarBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
              VarOkCrIfPresent s1' s2'
                (CC.Full.usedE (G + 1) (e2 G))
                (let ueBody := CC.Full.usedE (G + 1) (e2 G)
                 let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
                 CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
                v
                n :=
        ccBind_body_varOkIfPresent
          (hCpsExt := cpsEvalP_extends hEvalP)
          (hExt := extends_refl s2')
          (hCrX := hCrX)
          (hVar := hVar)
          (hBound := hBound)
      have hBoundBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
              n < G + 1 :=
        ccBind_body_bound hBound
      rcases hBody hCrX hHeap' (hEqBody x1 G) hVarBody hBoundBody with ⟨r2, hEvalBody, hComp⟩
      refine ⟨r2, ?_, hComp⟩
      exact hLiftPrim
        (k := fun x =>
          (ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv x (CC.Full.headFlag ueBody) eRest))
        (r := r2)
        (by simpa using hEvalBody)

theorem ccExp'_bind_case_sim_of_primop_final_loose
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e1 : CPS.Val → CPS.Exp CPS.Val} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Bind p1 e1) (.Bind p2 e2))
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' x1)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2' h1 h2)
    (hExt : Extends (ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).sE s2')
    (hBody :
      ∀ {h2' : Closed.Heap} {xv : Closed.Val},
        Cr s1' s2' x1 xv →
        HeapCr s1' s2' h1' h2' →
        CPS.ExpEquiv ((x1, G) :: Γ) (e1 x1) (e2 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1' s2'
              (CC.Full.usedE (G + 1) (e2 G))
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
              v n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval s2' h2'
            ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
            r2 ∧
          CompRLoose r1 r2) :
    ∃ r2,
      Closed.Eval s2' h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CompRLoose r1 r2 := by
  cases hEq with
  | EqBind _ _ _ _ _ hEqPrim hEqBody =>
      have hPrimExt :
          Extends (ccPrimop' fuel G p2 s2 hWf.1).sP s2' := by
        exact extends_trans
          (ccExp'_monotone fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2)
          hExt
      exact ccExp'_bind_case_sim_of_post_final_loose
        (hEq := .EqBind Γ p1 p2 e1 e2 hEqPrim hEqBody)
        (hEvalP := hEvalP)
        (hWf := hWf)
        (hVar := hVar)
        (hBound := hBound)
        (hPost := ccBind_primop_correct_final
          (hEvalP := hEvalP)
          (hEnough := hEnough)
          (hEq := hEqPrim)
          (hWf := hWf.1)
          (hVar := hVar)
          (hLen := hLen)
          (hBound := hBound)
          (hHeap := hHeap)
          (hExt := hPrimExt))
        (hBody := fun hCrX hHeap' hEqBody' hVarBody hBoundBody =>
          hBody hCrX hHeap' hEqBody' hVarBody hBoundBody)

theorem ccExp'_bind_case_sim_of_primop
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e1 : CPS.Val → CPS.Exp CPS.Val} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Bind p1 e1) (.Bind p2 e2))
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' x1)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hExt : Extends (ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).sE s2')
    (hHeap : HeapCr s1 s2 h1 h2)
    (hBody :
      ∀ {h2' : Closed.Heap} {xv : Closed.Val},
        Cr s1' s2' x1 xv →
        HeapCr s1' s2' h1' h2' →
        CPS.ExpEquiv ((x1, G) :: Γ) (e1 x1) (e2 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1' s2'
              (CC.Full.usedE (G + 1) (e2 G))
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
              v n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval s2' h2'
            ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
            r2 ∧
          CrR s1' s2' r1 r2) :
    ∃ r2,
      Closed.Eval s2' h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1' s2' r1 r2 := by
  cases hEq with
  | EqBind _ _ _ _ _ hEqPrim hEqBody =>
      have hPrimExt :
          Extends (ccPrimop' fuel G p2 s2 hWf.1).sP s2' := by
        exact extends_trans
          (ccExp'_monotone fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2)
          hExt
      exact ccExp'_bind_case_sim_of_post
        (hEq := .EqBind Γ p1 p2 e1 e2 hEqPrim hEqBody)
        (hEvalP := hEvalP)
        (hWf := hWf)
        (hVar := hVar)
        (hBound := hBound)
        (hExt := hExt)
        (hPost := ccBind_primop_correct
          (hEvalP := hEvalP)
          (hEnough := hEnough)
          (hEq := hEqPrim)
          (hWf := hWf.1)
          (hVar := hVar)
          (hLen := hLen)
          (hBound := hBound)
          (hHeap := hHeap)
          (hExt := hPrimExt))
        (hBody := fun hCrX hHeap' hEqBody' hVarBody hBoundBody =>
          hBody hCrX hHeap' hEqBody' hVarBody hBoundBody)

theorem ccExp'_bind_case_sim_of_primop_final_noAbs
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e1 : CPS.Val → CPS.Exp CPS.Val} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Bind p1 e1) (.Bind p2 e2))
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' x1)
    (hNoAbs : NoAbsPrimop p2)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2' h1 h2)
    (hBody :
      ∀ {h2' : Closed.Heap} {xv : Closed.Val},
        Cr s1' s2' x1 xv →
        HeapCr s1' s2' h1' h2' →
        CPS.ExpEquiv ((x1, G) :: Γ) (e1 x1) (e2 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1' s2'
              (CC.Full.usedE (G + 1) (e2 G))
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
              v n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval s2' h2'
            ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
            r2 ∧
          CrR s1' s2' r1 r2) :
    ∃ r2,
      Closed.Eval s2' h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1' s2' r1 r2 := by
  cases hEq with
  | EqBind _ _ _ _ _ hEqPrim hEqBody =>
      exact ccExp'_bind_case_sim_of_post_final
        (hEq := .EqBind Γ p1 p2 e1 e2 hEqPrim hEqBody)
        (hEvalP := hEvalP)
        (hWf := hWf)
        (hVar := hVar)
        (hBound := hBound)
        (hPost := ccBind_primop_correct_final_noAbs
          (hEvalP := hEvalP)
          (hNoAbs := hNoAbs)
          (hEnough := hEnough)
          (hEq := hEqPrim)
          (hWf := hWf.1)
          (hVar := hVar)
          (hLen := hLen)
          (hBound := hBound)
          (hHeap := hHeap))
        (hBody := fun hCrX hHeap' hEqBody' hVarBody hBoundBody =>
          hBody hCrX hHeap' hEqBody' hVarBody hBoundBody)

theorem ccExp'_bind_case_sim_exact_of_post
    {s1 s1' : CPS.Closures} {s2 : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e1 : CPS.Val → CPS.Exp CPS.Val} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Bind p1 e1) (.Bind p2 e2))
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' x1)
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hPost :
      PrimopExactPost s1' h1' x1
        (ccPrimop' fuel G p2 s2 hWf.1)
        h2
        (CC.Full.unmerge1 (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1) eE))
    (hBody :
      ∀ {h2' : Closed.Heap} {xv : Closed.Val},
        Cr s1' (ccPrimop' fuel G p2 s2 hWf.1).sP x1 xv →
        HeapCr s1' (ccPrimop' fuel G p2 s2 hWf.1).sP h1' h2' →
        CPS.ExpEquiv ((x1, G) :: Γ) (e1 x1) (e2 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1' (ccPrimop' fuel G p2 s2 hWf.1).sP
              (CC.Full.usedE (G + 1) (e2 G))
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
              v n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval (ccPrimop' fuel G p2 s2 hWf.1).sP h2'
            ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
            r2 ∧
          CrR s1' (ccPrimop' fuel G p2 s2 hWf.1).sP r1 r2) :
    ∃ r2,
      Closed.Eval (ccPrimop' fuel G p2 s2 hWf.1).sP h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1' (ccPrimop' fuel G p2 s2 hWf.1).sP r1 r2 := by
  rcases hPost with ⟨h2', xv, hLiftPrim, hCrX, hHeap'⟩
  let pr := ccPrimop' fuel G p2 s2 hWf.1
  let er := ccExp' fuel (G + 1) (e2 G) pr.sP hWf.2
  have hPrim :
      ∀ {r2 : Closed.Result},
        Closed.Eval pr.sP h2'
          (er.payloadE'
            (let ueBody := CC.Full.usedE (G + 1) (e2 G)
             let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
             CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
          r2 →
        Closed.Eval pr.sP h2
          ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
          r2 := by
    intro r2 hEvalBody
    exact hLiftPrim
      (k := fun x =>
        er.payloadE'
          (let ueBody := CC.Full.usedE (G + 1) (e2 G)
           let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
           CC.Full.pushEnv x (CC.Full.headFlag ueBody) eRest))
      (r := r2)
      (by simpa using hEvalBody)
  exact ccExp'_bind_case_sim_exact
    (hEq := hEq)
    (hEvalP := hEvalP)
    (hWf := hWf)
    (xv := xv)
    (hCrX := hCrX)
    (hVar := hVar)
    (hBound := hBound)
    (hPrim := hPrim)
    (hBody := fun hEqBody hVarBody hBoundBody =>
      hBody hCrX hHeap' hEqBody hVarBody hBoundBody)

theorem ccExp'_bind_case_sim_exact_of_primop
    {s1 s1' : CPS.Closures} {s2 : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e1 : CPS.Val → CPS.Exp CPS.Val} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Bind p1 e1) (.Bind p2 e2))
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' x1)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hHeap : HeapCr s1 s2 h1 h2)
    (hBody :
      ∀ {h2' : Closed.Heap} {xv : Closed.Val},
        Cr s1' (ccPrimop' fuel G p2 s2 hWf.1).sP x1 xv →
        HeapCr s1' (ccPrimop' fuel G p2 s2 hWf.1).sP h1' h2' →
        CPS.ExpEquiv ((x1, G) :: Γ) (e1 x1) (e2 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1' (ccPrimop' fuel G p2 s2 hWf.1).sP
              (CC.Full.usedE (G + 1) (e2 G))
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
              v n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval (ccPrimop' fuel G p2 s2 hWf.1).sP h2'
            ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
            r2 ∧
          CrR s1' (ccPrimop' fuel G p2 s2 hWf.1).sP r1 r2) :
    ∃ r2,
      Closed.Eval (ccPrimop' fuel G p2 s2 hWf.1).sP h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1' (ccPrimop' fuel G p2 s2 hWf.1).sP r1 r2 := by
  cases hEq with
  | EqBind _ _ _ _ _ hEqPrim hEqBody =>
      exact ccExp'_bind_case_sim_exact_of_post
        (hEq := .EqBind Γ p1 p2 e1 e2 hEqPrim hEqBody)
        (hEvalP := hEvalP)
        (hWf := hWf)
        (hVar := hVar)
        (hBound := hBound)
        (hPost := ccBind_primop_correct_exact
          (hEvalP := hEvalP)
          (hEnough := hEnough)
          (hEq := hEqPrim)
          (hWf := hWf.1)
          (hVar := hVar)
          (hLen := hLen)
          (hBound := hBound)
        (hHeap := hHeap))
        (hBody := fun hCrX hHeap' hEqBody' hVarBody hBoundBody =>
          hBody hCrX hHeap' hEqBody' hVarBody hBoundBody)

theorem ccExp'_bind_case_sim_exact_ext
    {s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h2 : Closed.Heap}
    {G : Nat}
    {fuel : Nat} {p2 : CPS.Primop Nat}
    {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {r1 : CPS.Result}
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hExt : Extends (ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).sE s2')
    (hSim :
      ∃ r2,
        Closed.Eval (ccPrimop' fuel G p2 s2 hWf.1).sP h2
          ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
          r2 ∧
        CrR s1' (ccPrimop' fuel G p2 s2 hWf.1).sP r1 r2) :
    ∃ r2,
      Closed.Eval s2' h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1' s2' r1 r2 := by
  rcases hSim with ⟨r2, hEval, hCrR⟩
  have hExt' :
      Extends (ccPrimop' fuel G p2 s2 hWf.1).sP s2' := by
    exact extends_trans
      (ccExp'_monotone fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2)
      hExt
  exact ⟨r2, eval_monotone hExt' hEval, crr_extends hCrR hExt'⟩

theorem ccExp'_bind_case_sim_exact_of_primop_ext
    {s1 s1' : CPS.Closures} {s2 s2' : Closed.Closures}
    {h1 h1' : CPS.Heap} {h2 : Closed.Heap}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {fuel : Nat} {p1 : CPS.Primop CPS.Val} {p2 : CPS.Primop Nat}
    {e1 : CPS.Val → CPS.Exp CPS.Val} {e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Bind p1 e1) (.Bind p2 e2))
    (hEvalP : CPS.EvalP s1 h1 p1 s1' h1' x1)
    (hEnough : EnoughPrimopFuel G fuel p2)
    (hWf : CC.Full.wfE G (.Bind p2 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs (CC.Full.usedP G p2) ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hExt : Extends (ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).sE s2')
    (hHeap : HeapCr s1 s2 h1 h2)
    (hBody :
      ∀ {h2' : Closed.Heap} {xv : Closed.Val},
        Cr s1' (ccPrimop' fuel G p2 s2 hWf.1).sP x1 xv →
        HeapCr s1' (ccPrimop' fuel G p2 s2 hWf.1).sP h1' h2' →
        CPS.ExpEquiv ((x1, G) :: Γ) (e1 x1) (e2 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1' (ccPrimop' fuel G p2 s2 hWf.1).sP
              (CC.Full.usedE (G + 1) (e2 G))
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
              v n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval (ccPrimop' fuel G p2 s2 hWf.1).sP h2'
            ((ccExp' fuel (G + 1) (e2 G) (ccPrimop' fuel G p2 s2 hWf.1).sP hWf.2).payloadE'
              (let ueBody := CC.Full.usedE (G + 1) (e2 G)
               let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
               CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest))
            r2 ∧
          CrR s1' (ccPrimop' fuel G p2 s2 hWf.1).sP r1 r2) :
    ∃ r2,
      Closed.Eval s2' h2
        ((ccExp' (fuel + 1) G (.Bind p2 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1' s2' r1 r2 := by
  exact ccExp'_bind_case_sim_exact_ext
    (s1' := s1')
    (s2 := s2)
    (s2' := s2')
    (h2 := h2)
    (G := G)
    (fuel := fuel)
    (p2 := p2)
    (e2 := e2)
    (eE := eE)
    (r1 := r1)
    (hWf := hWf)
    (hExt := hExt)
    (hSim := ccExp'_bind_case_sim_exact_of_primop
      (hEq := hEq)
      (hEvalP := hEvalP)
      (hEnough := hEnough)
      (hWf := hWf)
      (hVar := hVar)
      (hLen := hLen)
      (hBound := hBound)
      (hHeap := hHeap)
      (hBody := hBody))

theorem ccCase_left_body_varOkIfPresent
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {x : Nat} {e1 e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {yv : Closed.Val}
    (hCrY : Cr s1 s2 x1 yv)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs
              (CC.Full.oneFvs x G)
              (CC.Full.mergeFvs
                ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
            eE
            v
            n)
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G) :
    ∀ v n,
      (v, n) ∈ ((x1, G) :: Γ) →
      VarOkCrIfPresent s1 s2
        (CC.Full.usedE (G + 1) (e1 G))
        (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
         let ue2Body := CC.Full.usedE (G + 1) (e2 G)
         let ue1 := ue1Body.drop 1
         let ue2 := ue2Body.drop 1
         let ueRest := CC.Full.mergeFvs ue1 ue2
         let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
         let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
         CC.Full.pushEnv yv (CC.Full.headFlag ue1Body) eL0)
        v
        n := by
  let ue1Body := CC.Full.usedE (G + 1) (e1 G)
  let ue2Body := CC.Full.usedE (G + 1) (e2 G)
  let ue1 := ue1Body.drop 1
  let ue2 := ue2Body.drop 1
  let ueRest := CC.Full.mergeFvs ue1 ue2
  let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
  let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
  have hLen1Body : ue1Body.length = G + 1 := by
    simpa [ue1Body] using (CC.Full.usedE_length (G + 1) (e1 G))
  have hLen2Body : ue2Body.length = G + 1 := by
    simpa [ue2Body] using (CC.Full.usedE_length (G + 1) (e2 G))
  have hLen1 : ue1.length = G := by
    simpa [ue1, hLen1Body] using List.length_drop 1 ue1Body
  have hLen2 : ue2.length = G := by
    simpa [ue2, hLen2Body] using List.length_drop 1 ue2Body
  have hLenTail : ue1.length = ue2.length := by
    simpa [hLen1, hLen2]
  have hLenRest : ueRest.length = G := by
    calc
      ueRest.length = ue1.length := mergeFvs_length_eq (ue1 := ue1) (ue2 := ue2) hLenTail
      _ = G := hLen1
  have hLenMasks : (CC.Full.oneFvs x G).length = ueRest.length := by
    simpa [hLenRest] using (oneFvs_length x G)
  have hLeftVar :
      ∀ v n,
        (v, n) ∈ Γ →
        VarOkCrIfPresent s1 s2 ue1 eL0 v n := by
    intro v n hIn
    have hRestVar :
        VarOkCrIfPresent s1 s2 ueRest eRest v n := by
      exact varRelIfPresent_unmerge2_of_merge
        (ue1 := CC.Full.oneFvs x G)
        (ue2 := ueRest)
        (eE := eE)
        hLenMasks
        (hVar v n hIn)
    exact varRelIfPresent_unmerge1_of_merge
      (ue1 := ue1)
      (ue2 := ue2)
      (eE := eRest)
      hLenTail
      hRestVar
  have hMask :
      ue1Body = CC.Full.headFlag ue1Body :: ue1 := by
    apply fvs_eq_headFlag_cons_drop
    simpa [hLen1Body]
  intro v n hIn
  have hIn' : (v, n) ∈ ((x1, ue1.length) :: Γ) := by
    simpa [hLen1] using hIn
  have hPush :
      VarOkCrIfPresent s1 s2
        (CC.Full.headFlag ue1Body :: ue1)
        (CC.Full.pushEnv yv (CC.Full.headFlag ue1Body) eL0)
        v
        n :=
    varRelIfPresent_pushMember
      (R := Cr s1 s2)
      (ue := ue1)
      (eE := eL0)
      (Γ := Γ)
      (x1 := x1)
      (x2 := yv)
      hCrY
      hLeftVar
      (by
        intro v n hMem
        simpa [hLen1] using hBound v n hMem)
      hIn'
  have hMask' :
      CC.Full.usedE (G + 1) (e1 G) =
        CC.Full.headFlag (CC.Full.usedE (G + 1) (e1 G)) ::
          (CC.Full.usedE (G + 1) (e1 G)).drop 1 := by
    simpa [ue1Body, ue1] using hMask
  have hPush' :
      VarOkCrIfPresent s1 s2
        (CC.Full.headFlag (CC.Full.usedE (G + 1) (e1 G)) ::
          (CC.Full.usedE (G + 1) (e1 G)).drop 1)
        (CC.Full.pushEnv yv (CC.Full.headFlag (CC.Full.usedE (G + 1) (e1 G)))
          (CC.Full.unmerge1 ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
            ((CC.Full.usedE (G + 1) (e2 G)).drop 1)
            (CC.Full.unmerge2 (CC.Full.oneFvs x G)
              (CC.Full.mergeFvs ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
              eE)))
        v
        n := by
    simpa [ue1Body, ue2Body, ue1, ue2, ueRest, eRest, eL0] using hPush
  rw [hMask']
  exact hPush'

theorem ccCase_right_body_varOkIfPresent
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {G : Nat} {Γ : List (CPS.Val × Nat)}
    {x : Nat} {e1 e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {x1 : CPS.Val} {zv : Closed.Val}
    (hCrZ : Cr s1 s2 x1 zv)
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2
            (CC.Full.mergeFvs
              (CC.Full.oneFvs x G)
              (CC.Full.mergeFvs
                ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
            eE
            v
            n)
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G) :
    ∀ v n,
      (v, n) ∈ ((x1, G) :: Γ) →
      VarOkCrIfPresent s1 s2
        (CC.Full.usedE (G + 1) (e2 G))
        (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
         let ue2Body := CC.Full.usedE (G + 1) (e2 G)
         let ue1 := ue1Body.drop 1
         let ue2 := ue2Body.drop 1
         let ueRest := CC.Full.mergeFvs ue1 ue2
         let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
         let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
         CC.Full.pushEnv zv (CC.Full.headFlag ue2Body) eR0)
        v
        n := by
  let ue1Body := CC.Full.usedE (G + 1) (e1 G)
  let ue2Body := CC.Full.usedE (G + 1) (e2 G)
  let ue1 := ue1Body.drop 1
  let ue2 := ue2Body.drop 1
  let ueRest := CC.Full.mergeFvs ue1 ue2
  let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
  let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
  have hLen1Body : ue1Body.length = G + 1 := by
    simpa [ue1Body] using (CC.Full.usedE_length (G + 1) (e1 G))
  have hLen2Body : ue2Body.length = G + 1 := by
    simpa [ue2Body] using (CC.Full.usedE_length (G + 1) (e2 G))
  have hLen1 : ue1.length = G := by
    simpa [ue1, hLen1Body] using List.length_drop 1 ue1Body
  have hLen2 : ue2.length = G := by
    simpa [ue2, hLen2Body] using List.length_drop 1 ue2Body
  have hLenTail : ue1.length = ue2.length := by
    simpa [hLen1, hLen2]
  have hLenRest : ueRest.length = G := by
    calc
      ueRest.length = ue1.length := mergeFvs_length_eq (ue1 := ue1) (ue2 := ue2) hLenTail
      _ = G := hLen1
  have hLenMasks : (CC.Full.oneFvs x G).length = ueRest.length := by
    simpa [hLenRest] using (oneFvs_length x G)
  have hRightVar :
      ∀ v n,
        (v, n) ∈ Γ →
        VarOkCrIfPresent s1 s2 ue2 eR0 v n := by
    intro v n hIn
    have hRestVar :
        VarOkCrIfPresent s1 s2 ueRest eRest v n := by
      exact varRelIfPresent_unmerge2_of_merge
        (ue1 := CC.Full.oneFvs x G)
        (ue2 := ueRest)
        (eE := eE)
        hLenMasks
        (hVar v n hIn)
    exact varRelIfPresent_unmerge2_of_merge
      (ue1 := ue1)
      (ue2 := ue2)
      (eE := eRest)
      hLenTail
      hRestVar
  have hMask :
      ue2Body = CC.Full.headFlag ue2Body :: ue2 := by
    apply fvs_eq_headFlag_cons_drop
    simpa [hLen2Body]
  intro v n hIn
  have hIn' : (v, n) ∈ ((x1, ue2.length) :: Γ) := by
    simpa [hLen2] using hIn
  have hPush :
      VarOkCrIfPresent s1 s2
        (CC.Full.headFlag ue2Body :: ue2)
        (CC.Full.pushEnv zv (CC.Full.headFlag ue2Body) eR0)
        v
        n :=
    varRelIfPresent_pushMember
      (R := Cr s1 s2)
      (ue := ue2)
      (eE := eR0)
      (Γ := Γ)
      (x1 := x1)
      (x2 := zv)
      hCrZ
      hRightVar
      (by
        intro v n hMem
        simpa [hLen2] using hBound v n hMem)
      hIn'
  have hMask' :
      CC.Full.usedE (G + 1) (e2 G) =
        CC.Full.headFlag (CC.Full.usedE (G + 1) (e2 G)) ::
          (CC.Full.usedE (G + 1) (e2 G)).drop 1 := by
    simpa [ue2Body, ue2] using hMask
  have hPush' :
      VarOkCrIfPresent s1 s2
        (CC.Full.headFlag (CC.Full.usedE (G + 1) (e2 G)) ::
          (CC.Full.usedE (G + 1) (e2 G)).drop 1)
        (CC.Full.pushEnv zv (CC.Full.headFlag (CC.Full.usedE (G + 1) (e2 G)))
          (CC.Full.unmerge2 ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
            ((CC.Full.usedE (G + 1) (e2 G)).drop 1)
            (CC.Full.unmerge2 (CC.Full.oneFvs x G)
              (CC.Full.mergeFvs ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
              eE)))
        v
        n := by
    simpa [ue1Body, ue2Body, ue1, ue2, ueRest, eRest, eR0] using hPush
  rw [hMask']
  exact hPush'

theorem ccCase_left_body_env_length
    {G : Nat} {x : Nat} {e1 e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {yv : Closed.Val}
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs
            (CC.Full.oneFvs x G)
            (CC.Full.mergeFvs
              ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
              ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))) :
    (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
     let ue2Body := CC.Full.usedE (G + 1) (e2 G)
     let ue1 := ue1Body.drop 1
     let ue2 := ue2Body.drop 1
     let ueRest := CC.Full.mergeFvs ue1 ue2
     let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
     let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
     CC.Full.pushEnv yv (CC.Full.headFlag ue1Body) eL0).length =
      CC.Full.envProd (CC.Full.usedE (G + 1) (e1 G)) := by
  let ue1Body := CC.Full.usedE (G + 1) (e1 G)
  let ue2Body := CC.Full.usedE (G + 1) (e2 G)
  let ue1 := ue1Body.drop 1
  let ue2 := ue2Body.drop 1
  let ueRest := CC.Full.mergeFvs ue1 ue2
  have hLen1Body : ue1Body.length = G + 1 := by
    simpa [ue1Body] using (CC.Full.usedE_length (G + 1) (e1 G))
  have hLen2Body : ue2Body.length = G + 1 := by
    simpa [ue2Body] using (CC.Full.usedE_length (G + 1) (e2 G))
  have hLen1 : ue1.length = G := by
    simpa [ue1, hLen1Body] using List.length_drop 1 ue1Body
  have hLen2 : ue2.length = G := by
    simpa [ue2, hLen2Body] using List.length_drop 1 ue2Body
  have hLenTail : ue1.length = ue2.length := by
    simpa [hLen1, hLen2]
  have hLenRest : ueRest.length = G := by
    calc
      ueRest.length = ue1.length := mergeFvs_length_eq (ue1 := ue1) (ue2 := ue2) hLenTail
      _ = G := hLen1
  have hLenMasks : (CC.Full.oneFvs x G).length = ueRest.length := by
    simpa [hLenRest] using (oneFvs_length x G)
  have hRestLen :
      (CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE).length =
        CC.Full.envProd ueRest :=
    unmerge2_length_of_envProd_merge
      (ue1 := CC.Full.oneFvs x G)
      (ue2 := ueRest)
      (eE := eE)
      hLenMasks
      hLen
  have hLeftLen :
      (CC.Full.unmerge1 ue1 ue2 (CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE)).length =
        CC.Full.envProd ue1 :=
    unmerge1_length_of_envProd_merge
      (ue1 := ue1)
      (ue2 := ue2)
      (eE := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE)
      hLenTail
      hRestLen
  have hMask :
      ue1Body = CC.Full.headFlag ue1Body :: ue1 := by
    apply fvs_eq_headFlag_cons_drop
    simpa [hLen1Body]
  change
    (CC.Full.pushEnv yv (CC.Full.headFlag ue1Body)
      (CC.Full.unmerge1 ue1 ue2 (CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE))).length =
      CC.Full.envProd ue1Body
  rw [hMask]
  cases hHead : CC.Full.headFlag ue1Body <;>
    simp [pushEnv_length, CC.Full.envProd, CC.Full.headFlag, hHead, hLeftLen]

theorem ccCase_right_body_env_length
    {G : Nat} {x : Nat} {e1 e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {zv : Closed.Val}
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs
            (CC.Full.oneFvs x G)
            (CC.Full.mergeFvs
              ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
              ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))) :
    (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
     let ue2Body := CC.Full.usedE (G + 1) (e2 G)
     let ue1 := ue1Body.drop 1
     let ue2 := ue2Body.drop 1
     let ueRest := CC.Full.mergeFvs ue1 ue2
     let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
     let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
     CC.Full.pushEnv zv (CC.Full.headFlag ue2Body) eR0).length =
      CC.Full.envProd (CC.Full.usedE (G + 1) (e2 G)) := by
  let ue1Body := CC.Full.usedE (G + 1) (e1 G)
  let ue2Body := CC.Full.usedE (G + 1) (e2 G)
  let ue1 := ue1Body.drop 1
  let ue2 := ue2Body.drop 1
  let ueRest := CC.Full.mergeFvs ue1 ue2
  have hLen1Body : ue1Body.length = G + 1 := by
    simpa [ue1Body] using (CC.Full.usedE_length (G + 1) (e1 G))
  have hLen2Body : ue2Body.length = G + 1 := by
    simpa [ue2Body] using (CC.Full.usedE_length (G + 1) (e2 G))
  have hLen1 : ue1.length = G := by
    simpa [ue1, hLen1Body] using List.length_drop 1 ue1Body
  have hLen2 : ue2.length = G := by
    simpa [ue2, hLen2Body] using List.length_drop 1 ue2Body
  have hLenTail : ue1.length = ue2.length := by
    simpa [hLen1, hLen2]
  have hLenRest : ueRest.length = G := by
    calc
      ueRest.length = ue1.length := mergeFvs_length_eq (ue1 := ue1) (ue2 := ue2) hLenTail
      _ = G := hLen1
  have hLenMasks : (CC.Full.oneFvs x G).length = ueRest.length := by
    simpa [hLenRest] using (oneFvs_length x G)
  have hRestLen :
      (CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE).length =
        CC.Full.envProd ueRest :=
    unmerge2_length_of_envProd_merge
      (ue1 := CC.Full.oneFvs x G)
      (ue2 := ueRest)
      (eE := eE)
      hLenMasks
      hLen
  have hRightLen :
      (CC.Full.unmerge2 ue1 ue2 (CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE)).length =
        CC.Full.envProd ue2 :=
    unmerge2_length_of_envProd_merge
      (ue1 := ue1)
      (ue2 := ue2)
      (eE := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE)
      hLenTail
      hRestLen
  have hMask :
      ue2Body = CC.Full.headFlag ue2Body :: ue2 := by
    apply fvs_eq_headFlag_cons_drop
    simpa [hLen2Body]
  change
    (CC.Full.pushEnv zv (CC.Full.headFlag ue2Body)
      (CC.Full.unmerge2 ue1 ue2 (CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE))).length =
      CC.Full.envProd ue2Body
  rw [hMask]
  cases hHead : CC.Full.headFlag ue2Body <;>
    simp [pushEnv_length, CC.Full.envProd, CC.Full.headFlag, hHead, hRightLen]

theorem ccExp'_case_left_sim
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h : Closed.Heap}
    {Γ : List (CPS.Val × Nat)}
    {fuel G x : Nat} {x1 : CPS.Val}
    {e1s e2s : CPS.Val → CPS.Exp CPS.Val} {e1 e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.ECase (.VInl x1) e1s e2s) (.ECase x e1 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.mergeFvs
              (CC.Full.oneFvs x G)
              (CC.Full.mergeFvs
                ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs
            (CC.Full.oneFvs x G)
            (CC.Full.mergeFvs
              ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
              ((CC.Full.usedE (G + 1) (e2 G)).drop 1))))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hWf : CC.Full.wfE G (.ECase x e1 e2))
    (hBody :
      ∀ {yv : Closed.Val},
        Cr s1 s2' x1 yv →
        CPS.ExpEquiv ((x1, G) :: Γ) (e1s x1) (e1 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1 s2'
              (CC.Full.usedE (G + 1) (e1 G))
              (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
               let ue2Body := CC.Full.usedE (G + 1) (e2 G)
               let ue1 := ue1Body.drop 1
               let ue2 := ue2Body.drop 1
               let ueRest := CC.Full.mergeFvs ue1 ue2
               let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
               let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
               CC.Full.pushEnv yv (CC.Full.headFlag ue1Body) eL0)
              v
              n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval s2' h
            ((ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE'
              (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
               let ue2Body := CC.Full.usedE (G + 1) (e2 G)
               let ue1 := ue1Body.drop 1
               let ue2 := ue2Body.drop 1
               let ueRest := CC.Full.mergeFvs ue1 ue2
               let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
               let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
               CC.Full.pushEnv yv (CC.Full.headFlag ue1Body) eL0))
            r2 ∧
          CrR s1 s2' r1 r2) :
    ∃ r2,
      Closed.Eval s2' h
        ((ccExp' (fuel + 1) G (.ECase x e1 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1 s2' r1 r2 := by
  cases hEq with
  | EqCase _ _ _ _ _ _ _ hInX hEqL _hEqR =>
      let ueRest :=
        CC.Full.mergeFvs
          ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
          ((CC.Full.usedE (G + 1) (e2 G)).drop 1)
      have hLen1 : ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length = G := by
        have hLenBody : (CC.Full.usedE (G + 1) (e1 G)).length = G + 1 := CC.Full.usedE_length (G + 1) (e1 G)
        simpa [hLenBody] using List.length_drop 1 (CC.Full.usedE (G + 1) (e1 G))
      have hLen2 : ((CC.Full.usedE (G + 1) (e2 G)).drop 1).length = G := by
        have hLenBody : (CC.Full.usedE (G + 1) (e2 G)).length = G + 1 := CC.Full.usedE_length (G + 1) (e2 G)
        simpa [hLenBody] using List.length_drop 1 (CC.Full.usedE (G + 1) (e2 G))
      have hLenRest : ueRest.length = G := by
        have hLenTail : ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length =
            ((CC.Full.usedE (G + 1) (e2 G)).drop 1).length := by
          rw [hLen1, hLen2]
        calc
          ueRest.length = ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length := by
            dsimp [ueRest]
            exact mergeFvs_length_eq
              (ue1 := (CC.Full.usedE (G + 1) (e1 G)).drop 1)
              (ue2 := (CC.Full.usedE (G + 1) (e2 G)).drop 1)
              hLenTail
          _ = G := hLen1
      have hLtX : x < G := hBound _ _ hInX
      rcases oneE?_merge_left_exists_of_env_length_general
          (x := x)
          (G := G)
          (ue2 := ueRest)
          (eE := eE)
          hLtX
          hLenRest
          (by simpa [ueRest] using hLen) with
        ⟨wv, hLookupX⟩
      have hCrScrut :
          Cr s1 s2' (.VInl x1) wv :=
        hVar _ _ hInX _ hLookupX
      rcases cr_inl_inv hCrScrut with ⟨yv, rfl, hCrY⟩
      have hLookupX1 :
          CC.Full.oneE? x (CC.Full.oneFvs x G)
            (CC.Full.unmerge1 (CC.Full.oneFvs x G) ueRest eE) = some (.VInl yv) := by
        exact oneE?_oneFvs_unmerge1_of_merge
          (x := x)
          (G := G)
          (ue2 := ueRest)
          (eE := eE)
          (v := .VInl yv)
          hLtX
          hLenRest
          hLookupX
      have hVarBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
              VarOkCrIfPresent s1 s2'
                (CC.Full.usedE (G + 1) (e1 G))
                (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                 let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                 let ue1 := ue1Body.drop 1
                 let ue2 := ue2Body.drop 1
                 let ueRest := CC.Full.mergeFvs ue1 ue2
                 let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                 let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                 CC.Full.pushEnv yv (CC.Full.headFlag ue1Body) eL0)
                v
                n :=
        ccCase_left_body_varOkIfPresent
          (hCrY := hCrY)
          (hVar := hVar)
          (hBound := hBound)
      have hBoundBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1 :=
        ccBind_body_bound (G := G) (Γ := Γ) (x1 := x1) hBound
      rcases hBody hCrY (hEqL x1 G) hVarBody hBoundBody with ⟨r2, hEvalBody, hCrR⟩
      have hEvalCase :
          Closed.Eval s2' h
            (Closed.Exp.ECase (.VInl yv)
              (fun y =>
                let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                let ue1 := ue1Body.drop 1
                let ue2 := ue2Body.drop 1
                let ueRest := CC.Full.mergeFvs ue1 ue2
                let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
              (fun z =>
                let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                let ue1 := ue1Body.drop 1
                let ue2 := ue2Body.drop 1
                let ueRest := CC.Full.mergeFvs ue1 ue2
                let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
                  hWf.2.2).payloadE' eR))
            r2 :=
        Closed.Eval.EvalCaseL (s := s2') (h1 := h) (v := yv) (e1 := fun y =>
          let ue1Body := CC.Full.usedE (G + 1) (e1 G)
          let ue2Body := CC.Full.usedE (G + 1) (e2 G)
          let ue1 := ue1Body.drop 1
          let ue2 := ue2Body.drop 1
          let ueRest := CC.Full.mergeFvs ue1 ue2
          let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
          let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
          let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
          (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
          (e2 := fun z =>
            let ue1Body := CC.Full.usedE (G + 1) (e1 G)
            let ue2Body := CC.Full.usedE (G + 1) (e2 G)
            let ue1 := ue1Body.drop 1
            let ue2 := ue2Body.drop 1
            let ueRest := CC.Full.mergeFvs ue1 ue2
            let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
            let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
            let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
            (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
              hWf.2.2).payloadE' eR)
          (r := r2)
          hEvalBody
      refine ⟨r2, ?_, hCrR⟩
      have hEvalPayload :
          Closed.Eval s2' h
            (CC.Full.withOneE x
              (CC.Full.oneFvs x G)
              (CC.Full.unmerge1
                (CC.Full.oneFvs x G)
                (CC.Full.mergeFvs
                  ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                  ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
                eE)
              (fun xv =>
                Closed.Exp.ECase xv
                  (fun y =>
                    let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                    let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                    let ue1 := ue1Body.drop 1
                    let ue2 := ue2Body.drop 1
                    let ueRest := CC.Full.mergeFvs ue1 ue2
                    let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                    let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                    let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                    (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
                  (fun z =>
                    let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                    let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                    let ue1 := ue1Body.drop 1
                    let ue2 := ue2Body.drop 1
                    let ueRest := CC.Full.mergeFvs ue1 ue2
                    let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                    let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                    let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                    (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
                      hWf.2.2).payloadE' eR)))
            r2 :=
        withOneE_eval_of_some hLookupX1 hEvalCase
      simpa [ccExp'] using hEvalPayload

theorem ccExp'_case_left_sim_loose
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h : Closed.Heap}
    {Γ : List (CPS.Val × Nat)}
    {fuel G x : Nat} {x1 : CPS.Val}
    {e1s e2s : CPS.Val → CPS.Exp CPS.Val} {e1 e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.ECase (.VInl x1) e1s e2s) (.ECase x e1 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.mergeFvs
              (CC.Full.oneFvs x G)
              (CC.Full.mergeFvs
                ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs
            (CC.Full.oneFvs x G)
            (CC.Full.mergeFvs
              ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
              ((CC.Full.usedE (G + 1) (e2 G)).drop 1))))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hWf : CC.Full.wfE G (.ECase x e1 e2))
    (hBody :
      ∀ {yv : Closed.Val},
        Cr s1 s2' x1 yv →
        CPS.ExpEquiv ((x1, G) :: Γ) (e1s x1) (e1 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1 s2'
              (CC.Full.usedE (G + 1) (e1 G))
              (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
               let ue2Body := CC.Full.usedE (G + 1) (e2 G)
               let ue1 := ue1Body.drop 1
               let ue2 := ue2Body.drop 1
               let ueRest := CC.Full.mergeFvs ue1 ue2
               let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
               let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
               CC.Full.pushEnv yv (CC.Full.headFlag ue1Body) eL0)
              v
              n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval s2' h
            ((ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE'
              (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
               let ue2Body := CC.Full.usedE (G + 1) (e2 G)
               let ue1 := ue1Body.drop 1
               let ue2 := ue2Body.drop 1
               let ueRest := CC.Full.mergeFvs ue1 ue2
               let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
               let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
               CC.Full.pushEnv yv (CC.Full.headFlag ue1Body) eL0))
            r2 ∧
          CompRLoose r1 r2) :
    ∃ r2,
      Closed.Eval s2' h
        ((ccExp' (fuel + 1) G (.ECase x e1 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CompRLoose r1 r2 := by
  cases hEq with
  | EqCase _ _ _ _ _ _ _ hInX hEqL _hEqR =>
      let ueRest :=
        CC.Full.mergeFvs
          ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
          ((CC.Full.usedE (G + 1) (e2 G)).drop 1)
      have hLen1 : ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length = G := by
        have hLenBody : (CC.Full.usedE (G + 1) (e1 G)).length = G + 1 := CC.Full.usedE_length (G + 1) (e1 G)
        simpa [hLenBody] using List.length_drop 1 (CC.Full.usedE (G + 1) (e1 G))
      have hLen2 : ((CC.Full.usedE (G + 1) (e2 G)).drop 1).length = G := by
        have hLenBody : (CC.Full.usedE (G + 1) (e2 G)).length = G + 1 := CC.Full.usedE_length (G + 1) (e2 G)
        simpa [hLenBody] using List.length_drop 1 (CC.Full.usedE (G + 1) (e2 G))
      have hLenRest : ueRest.length = G := by
        have hLenTail : ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length =
            ((CC.Full.usedE (G + 1) (e2 G)).drop 1).length := by
          rw [hLen1, hLen2]
        calc
          ueRest.length = ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length := by
            dsimp [ueRest]
            exact mergeFvs_length_eq
              (ue1 := (CC.Full.usedE (G + 1) (e1 G)).drop 1)
              (ue2 := (CC.Full.usedE (G + 1) (e2 G)).drop 1)
              hLenTail
          _ = G := hLen1
      have hLtX : x < G := hBound _ _ hInX
      rcases oneE?_merge_left_exists_of_env_length_general
          (x := x)
          (G := G)
          (ue2 := ueRest)
          (eE := eE)
          hLtX
          hLenRest
          (by simpa [ueRest] using hLen) with
        ⟨wv, hLookupX⟩
      have hCrScrut :
          Cr s1 s2' (.VInl x1) wv :=
        hVar _ _ hInX _ hLookupX
      rcases cr_inl_inv hCrScrut with ⟨yv, rfl, hCrY⟩
      have hLookupX1 :
          CC.Full.oneE? x (CC.Full.oneFvs x G)
            (CC.Full.unmerge1 (CC.Full.oneFvs x G) ueRest eE) = some (.VInl yv) := by
        exact oneE?_oneFvs_unmerge1_of_merge
          (x := x)
          (G := G)
          (ue2 := ueRest)
          (eE := eE)
          (v := .VInl yv)
          hLtX
          hLenRest
          hLookupX
      have hVarBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
              VarOkCrIfPresent s1 s2'
                (CC.Full.usedE (G + 1) (e1 G))
                (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                 let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                 let ue1 := ue1Body.drop 1
                 let ue2 := ue2Body.drop 1
                 let ueRest := CC.Full.mergeFvs ue1 ue2
                 let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                 let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                 CC.Full.pushEnv yv (CC.Full.headFlag ue1Body) eL0)
                v
                n :=
        ccCase_left_body_varOkIfPresent
          (hCrY := hCrY)
          (hVar := hVar)
          (hBound := hBound)
      have hBoundBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1 :=
        ccBind_body_bound (G := G) (Γ := Γ) (x1 := x1) hBound
      rcases hBody hCrY (hEqL x1 G) hVarBody hBoundBody with ⟨r2, hEvalBody, hComp⟩
      have hEvalCase :
          Closed.Eval s2' h
            (Closed.Exp.ECase (.VInl yv)
              (fun y =>
                let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                let ue1 := ue1Body.drop 1
                let ue2 := ue2Body.drop 1
                let ueRest := CC.Full.mergeFvs ue1 ue2
                let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
              (fun z =>
                let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                let ue1 := ue1Body.drop 1
                let ue2 := ue2Body.drop 1
                let ueRest := CC.Full.mergeFvs ue1 ue2
                let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
                  hWf.2.2).payloadE' eR))
            r2 :=
        Closed.Eval.EvalCaseL (s := s2') (h1 := h) (v := yv) (e1 := fun y =>
          let ue1Body := CC.Full.usedE (G + 1) (e1 G)
          let ue2Body := CC.Full.usedE (G + 1) (e2 G)
          let ue1 := ue1Body.drop 1
          let ue2 := ue2Body.drop 1
          let ueRest := CC.Full.mergeFvs ue1 ue2
          let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
          let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
          let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
          (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
          (e2 := fun z =>
            let ue1Body := CC.Full.usedE (G + 1) (e1 G)
            let ue2Body := CC.Full.usedE (G + 1) (e2 G)
            let ue1 := ue1Body.drop 1
            let ue2 := ue2Body.drop 1
            let ueRest := CC.Full.mergeFvs ue1 ue2
            let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
            let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
            let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
            (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
              hWf.2.2).payloadE' eR)
          (r := r2)
          hEvalBody
      refine ⟨r2, ?_, hComp⟩
      have hEvalPayload :
          Closed.Eval s2' h
            (CC.Full.withOneE x
              (CC.Full.oneFvs x G)
              (CC.Full.unmerge1
                (CC.Full.oneFvs x G)
                (CC.Full.mergeFvs
                  ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                  ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
                eE)
              (fun xv =>
                Closed.Exp.ECase xv
                  (fun y =>
                    let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                    let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                    let ue1 := ue1Body.drop 1
                    let ue2 := ue2Body.drop 1
                    let ueRest := CC.Full.mergeFvs ue1 ue2
                    let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                    let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                    let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                    (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
                  (fun z =>
                    let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                    let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                    let ue1 := ue1Body.drop 1
                    let ue2 := ue2Body.drop 1
                    let ueRest := CC.Full.mergeFvs ue1 ue2
                    let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                    let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                    let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                    (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
                      hWf.2.2).payloadE' eR)))
            r2 :=
        withOneE_eval_of_some hLookupX1 hEvalCase
      simpa [ccExp'] using hEvalPayload

theorem ccExp'_case_right_sim
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h : Closed.Heap}
    {Γ : List (CPS.Val × Nat)}
    {fuel G x : Nat} {x1 : CPS.Val}
    {e1s e2s : CPS.Val → CPS.Exp CPS.Val} {e1 e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.ECase (.VInr x1) e1s e2s) (.ECase x e1 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.mergeFvs
              (CC.Full.oneFvs x G)
              (CC.Full.mergeFvs
                ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs
            (CC.Full.oneFvs x G)
            (CC.Full.mergeFvs
              ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
              ((CC.Full.usedE (G + 1) (e2 G)).drop 1))))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hWf : CC.Full.wfE G (.ECase x e1 e2))
    (hBody :
      ∀ {zv : Closed.Val},
        Cr s1 s2' x1 zv →
        CPS.ExpEquiv ((x1, G) :: Γ) (e2s x1) (e2 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1 s2'
              (CC.Full.usedE (G + 1) (e2 G))
              (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
               let ue2Body := CC.Full.usedE (G + 1) (e2 G)
               let ue1 := ue1Body.drop 1
               let ue2 := ue2Body.drop 1
               let ueRest := CC.Full.mergeFvs ue1 ue2
               let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
               let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
               CC.Full.pushEnv zv (CC.Full.headFlag ue2Body) eR0)
              v
              n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval s2' h
            ((ccExp' fuel (G + 1) (e2 G)
                (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE hWf.2.2).payloadE'
              (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
               let ue2Body := CC.Full.usedE (G + 1) (e2 G)
               let ue1 := ue1Body.drop 1
               let ue2 := ue2Body.drop 1
               let ueRest := CC.Full.mergeFvs ue1 ue2
               let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
               let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
               CC.Full.pushEnv zv (CC.Full.headFlag ue2Body) eR0))
            r2 ∧
          CrR s1 s2' r1 r2) :
    ∃ r2,
      Closed.Eval s2' h
        ((ccExp' (fuel + 1) G (.ECase x e1 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CrR s1 s2' r1 r2 := by
  cases hEq with
  | EqCase _ _ _ _ _ _ _ hInX _hEqL hEqR =>
      let ueRest :=
        CC.Full.mergeFvs
          ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
          ((CC.Full.usedE (G + 1) (e2 G)).drop 1)
      have hLen1 : ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length = G := by
        have hLenBody : (CC.Full.usedE (G + 1) (e1 G)).length = G + 1 := CC.Full.usedE_length (G + 1) (e1 G)
        simpa [hLenBody] using List.length_drop 1 (CC.Full.usedE (G + 1) (e1 G))
      have hLen2 : ((CC.Full.usedE (G + 1) (e2 G)).drop 1).length = G := by
        have hLenBody : (CC.Full.usedE (G + 1) (e2 G)).length = G + 1 := CC.Full.usedE_length (G + 1) (e2 G)
        simpa [hLenBody] using List.length_drop 1 (CC.Full.usedE (G + 1) (e2 G))
      have hLenRest : ueRest.length = G := by
        have hLenTail : ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length =
            ((CC.Full.usedE (G + 1) (e2 G)).drop 1).length := by
          rw [hLen1, hLen2]
        calc
          ueRest.length = ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length := by
            dsimp [ueRest]
            exact mergeFvs_length_eq
              (ue1 := (CC.Full.usedE (G + 1) (e1 G)).drop 1)
              (ue2 := (CC.Full.usedE (G + 1) (e2 G)).drop 1)
              hLenTail
          _ = G := hLen1
      have hLtX : x < G := hBound _ _ hInX
      rcases oneE?_merge_left_exists_of_env_length_general
          (x := x)
          (G := G)
          (ue2 := ueRest)
          (eE := eE)
          hLtX
          hLenRest
          (by simpa [ueRest] using hLen) with
        ⟨wv, hLookupX⟩
      have hCrScrut :
          Cr s1 s2' (.VInr x1) wv :=
        hVar _ _ hInX _ hLookupX
      rcases cr_inr_inv hCrScrut with ⟨zv, rfl, hCrZ⟩
      have hLookupX1 :
          CC.Full.oneE? x (CC.Full.oneFvs x G)
            (CC.Full.unmerge1 (CC.Full.oneFvs x G) ueRest eE) = some (.VInr zv) := by
        exact oneE?_oneFvs_unmerge1_of_merge
          (x := x)
          (G := G)
          (ue2 := ueRest)
          (eE := eE)
          (v := .VInr zv)
          hLtX
          hLenRest
          hLookupX
      have hVarBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
              VarOkCrIfPresent s1 s2'
                (CC.Full.usedE (G + 1) (e2 G))
                (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                 let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                 let ue1 := ue1Body.drop 1
                 let ue2 := ue2Body.drop 1
                 let ueRest := CC.Full.mergeFvs ue1 ue2
                 let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                 let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                 CC.Full.pushEnv zv (CC.Full.headFlag ue2Body) eR0)
                v
                n :=
        ccCase_right_body_varOkIfPresent
          (hCrZ := hCrZ)
          (hVar := hVar)
          (hBound := hBound)
      have hBoundBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1 :=
        ccBind_body_bound (G := G) (Γ := Γ) (x1 := x1) hBound
      rcases hBody hCrZ (hEqR x1 G) hVarBody hBoundBody with ⟨r2, hEvalBody, hCrR⟩
      have hEvalCase :
          Closed.Eval s2' h
            (Closed.Exp.ECase (.VInr zv)
              (fun y =>
                let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                let ue1 := ue1Body.drop 1
                let ue2 := ue2Body.drop 1
                let ueRest := CC.Full.mergeFvs ue1 ue2
                let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
              (fun z =>
                let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                let ue1 := ue1Body.drop 1
                let ue2 := ue2Body.drop 1
                let ueRest := CC.Full.mergeFvs ue1 ue2
                let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
                  hWf.2.2).payloadE' eR))
            r2 :=
        Closed.Eval.EvalCaseR (s := s2') (h1 := h) (v := zv) (e1 := fun y =>
          let ue1Body := CC.Full.usedE (G + 1) (e1 G)
          let ue2Body := CC.Full.usedE (G + 1) (e2 G)
          let ue1 := ue1Body.drop 1
          let ue2 := ue2Body.drop 1
          let ueRest := CC.Full.mergeFvs ue1 ue2
          let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
          let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
          let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
          (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
          (e2 := fun z =>
            let ue1Body := CC.Full.usedE (G + 1) (e1 G)
            let ue2Body := CC.Full.usedE (G + 1) (e2 G)
            let ue1 := ue1Body.drop 1
            let ue2 := ue2Body.drop 1
            let ueRest := CC.Full.mergeFvs ue1 ue2
            let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
            let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
            let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
            (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
              hWf.2.2).payloadE' eR)
          (r := r2)
          hEvalBody
      refine ⟨r2, ?_, hCrR⟩
      have hEvalPayload :
          Closed.Eval s2' h
            (CC.Full.withOneE x
              (CC.Full.oneFvs x G)
              (CC.Full.unmerge1
                (CC.Full.oneFvs x G)
                (CC.Full.mergeFvs
                  ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                  ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
                eE)
              (fun xv =>
                Closed.Exp.ECase xv
                  (fun y =>
                    let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                    let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                    let ue1 := ue1Body.drop 1
                    let ue2 := ue2Body.drop 1
                    let ueRest := CC.Full.mergeFvs ue1 ue2
                    let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                    let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                    let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                    (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
                  (fun z =>
                    let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                    let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                    let ue1 := ue1Body.drop 1
                    let ue2 := ue2Body.drop 1
                    let ueRest := CC.Full.mergeFvs ue1 ue2
                    let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                    let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                    let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                    (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
                      hWf.2.2).payloadE' eR)))
            r2 :=
        withOneE_eval_of_some hLookupX1 hEvalCase
      simpa [ccExp'] using hEvalPayload

theorem ccExp'_case_right_sim_loose
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h : Closed.Heap}
    {Γ : List (CPS.Val × Nat)}
    {fuel G x : Nat} {x1 : CPS.Val}
    {e1s e2s : CPS.Val → CPS.Exp CPS.Val} {e1 e2 : Nat → CPS.Exp Nat}
    {eE : List Closed.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.ECase (.VInr x1) e1s e2s) (.ECase x e1 e2))
    (hVar :
      ∀ v n,
        (v, n) ∈ Γ →
          VarOkCrIfPresent s1 s2'
            (CC.Full.mergeFvs
              (CC.Full.oneFvs x G)
              (CC.Full.mergeFvs
                ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                ((CC.Full.usedE (G + 1) (e2 G)).drop 1)))
            eE
            v
            n)
    (hLen :
      eE.length =
        CC.Full.envProd
          (CC.Full.mergeFvs
            (CC.Full.oneFvs x G)
            (CC.Full.mergeFvs
              ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
              ((CC.Full.usedE (G + 1) (e2 G)).drop 1))))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hWf : CC.Full.wfE G (.ECase x e1 e2))
    (hBody :
      ∀ {zv : Closed.Val},
        Cr s1 s2' x1 zv →
        CPS.ExpEquiv ((x1, G) :: Γ) (e2s x1) (e2 G) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            VarOkCrIfPresent s1 s2'
              (CC.Full.usedE (G + 1) (e2 G))
              (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
               let ue2Body := CC.Full.usedE (G + 1) (e2 G)
               let ue1 := ue1Body.drop 1
               let ue2 := ue2Body.drop 1
               let ueRest := CC.Full.mergeFvs ue1 ue2
               let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
               let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
               CC.Full.pushEnv zv (CC.Full.headFlag ue2Body) eR0)
              v
              n) →
        (∀ v n,
          (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1) →
        ∃ r2,
          Closed.Eval s2' h
            ((ccExp' fuel (G + 1) (e2 G)
                (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE hWf.2.2).payloadE'
              (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
               let ue2Body := CC.Full.usedE (G + 1) (e2 G)
               let ue1 := ue1Body.drop 1
               let ue2 := ue2Body.drop 1
               let ueRest := CC.Full.mergeFvs ue1 ue2
               let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
               let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
               CC.Full.pushEnv zv (CC.Full.headFlag ue2Body) eR0))
            r2 ∧
          CompRLoose r1 r2) :
    ∃ r2,
      Closed.Eval s2' h
        ((ccExp' (fuel + 1) G (.ECase x e1 e2) s2 hWf).payloadE' eE)
        r2 ∧
      CompRLoose r1 r2 := by
  cases hEq with
  | EqCase _ _ _ _ _ _ _ hInX _hEqL hEqR =>
      let ueRest :=
        CC.Full.mergeFvs
          ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
          ((CC.Full.usedE (G + 1) (e2 G)).drop 1)
      have hLen1 : ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length = G := by
        have hLenBody : (CC.Full.usedE (G + 1) (e1 G)).length = G + 1 := CC.Full.usedE_length (G + 1) (e1 G)
        simpa [hLenBody] using List.length_drop 1 (CC.Full.usedE (G + 1) (e1 G))
      have hLen2 : ((CC.Full.usedE (G + 1) (e2 G)).drop 1).length = G := by
        have hLenBody : (CC.Full.usedE (G + 1) (e2 G)).length = G + 1 := CC.Full.usedE_length (G + 1) (e2 G)
        simpa [hLenBody] using List.length_drop 1 (CC.Full.usedE (G + 1) (e2 G))
      have hLenRest : ueRest.length = G := by
        have hLenTail : ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length =
            ((CC.Full.usedE (G + 1) (e2 G)).drop 1).length := by
          rw [hLen1, hLen2]
        calc
          ueRest.length = ((CC.Full.usedE (G + 1) (e1 G)).drop 1).length := by
            dsimp [ueRest]
            exact mergeFvs_length_eq
              (ue1 := (CC.Full.usedE (G + 1) (e1 G)).drop 1)
              (ue2 := (CC.Full.usedE (G + 1) (e2 G)).drop 1)
              hLenTail
          _ = G := hLen1
      have hLtX : x < G := hBound _ _ hInX
      rcases oneE?_merge_left_exists_of_env_length_general
          (x := x)
          (G := G)
          (ue2 := ueRest)
          (eE := eE)
          hLtX
          hLenRest
          (by simpa [ueRest] using hLen) with
        ⟨wv, hLookupX⟩
      have hCrScrut :
          Cr s1 s2' (.VInr x1) wv :=
        hVar _ _ hInX _ hLookupX
      rcases cr_inr_inv hCrScrut with ⟨zv, rfl, hCrZ⟩
      have hLookupX1 :
          CC.Full.oneE? x (CC.Full.oneFvs x G)
            (CC.Full.unmerge1 (CC.Full.oneFvs x G) ueRest eE) = some (.VInr zv) := by
        exact oneE?_oneFvs_unmerge1_of_merge
          (x := x)
          (G := G)
          (ue2 := ueRest)
          (eE := eE)
          (v := .VInr zv)
          hLtX
          hLenRest
          hLookupX
      have hVarBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
              VarOkCrIfPresent s1 s2'
                (CC.Full.usedE (G + 1) (e2 G))
                (let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                 let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                 let ue1 := ue1Body.drop 1
                 let ue2 := ue2Body.drop 1
                 let ueRest := CC.Full.mergeFvs ue1 ue2
                 let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                 let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                 CC.Full.pushEnv zv (CC.Full.headFlag ue2Body) eR0)
                v
                n :=
        ccCase_right_body_varOkIfPresent
          (hCrZ := hCrZ)
          (hVar := hVar)
          (hBound := hBound)
      have hBoundBody :
          ∀ v n,
            (v, n) ∈ ((x1, G) :: Γ) →
            n < G + 1 :=
        ccBind_body_bound (G := G) (Γ := Γ) (x1 := x1) hBound
      rcases hBody hCrZ (hEqR x1 G) hVarBody hBoundBody with ⟨r2, hEvalBody, hComp⟩
      have hEvalCase :
          Closed.Eval s2' h
            (Closed.Exp.ECase (.VInr zv)
              (fun y =>
                let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                let ue1 := ue1Body.drop 1
                let ue2 := ue2Body.drop 1
                let ueRest := CC.Full.mergeFvs ue1 ue2
                let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
              (fun z =>
                let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                let ue1 := ue1Body.drop 1
                let ue2 := ue2Body.drop 1
                let ueRest := CC.Full.mergeFvs ue1 ue2
                let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
                  hWf.2.2).payloadE' eR))
            r2 :=
        Closed.Eval.EvalCaseR (s := s2') (h1 := h) (v := zv) (e1 := fun y =>
          let ue1Body := CC.Full.usedE (G + 1) (e1 G)
          let ue2Body := CC.Full.usedE (G + 1) (e2 G)
          let ue1 := ue1Body.drop 1
          let ue2 := ue2Body.drop 1
          let ueRest := CC.Full.mergeFvs ue1 ue2
          let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
          let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
          let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
          (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
          (e2 := fun z =>
            let ue1Body := CC.Full.usedE (G + 1) (e1 G)
            let ue2Body := CC.Full.usedE (G + 1) (e2 G)
            let ue1 := ue1Body.drop 1
            let ue2 := ue2Body.drop 1
            let ueRest := CC.Full.mergeFvs ue1 ue2
            let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
            let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
            let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
            (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
              hWf.2.2).payloadE' eR)
          (r := r2)
          hEvalBody
      refine ⟨r2, ?_, hComp⟩
      have hEvalPayload :
          Closed.Eval s2' h
            (CC.Full.withOneE x
              (CC.Full.oneFvs x G)
              (CC.Full.unmerge1
                (CC.Full.oneFvs x G)
                (CC.Full.mergeFvs
                  ((CC.Full.usedE (G + 1) (e1 G)).drop 1)
                  ((CC.Full.usedE (G + 1) (e2 G)).drop 1))
                eE)
              (fun xv =>
                Closed.Exp.ECase xv
                  (fun y =>
                    let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                    let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                    let ue1 := ue1Body.drop 1
                    let ue2 := ue2Body.drop 1
                    let ueRest := CC.Full.mergeFvs ue1 ue2
                    let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                    let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                    let eL := CC.Full.pushEnv y (CC.Full.headFlag ue1Body) eL0
                    (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).payloadE' eL)
                  (fun z =>
                    let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                    let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                    let ue1 := ue1Body.drop 1
                    let ue2 := ue2Body.drop 1
                    let ueRest := CC.Full.mergeFvs ue1 ue2
                    let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                    let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                    let eR := CC.Full.pushEnv z (CC.Full.headFlag ue2Body) eR0
                    (ccExp' fuel (G + 1) (e2 G) (ccExp' fuel (G + 1) (e1 G) s2 hWf.2.1).sE
                      hWf.2.2).payloadE' eR)))
            r2 :=
        withOneE_eval_of_some hLookupX1 hEvalCase
      simpa [ccExp'] using hEvalPayload

theorem ccCont_body_varOkIfPresent
    {s1 : CPS.Closures} {s2 : Closed.Closures}
    {l1 G : Nat} {Γ : List (CPS.Val × Nat)}
    {f1 : CPS.Closure} {f2 : Nat → Nat → CPS.Exp Nat}
    {er : Ecl'} {eE : List Closed.Val} {x1 : CPS.Val} {xv : Closed.Val}
    (hLookup : CPS.lookupClosure? s1 l1 = some f1)
    (hEq :
      ∀ F1 F2 y1 y2,
        CPS.ExpEquiv ((F1, F2) :: (y1, y2) :: Γ) (f1 F1 y1) (f2 F2 y2))
    (hEnv : CrEnv s1 s2 (ccContMask G f2) eE Γ)
    (hLen : eE.length = CC.Full.envProd (ccContMask G f2))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hStore : Extends (ccContClosure G f2 er :: er.sE) s2)
    (hCrF : Cr s1 s2 (.VCont l1) (ccContVal G f2 er eE))
    (hCrX : Cr s1 s2 x1 xv) :
    ∀ v n,
      (v, n) ∈ ((.VCont l1, G + 1) :: (x1, G) :: Γ) →
      VarOkCrIfPresent s1 s2
        (CC.Full.usedE (G + 2) (ccContBody G f2))
        (let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
         let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE
         CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg)
        v n := by
  let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
  let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE
  have hLenBody : bodyUsed.length = G + 2 := by
    simpa [bodyUsed, ccContBody] using (CC.Full.usedE_length (G + 2) (f2 (G + 1) G))
  have hLenDrop1 : (bodyUsed.drop 1).length = G + 1 := by
    simpa [hLenBody] using List.length_drop 1 bodyUsed
  have hLenDrop2 : (bodyUsed.drop 2).length = G := by
    simpa [hLenBody] using List.length_drop 2 bodyUsed
  have hMaskDrop1 :
      bodyUsed.drop 1 =
        CC.Full.headFlag (bodyUsed.drop 1) :: bodyUsed.drop 2 := by
    apply fvs_drop1_eq_headFlag_cons_drop2
    simpa [hLenBody]
  have hMaskBody :
      bodyUsed = CC.Full.headFlag bodyUsed :: bodyUsed.drop 1 := by
    apply fvs_eq_headFlag_cons_drop
    simpa [hLenBody]
  have hTailVar :
      ∀ v n, (v, n) ∈ Γ →
        VarOkCrIfPresent s1 s2 (ccContMask G f2) eE v n := by
    intro v n hIn
    exact crEnv_mem_ifPresent hEnv hIn
  have hArgVar :
      ∀ v n, (v, n) ∈ (x1, G) :: Γ →
        VarOkCrIfPresent s1 s2 (bodyUsed.drop 1) eWithArg v n := by
    intro v n hIn
    have hIn' : (v, n) ∈ ((x1, (bodyUsed.drop 2).length) :: Γ) := by
      simpa [hLenDrop2] using hIn
    have hPush :
        VarOkCrIfPresent s1 s2
          (CC.Full.headFlag (bodyUsed.drop 1) :: bodyUsed.drop 2)
          eWithArg
          v
          n :=
      varRelIfPresent_pushMember
        (R := Cr s1 s2)
        (ue := bodyUsed.drop 2)
        (eE := eE)
        (Γ := Γ)
        (x1 := x1)
        (x2 := xv)
        hCrX
        (by
          intro v n hMem
          simpa [bodyUsed, ccContMask] using hTailVar v n hMem)
        (by
          intro v n hMem
          have hLt : n < G := hBound v n hMem
          simpa [hLenDrop2] using hLt)
        hIn'
    rw [hMaskDrop1]
    exact hPush
  intro v n hIn
  have hIn' : (v, n) ∈ ((.VCont l1, (bodyUsed.drop 1).length) :: (x1, G) :: Γ) := by
    simpa [List.length_drop, hLenBody] using hIn
  have hPush :
      VarOkCrIfPresent s1 s2
        (CC.Full.headFlag bodyUsed :: bodyUsed.drop 1)
        (CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg)
        v
        n :=
    varRelIfPresent_pushMember
      (R := Cr s1 s2)
      (ue := bodyUsed.drop 1)
      (eE := eWithArg)
      (Γ := (x1, G) :: Γ)
      (x1 := .VCont l1)
      (x2 := ccContVal G f2 er eE)
      hCrF
      hArgVar
      (by
        intro v n hMem
        simp at hMem
        rcases hMem with hEqMem | hMem
        · rcases hEqMem with ⟨rfl, rfl⟩
          simpa [List.length_drop, hLenBody] using (Nat.lt_succ_self G)
        · have hLt : n < G := hBound v n hMem
          have hLt' : n < G + 1 := Nat.lt_trans hLt (Nat.lt_succ_self G)
          simpa [List.length_drop, hLenBody] using hLt')
      hIn'
  have hPush' :
      VarOkCrIfPresent s1 s2
        bodyUsed
        (CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg)
        v
        n := by
    rw [hMaskBody]
    exact hPush
  simpa [bodyUsed, eWithArg] using hPush'

theorem ccCont_body_bound
    {l1 G : Nat} {Γ : List (CPS.Val × Nat)} {x1 : CPS.Val}
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G) :
    ∀ v n,
      (v, n) ∈ ((.VCont l1, G + 1) :: (x1, G) :: Γ) →
      n < G + 2 := by
  intro v n hIn
  simp at hIn
  rcases hIn with hEq | hRest
  · rcases hEq with ⟨rfl, rfl⟩
    exact Nat.lt_succ_self (G + 1)
  · rcases hRest with hEq | hIn
    · rcases hEq with ⟨rfl, rfl⟩
      exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    · exact Nat.lt_trans (hBound _ _ hIn)
          (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))

theorem ccCont_body_env_length
    {G : Nat} {f2 : Nat → Nat → CPS.Exp Nat}
    {er : Ecl'} {eE : List Closed.Val} {xv : Closed.Val}
    (hLen : eE.length = CC.Full.envProd (ccContMask G f2)) :
    (let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
     let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE
     CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg).length =
      CC.Full.envProd (CC.Full.usedE (G + 2) (ccContBody G f2)) := by
  let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
  have hLenBody : bodyUsed.length = G + 2 := by
    simpa [bodyUsed, ccContBody] using (CC.Full.usedE_length (G + 2) (f2 (G + 1) G))
  have hMaskDrop1 :
      bodyUsed.drop 1 =
        CC.Full.headFlag (bodyUsed.drop 1) :: bodyUsed.drop 2 := by
    apply fvs_drop1_eq_headFlag_cons_drop2
    simpa [hLenBody]
  have hMaskBody :
      bodyUsed = CC.Full.headFlag bodyUsed :: bodyUsed.drop 1 := by
    apply fvs_eq_headFlag_cons_drop
    simpa [hLenBody]
  have hArgLen :
      (CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE).length =
        CC.Full.envProd (bodyUsed.drop 1) := by
    rw [hMaskDrop1]
    cases hHead1 : CC.Full.headFlag (bodyUsed.drop 1) <;>
      simpa [pushEnv_length, CC.Full.envProd, CC.Full.headFlag, hLen, ccContMask, bodyUsed, hHead1]
  change
    (CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed)
      (CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE)).length =
      CC.Full.envProd bodyUsed
  rw [hMaskBody]
  cases hHead0 : CC.Full.headFlag bodyUsed <;>
    simpa [List.tail, pushEnv_length, CC.Full.envProd, CC.Full.headFlag] using hArgLen

theorem ccCont_call_of_body
    {s2 : Closed.Closures} {h : Closed.Heap} {r : Closed.Result}
    {G : Nat} {f2 : Nat → Nat → CPS.Exp Nat}
    {er : Ecl'} {eE : List Closed.Val} {xv : Closed.Val}
    (hLen : eE.length = CC.Full.envProd (ccContMask G f2))
    (hStore : Extends (ccContClosure G f2 er :: er.sE) s2)
    (hBody :
      Closed.Eval s2 h
        (er.payloadE'
          (let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
           let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE
           CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg))
        r) :
    Closed.Eval s2 h
      (Closed.Exp.Call (Closed.Val.VCont er.sE.length)
        (Closed.Val.VPair (envTuple (ccContMask G f2) eE) xv))
      r := by
  let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
  let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE
  have hLookupBase :
      Closed.lookupRev? (ccContClosure G f2 er :: er.sE) er.sE.length = some (ccContClosure G f2 er) := by
    simp [Closed.lookupRev?]
  have hLookup :
      Closed.lookupRev? s2 er.sE.length = some (ccContClosure G f2 er) :=
    hStore _ _ hLookupBase
  have hSupply :
      Closed.Eval s2 h
        (CC.Full.supplyEnv (ccContMask G f2) (envTuple (ccContMask G f2) eE) (fun eEnv =>
          let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
          let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
          let eWithF := CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg
          er.payloadE' eWithF))
        r := by
    simpa [bodyUsed, eWithArg] using
      (supplyEnv_correct s2 h r (ccContMask G f2) eE
        (fun eEnv =>
          let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
          let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
          let eWithF := CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg
          er.payloadE' eWithF)
        hLen
        hBody)
  have hPair :
      Closed.Eval s2 h
        (Closed.Exp.Bind
          (Closed.Primop.Pair (envTuple (ccContMask G f2) eE) (Closed.Val.VCont er.sE.length))
          (fun F' =>
            CC.Full.supplyEnv (ccContMask G f2) (envTuple (ccContMask G f2) eE) (fun eEnv =>
              let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
              let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
              let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
              er.payloadE' eWithF)))
        r := by
    exact Closed.Eval.EvalBind
      (s := s2)
      (h1 := h)
      (p := Closed.Primop.Pair (envTuple (ccContMask G f2) eE) (Closed.Val.VCont er.sE.length))
      (e := fun F' =>
        CC.Full.supplyEnv (ccContMask G f2) (envTuple (ccContMask G f2) eE) (fun eEnv =>
          let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
          let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
          let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
          er.payloadE' eWithF))
      (h2 := h)
      (v1 := ccContVal G f2 er eE)
      (v2 := r)
      (Closed.EvalP.EvalPair (h := h) (envTuple (ccContMask G f2) eE) (Closed.Val.VCont er.sE.length))
      (by simpa [ccContVal] using hSupply)
  have hSnd :
      Closed.Eval s2 h
        (Closed.Exp.Bind
          (Closed.Primop.ESnd (Closed.Val.VPair (envTuple (ccContMask G f2) eE) xv))
          (fun arg =>
            Closed.Exp.Bind
              (Closed.Primop.Pair (envTuple (ccContMask G f2) eE) (Closed.Val.VCont er.sE.length))
              (fun F' =>
                CC.Full.supplyEnv (ccContMask G f2) (envTuple (ccContMask G f2) eE) (fun eEnv =>
                  let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
                  let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                  let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                  er.payloadE' eWithF))))
        r := by
    exact Closed.Eval.EvalBind
      (s := s2)
      (h1 := h)
      (p := Closed.Primop.ESnd (Closed.Val.VPair (envTuple (ccContMask G f2) eE) xv))
      (e := fun arg =>
        Closed.Exp.Bind
          (Closed.Primop.Pair (envTuple (ccContMask G f2) eE) (Closed.Val.VCont er.sE.length))
          (fun F' =>
            CC.Full.supplyEnv (ccContMask G f2) (envTuple (ccContMask G f2) eE) (fun eEnv =>
              let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
              let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
              let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
              er.payloadE' eWithF)))
      (h2 := h)
      (v1 := xv)
      (v2 := r)
      (Closed.EvalP.EvalSnd (h := h) (envTuple (ccContMask G f2) eE) xv)
      hPair
  have hClosure :
      Closed.Eval s2 h
        (ccContClosure G f2 er (.VCont er.sE.length)
          (Closed.Val.VPair (envTuple (ccContMask G f2) eE) xv))
        r := by
    exact Closed.Eval.EvalBind
      (s := s2)
      (h1 := h)
      (p := Closed.Primop.EFst (Closed.Val.VPair (envTuple (ccContMask G f2) eE) xv))
      (e := fun veE =>
        Closed.Exp.Bind
          (Closed.Primop.ESnd (Closed.Val.VPair (envTuple (ccContMask G f2) eE) xv))
          (fun arg =>
            Closed.Exp.Bind
              (Closed.Primop.Pair veE (Closed.Val.VCont er.sE.length))
              (fun F' =>
                CC.Full.supplyEnv (ccContMask G f2) veE (fun eEnv =>
                  let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
                  let eWithArg := CC.Full.pushEnv arg (CC.Full.headFlag (bodyUsed.drop 1)) eEnv
                  let eWithF := CC.Full.pushEnv F' (CC.Full.headFlag bodyUsed) eWithArg
                  er.payloadE' eWithF))))
      (h2 := h)
      (v1 := envTuple (ccContMask G f2) eE)
      (v2 := r)
      (Closed.EvalP.EvalFst (h := h) (envTuple (ccContMask G f2) eE) xv)
      hSnd
  exact Closed.Eval.EvalApp
    (s := s2)
    (h1 := h)
    (l := er.sE.length)
    (v := Closed.Val.VPair (envTuple (ccContMask G f2) eE) xv)
    (f := ccContClosure G f2 er)
    (r := r)
    hLookup
    hClosure

theorem ccExp'_call_body_sim
    {s1 : CPS.Closures} {s2' : Closed.Closures}
    {h : Closed.Heap}
    {l1 G : Nat} {Γ : List (CPS.Val × Nat)}
    {f1 : CPS.Closure} {f2 : Nat → Nat → CPS.Exp Nat}
    {er : Ecl'} {eE : List Closed.Val} {x1 : CPS.Val} {xv : Closed.Val}
    {r1 : CPS.Result}
    (hLookup : CPS.lookupClosure? s1 l1 = some f1)
    (hEq :
      ∀ F1 F2 y1 y2,
        CPS.ExpEquiv ((F1, F2) :: (y1, y2) :: Γ) (f1 F1 y1) (f2 F2 y2))
    (hEnv : CrEnv s1 s2' (ccContMask G f2) eE Γ)
    (hLen : eE.length = CC.Full.envProd (ccContMask G f2))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hStore : Extends (ccContClosure G f2 er :: er.sE) s2')
    (hCrF : Cr s1 s2' (.VCont l1) (ccContVal G f2 er eE))
    (hCrX : Cr s1 s2' x1 xv)
    (hBody :
      (∀ v n,
        (v, n) ∈ ((.VCont l1, G + 1) :: (x1, G) :: Γ) →
          VarOkCrIfPresent s1 s2'
            (CC.Full.usedE (G + 2) (ccContBody G f2))
            (let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
             let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE
             CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg)
            v n) →
      (∀ v n,
        (v, n) ∈ ((.VCont l1, G + 1) :: (x1, G) :: Γ) →
          n < G + 2) →
      ∃ r2,
        Closed.Eval s2' h
          (er.payloadE'
            (let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
             let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE
             CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg))
          r2 ∧
        CrR s1 s2' r1 r2) :
    ∃ r2,
      Closed.Eval s2' h
        (Closed.Exp.Call (Closed.Val.VCont er.sE.length)
          (Closed.Val.VPair (envTuple (ccContMask G f2) eE) xv))
        r2 ∧
      CrR s1 s2' r1 r2 := by
  have hVarBody :
      ∀ v n,
        (v, n) ∈ ((.VCont l1, G + 1) :: (x1, G) :: Γ) →
          VarOkCrIfPresent s1 s2'
            (CC.Full.usedE (G + 2) (ccContBody G f2))
            (let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
             let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE
             CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg)
            v n :=
    ccCont_body_varOkIfPresent hLookup hEq hEnv hLen hBound hStore hCrF hCrX
  have hBoundBody :
      ∀ v n,
        (v, n) ∈ ((.VCont l1, G + 1) :: (x1, G) :: Γ) →
          n < G + 2 :=
    ccCont_body_bound hBound
  rcases hBody hVarBody hBoundBody with ⟨r2, hEvalBody, hCrR⟩
  refine ⟨r2, ?_, hCrR⟩
  exact ccCont_call_of_body hLen hStore hEvalBody

theorem ccExp'_call_body_sim_loose
    {s1 : CPS.Closures} {s2' : Closed.Closures}
    {h : Closed.Heap}
    {l1 G : Nat} {Γ : List (CPS.Val × Nat)}
    {f1 : CPS.Closure} {f2 : Nat → Nat → CPS.Exp Nat}
    {er : Ecl'} {eE : List Closed.Val} {x1 : CPS.Val} {xv : Closed.Val}
    {r1 : CPS.Result}
    (hLookup : CPS.lookupClosure? s1 l1 = some f1)
    (hEq :
      ∀ F1 F2 y1 y2,
        CPS.ExpEquiv ((F1, F2) :: (y1, y2) :: Γ) (f1 F1 y1) (f2 F2 y2))
    (hEnv : CrEnv s1 s2' (ccContMask G f2) eE Γ)
    (hLen : eE.length = CC.Full.envProd (ccContMask G f2))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hStore : Extends (ccContClosure G f2 er :: er.sE) s2')
    (hCrF : Cr s1 s2' (.VCont l1) (ccContVal G f2 er eE))
    (hCrX : Cr s1 s2' x1 xv)
    (hBody :
      (∀ v n,
        (v, n) ∈ ((.VCont l1, G + 1) :: (x1, G) :: Γ) →
          VarOkCrIfPresent s1 s2'
            (CC.Full.usedE (G + 2) (ccContBody G f2))
            (let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
             let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE
             CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg)
            v n) →
      (∀ v n,
        (v, n) ∈ ((.VCont l1, G + 1) :: (x1, G) :: Γ) →
          n < G + 2) →
      ∃ r2,
        Closed.Eval s2' h
          (er.payloadE'
            (let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
             let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE
             CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg))
          r2 ∧
        CompRLoose r1 r2) :
    ∃ r2,
      Closed.Eval s2' h
        (Closed.Exp.Call (Closed.Val.VCont er.sE.length)
          (Closed.Val.VPair (envTuple (ccContMask G f2) eE) xv))
        r2 ∧
      CompRLoose r1 r2 := by
  have hVarBody :
      ∀ v n,
        (v, n) ∈ ((.VCont l1, G + 1) :: (x1, G) :: Γ) →
          VarOkCrIfPresent s1 s2'
            (CC.Full.usedE (G + 2) (ccContBody G f2))
            (let bodyUsed := CC.Full.usedE (G + 2) (ccContBody G f2)
             let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE
             CC.Full.pushEnv (ccContVal G f2 er eE) (CC.Full.headFlag bodyUsed) eWithArg)
            v n :=
    ccCont_body_varOkIfPresent hLookup hEq hEnv hLen hBound hStore hCrF hCrX
  have hBoundBody :
      ∀ v n,
        (v, n) ∈ ((.VCont l1, G + 1) :: (x1, G) :: Γ) →
          n < G + 2 :=
    ccCont_body_bound hBound
  rcases hBody hVarBody hBoundBody with ⟨r2, hEvalBody, hComp⟩
  refine ⟨r2, ?_, hComp⟩
  exact ccCont_call_of_body hLen hStore hEvalBody

theorem ccExp'_halt_sim
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h : Closed.Heap}
    {Γ : List (CPS.Val × Nat)}
    {fuel G : Nat} {x1 : CPS.Val} {x2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.ExpEquiv Γ (.EHalt x1) (.EHalt x2))
    (hVar : ∀ v n, (v, n) ∈ Γ → VarOkCrIfPresent s1 s2' (CC.Full.oneFvs x2 G) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.oneFvs x2 G))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hWf : CC.Full.wfE G (.EHalt x2)) :
    ∃ r2,
      Closed.Eval s2' h ((ccExp' (fuel + 1) G (.EHalt x2) s2 hWf).payloadE' eE) r2 ∧
      CrR s1 s2' (.Ans x1) r2 := by
  cases hEq with
  | EqHalt _ _ _ hIn =>
      have hLt : x2 < G := hBound _ _ hIn
      rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
        ⟨w, hLookup⟩
      have hCr : Cr s1 s2' x1 w := hVar _ _ hIn _ hLookup
      refine ⟨.Ans w, ?_, .ans _ _ hCr⟩
      have hEvalHalt : Closed.Eval s2' h (.EHalt w) (.Ans w) :=
        Closed.Eval.EvalHalt (s := s2') (h := h) (v := w)
      have hEvalPayload :
          Closed.Eval s2' h
            (CC.Full.withOneE x2 (CC.Full.oneFvs x2 G) eE (fun v => .EHalt v))
            (.Ans w) :=
        withOneE_eval_of_some hLookup hEvalHalt
      simpa [ccExp'] using hEvalPayload

theorem ccExp'_halt_sim_loose
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h : Closed.Heap}
    {Γ : List (CPS.Val × Nat)}
    {fuel G : Nat} {x1 : CPS.Val} {x2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.ExpEquiv Γ (.EHalt x1) (.EHalt x2))
    (hVar : ∀ v n, (v, n) ∈ Γ → VarOkCrIfPresent s1 s2' (CC.Full.oneFvs x2 G) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.oneFvs x2 G))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hWf : CC.Full.wfE G (.EHalt x2)) :
    ∃ r2,
      Closed.Eval s2' h ((ccExp' (fuel + 1) G (.EHalt x2) s2 hWf).payloadE' eE) r2 ∧
      CompRLoose (.Ans x1) r2 := by
  rcases ccExp'_halt_sim
      (hEq := hEq)
      (hVar := hVar)
      (hLen := hLen)
      (hBound := hBound)
      (hWf := hWf) with
    ⟨r2, hEval, hCrR⟩
  exact ⟨r2, hEval, compRLoose_of_crR hCrR⟩

theorem ccExp'_uncaught_sim
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h : Closed.Heap}
    {Γ : List (CPS.Val × Nat)}
    {fuel G : Nat} {x1 : CPS.Val} {x2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.ExpEquiv Γ (.EUncaught x1) (.EUncaught x2))
    (hVar : ∀ v n, (v, n) ∈ Γ → VarOkCrIfPresent s1 s2' (CC.Full.oneFvs x2 G) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.oneFvs x2 G))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hWf : CC.Full.wfE G (.EUncaught x2)) :
    ∃ r2,
      Closed.Eval s2' h ((ccExp' (fuel + 1) G (.EUncaught x2) s2 hWf).payloadE' eE) r2 ∧
      CrR s1 s2' (.Ex x1) r2 := by
  cases hEq with
  | EqUncaught _ _ _ hIn =>
      have hLt : x2 < G := hBound _ _ hIn
      rcases oneE?_oneFvs_exists_of_env_length (x := x2) (G := G) (eE := eE) hLt hLen with
        ⟨w, hLookup⟩
      have hCr : Cr s1 s2' x1 w := hVar _ _ hIn _ hLookup
      refine ⟨.Ex w, ?_, .ex _ _ hCr⟩
      have hEvalUncaught : Closed.Eval s2' h (.EUncaught w) (.Ex w) :=
        Closed.Eval.EvalUncaught (s := s2') (h := h) (v := w)
      have hEvalPayload :
          Closed.Eval s2' h
            (CC.Full.withOneE x2 (CC.Full.oneFvs x2 G) eE (fun v => .EUncaught v))
            (.Ex w) :=
        withOneE_eval_of_some hLookup hEvalUncaught
      simpa [ccExp'] using hEvalPayload

theorem ccExp'_uncaught_sim_loose
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h : Closed.Heap}
    {Γ : List (CPS.Val × Nat)}
    {fuel G : Nat} {x1 : CPS.Val} {x2 : Nat}
    {eE : List Closed.Val}
    (hEq : CPS.ExpEquiv Γ (.EUncaught x1) (.EUncaught x2))
    (hVar : ∀ v n, (v, n) ∈ Γ → VarOkCrIfPresent s1 s2' (CC.Full.oneFvs x2 G) eE v n)
    (hLen : eE.length = CC.Full.envProd (CC.Full.oneFvs x2 G))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hWf : CC.Full.wfE G (.EUncaught x2)) :
    ∃ r2,
      Closed.Eval s2' h ((ccExp' (fuel + 1) G (.EUncaught x2) s2 hWf).payloadE' eE) r2 ∧
      CompRLoose (.Ex x1) r2 := by
  rcases ccExp'_uncaught_sim
      (hEq := hEq)
      (hVar := hVar)
      (hLen := hLen)
      (hBound := hBound)
      (hWf := hWf) with
    ⟨r2, hEval, hCrR⟩
  exact ⟨r2, hEval, compRLoose_of_crR hCrR⟩

theorem ccExp'_call_payload_of_varOkCr
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h : Closed.Heap}
    {fuel G f x l1 : Nat} {x1 : CPS.Val}
    {eE : List Closed.Val} {r : Closed.Result}
    (hWf : CC.Full.wfE G (.Call f x))
    (hF :
      VarOkCr s1 s2'
        (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
        eE
        (.VCont l1)
        f)
    (hX :
      VarOkCr s1 s2'
        (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
        eE
        x1
        x)
    (hCall :
      ∀ {Gc fuelc : Nat} {Γc : List (CPS.Val × Nat)}
        {f1 : CPS.Closure} {f2 : Nat → Nat → CPS.Exp Nat}
        {sBase : Closed.Closures}
        {hWfBody : CC.Full.wfE (Gc + 2) (ccContBody Gc f2)}
        {eE' : List Closed.Val} {xv : Closed.Val},
        CC.Full.oneE? f
          (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
          eE = some (ccContVal Gc f2 (ccContErAt fuelc Gc f2 sBase hWfBody) eE') →
        CPS.lookupClosure? s1 l1 = some f1 →
        EnoughExpFuel (Gc + 2) fuelc (ccContBody Gc f2) →
        (∀ F1 F2 y1 y2,
        CPS.ExpEquiv ((F1, F2) :: (y1, y2) :: Γc) (f1 F1 y1) (f2 F2 y2)) →
        CrEnv s1 s2'
          (ccContMask Gc f2) eE' Γc →
        eE'.length = CC.Full.envProd (ccContMask Gc f2) →
        (∀ v n, (v, n) ∈ Γc → n < Gc) →
        Extends
          (ccContClosure Gc f2 (ccContErAt fuelc Gc f2 sBase hWfBody) ::
            (ccContErAt fuelc Gc f2 sBase hWfBody).sE)
          s2' →
        CC.Full.oneE? x
          (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
          eE = some xv →
        Cr s1 s2' x1 xv →
        Closed.Eval s2' h
          (Closed.Exp.Call
            (Closed.Val.VCont (ccContErAt fuelc Gc f2 sBase hWfBody).sE.length)
            (Closed.Val.VPair (envTuple (ccContMask Gc f2) eE') xv))
          r) :
    Closed.Eval s2' h ((ccExp' (fuel + 1) G (.Call f x) s2 hWf).payloadE' eE) r := by
  rcases varOkCr_cont_inv hF with
    ⟨Gc, fuelc, Γc, f1, f2, sBase, hWfBody, eE', hLookupF, hFun, hEnough, hEq,
      hEnv, hLen, hBound, hStore⟩
  rcases varOkCr_lookup hX with ⟨xv, hLookupX, hCrX⟩
  have hCall' :
      Closed.Eval s2' h
        (Closed.Exp.Call
          (Closed.Val.VCont (ccContErAt fuelc Gc f2 sBase hWfBody).sE.length)
          (Closed.Val.VPair (envTuple (ccContMask Gc f2) eE') xv))
        r :=
    hCall hLookupF hFun hEnough hEq hEnv hLen hBound hStore hLookupX hCrX
  simpa [ccExp'] using
    (ccExp'_call_payload_correct_of_merge
      fuel
      G
      f
      x
      s2'
      hWf
      h
      eE
      r
      (envTuple (ccContMask Gc f2) eE')
      xv
      (ccContErAt fuelc Gc f2 sBase hWfBody).sE.length
      hWf.1
      hWf.2
      (by simpa [ccContVal] using hLookupF)
      hLookupX
      hCall')

theorem ccExp'_call_sim
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h : Closed.Heap}
    {Γ : List (CPS.Val × Nat)}
    {fuel G f x l1 : Nat} {x1 : CPS.Val}
    {eE : List Closed.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Call (.VCont l1) x1) (.Call f x))
    (hVar :
      ∀ v n, (v, n) ∈ Γ →
        VarOkCrIfPresent s1 s2'
          (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
          eE
          v
          n)
    (hLen :
      eE.length =
        CC.Full.envProd (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hWf : CC.Full.wfE G (.Call f x))
    (hBody :
      ∀ {Gc fuelc : Nat} {Γc : List (CPS.Val × Nat)}
        {f1 : CPS.Closure} {f2 : Nat → Nat → CPS.Exp Nat}
        {sBase : Closed.Closures}
        {hWfBody : CC.Full.wfE (Gc + 2) (ccContBody Gc f2)}
        {eE' : List Closed.Val} {xv : Closed.Val},
        CC.Full.oneE? f
          (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
          eE = some (ccContVal Gc f2 (ccContErAt fuelc Gc f2 sBase hWfBody) eE') →
        CPS.lookupClosure? s1 l1 = some f1 →
        EnoughExpFuel (Gc + 2) fuelc (ccContBody Gc f2) →
        (∀ F1 F2 y1 y2,
        CPS.ExpEquiv ((F1, F2) :: (y1, y2) :: Γc) (f1 F1 y1) (f2 F2 y2)) →
        CrEnv s1 s2'
          (ccContMask Gc f2) eE' Γc →
        eE'.length = CC.Full.envProd (ccContMask Gc f2) →
        (∀ v n, (v, n) ∈ Γc → n < Gc) →
        Extends
          (ccContClosure Gc f2 (ccContErAt fuelc Gc f2 sBase hWfBody) ::
            (ccContErAt fuelc Gc f2 sBase hWfBody).sE)
          s2' →
        CC.Full.oneE? x
          (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
          eE = some xv →
        Cr s1 s2' x1 xv →
        ∃ r2,
          Closed.Eval s2' h
            (Closed.Exp.Call
              (Closed.Val.VCont (ccContErAt fuelc Gc f2 sBase hWfBody).sE.length)
              (Closed.Val.VPair (envTuple (ccContMask Gc f2) eE') xv))
            r2 ∧
          CrR s1 s2' r1 r2) :
    ∃ r2,
      Closed.Eval s2' h ((ccExp' (fuel + 1) G (.Call f x) s2 hWf).payloadE' eE) r2 ∧
      CrR s1 s2' r1 r2 := by
  cases hEq with
  | EqApp _ _ _ _ _ hInF hInX =>
      have hLtF : f < G := hBound _ _ hInF
      have hLtX : x < G := hBound _ _ hInX
      rcases oneE?_merge_left_exists_of_env_length
          (x1 := f)
          (x2 := x)
          (G := G)
          (eE := eE)
          hLtF
          hLen with
        ⟨wf, hLookupF⟩
      rcases oneE?_merge_right_exists_of_env_length
          (x1 := f)
          (x2 := x)
          (G := G)
          (eE := eE)
          hLtX
          hLen with
        ⟨wx, hLookupX⟩
      have hF :
          VarOkCr s1 s2'
            (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
            eE
            (.VCont l1)
            f :=
        varRel_of_some hLookupF (hVar _ _ hInF _ hLookupF)
      have hX :
          VarOkCr s1 s2'
            (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
            eE
            x1
            x :=
        varRel_of_some hLookupX (hVar _ _ hInX _ hLookupX)
      rcases varOkCr_cont_inv hF with
        ⟨Gc, fuelc, Γc, f1, f2, sBase, hWfBody, eE', hLookupF, hLookupFun, hEnough,
          hEqFun, hEnv, hLen, hBound, hStore⟩
      rcases varOkCr_lookup hX with ⟨xv, hLookupX, hCrX⟩
      rcases hBody hLookupF hLookupFun hEnough hEqFun hEnv hLen hBound hStore hLookupX hCrX with
        ⟨r2, hEvalCall, hCrR⟩
      refine ⟨r2, ?_, hCrR⟩
      simpa [ccExp'] using
        (ccExp'_call_payload_correct_of_merge
          fuel
          G
          f
          x
          s2'
          hWf
          h
          eE
          r2
          (envTuple (ccContMask Gc f2) eE')
          xv
          (ccContErAt fuelc Gc f2 sBase hWfBody).sE.length
          hWf.1
          hWf.2
          (by simpa [ccContVal] using hLookupF)
          hLookupX
          hEvalCall)

theorem ccExp'_call_sim_loose
    {s1 : CPS.Closures} {s2 s2' : Closed.Closures}
    {h : Closed.Heap}
    {Γ : List (CPS.Val × Nat)}
    {fuel G f x l1 : Nat} {x1 : CPS.Val}
    {eE : List Closed.Val} {r1 : CPS.Result}
    (hEq : CPS.ExpEquiv Γ (.Call (.VCont l1) x1) (.Call f x))
    (hVar :
      ∀ v n, (v, n) ∈ Γ →
        VarOkCrIfPresent s1 s2'
          (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
          eE
          v
          n)
    (hLen :
      eE.length =
        CC.Full.envProd (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G)))
    (hBound : ∀ v n, (v, n) ∈ Γ → n < G)
    (hWf : CC.Full.wfE G (.Call f x))
    (hBody :
      ∀ {Gc fuelc : Nat} {Γc : List (CPS.Val × Nat)}
        {f1 : CPS.Closure} {f2 : Nat → Nat → CPS.Exp Nat}
        {sBase : Closed.Closures}
        {hWfBody : CC.Full.wfE (Gc + 2) (ccContBody Gc f2)}
        {eE' : List Closed.Val} {xv : Closed.Val},
        CC.Full.oneE? f
          (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
          eE = some (ccContVal Gc f2 (ccContErAt fuelc Gc f2 sBase hWfBody) eE') →
        CPS.lookupClosure? s1 l1 = some f1 →
        EnoughExpFuel (Gc + 2) fuelc (ccContBody Gc f2) →
        (∀ F1 F2 y1 y2,
        CPS.ExpEquiv ((F1, F2) :: (y1, y2) :: Γc) (f1 F1 y1) (f2 F2 y2)) →
        CrEnv s1 s2'
          (ccContMask Gc f2) eE' Γc →
        eE'.length = CC.Full.envProd (ccContMask Gc f2) →
        (∀ v n, (v, n) ∈ Γc → n < Gc) →
        Extends
          (ccContClosure Gc f2 (ccContErAt fuelc Gc f2 sBase hWfBody) ::
            (ccContErAt fuelc Gc f2 sBase hWfBody).sE)
          s2' →
        CC.Full.oneE? x
          (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
          eE = some xv →
        Cr s1 s2' x1 xv →
        ∃ r2,
          Closed.Eval s2' h
            (Closed.Exp.Call
              (Closed.Val.VCont (ccContErAt fuelc Gc f2 sBase hWfBody).sE.length)
              (Closed.Val.VPair (envTuple (ccContMask Gc f2) eE') xv))
            r2 ∧
          CompRLoose r1 r2) :
    ∃ r2,
      Closed.Eval s2' h ((ccExp' (fuel + 1) G (.Call f x) s2 hWf).payloadE' eE) r2 ∧
      CompRLoose r1 r2 := by
  cases hEq with
  | EqApp _ _ _ _ _ hInF hInX =>
      have hLtF : f < G := hBound _ _ hInF
      have hLtX : x < G := hBound _ _ hInX
      rcases oneE?_merge_left_exists_of_env_length
          (x1 := f)
          (x2 := x)
          (G := G)
          (eE := eE)
          hLtF
          hLen with
        ⟨wf, hLookupF⟩
      rcases oneE?_merge_right_exists_of_env_length
          (x1 := f)
          (x2 := x)
          (G := G)
          (eE := eE)
          hLtX
          hLen with
        ⟨wx, hLookupX⟩
      have hF :
          VarOkCr s1 s2'
            (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
            eE
            (.VCont l1)
            f :=
        varRel_of_some hLookupF (hVar _ _ hInF _ hLookupF)
      have hX :
          VarOkCr s1 s2'
            (CC.Full.mergeFvs (CC.Full.oneFvs f G) (CC.Full.oneFvs x G))
            eE
            x1
            x :=
        varRel_of_some hLookupX (hVar _ _ hInX _ hLookupX)
      rcases varOkCr_cont_inv hF with
        ⟨Gc, fuelc, Γc, f1, f2, sBase, hWfBody, eE', hLookupF, hLookupFun, hEnough,
          hEqFun, hEnv, hLen, hBound, hStore⟩
      rcases varOkCr_lookup hX with ⟨xv, hLookupX, hCrX⟩
      rcases hBody hLookupF hLookupFun hEnough hEqFun hEnv hLen hBound hStore hLookupX hCrX with
        ⟨r2, hEvalCall, hComp⟩
      refine ⟨r2, ?_, hComp⟩
      simpa [ccExp'] using
        (ccExp'_call_payload_correct_of_merge
          fuel
          G
          f
          x
          s2'
          hWf
          h
          eE
          r2
          (envTuple (ccContMask Gc f2) eE')
          xv
          (ccContErAt fuelc Gc f2 sBase hWfBody).sE.length
          hWf.1
          hWf.2
          (by simpa [ccContVal] using hLookupF)
          hLookupX
          hEvalCall)

theorem ccExp'_correct_loose
    {s1 : CPS.Closures} {h1 : CPS.Heap} {e1 : CPS.Exp CPS.Val} {r1 : CPS.Result}
    (hEval : CPS.Eval s1 h1 e1 r1) :
    ∀ {s2 s2' : Closed.Closures} {h2 : Closed.Heap}
      {G fuel : Nat} {Γ : List (CPS.Val × Nat)} {e2 : CPS.Exp Nat} {eE : List Closed.Val},
      EnoughExpFuel G fuel e2 →
      CPS.ExpEquiv Γ e1 e2 →
      (hWf : CC.Full.wfE G e2) →
      (∀ v n, (v, n) ∈ Γ → VarOkCrIfPresent s1 s2' (CC.Full.usedE G e2) eE v n) →
      eE.length = CC.Full.envProd (CC.Full.usedE G e2) →
      (∀ v n, (v, n) ∈ Γ → n < G) →
      HeapCr s1 s2' h1 h2 →
      Extends (ccExp' fuel G e2 s2 hWf).sE s2' →
      ∃ r2,
        Closed.Eval s2' h2 ((ccExp' fuel G e2 s2 hWf).payloadE' eE) r2 ∧
        CompRLoose r1 r2 := by
  intro s2 s2' h2 G fuel Γ e2 eE hEnough hEq hWf hVar hLen hBound hHeap hExt
  induction hEval generalizing s2 s2' G fuel Γ e2 eE h2 with
  | EvalHalt s1 h1 x1 =>
      cases hEq with
      | EqHalt _ _ x2 hIn =>
          cases hEnough with
          | @halt _ fuel' _ =>
              exact ccExp'_halt_sim_loose
                (hEq := .EqHalt Γ x1 x2 hIn)
                (hVar := by simpa [CC.Full.usedE] using hVar)
                (hLen := by simpa [CC.Full.usedE] using hLen)
                (hBound := hBound)
                (hWf := hWf)
  | EvalApp s1 h1 l x1 f1 r1 hLookupFun hEvalBody ih =>
      cases hEq with
      | EqApp _ _ _ f x hInF hInX =>
          cases hEnough with
          | @call _ fuel' _ _ =>
              exact ccExp'_call_sim_loose
                (hEq := .EqApp Γ (.VCont l) x1 f x hInF hInX)
                (hVar := by simpa [CC.Full.usedE] using hVar)
                (hLen := by simpa [CC.Full.usedE] using hLen)
                (hBound := hBound)
                (hWf := hWf)
                (hBody := by
                  intro Gc fuelc Γc f1' f2 sBase hWfBody eE' xv
                    hLookupF hLookupFun' hEnoughBody hEqFun hEnv hLenEnv hBoundEnv hStore hLookupX hCrX
                  have hCrF :
                      Cr s1 s2' (.VCont l)
                        (ccContVal Gc f2 (ccContErAt fuelc Gc f2 sBase hWfBody) eE') :=
                    hVar _ _ hInF _ hLookupF
                  have hf1 : f1' = f1 := by
                    rw [hLookupFun] at hLookupFun'
                    cases hLookupFun'
                    rfl
                  subst hf1
                  exact ccExp'_call_body_sim_loose
                    (hLookup := hLookupFun)
                    (hEq := hEqFun)
                    (hEnv := hEnv)
                    (hLen := hLenEnv)
                    (hBound := hBoundEnv)
                    (hStore := hStore)
                    (hCrF := hCrF)
                    (hCrX := hCrX)
                    (hBody := by
                      intro hVarBody hBoundBody
                      have hBodyLen :
                          (let bodyUsed := CC.Full.usedE (Gc + 2) (ccContBody Gc f2)
                           let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE'
                           CC.Full.pushEnv
                             (ccContVal Gc f2 (ccContErAt fuelc Gc f2 sBase hWfBody) eE')
                             (CC.Full.headFlag bodyUsed)
                             eWithArg).length =
                            CC.Full.envProd (CC.Full.usedE (Gc + 2) (ccContBody Gc f2)) :=
                        ccCont_body_env_length hLenEnv
                      have hBodyExt :
                          Extends
                            (ccExp' fuelc (Gc + 2) (ccContBody Gc f2) sBase hWfBody).sE
                            s2' := by
                        exact extends_trans
                          (extends_cons
                            (ccContClosure Gc f2 (ccContErAt fuelc Gc f2 sBase hWfBody))
                            (ccContErAt fuelc Gc f2 sBase hWfBody).sE)
                          hStore
                      exact ih
                        (s2 := sBase)
                        (s2' := s2')
                        (h2 := h2)
                        (G := Gc + 2)
                        (fuel := fuelc)
                        (Γ := ((.VCont l, Gc + 1) :: (x1, Gc) :: Γc))
                        (e2 := ccContBody Gc f2)
                        (eE := let bodyUsed := CC.Full.usedE (Gc + 2) (ccContBody Gc f2)
                               let eWithArg := CC.Full.pushEnv xv (CC.Full.headFlag (bodyUsed.drop 1)) eE'
                               CC.Full.pushEnv
                                 (ccContVal Gc f2 (ccContErAt fuelc Gc f2 sBase hWfBody) eE')
                                 (CC.Full.headFlag bodyUsed)
                                 eWithArg)
                        hEnoughBody
                        (hEqFun (.VCont l) (Gc + 1) x1 Gc)
                        hWfBody
                        hVarBody
                        hBodyLen
                        hBoundBody
                        hHeap
                        hBodyExt))
  | EvalBind s1 h1 p1 e1 s1' h1' x1 r1 hEvalP hEvalBody ih =>
      cases hEq with
      | EqBind _ _ p2 _ e2 hEqPrim hEqBody =>
          cases hEnough with
          | @bind _ fuel' _ _ hEnoughP hEnoughE =>
              have hBodyExt :
                  Extends
                    (ccExp' fuel' (G + 1) (e2 G) (ccPrimop' fuel' G p2 s2 hWf.1).sP hWf.2).sE
                    s2' := by
                simpa [ccExp'] using hExt
              exact ccExp'_bind_case_sim_of_primop_final_loose
                (hEq := .EqBind Γ p1 p2 e1 e2 hEqPrim hEqBody)
                (hEvalP := hEvalP)
                (hEnough := hEnoughP)
                (hWf := hWf)
                (hVar := by simpa [CC.Full.usedE] using hVar)
                (hLen := by simpa [CC.Full.usedE] using hLen)
                (hBound := hBound)
                (hHeap := hHeap)
                (hExt := hExt)
                (hBody := by
                  intro h2' xv hCrX hHeap' hEqBody' hVarBody hBoundBody
                  exact ih
                    (s2 := (ccPrimop' fuel' G p2 s2 hWf.1).sP)
                    (s2' := s2')
                    (h2 := h2')
                    (G := G + 1)
                    (fuel := fuel')
                    (Γ := (x1, G) :: Γ)
                    (e2 := e2 G)
                    (eE := let ueBody := CC.Full.usedE (G + 1) (e2 G)
                           let eRest := CC.Full.unmerge2 (CC.Full.usedP G p2) (ueBody.drop 1) eE
                           CC.Full.pushEnv xv (CC.Full.headFlag ueBody) eRest)
                    hEnoughE
                    hEqBody'
                    hWf.2
                    hVarBody
                    (ccBind_body_env_length (p := p2) (e := e2) hLen)
                    hBoundBody
                    hHeap'
                    hBodyExt)
  | EvalCaseL s1 h1 yv e1s e2s r1 hEvalBody ih =>
      cases hEq with
      | EqCase _ _ x _ e1 _ e2 hInX hEqL _hEqR =>
          cases hEnough with
          | @ecase _ fuel' _ _ _ hEnoughL _hEnoughR =>
              have hLeftExt :
                  Extends (ccExp' fuel' (G + 1) (e1 G) s2 hWf.2.1).sE s2' := by
                exact extends_trans
                  (ccExp'_monotone fuel' (G + 1) (e2 G)
                    (ccExp' fuel' (G + 1) (e1 G) s2 hWf.2.1).sE hWf.2.2)
                  hExt
              exact ccExp'_case_left_sim_loose
                (hEq := .EqCase Γ (.VInl yv) x e1s e1 e2s e2 hInX hEqL _hEqR)
                (hVar := by simpa [CC.Full.usedE] using hVar)
                (hLen := by simpa [CC.Full.usedE] using hLen)
                (hBound := hBound)
                (hWf := hWf)
                (hBody := by
                  intro wv hCrY hEqBody hVarBody hBoundBody
                  exact ih
                    (s2 := s2)
                    (s2' := s2')
                    (h2 := h2)
                    (G := G + 1)
                    (fuel := fuel')
                    (Γ := (yv, G) :: Γ)
                    (e2 := e1 G)
                    (eE := let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                           let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                           let ue1 := ue1Body.drop 1
                           let ue2 := ue2Body.drop 1
                           let ueRest := CC.Full.mergeFvs ue1 ue2
                           let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                           let eL0 := CC.Full.unmerge1 ue1 ue2 eRest
                           CC.Full.pushEnv wv (CC.Full.headFlag ue1Body) eL0)
                    hEnoughL
                    hEqBody
                    hWf.2.1
                    hVarBody
                    (ccCase_left_body_env_length (x := x) (e1 := e1) (e2 := e2) hLen)
                    hBoundBody
                    hHeap
                    hLeftExt)
  | EvalCaseR s1 h1 zv e1s e2s r1 hEvalBody ih =>
      cases hEq with
      | EqCase _ _ x _ e1 _ e2 hInX _hEqL hEqR =>
          cases hEnough with
          | @ecase _ fuel' _ _ _ _hEnoughL hEnoughR =>
              have hRightExt :
                  Extends
                    (ccExp' fuel' (G + 1) (e2 G)
                      (ccExp' fuel' (G + 1) (e1 G) s2 hWf.2.1).sE hWf.2.2).sE
                    s2' := by
                simpa [ccExp'] using hExt
              exact ccExp'_case_right_sim_loose
                (hEq := .EqCase Γ (.VInr zv) x e1s e1 e2s e2 hInX _hEqL hEqR)
                (hVar := by simpa [CC.Full.usedE] using hVar)
                (hLen := by simpa [CC.Full.usedE] using hLen)
                (hBound := hBound)
                (hWf := hWf)
                (hBody := by
                  intro wv hCrZ hEqBody hVarBody hBoundBody
                  exact ih
                    (s2 := (ccExp' fuel' (G + 1) (e1 G) s2 hWf.2.1).sE)
                    (s2' := s2')
                    (h2 := h2)
                    (G := G + 1)
                    (fuel := fuel')
                    (Γ := (zv, G) :: Γ)
                    (e2 := e2 G)
                    (eE := let ue1Body := CC.Full.usedE (G + 1) (e1 G)
                           let ue2Body := CC.Full.usedE (G + 1) (e2 G)
                           let ue1 := ue1Body.drop 1
                           let ue2 := ue2Body.drop 1
                           let ueRest := CC.Full.mergeFvs ue1 ue2
                           let eRest := CC.Full.unmerge2 (CC.Full.oneFvs x G) ueRest eE
                           let eR0 := CC.Full.unmerge2 ue1 ue2 eRest
                           CC.Full.pushEnv wv (CC.Full.headFlag ue2Body) eR0)
                    hEnoughR
                    hEqBody
                    hWf.2.2
                    hVarBody
                    (ccCase_right_body_env_length (x := x) (e1 := e1) (e2 := e2) hLen)
                    hBoundBody
                    hHeap
                    hRightExt)
  | EvalUncaught s1 h1 x1 =>
      cases hEq with
      | EqUncaught _ _ x2 hIn =>
          cases hEnough with
          | @uncaught _ fuel' _ =>
              exact ccExp'_uncaught_sim_loose
                (hEq := .EqUncaught Γ x1 x2 hIn)
                (hVar := by simpa [CC.Full.usedE] using hVar)
                (hLen := by simpa [CC.Full.usedE] using hLen)
                (hBound := hBound)
                (hWf := hWf)

theorem compLoose_of_comp :
    ∀ {v : CPS.Val} {w : Closed.Val},
      Comp v w →
      CompLoose v w := by
  intro v w hComp
  induction hComp with
  | CompCont l =>
      exact CompLoose.CompCont l (.VCont l)
  | CompUnit =>
      exact CompLoose.CompUnit
  | CompPair _ _ _ _ h1 h2 ih1 ih2 =>
      exact CompLoose.CompPair _ _ _ _ ih1 ih2
  | CompInl _ _ h ih =>
      exact CompLoose.CompInl _ _ ih
  | CompInr _ _ h ih =>
      exact CompLoose.CompInr _ _ ih
  | CompRef l =>
      exact CompLoose.CompRef l (.VRef l)
  | CompBase b =>
      exact CompLoose.CompBase b

theorem compRLoose_of_compR :
    ∀ {r1 : CPS.Result} {r2 : Closed.Result},
      CompR r1 r2 →
      CompRLoose r1 r2 := by
  intro r1 r2 hComp
  cases hComp with
  | CompAns _ _ h =>
      exact CompRLoose.CompAns _ _ (compLoose_of_comp h)
  | CompEx _ _ h =>
      exact CompRLoose.CompEx _ _ (compLoose_of_comp h)

/--
Legacy strict closure-conversion correctness shape:
`CcProg` preserves CPS evaluation from `nil/nil`, up to `CompR`.
This is intentionally stronger than the original Coq relation and is kept only
for backwards-compatibility wrappers.
-/
def CcProgCorrectNilStrictSpec : Prop :=
  ∀ (E : CPS.ExpClosed) (rCps : CPS.Result),
    CPS.Eval [] [] (E CPS.Val) rCps →
      ∃ (rClosed : Closed.Result),
        Closed.EvalPr [] (CcProg E Closed.Val) rClosed ∧
        CompR rCps rClosed

/--
Legacy placeholder for the strict `CompR`-based theorem.
-/
theorem CcProg_correct_nil_strict : CcProgCorrectNilStrictSpec := by
  sorry

/--
Legacy strict correctness shape for full closure conversion (`CC.Full.CcProgFull`).
-/
def CcProgFullCorrectNilStrictSpec : Prop :=
  ∀ (E : CPS.ExpClosed) (hWf : CC.Full.wfE 0 (E Nat)) (rCps : CPS.Result),
    CPS.Eval [] [] (E CPS.Val) rCps →
      ∃ (rClosed : Closed.Result),
        Closed.EvalPr [] (CC.Full.CcProgFull E hWf Closed.Val) rClosed ∧
        CompR rCps rClosed

/--
Legacy placeholder for the strict full-CC theorem.
-/
theorem CcProgFull_correct_nil_strict : CcProgFullCorrectNilStrictSpec := by
  sorry

/--
Weak Coq-aligned closure-conversion correctness shape:
`CcProg` preserves CPS evaluation from `nil/nil`, up to `CompRLoose`.
-/
def CcProgCorrectNilLooseSpec : Prop :=
  ∀ (E : CPS.ExpClosed) (rCps : CPS.Result),
    CPS.Eval [] [] (E CPS.Val) rCps →
      ∃ (rClosed : Closed.Result),
        Closed.EvalPr [] (CcProg E Closed.Val) rClosed ∧
        CompRLoose rCps rClosed

/--
Weak Coq-aligned correctness shape for full closure conversion (`CC.Full.CcProgFull`).
-/
def CcProgFullCorrectNilLooseSpec : Prop :=
  ∀ (E : CPS.ExpClosed) (hWf : CC.Full.wfE 0 (E Nat)) (rCps : CPS.Result),
    CPS.Eval [] [] (E CPS.Val) rCps →
      ∃ (rClosed : Closed.Result),
        Closed.EvalPr [] (CC.Full.CcProgFull E hWf Closed.Val) rClosed ∧
        CompRLoose rCps rClosed

/--
Primary CC correctness spec aliases (Coq-aligned): use the loose relation.
-/
abbrev CcProgCorrectNilSpec : Prop := CcProgCorrectNilLooseSpec
abbrev CcProgFullCorrectNilSpec : Prop := CcProgFullCorrectNilLooseSpec

theorem ccProgCorrectNilLoose_of_strict
    (hCc : CcProgCorrectNilStrictSpec) :
    CcProgCorrectNilLooseSpec := by
  intro E rCps hEval
  rcases hCc E rCps hEval with ⟨rClosed, hEvalClosed, hCompClosed⟩
  exact ⟨rClosed, hEvalClosed, compRLoose_of_compR hCompClosed⟩

theorem ccProgFullCorrectNilLoose_of_strict
    (hCc : CcProgFullCorrectNilStrictSpec) :
    CcProgFullCorrectNilLooseSpec := by
  intro E hWf rCps hEval
  rcases hCc E hWf rCps hEval with ⟨rClosed, hEvalClosed, hCompClosed⟩
  exact ⟨rClosed, hEvalClosed, compRLoose_of_compR hCompClosed⟩

/--
Usable full-CC `nil/nil` correctness theorem under explicit CPS parametricity.
This is the sound form needed by the current port: the proof requires a
`CPS.ExpEquiv [] (E CPS.Val) (E Nat)` witness, which is packaged by `CPS.ExpWf`.
-/
theorem CcProgFull_correct_nil_of_expWf :
    ∀ (E : CPS.ExpClosed) (hExpWf : CPS.ExpWf E)
      (hWf : CC.Full.wfE 0 (E Nat)) (rCps : CPS.Result),
      CPS.Eval [] [] (E CPS.Val) rCps →
        ∃ (rClosed : Closed.Result),
          Closed.EvalPr [] (CC.Full.CcProgFull E hWf Closed.Val) rClosed ∧
          CompRLoose rCps rClosed := by
  intro E hExpWf hWf rCps hEval
  let fuel := enoughExpFuelWitness 0 (E Nat)
  let er := ccExp' fuel 0 (E Nat) [] hWf
  have hUsedNil : CC.Full.usedE 0 (E Nat) = [] := by
    exact CC.Full.fvs_eq_nil_of_length_zero (CC.Full.usedE_length 0 (E Nat))
  have hSim :=
    ccExp'_correct_loose (s1 := []) (h1 := []) (e1 := E CPS.Val) (r1 := rCps) hEval
      (s2 := [])
      (s2' := er.sE)
      (h2 := [])
      (G := 0)
      (fuel := fuel)
      (Γ := [])
      (e2 := E Nat)
      (eE := [])
      (enoughExpFuelWitness_spec 0 (E Nat))
      (hExpWf CPS.Val Nat)
      hWf
      (by
        intro v n hIn
        cases hIn)
      (by
        simpa [hUsedNil, CC.Full.envProd])
      (by
        intro v n hIn
        cases hIn)
      HeapCr.nil
      (extends_refl er.sE)
  rcases hSim with ⟨rClosed, hEvalBody, hCompClosed⟩
  have hEvalPr :
      Closed.EvalPr er.sE (Closed.Prog.EBody (er.payloadE' [])) rClosed := by
    exact Closed.EvalPr.EvalBody
      (s := er.sE)
      (e := er.payloadE' [])
      (r := rClosed)
      hEvalBody
  exact ⟨rClosed, ccProgFull_lift_enough E hWf rClosed hEvalPr, hCompClosed⟩

/--
Primary placeholder theorem (Coq-aligned): `CompRLoose` post-condition.
-/
theorem CcProg_correct_nil : CcProgCorrectNilSpec := by
  sorry

/--
Primary full-CC placeholder theorem (Coq-aligned): `CompRLoose` post-condition.
-/
theorem CcProgFull_correct_nil : CcProgFullCorrectNilSpec := by
  sorry

theorem CcProg_correct_nil_loose : CcProgCorrectNilLooseSpec := by
  exact CcProg_correct_nil

theorem CcProgFull_correct_nil_loose : CcProgFullCorrectNilLooseSpec := by
  exact CcProgFull_correct_nil

/--
Concrete counterexample showing `CcProgCorrectNilStrictSpec` is not derivable from the
current `CcProg` definition in `CC.lean` (which maps `Abs` to `Unit`).
-/
def ccCounterexampleExp : CPS.ExpClosed :=
  fun _ =>
    CPS.Exp.Bind
      (CPS.Primop.Abs (fun _ x => CPS.Exp.EHalt x))
      (fun f => CPS.Exp.EHalt f)

theorem ccCounterexampleEvalCps :
    CPS.Eval [] [] (ccCounterexampleExp CPS.Val) (CPS.Result.Ans (CPS.Val.VCont 0)) := by
  unfold ccCounterexampleExp
  exact CPS.Eval.EvalBind
    (s1 := [])
    (h1 := [])
    (p := CPS.Primop.Abs (fun _ x => CPS.Exp.EHalt x))
    (e := fun f => CPS.Exp.EHalt f)
    (s2 := [fun _ x => CPS.Exp.EHalt x])
    (h2 := [])
    (v1 := CPS.Val.VCont 0)
    (v2 := CPS.Result.Ans (CPS.Val.VCont 0))
    (CPS.EvalP.EvalAbs (s := []) (h := []) (e1 := fun _ x => CPS.Exp.EHalt x))
    (by
      simpa using
        (CPS.Eval.EvalHalt (s := [fun _ x => CPS.Exp.EHalt x]) (h := []) (v := CPS.Val.VCont 0)))

theorem ccCounterexampleEvalClosed :
    Closed.EvalPr [] (CcProg ccCounterexampleExp Closed.Val) (Closed.Result.Ans Closed.Val.VUnit) := by
  have hEval :
      Closed.EvalPr []
        (Closed.Prog.EBody (Closed.Exp.Bind Closed.Primop.Unit (fun u => Closed.Exp.EHalt u)))
        (Closed.Result.Ans Closed.Val.VUnit) := by
    exact Closed.EvalPr.EvalBody
      (s := [])
      (e := Closed.Exp.Bind Closed.Primop.Unit (fun u => Closed.Exp.EHalt u))
      (r := Closed.Result.Ans Closed.Val.VUnit)
      (Closed.Eval.EvalBind
        (s := [])
        (h1 := [])
        (p := Closed.Primop.Unit)
        (e := fun u => Closed.Exp.EHalt u)
        (h2 := [])
        (v1 := Closed.Val.VUnit)
        (v2 := Closed.Result.Ans Closed.Val.VUnit)
        (Closed.EvalP.EvalUnit (h := []))
        (by
          simpa using (Closed.Eval.EvalHalt (s := []) (h := []) (v := Closed.Val.VUnit))))
  simpa [CcProg, ccCounterexampleExp, CC.ccExp, CC.ccPrimop] using hEval

theorem ccCounterexample_noCompR :
    ¬ CompR (CPS.Result.Ans (CPS.Val.VCont 0)) (Closed.Result.Ans Closed.Val.VUnit) := by
  intro hCompR
  cases hCompR with
  | CompAns _ _ hComp =>
      cases hComp

theorem ccProg_correct_nil_not_universal :
    ¬ CcProgCorrectNilStrictSpec := by
  intro hCc
  rcases hCc ccCounterexampleExp (CPS.Result.Ans (CPS.Val.VCont 0)) ccCounterexampleEvalCps with
    ⟨rClosed, hEvalClosed, hCompR⟩
  have hEq : rClosed = Closed.Result.Ans Closed.Val.VUnit :=
    Closed.evalPr_det hEvalClosed ccCounterexampleEvalClosed
  have hBad : CompR (CPS.Result.Ans (CPS.Val.VCont 0)) (Closed.Result.Ans Closed.Val.VUnit) := by
    simpa [hEq] using hCompR
  exact ccCounterexample_noCompR hBad

/--
Well-formedness witness for `ccCounterexampleExp` in the first-order Full CC world.
-/
def ccCounterexampleWfFull : CC.Full.wfE 0 (ccCounterexampleExp Nat) := by
  simp [ccCounterexampleExp, CC.Full.wfE, CC.Full.wfP]

/--
Fuelized first-order CC result for the counterexample expression.
This uses the transparent helper translator `ccExp'`.
-/
def ccCounterexampleEclFuel : Ecl' :=
  ccExp' 8 0 (ccCounterexampleExp Nat) [] ccCounterexampleWfFull

theorem ccCounterexampleEnoughFuel :
    EnoughExpFuel 0 8 (ccCounterexampleExp Nat) := by
  unfold ccCounterexampleExp
  exact EnoughExpFuel.bind
    (EnoughPrimopFuel.abs EnoughExpFuel.halt)
    EnoughExpFuel.halt

theorem ccCounterexampleEclFuel_eval :
    Closed.Eval ccCounterexampleEclFuel.sE [] (ccCounterexampleEclFuel.payloadE' [])
      (Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0))) := by
  change Closed.Eval
    [fun F p =>
      Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
        Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
          Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' => Closed.Exp.EHalt arg)))]
    []
    (Closed.Exp.Bind Closed.Primop.Unit (fun veE =>
      Closed.Exp.Bind (Closed.Primop.Pair veE (Closed.Val.VCont 0)) (fun v => Closed.Exp.EHalt v)))
    (Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0)))
  exact Closed.Eval.EvalBind
    (h1 := [])
    (p := Closed.Primop.Unit)
    (e := fun veE =>
      Closed.Exp.Bind (Closed.Primop.Pair veE (Closed.Val.VCont 0)) (fun v => Closed.Exp.EHalt v))
    (h2 := [])
    (v1 := Closed.Val.VUnit)
    (v2 := Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0)))
    (Closed.EvalP.EvalUnit (h := []))
    (Closed.Eval.EvalBind
      (h1 := [])
      (p := Closed.Primop.Pair Closed.Val.VUnit (Closed.Val.VCont 0))
      (e := fun v => Closed.Exp.EHalt v)
      (h2 := [])
      (v1 := Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0))
      (v2 := Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0)))
      (Closed.EvalP.EvalPair (h := []) Closed.Val.VUnit (Closed.Val.VCont 0))
      (by
        simpa using
          (Closed.Eval.EvalHalt
            (s := [fun F p =>
              Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
                Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
                  Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' => Closed.Exp.EHalt arg)))])
            (h := [])
            (v := Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0)))))

theorem ccCounterexampleEclFuel_noCompR :
    ¬ CompR (CPS.Result.Ans (CPS.Val.VCont 0))
        (Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0))) := by
  intro hCompR
  cases hCompR with
  | CompAns _ _ hComp =>
      cases hComp

theorem ccCounterexampleEclFuel_compRLoose :
    CompRLoose (CPS.Result.Ans (CPS.Val.VCont 0))
      (Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0))) := by
  exact CompRLoose.CompAns _ _ (CompLoose.CompCont 0 _)

theorem ccCounterexampleEvalCcProgFull :
    Closed.EvalPr []
      (CC.Full.CcProgFull ccCounterexampleExp ccCounterexampleWfFull Closed.Val)
      (Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0))) := by
  have hEvalBody :
      Closed.EvalPr
        [fun F p =>
          Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
            Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
              Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' => Closed.Exp.EHalt arg)))]
        (Closed.Prog.EBody
          (Closed.Exp.Bind Closed.Primop.Unit (fun veE =>
            Closed.Exp.Bind (Closed.Primop.Pair veE (Closed.Val.VCont 0)) (fun v =>
              Closed.Exp.EHalt v))))
        (Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0))) := by
    exact Closed.EvalPr.EvalBody
      (s := [fun F p =>
        Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
          Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
            Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' => Closed.Exp.EHalt arg)))])
      (e := Closed.Exp.Bind Closed.Primop.Unit (fun veE =>
        Closed.Exp.Bind (Closed.Primop.Pair veE (Closed.Val.VCont 0)) (fun v => Closed.Exp.EHalt v)))
      (r := Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0)))
      ccCounterexampleEclFuel_eval
  have hEvalPr :
      Closed.EvalPr []
        (Closed.Prog.Abs
          (fun F p =>
            Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
              Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
                Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' => Closed.Exp.EHalt arg))))
          (fun f =>
            Closed.Prog.EBody
              (Closed.Exp.Bind Closed.Primop.Unit (fun veE =>
                Closed.Exp.Bind (Closed.Primop.Pair veE f) (fun x =>
                  Closed.Exp.EHalt x)))))
        (Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0))) := by
    exact Closed.EvalPr.EvalAbs
      (s := [])
      (f := fun F p =>
        Closed.Exp.Bind (Closed.Primop.EFst p) (fun veE =>
          Closed.Exp.Bind (Closed.Primop.ESnd p) (fun arg =>
            Closed.Exp.Bind (Closed.Primop.Pair veE F) (fun F' => Closed.Exp.EHalt arg))))
      (pr := fun f =>
        Closed.Prog.EBody
          (Closed.Exp.Bind Closed.Primop.Unit (fun veE =>
            Closed.Exp.Bind (Closed.Primop.Pair veE f) (fun x =>
              Closed.Exp.EHalt x))))
      (r := Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0)))
      (by
        simpa using hEvalBody)
  simpa [CC.Full.CcProgFull, CC.Full.ccProg, ccCounterexampleExp,
    CC.Full.ccExp, CC.Full.ccPrimop,
    CC.Full.withOneE, CC.Full.oneE?, CC.Full.oneFvs,
    CC.Full.unmerge1, CC.Full.unmerge2,
    CC.Full.usedE, CC.Full.usedP, CC.Full.noneFvs, CC.Full.mergeFvs,
    CC.Full.makeEnv, CC.Full.supplyEnv, CC.Full.pushEnv, CC.Full.headFlag] using hEvalPr

theorem ccProgFull_correct_nil_not_universal :
    ¬ CcProgFullCorrectNilStrictSpec := by
  intro hCc
  rcases hCc ccCounterexampleExp ccCounterexampleWfFull
    (CPS.Result.Ans (CPS.Val.VCont 0)) ccCounterexampleEvalCps with
    ⟨rClosed, hEvalClosed, hCompR⟩
  have hEq : rClosed = Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0)) :=
    Closed.evalPr_det hEvalClosed ccCounterexampleEvalCcProgFull
  have hBad :
      CompR (CPS.Result.Ans (CPS.Val.VCont 0))
        (Closed.Result.Ans (Closed.Val.VPair Closed.Val.VUnit (Closed.Val.VCont 0))) := by
    simpa [hEq] using hCompR
  exact ccCounterexampleEclFuel_noCompR hBad

/--
Bridging post-condition needed to combine `CPSifyCorrect.CompRW` with
`CCCorrect.CompR` and recover a concrete Core→Closed result map.
-/
def CoreToClosedMatchSpec (toClosed : Core.Result → Closed.Result) : Prop :=
  ∀ (rCore : Core.Result) (rCps : CPS.Result) (rClosed : Closed.Result),
    CPSifyCorrect.CompRW rCore rCps →
    CompR rCps rClosed →
      rClosed = toClosed rCore

/--
Bridge obligation between CPSify and closure conversion.
Given a Core↔CPS simulation witness for `CpsExp`, produce a Closed evaluation
for the closure-converted CPS program, with any caller-chosen Core→Closed result map.
-/
def CpsToClosedBridgeSpec (toClosed : Core.Result → Closed.Result) : Prop :=
  ∀ (e : Core.ExpClosed)
    (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result)
    (sCps : CPS.Closures) (hCps : CPS.Heap) (rCps : CPS.Result),
    CPSifyCorrect.CompR sCore sCps rCore rCps →
    CPSifyCorrect.CompH sCore sCps hCore hCps →
    CPS.Eval sCps hCps (CpsExp e CPS.Val) rCps →
      Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (toClosed rCore)

/--
Coq-aligned bridge shape: consume a weak Core↔CPS result relation and a
`nil/nil` CPS evaluation of `CpsExp`, producing a Closed evaluation.
-/
def CpsToClosedNilBridgeSpec (toClosed : Core.Result → Closed.Result) : Prop :=
  ∀ (e : Core.ExpClosed) (rCore : Core.Result) (rCps : CPS.Result),
    CPSifyCorrect.CompRW rCore rCps →
    CPS.Eval [] [] (CpsExp e CPS.Val) rCps →
      Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) (toClosed rCore)

/--
Full-CC version of `CpsToClosedNilBridgeSpec`, targeting `CC.Full.CcProgFull`.
-/
def CpsToClosedFullNilBridgeSpec (toClosed : Core.Result → Closed.Result) : Prop :=
  ∀ (e : Core.ExpClosed) (hWf : CC.Full.wfE 0 (CpsExp e Nat))
    (rCore : Core.Result) (rCps : CPS.Result),
    CPSifyCorrect.CompRW rCore rCps →
    CPS.Eval [] [] (CpsExp e CPS.Val) rCps →
      Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) hWf Closed.Val) (toClosed rCore)

/--
Loose bridge obligation between CPSify and closure conversion in the `nil/nil` setting.
-/
def CpsToClosedNilBridgeLooseSpec : Prop :=
  ∀ (e : Core.ExpClosed) (rCore : Core.Result) (rCps : CPS.Result),
    CPSifyCorrect.CompRLoose rCore rCps →
    CPS.Eval [] [] (CpsExp e CPS.Val) rCps →
      ∃ (rClosed : Closed.Result),
        Closed.EvalPr [] (CcProg (CpsExp e) Closed.Val) rClosed ∧
        CompRLoose rCps rClosed

/--
Loose full-CC bridge obligation for `CC.Full.CcProgFull` in the `nil/nil` setting.
-/
def CpsToClosedFullNilBridgeLooseSpec : Prop :=
  ∀ (e : Core.ExpClosed) (hWf : CC.Full.wfE 0 (CpsExp e Nat))
    (rCore : Core.Result) (rCps : CPS.Result),
    CPSifyCorrect.CompRLoose rCore rCps →
    CPS.Eval [] [] (CpsExp e CPS.Val) rCps →
      ∃ (rClosed : Closed.Result),
        Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) hWf Closed.Val) rClosed ∧
        CompRLoose rCps rClosed

theorem cpsToClosedNilBridge_of_specs
    (toClosed : Core.Result → Closed.Result)
    (hCc : CcProgCorrectNilStrictSpec)
    (hMatch : CoreToClosedMatchSpec toClosed) :
    CpsToClosedNilBridgeSpec toClosed := by
  intro e rCore rCps hComp hEval
  rcases hCc (CpsExp e) rCps hEval with ⟨rClosed, hEvalClosed, hCompClosed⟩
  have hEq : rClosed = toClosed rCore := hMatch rCore rCps rClosed hComp hCompClosed
  simpa [hEq] using hEvalClosed

theorem cpsToClosedFullNilBridge_of_specs
    (toClosed : Core.Result → Closed.Result)
    (hCc : CcProgFullCorrectNilStrictSpec)
    (hMatch : CoreToClosedMatchSpec toClosed) :
    CpsToClosedFullNilBridgeSpec toClosed := by
  intro e hWf rCore rCps hComp hEval
  rcases hCc (CpsExp e) hWf rCps hEval with ⟨rClosed, hEvalClosed, hCompClosed⟩
  have hEq : rClosed = toClosed rCore := hMatch rCore rCps rClosed hComp hCompClosed
  simpa [hEq] using hEvalClosed

theorem cpsToClosedNilBridgeLoose_of_specs
    (hCc : CcProgCorrectNilLooseSpec) :
    CpsToClosedNilBridgeLooseSpec := by
  intro e rCore rCps _hComp hEval
  exact hCc (CpsExp e) rCps hEval

theorem cpsToClosedFullNilBridgeLoose_of_specs
    (hCc : CcProgFullCorrectNilLooseSpec) :
    CpsToClosedFullNilBridgeLooseSpec := by
  intro e hWf rCore rCps _hComp hEval
  exact hCc (CpsExp e) hWf rCps hEval

theorem cpsToClosedFullNilBridgeLoose_of_expWf
    (hCc :
      ∀ (E : CPS.ExpClosed) (hExpWf : CPS.ExpWf E)
        (hWf : CC.Full.wfE 0 (E Nat)) (rCps : CPS.Result),
        CPS.Eval [] [] (E CPS.Val) rCps →
          ∃ (rClosed : Closed.Result),
            Closed.EvalPr [] (CC.Full.CcProgFull E hWf Closed.Val) rClosed ∧
            CompRLoose rCps rClosed)
    (core_wf : ∀ (e : Core.ExpClosed), Core.ExpWf e) :
    CpsToClosedFullNilBridgeLooseSpec := by
  intro e hWf rCore rCps _hComp hEval
  exact hCc (CpsExp e) (CPSify.CpsExp_wf e (core_wf e)) hWf rCps hEval

end LeanCompiler.Untyped.CCCorrect
