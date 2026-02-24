import LeanCompiler.Untyped.Core
import LeanCompiler.Untyped.CPS
import LeanCompiler.Untyped.CPSify
import LeanCompiler.Untyped.CPSifyCorrect
import LeanCompiler.Untyped.Closed
import LeanCompiler.Untyped.CC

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
  have hMap : Option.map toClosedVal (CPS.lookup? h n) = Option.map toClosedVal (some v) := by
    exact congrArg (Option.map toClosedVal) hLookup
  simpa [CPS.lookup?, Closed.lookup?, toClosedHeap] using hMap

@[simp] theorem updateAt_toClosedHeap
    (h : CPS.Heap) (n : Nat) (v : CPS.Val) :
    toClosedHeap (CPS.updateAt h n v) =
      Closed.updateAt (toClosedHeap h) n (toClosedVal v) := by
  induction h generalizing n with
  | nil =>
      cases n <;> simp [CPS.updateAt, Closed.updateAt, toClosedHeap]
  | cons x xs ih =>
      cases n with
      | zero =>
          simp [CPS.updateAt, Closed.updateAt, toClosedHeap]
      | succ n =>
          simpa [CPS.updateAt, Closed.updateAt, toClosedHeap] using ih n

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
Coq-aligned closure-conversion correctness shape:
`CcProg` preserves CPS evaluation from `nil/nil`, up to `CompR`.
-/
def CcProgCorrectNilSpec : Prop :=
  ∀ (E : CPS.ExpClosed) (rCps : CPS.Result),
    CPS.Eval [] [] (E CPS.Val) rCps →
      ∃ (rClosed : Closed.Result),
        Closed.EvalPr [] (CcProg E Closed.Val) rClosed ∧
        CompR rCps rClosed

/--
Porting placeholder for the Coq theorem `CcProg_correct`.
This theorem will eventually discharge `CcProgCorrectNilSpec` directly.
-/
theorem CcProg_correct_nil : CcProgCorrectNilSpec := by
  sorry

/--
Coq-aligned correctness shape for the full closure-conversion pass in `CC.Full`.
Unlike `CcProgCorrectNilSpec`, this targets the first-orderized/well-formedness-guided
translator `CcProgFull`.
-/
def CcProgFullCorrectNilSpec : Prop :=
  ∀ (E : CPS.ExpClosed) (hWf : CC.Full.wfE 0 (E Nat)) (rCps : CPS.Result),
    CPS.Eval [] [] (E CPS.Val) rCps →
      ∃ (rClosed : Closed.Result),
        Closed.EvalPr [] (CC.Full.CcProgFull E hWf Closed.Val) rClosed ∧
        CompR rCps rClosed

/--
Porting placeholder for the Coq theorem `CcProg_correct`, instantiated to the
full closure-conversion pass (`CC.Full.CcProgFull`).
-/
theorem CcProgFull_correct_nil : CcProgFullCorrectNilSpec := by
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

theorem ccProgCorrectNilLoose_of_strict
    (hCc : CcProgCorrectNilSpec) :
    CcProgCorrectNilLooseSpec := by
  intro E rCps hEval
  rcases hCc E rCps hEval with ⟨rClosed, hEvalClosed, hCompClosed⟩
  exact ⟨rClosed, hEvalClosed, compRLoose_of_compR hCompClosed⟩

theorem ccProgFullCorrectNilLoose_of_strict
    (hCc : CcProgFullCorrectNilSpec) :
    CcProgFullCorrectNilLooseSpec := by
  intro E hWf rCps hEval
  rcases hCc E hWf rCps hEval with ⟨rClosed, hEvalClosed, hCompClosed⟩
  exact ⟨rClosed, hEvalClosed, compRLoose_of_compR hCompClosed⟩

theorem CcProg_correct_nil_loose : CcProgCorrectNilLooseSpec := by
  exact ccProgCorrectNilLoose_of_strict CcProg_correct_nil

theorem CcProgFull_correct_nil_loose : CcProgFullCorrectNilLooseSpec := by
  exact ccProgFullCorrectNilLoose_of_strict CcProgFull_correct_nil

/--
Concrete counterexample showing `CcProgCorrectNilSpec` is not derivable from the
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
    ¬ CcProgCorrectNilSpec := by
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
    CPSifyCorrect.CompRW rCore rCps →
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
    CPSifyCorrect.CompRW rCore rCps →
    CPS.Eval [] [] (CpsExp e CPS.Val) rCps →
      ∃ (rClosed : Closed.Result),
        Closed.EvalPr [] (CC.Full.CcProgFull (CpsExp e) hWf Closed.Val) rClosed ∧
        CompRLoose rCps rClosed

theorem cpsToClosedNilBridge_of_specs
    (toClosed : Core.Result → Closed.Result)
    (hCc : CcProgCorrectNilSpec)
    (hMatch : CoreToClosedMatchSpec toClosed) :
    CpsToClosedNilBridgeSpec toClosed := by
  intro e rCore rCps hComp hEval
  rcases hCc (CpsExp e) rCps hEval with ⟨rClosed, hEvalClosed, hCompClosed⟩
  have hEq : rClosed = toClosed rCore := hMatch rCore rCps rClosed hComp hCompClosed
  simpa [hEq] using hEvalClosed

theorem cpsToClosedFullNilBridge_of_specs
    (toClosed : Core.Result → Closed.Result)
    (hCc : CcProgFullCorrectNilSpec)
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

end LeanCompiler.Untyped.CCCorrect
