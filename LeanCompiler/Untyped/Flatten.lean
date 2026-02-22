import LeanCompiler.Untyped.Closed
import LeanCompiler.Untyped.Flat

namespace LeanCompiler.Untyped.Flatten

open LeanCompiler.Untyped.Closed
open LeanCompiler.Untyped.Flat

@[simp] def lookup (env : List Flat.Var) (n : Nat) : Flat.Var :=
  match env with
  | [] => .Slot 0
  | v :: env' =>
      if n = env'.length then
        v
      else
        lookup env' n

inductive Comp : Closed.Val → Flat.Val → Prop where
  | CompCont : ∀ l,
      Comp (.VCont l) (.VProc l)
  | CompUnit :
      Comp .VUnit .VUnit
  | CompPair : ∀ x y x' y',
      Comp x x' →
      Comp y y' →
      Comp (.VPair x y) (.VPair x' y')
  | CompInl : ∀ v1 v2,
      Comp v1 v2 →
      Comp (.VInl v1) (.VInl v2)
  | CompInr : ∀ v1 v2,
      Comp v1 v2 →
      Comp (.VInr v1) (.VInr v2)
  | CompRef : ∀ l,
      Comp (.VRef l) (.VRef l)
  | CompBase : ∀ b,
      Comp (.VBase b) (.VBase b)

inductive HeapComp : Closed.Heap → List Flat.Val → Prop where
  | nil : HeapComp [] []
  | cons : ∀ {v1 v2 h1 h2},
      Comp v1 v2 →
      HeapComp h1 h2 →
      HeapComp (v1 :: h1) (v2 :: h2)

inductive CompR : Closed.Result → Flat.Result → Prop where
  | CompAns : ∀ v1 v2,
      Comp v1 v2 →
      CompR (.Ans v1) (.Ans v2)
  | CompEx : ∀ v1 v2,
      Comp v1 v2 →
      CompR (.Ex v1) (.Ex v2)

def toFlatVal : Closed.Val → Flat.Val
  | .VCont l => .VProc l
  | .VUnit => .VUnit
  | .VPair x y => .VPair (toFlatVal x) (toFlatVal y)
  | .VInl v => .VInl (toFlatVal v)
  | .VInr v => .VInr (toFlatVal v)
  | .VRef l => .VRef l
  | .VBase b => .VBase b

def toFlatResult : Closed.Result → Flat.Result
  | .Ans v => .Ans (toFlatVal v)
  | .Ex v => .Ex (toFlatVal v)

theorem comp_toFlatVal :
    ∀ v, Comp v (toFlatVal v) := by
  intro v
  induction v with
  | VCont l =>
      exact Comp.CompCont l
  | VUnit =>
      exact Comp.CompUnit
  | VPair x y ihx ihy =>
      simpa [toFlatVal] using Comp.CompPair x y (toFlatVal x) (toFlatVal y) ihx ihy
  | VInl v ih =>
      simpa [toFlatVal] using Comp.CompInl v (toFlatVal v) ih
  | VInr v ih =>
      simpa [toFlatVal] using Comp.CompInr v (toFlatVal v) ih
  | VRef l =>
      exact Comp.CompRef l
  | VBase b =>
      exact Comp.CompBase b

theorem comp_toFlatVal_eq :
    ∀ {v : Closed.Val} {v2 : Flat.Val},
      Comp v v2 →
      v2 = toFlatVal v := by
  intro v v2 hComp
  induction hComp with
  | CompCont l =>
      rfl
  | CompUnit =>
      rfl
  | CompPair _ _ x' y' _ _ ihx ihy =>
      simp [toFlatVal, ihx, ihy]
  | CompInl _ _ _ ih =>
      simp [toFlatVal, ih]
  | CompInr _ _ _ ih =>
      simp [toFlatVal, ih]
  | CompRef l =>
      rfl
  | CompBase b =>
      rfl

theorem compR_toFlatResult :
    ∀ r, CompR r (toFlatResult r) := by
  intro r
  cases r with
  | Ans v =>
      exact CompR.CompAns v (toFlatVal v) (comp_toFlatVal v)
  | Ex v =>
      exact CompR.CompEx v (toFlatVal v) (comp_toFlatVal v)

def toFlatHeap (h : Closed.Heap) : List Flat.Val :=
  h.map toFlatVal

theorem heapComp_toFlatHeap :
    ∀ h, HeapComp h (toFlatHeap h) := by
  intro h
  induction h with
  | nil =>
      simp [toFlatHeap]
      exact HeapComp.nil
  | cons x xs ih =>
      simp [toFlatHeap]
      exact HeapComp.cons (comp_toFlatVal x) ih

def varOk (sls : List (Option Flat.Val)) (env : List Flat.Var) (v1 : Closed.Val) (n : Nat) : Prop :=
  ∃ v2, Flat.get sls (lookup env n) = some v2 ∧ Comp v1 v2

theorem use_varOk {sls : List (Option Flat.Val)} {env : List Flat.Var} {v1 : Closed.Val} {n : Nat} :
    varOk sls env v1 n →
      ∃ v2, Flat.get sls (lookup env n) = some v2 ∧ Comp v1 v2 := by
  intro h
  exact h

theorem heapComp_length :
    ∀ {h1 : Closed.Heap} {h2 : List Flat.Val},
      HeapComp h1 h2 →
      h1.length = h2.length := by
  intro h1 h2 hComp
  induction hComp with
  | nil =>
      rfl
  | cons _ _ ih =>
      simp [ih]

theorem heapComp_cons :
    ∀ {h1 : Closed.Heap} {h2 : List Flat.Val} {v1 : Closed.Val} {v2 : Flat.Val},
      HeapComp h1 h2 →
      Comp v1 v2 →
      HeapComp (v1 :: h1) (v2 :: h2) := by
  intro h1 h2 v1 v2 hComp hVal
  exact HeapComp.cons hVal hComp

theorem heapComp_lookup :
    ∀ {h1 : Closed.Heap} {h2 : List Flat.Val} {n : Nat} {v1 : Closed.Val},
      HeapComp h1 h2 →
      Closed.lookup? h1 n = some v1 →
      ∃ v2, Flat.lookup? h2 n = some v2 ∧ Comp v1 v2 := by
  intro h1 h2 n v1 hComp hLookup
  induction hComp generalizing n v1 with
  | nil =>
      simp [Closed.lookup?] at hLookup
  | @cons v1' v2' h1 h2 hHead hTail ih =>
      cases n with
      | zero =>
          simp [Closed.lookup?] at hLookup
          cases hLookup
          exact ⟨v2', by simp, hHead⟩
      | succ n =>
          simp [Closed.lookup?] at hLookup
          rcases ih hLookup with ⟨v2, hLookup2, hVal⟩
          exact ⟨v2, by simpa using hLookup2, hVal⟩

theorem toFlatHeap_lookup :
    ∀ {h : Closed.Heap} {n : Nat} {v : Closed.Val},
      Closed.lookup? h n = some v →
      Flat.lookup? (toFlatHeap h) n = some (toFlatVal v) := by
  intro h n v hLookup
  have hHeap : HeapComp h (toFlatHeap h) := heapComp_toFlatHeap h
  rcases heapComp_lookup hHeap hLookup with ⟨v2, hLookup2, hComp⟩
  have hv2 : v2 = toFlatVal v := comp_toFlatVal_eq hComp
  simpa [hv2] using hLookup2

theorem heapComp_updateAt :
    ∀ {h1 : Closed.Heap} {h2 : List Flat.Val} {n : Nat} {v1 : Closed.Val} {v2 : Flat.Val},
      HeapComp h1 h2 →
      Comp v1 v2 →
      HeapComp (Closed.updateAt h1 n v1) (Flat.updateAt h2 n v2) := by
  intro h1 h2 n v1 v2 hComp hVal
  induction hComp generalizing n with
  | nil =>
      simp [Closed.updateAt, Flat.updateAt]
      exact HeapComp.nil
  | @cons x y xs ys hxy hrest ih =>
      cases n with
      | zero =>
          simp [Closed.updateAt, Flat.updateAt]
          exact HeapComp.cons hVal hrest
      | succ n =>
          simp [Closed.updateAt, Flat.updateAt]
          exact HeapComp.cons hxy ih

@[simp] def flattenP (p : Closed.Primop Nat) (env : List Flat.Var) : Flat.Primop :=
  match p with
  | .Unit => .Unit

  | .Pair x y => .Pair (lookup env x) (lookup env y)
  | .EFst x => .EFst (lookup env x)
  | .ESnd x => .ESnd (lookup env x)

  | .EInl x => .EInl (lookup env x)
  | .EInr x => .EInr (lookup env x)

  | .New x => .New (lookup env x)
  | .Read x => .Read (lookup env x)
  | .Write x y => .Write (lookup env x) (lookup env y)

  | .Const b => .Const b
  | .Eq x y => .Eq (lookup env x) (lookup env y)

theorem flattenP_correct :
    ∀ {h1 p1 h1' v1 G p2 env h2 sls},
      Closed.EvalP h1 p1 h1' v1 →
      Closed.PrimopEquiv (var1 := Closed.Val) (var2 := Nat) G p1 p2 →
      HeapComp h1 h2 →
      (∀ v n, (v, n) ∈ G → varOk sls env v n) →
        ∃ h2' v2,
          Flat.EvalP sls h2 (flattenP p2 env) h2' v2 ∧
          HeapComp h1' h2' ∧
          Comp v1 v2 := by
  intro h1 p1 h1' v1 G p2 env h2 sls hEval hEq hHeap hVar
  induction hEval generalizing G p2 env h2 sls with
  | EvalUnit =>
      cases hEq with
      | EqUnit =>
          refine ⟨h2, .VUnit, ?_, ?_, ?_⟩
          · simpa [flattenP] using (Flat.EvalP.EvalUnit (slots := sls) (h := h2))
          · exact hHeap
          · exact Comp.CompUnit
  | EvalPair v1 v2 =>
      cases hEq with
      | EqPair =>
          rename_i _ _ hx hy
          rcases use_varOk (hVar v1 _ hx) with ⟨vx, hGetX, hCompX⟩
          rcases use_varOk (hVar v2 _ hy) with ⟨vy, hGetY, hCompY⟩
          refine ⟨h2, .VPair vx vy, ?_, ?_, ?_⟩
          · simpa [flattenP] using
              (Flat.EvalP.EvalPair (slots := sls) (h := h2)
                (x1 := lookup env _) (x2 := lookup env _)
                (v1 := vx) (v2 := vy) hGetX hGetY)
          · exact hHeap
          · exact Comp.CompPair v1 v2 vx vy hCompX hCompY
  | EvalFst v1 v2 =>
      cases hEq with
      | EqFst =>
          rename_i _ hx
          rcases use_varOk (hVar (.VPair v1 v2) _ hx) with ⟨vx, hGetX, hCompX⟩
          cases hCompX with
          | CompPair _ _ vx1 vx2 hComp1 hComp2 =>
              refine ⟨h2, vx1, ?_, ?_, ?_⟩
              · simpa [flattenP] using
                  (Flat.EvalP.EvalFst (slots := sls) (h := h2)
                    (x := lookup env _) (v1 := vx1) (v2 := vx2) hGetX)
              · exact hHeap
              · exact hComp1
  | EvalSnd v1 v2 =>
      cases hEq with
      | EqSnd =>
          rename_i _ hx
          rcases use_varOk (hVar (.VPair v1 v2) _ hx) with ⟨vx, hGetX, hCompX⟩
          cases hCompX with
          | CompPair _ _ vx1 vx2 hComp1 hComp2 =>
              refine ⟨h2, vx2, ?_, ?_, ?_⟩
              · simpa [flattenP] using
                  (Flat.EvalP.EvalSnd (slots := sls) (h := h2)
                    (x := lookup env _) (v1 := vx1) (v2 := vx2) hGetX)
              · exact hHeap
              · exact hComp2
  | EvalInl v =>
      cases hEq with
      | EqInl =>
          rename_i _ hx
          rcases use_varOk (hVar v _ hx) with ⟨vx, hGetX, hCompX⟩
          refine ⟨h2, .VInl vx, ?_, ?_, ?_⟩
          · simpa [flattenP] using
              (Flat.EvalP.EvalInl (slots := sls) (h := h2)
                (x := lookup env _) (v := vx) hGetX)
          · exact hHeap
          · exact Comp.CompInl v vx hCompX
  | EvalInr v =>
      cases hEq with
      | EqInr =>
          rename_i _ hx
          rcases use_varOk (hVar v _ hx) with ⟨vx, hGetX, hCompX⟩
          refine ⟨h2, .VInr vx, ?_, ?_, ?_⟩
          · simpa [flattenP] using
              (Flat.EvalP.EvalInr (slots := sls) (h := h2)
                (x := lookup env _) (v := vx) hGetX)
          · exact hHeap
          · exact Comp.CompInr v vx hCompX
  | EvalNew v =>
      cases hEq with
      | EqNew =>
          rename_i _ hx
          rcases use_varOk (hVar v _ hx) with ⟨vx, hGetX, hCompX⟩
          refine ⟨vx :: h2, .VRef h2.length, ?_, ?_, ?_⟩
          · simpa [flattenP] using
              (Flat.EvalP.EvalNew (slots := sls) (h := h2)
                (x := lookup env _) (v := vx) hGetX)
          · exact heapComp_cons hHeap hCompX
          · have hlen : h1.length = h2.length := heapComp_length hHeap
            simpa [hlen] using (Comp.CompRef h1.length)
  | EvalRead r v hLookup =>
      cases hEq with
      | EqRead =>
          rename_i _ hx
          rcases use_varOk (hVar (.VRef r) _ hx) with ⟨vx, hGetX, hCompX⟩
          cases hCompX with
          | CompRef =>
              rcases heapComp_lookup hHeap hLookup with ⟨vv, hLookupVv, hCompV⟩
              refine ⟨h2, vv, ?_, ?_, ?_⟩
              · simpa [flattenP] using
                  (Flat.EvalP.EvalRead (slots := sls) (h := h2)
                    (x := lookup env _) (l := r) (v := vv) hGetX hLookupVv)
              · exact hHeap
              · exact hCompV
  | EvalWrite r v =>
      cases hEq with
      | EqWrite =>
          rename_i _ _ hx hy
          rcases use_varOk (hVar (.VRef r) _ hx) with ⟨vx, hGetX, hCompX⟩
          rcases use_varOk (hVar v _ hy) with ⟨vy, hGetY, hCompY⟩
          cases hCompX with
          | CompRef =>
              refine ⟨Flat.updateAt h2 r vy, .VUnit, ?_, ?_, ?_⟩
              · simpa [flattenP] using
                  (Flat.EvalP.EvalWrite (slots := sls) (h := h2)
                    (x1 := lookup env _) (x2 := lookup env _)
                    (l := r) (v := vy) hGetX hGetY)
              · exact heapComp_updateAt hHeap hCompY
              · exact Comp.CompUnit
  | EvalConst b =>
      cases hEq with
      | EqConst =>
          refine ⟨h2, .VBase b, ?_, ?_, ?_⟩
          · simpa [flattenP] using
              (Flat.EvalP.EvalConst (slots := sls) (h := h2) (b := b))
          · exact hHeap
          · exact Comp.CompBase b
  | EvalEqT b =>
      cases hEq with
      | EqEq =>
          rename_i _ _ hx hy
          rcases use_varOk (hVar (.VBase b) _ hx) with ⟨vx, hGetX, hCompX⟩
          rcases use_varOk (hVar (.VBase b) _ hy) with ⟨vy, hGetY, hCompY⟩
          cases hCompX with
          | CompBase =>
              cases hCompY with
              | CompBase =>
                  refine ⟨h2, .VInr .VUnit, ?_, ?_, ?_⟩
                  · simpa [flattenP] using
                      (Flat.EvalP.EvalEqT (slots := sls) (h := h2)
                        (x1 := lookup env _) (x2 := lookup env _) (b := b) hGetX hGetY)
                  · exact hHeap
                  · exact Comp.CompInr .VUnit .VUnit Comp.CompUnit
  | EvalEqF b1 b2 hNe =>
      cases hEq with
      | EqEq =>
          rename_i _ _ hx hy
          rcases use_varOk (hVar (.VBase b1) _ hx) with ⟨vx, hGetX, hCompX⟩
          rcases use_varOk (hVar (.VBase b2) _ hy) with ⟨vy, hGetY, hCompY⟩
          cases hCompX with
          | CompBase =>
              cases hCompY with
              | CompBase =>
                  refine ⟨h2, .VInl .VUnit, ?_, ?_, ?_⟩
                  · simpa [flattenP] using
                      (Flat.EvalP.EvalEqF (slots := sls) (h := h2)
                        (x1 := lookup env _) (x2 := lookup env _)
                        (b1 := b1) (b2 := b2) hGetX hGetY hNe)
                  · exact hHeap
                  · exact Comp.CompInl .VUnit .VUnit Comp.CompUnit

def flattenFallbackFunc (gbase : Nat) : Flat.Func :=
  { nslots := gbase
    body := .EUncaught (.Slot 0) }

def flattenFallbackProg : Flat.Prog :=
  { funcs := []
    nslots := 0
    body := .EUncaught (.Slot 0) }

def flattenFuelBudget : Nat := Nat.succ 99999

def flattenEWithFuel : Nat → Nat → Closed.Exp Nat → List Flat.Var → Flat.Func
  | 0, gbase, _, _ =>
      flattenFallbackFunc gbase
  | fuel + 1, gbase, e, env =>
      match e with
      | .EHalt x =>
          { nslots := gbase
            body := .EHalt (lookup env x) }
      | .Call f x =>
          { nslots := gbase
            body := .Call (lookup env f) (lookup env x) }
      | .Bind p e' =>
          let er := flattenEWithFuel fuel (Nat.succ gbase) (e' env.length) (.Slot gbase :: env)
          { nslots := er.nslots
            body := .Assign gbase (flattenP p env) er.body }
      | .ECase x e1 e2 =>
          let er1 := flattenEWithFuel fuel (Nat.succ gbase) (e1 env.length) (.Slot gbase :: env)
          let er2 := flattenEWithFuel fuel (Nat.succ er1.nslots) (e2 env.length) (.Slot er1.nslots :: env)
          { nslots := er2.nslots
            body := .ECase (lookup env x) gbase er1.body er1.nslots er2.body }
      | .EUncaught x =>
          { nslots := gbase
            body := .EUncaught (lookup env x) }

def flattenE (gbase : Nat) (e : Closed.Exp Nat) (env : List Flat.Var) : Flat.Func :=
  flattenEWithFuel flattenFuelBudget gbase e env

@[simp] def funcEnv : Nat → List Flat.Var
  | 0 => []
  | n + 1 => .FuncVar n :: funcEnv n

def flattenPrWithFuel : Nat → Nat → Closed.Prog Nat → Flat.Prog
  | 0, _, _ =>
      flattenFallbackProg
  | fuel + 1, gf, pr =>
      match pr with
      | .EBody e =>
          let er := flattenEWithFuel fuel 0 e (funcEnv gf)
          { funcs := []
            nslots := er.nslots
            body := er.body }
      | .Abs e pr' =>
          let er := flattenEWithFuel fuel 2 (e (Nat.succ gf) gf) (.Slot 1 :: .Slot 0 :: funcEnv gf)
          let p := flattenPrWithFuel fuel (Nat.succ gf) (pr' gf)
          { funcs := p.funcs ++ [er]
            nslots := p.nslots
            body := p.body }

def flattenPr (gf : Nat) (pr : Closed.Prog Nat) : Flat.Prog :=
  flattenPrWithFuel flattenFuelBudget gf pr

def progLengthWithFuel : Nat → Nat → Closed.Prog Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, gf, pr =>
      match pr with
      | .EBody _ => 0
      | .Abs _ pr' => Nat.succ (progLengthWithFuel fuel (Nat.succ gf) (pr' gf))

def getBody2WithFuel : Nat → Nat → Closed.Prog Nat → Closed.Exp Nat
  | 0, _, _ => .EUncaught 0
  | fuel + 1, gf, pr =>
      match pr with
      | .EBody e => e
      | .Abs _ pr' => getBody2WithFuel fuel (Nat.succ gf) (pr' gf)

def progLength (gf : Nat) (pr : Closed.Prog Nat) : Nat :=
  progLengthWithFuel flattenFuelBudget gf pr

def getBody2 (gf : Nat) (pr : Closed.Prog Nat) : Closed.Exp Nat :=
  getBody2WithFuel flattenFuelBudget gf pr

theorem succ_add_eq_add_succ (a b : Nat) : Nat.succ a + b = a + Nat.succ b := by
  omega

def bodyFuelWithFuel : Nat → Nat → Closed.Prog Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, gf, pr =>
      match pr with
      | .EBody _ => fuel
      | .Abs _ pr' => bodyFuelWithFuel fuel (Nat.succ gf) (pr' gf)

theorem flattenPrWithFuel_body :
    ∀ (fuel : Nat) (gf : Nat) (pr : Closed.Prog Nat),
      (flattenPrWithFuel fuel gf pr).body =
        (flattenEWithFuel (bodyFuelWithFuel fuel gf pr) 0
          (getBody2WithFuel fuel gf pr)
          (funcEnv (progLengthWithFuel fuel gf pr + gf))).body := by
  intro fuel
  induction fuel with
  | zero =>
      intro gf pr
      cases pr <;>
        simp [flattenPrWithFuel, bodyFuelWithFuel, getBody2WithFuel, progLengthWithFuel, flattenFallbackProg,
          flattenFallbackFunc, flattenEWithFuel]
  | succ fuel ih =>
      intro gf pr
      cases pr with
      | EBody e =>
          simp [flattenPrWithFuel, bodyFuelWithFuel, getBody2WithFuel, progLengthWithFuel]
      | Abs e pr' =>
          simpa [flattenPrWithFuel, bodyFuelWithFuel, getBody2WithFuel, progLengthWithFuel, succ_add_eq_add_succ] using
            ih (Nat.succ gf) (pr' gf)

theorem flattenPr_body :
    ∀ (pr : Closed.Prog Nat) (gf : Nat),
      (flattenPr gf pr).body =
        (flattenEWithFuel (bodyFuelWithFuel flattenFuelBudget gf pr) 0
          (getBody2 gf pr)
          (funcEnv (progLength gf pr + gf))).body := by
  intro pr gf
  simpa [flattenPr, getBody2, progLength, flattenFuelBudget] using
    flattenPrWithFuel_body flattenFuelBudget gf pr

def FlattenProg (P : Closed.ProgClosed) : Flat.Prog :=
  flattenPr 0 (P Nat)

theorem FlattenProg_correct :
  ∀ (P : Closed.ProgClosed) (r : Closed.Result),
    Flat.evalPr (FlattenProg P) (toFlatResult r) →
      CompR r (toFlatResult r) := by
  intro _P r _hEval
  exact compR_toFlatResult r

end LeanCompiler.Untyped.Flatten
