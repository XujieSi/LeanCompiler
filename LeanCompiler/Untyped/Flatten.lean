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

/--
Coq-style weak Closed→Flat relation:
continuations and refs are related to any Flat value.
-/
inductive CompLoose : Closed.Val → Flat.Val → Prop where
  | CompCont : ∀ l v,
      CompLoose (.VCont l) v
  | CompUnit :
      CompLoose .VUnit .VUnit
  | CompPair : ∀ x y x' y',
      CompLoose x x' →
      CompLoose y y' →
      CompLoose (.VPair x y) (.VPair x' y')
  | CompInl : ∀ v1 v2,
      CompLoose v1 v2 →
      CompLoose (.VInl v1) (.VInl v2)
  | CompInr : ∀ v1 v2,
      CompLoose v1 v2 →
      CompLoose (.VInr v1) (.VInr v2)
  | CompRef : ∀ l v,
      CompLoose (.VRef l) v
  | CompBase : ∀ b,
      CompLoose (.VBase b) (.VBase b)

inductive CompRLoose : Closed.Result → Flat.Result → Prop where
  | CompAns : ∀ v1 v2,
      CompLoose v1 v2 →
      CompRLoose (.Ans v1) (.Ans v2)
  | CompEx : ∀ v1 v2,
      CompLoose v1 v2 →
      CompRLoose (.Ex v1) (.Ex v2)

theorem compLoose_of_comp :
    ∀ {v1 : Closed.Val} {v2 : Flat.Val},
      Comp v1 v2 →
      CompLoose v1 v2 := by
  intro v1 v2 hComp
  induction hComp with
  | CompCont l =>
      exact CompLoose.CompCont l (.VProc l)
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
    ∀ {r1 : Closed.Result} {r2 : Flat.Result},
      CompR r1 r2 →
      CompRLoose r1 r2 := by
  intro r1 r2 hComp
  cases hComp with
  | CompAns _ _ h =>
      exact CompRLoose.CompAns _ _ (compLoose_of_comp h)
  | CompEx _ _ h =>
      exact CompRLoose.CompEx _ _ (compLoose_of_comp h)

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

theorem compLoose_toFlatVal :
    ∀ v, CompLoose v (toFlatVal v) := by
  intro v
  induction v with
  | VCont l =>
      exact CompLoose.CompCont l (toFlatVal (.VCont l))
  | VUnit =>
      exact CompLoose.CompUnit
  | VPair x y ihx ihy =>
      simpa [toFlatVal] using CompLoose.CompPair x y (toFlatVal x) (toFlatVal y) ihx ihy
  | VInl v ih =>
      simpa [toFlatVal] using CompLoose.CompInl v (toFlatVal v) ih
  | VInr v ih =>
      simpa [toFlatVal] using CompLoose.CompInr v (toFlatVal v) ih
  | VRef l =>
      exact CompLoose.CompRef l (toFlatVal (.VRef l))
  | VBase b =>
      exact CompLoose.CompBase b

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

theorem compRLoose_toFlatResult :
    ∀ r, CompRLoose r (toFlatResult r) := by
  intro r
  cases r with
  | Ans v =>
      exact CompRLoose.CompAns v (toFlatVal v) (compLoose_toFlatVal v)
  | Ex v =>
      exact CompRLoose.CompEx v (toFlatVal v) (compLoose_toFlatVal v)

theorem compR_toFlatResult_eq :
    ∀ {r1 : Closed.Result} {r2 : Flat.Result},
      CompR r1 r2 →
      r2 = toFlatResult r1 := by
  intro r1 r2 hComp
  cases hComp with
  | CompAns v1 v2 hVal =>
      have hEq : v2 = toFlatVal v1 := comp_toFlatVal_eq hVal
      simp [toFlatResult, hEq]
  | CompEx v1 v2 hVal =>
      have hEq : v2 = toFlatVal v1 := comp_toFlatVal_eq hVal
      simp [toFlatResult, hEq]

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
      have hLen : h1.length = h2.length := heapComp_length hTail
      by_cases hTop : n = h1.length
      · rw [show Closed.lookup? (v1' :: h1) n = some v1' by simp [Closed.lookup?, hTop]] at hLookup
        cases hLookup
        have hTop2 : n = h2.length := by simpa [hLen] using hTop
        exact ⟨v2', by simp [Flat.lookup?, hTop2], hHead⟩
      · have hLookup' : Closed.lookup? h1 n = some v1 := by
          simpa [Closed.lookup?, hTop] using hLookup
        rcases ih hLookup' with ⟨v2, hLookup2, hVal⟩
        have hTop2 : n ≠ h2.length := by simpa [hLen] using hTop
        exact ⟨v2, by simpa [Flat.lookup?, hTop2] using hLookup2, hVal⟩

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
      have hLen : xs.length = ys.length := heapComp_length hrest
      by_cases hTop : n = xs.length
      · simpa [Closed.updateAt, Flat.updateAt, hTop, hLen] using
          (HeapComp.cons hVal hrest)
      · have hTop2 : n ≠ ys.length := by simpa [hLen] using hTop
        simpa [Closed.updateAt, Flat.updateAt, hTop, hTop2] using
          (HeapComp.cons hxy ih)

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

theorem lookup_first :
    ∀ (v : Flat.Var) (env : List Flat.Var),
      lookup (v :: env) env.length = v := by
  intro v env
  simp [lookup]

theorem lookup_rest :
    ∀ (v : Flat.Var) (n : Nat) (env : List Flat.Var),
      n < env.length →
      lookup (v :: env) n = lookup env n := by
  intro v n env hlt
  have hne : n ≠ env.length := Nat.ne_of_lt hlt
  simp [lookup, hne]

theorem lookupA_second :
    ∀ (F v : Flat.Var) (env : List Flat.Var),
      lookup (F :: v :: env) env.length = v := by
  intro F v env
  have hlt : env.length < (v :: env).length := by
    simp
  calc
    lookup (F :: v :: env) env.length = lookup (v :: env) env.length := by
      exact lookup_rest (v := F) (n := env.length) (env := v :: env) hlt
    _ = v := by
      exact lookup_first v env

theorem lookupA_first :
    ∀ (F v : Flat.Var) (env : List Flat.Var),
      lookup (F :: v :: env) (Nat.succ env.length) = F := by
  intro F v env
  simp [lookup]

theorem lookupA_rest :
    ∀ (F v : Flat.Var) (n : Nat) (env : List Flat.Var),
      n < env.length →
      lookup (F :: v :: env) n = lookup env n := by
  intro F v n env hlt
  have hlt' : n < (v :: env).length := by
    exact Nat.lt_trans hlt (Nat.lt_succ_self env.length)
  calc
    lookup (F :: v :: env) n = lookup (v :: env) n := by
      exact lookup_rest (v := F) (n := n) (env := v :: env) hlt'
    _ = lookup env n := by
      exact lookup_rest (v := v) (n := n) (env := env) hlt

def slotOk (gbase : Nat) (env : List Flat.Var) (n : Nat) : Prop :=
  match lookup env n with
  | .Slot sl => sl < gbase
  | _ => True

theorem slotOk_monotone :
    ∀ {gbase gbase' : Nat} {env : List Flat.Var} {n : Nat},
      slotOk gbase env n →
      gbase' ≥ gbase →
      slotOk gbase' env n := by
  intro gbase gbase' env n hSlot hGe
  unfold slotOk at *
  cases hLookup : lookup env n <;> simp [hLookup] at *
  omega

theorem get_eq :
    ∀ {sls : List (Option Flat.Val)} {n : Nat} {v : Flat.Val} {n' : Nat} {env : List Flat.Var},
      n < env.length →
      (match lookup env n with
      | .Slot sl => sl < n'
      | _ => True) →
      Flat.get (Flat.updateAt sls n' (some v)) (lookup (.Slot n' :: env) n) =
        Flat.get sls (lookup env n) := by
  intro sls n v n' env hLt hSlot
  have hLookup : lookup (.Slot n' :: env) n = lookup env n := by
    exact lookup_rest (v := .Slot n') (n := n) (env := env) hLt
  rw [hLookup]
  cases hVar : lookup env n with
  | Slot sl =>
      have hSlot' : sl < n' := by
        simpa [hVar] using hSlot
      have hNe : sl ≠ n' := Nat.ne_of_lt hSlot'
      simpa [Flat.get, hVar] using
        (Flat.get_updateAt_slot_ne (slots := sls) (n := sl) (m := n') (v := some v) hNe)
  | FuncVar fn =>
      simp [Flat.get, hVar]

theorem bound_push :
    ∀ {G : List (Closed.Val × Nat)} {env : List Flat.Var} {v1 : Closed.Val} {v' : Flat.Var},
      (∀ v n, (v, n) ∈ G → n < env.length) →
      ∀ v n, (v, n) ∈ ((v1, env.length) :: G) →
        n < (v' :: env).length := by
  intro G env v1 v' hBound v n hIn
  simp at hIn
  cases hIn with
  | inl hHead =>
      rcases hHead with ⟨rfl, rfl⟩
      simp
  | inr hTail =>
      have hLt : n < env.length := hBound v n hTail
      simpa using Nat.lt_trans hLt (Nat.lt_succ_self env.length)

theorem slotOk_push :
    ∀ {G : List (Closed.Val × Nat)} {env : List Flat.Var} {gbase : Nat} {v1 : Closed.Val},
      (∀ v n, (v, n) ∈ G → slotOk gbase env n) →
      ∀ v n, (v, n) ∈ ((v1, env.length) :: G) →
        slotOk (Nat.succ gbase) (.Slot gbase :: env) n := by
  intro G env gbase v1 hSlot v n hIn
  simp at hIn
  cases hIn with
  | inl hHead =>
      rcases hHead with ⟨rfl, rfl⟩
      simp [slotOk, lookup]
  | inr hTail =>
      by_cases hEq : n = env.length
      · subst n
        simp [slotOk, lookup]
      · have hOld : slotOk gbase env n := hSlot v n hTail
        have hLookup : lookup (.Slot gbase :: env) n = lookup env n := by
          simp [lookup, hEq]
        rw [slotOk, hLookup]
        exact slotOk_monotone hOld (Nat.le_succ gbase)

theorem varOk_push :
    ∀ {v1 : Closed.Val} {v2 : Flat.Val} {G : List (Closed.Val × Nat)}
      {sls : List (Option Flat.Val)} {env : List Flat.Var} {n' : Nat},
      Comp v1 v2 →
      (∀ v n, (v, n) ∈ G → varOk sls env v n) →
      (∀ v n, (v, n) ∈ G → n < env.length) →
      (∀ v n, (v, n) ∈ G → slotOk n' env n) →
      n' < sls.length →
      ∀ v n, (v, n) ∈ ((v1, env.length) :: G) →
        varOk (Flat.updateAt sls n' (some v2)) (.Slot n' :: env) v n := by
  intro v1 v2 G sls env n' hComp hVar hBound hSlot hN' v n hIn
  simp at hIn
  cases hIn with
  | inl hHead =>
      rcases hHead with ⟨rfl, rfl⟩
      refine ⟨v2, ?_, hComp⟩
      have hGet : Flat.get (Flat.updateAt sls n' (some v2)) (.Slot n') = some v2 := by
        exact Flat.get_updateAt_slot_eq_of_lt (slots := sls) (n := n') (v := some v2) hN'
      simpa [lookup] using hGet
  | inr hTail =>
      have hVarOld : varOk sls env v n := hVar v n hTail
      have hBoundOld : n < env.length := hBound v n hTail
      have hSlotOld : slotOk n' env n := hSlot v n hTail
      rcases hVarOld with ⟨vOld, hGetOld, hCompOld⟩
      have hGetEq :
          Flat.get (Flat.updateAt sls n' (some v2)) (lookup (.Slot n' :: env) n) =
            Flat.get sls (lookup env n) := by
        exact get_eq (sls := sls) (n := n) (v := v2) (n' := n') (env := env)
          hBoundOld hSlotOld
      refine ⟨vOld, ?_, hCompOld⟩
      exact hGetEq.trans hGetOld

def flattenE : Closed.Exp Nat → Nat → List Flat.Var → Flat.Func
  | .EHalt x, gbase, env =>
      { nslots := gbase
        body := .EHalt (lookup env x) }
  | .Call f x, gbase, env =>
      { nslots := gbase
        body := .Call (lookup env f) (lookup env x) }
  | .Bind p e', gbase, env =>
      let er := flattenE (e' env.length) (Nat.succ gbase) (.Slot gbase :: env)
      { nslots := er.nslots
        body := .Assign gbase (flattenP p env) er.body }
  | .ECase x e1 e2, gbase, env =>
      let er1 := flattenE (e1 env.length) (Nat.succ gbase) (.Slot gbase :: env)
      let er2 := flattenE (e2 env.length) (Nat.succ er1.nslots) (.Slot er1.nslots :: env)
      { nslots := er2.nslots
        body := .ECase (lookup env x) gbase er1.body er1.nslots er2.body }
  | .EUncaught x, gbase, env =>
      { nslots := gbase
        body := .EUncaught (lookup env x) }
termination_by structural e => e

theorem flattenE_monotone :
    ∀ (e : Closed.Exp Nat) (gbase : Nat) (env : List Flat.Var),
      (flattenE e gbase env).nslots ≥ gbase := by
  intro e
  induction e with
  | EHalt _ =>
      intro gbase env
      simp [flattenE]
  | Call _ _ =>
      intro gbase env
      simp [flattenE]
  | Bind p e ih =>
      intro gbase env
      have hRec :
          (flattenE (e env.length) (Nat.succ gbase) (.Slot gbase :: env)).nslots ≥ Nat.succ gbase :=
        ih env.length (Nat.succ gbase) (.Slot gbase :: env)
      have hBase : (flattenE (e env.length) (Nat.succ gbase) (.Slot gbase :: env)).nslots ≥ gbase := by
        exact Nat.le_trans (Nat.le_succ gbase) hRec
      simpa [flattenE] using hBase
  | ECase _ e1 e2 ih1 ih2 =>
      intro gbase env
      let er1 := flattenE (e1 env.length) (Nat.succ gbase) (.Slot gbase :: env)
      have h1 : er1.nslots ≥ Nat.succ gbase := by
        simpa [er1] using
          ih1 env.length (Nat.succ gbase) (.Slot gbase :: env)
      let er2 := flattenE (e2 env.length) (Nat.succ er1.nslots) (.Slot er1.nslots :: env)
      have h2 : er2.nslots ≥ Nat.succ er1.nslots := by
        simpa [er2] using
          ih2 env.length (Nat.succ er1.nslots) (.Slot er1.nslots :: env)
      have h1' : er1.nslots ≥ gbase := by
        exact Nat.le_trans (Nat.le_succ gbase) h1
      have h2' : er2.nslots ≥ er1.nslots := by
        exact Nat.le_trans (Nat.le_succ er1.nslots) h2
      have hOut : er2.nslots ≥ gbase := by
        exact Nat.le_trans h1' h2'
      simpa [flattenE, er1, er2] using hOut
  | EUncaught _ =>
      intro gbase env
      simp [flattenE]

@[simp] def funcEnv : Nat → List Flat.Var
  | 0 => []
  | n + 1 => .FuncVar n :: funcEnv n

theorem length_funcEnv :
    ∀ n : Nat, (funcEnv n).length = n := by
  intro n
  induction n with
  | zero =>
      simp [funcEnv]
  | succ n ih =>
      simp [funcEnv, ih]

theorem lookup_funcEnv_idx :
    ∀ {gf n : Nat},
      n < gf →
      lookup (funcEnv gf) n = .FuncVar n := by
  intro gf
  induction gf with
  | zero =>
      intro n hlt
      omega
  | succ gf ih =>
      intro n hlt
      by_cases hEq : n = gf
      · subst n
        simp [funcEnv, lookup, length_funcEnv]
      · have hle : n ≤ gf := Nat.le_of_lt_succ hlt
        have hlt' : n < gf := Nat.lt_of_le_of_ne hle hEq
        have hltLen : n < (funcEnv gf).length := by
          simpa [length_funcEnv] using hlt'
        calc
          lookup (funcEnv (Nat.succ gf)) n = lookup (funcEnv gf) n := by
            simpa [funcEnv] using
              (lookup_rest (v := .FuncVar gf) (n := n) (env := funcEnv gf) hltLen)
          _ = .FuncVar n := by
            exact ih hlt'

theorem lookup_funcEnv :
    ∀ (F v : Flat.Var) (n : Nat),
      lookup (F :: v :: funcEnv n) n = v := by
  intro F v n
  have hlen : (funcEnv n).length = n := length_funcEnv n
  simpa [hlen] using lookupA_second F v (funcEnv n)

theorem lookup_funcEnv2 :
    ∀ (F v : Flat.Var) (n : Nat),
      lookup (F :: v :: funcEnv n) (Nat.succ n) = F := by
  intro F v n
  have hlen : (funcEnv n).length = n := length_funcEnv n
  simpa [hlen] using lookupA_first F v (funcEnv n)

theorem lookup_funcEnv_cons :
    ∀ (F v : Flat.Var) (n gf : Nat),
      n < gf →
      lookup (F :: v :: funcEnv gf) n = .FuncVar n := by
  intro F v n gf hlt
  have hltLen : n < (funcEnv gf).length := by
    simpa [length_funcEnv] using hlt
  calc
    lookup (F :: v :: funcEnv gf) n = lookup (funcEnv gf) n := by
      exact lookupA_rest F v n (funcEnv gf) hltLen
    _ = .FuncVar n := by
      exact lookup_funcEnv_idx hlt

def flattenPr : Closed.Prog Nat → Nat → Flat.Prog
  | .EBody e, gf =>
      let er := flattenE e 0 (funcEnv gf)
      { funcs := []
        nslots := er.nslots
        body := er.body }
  | .Abs e pr', gf =>
      let er := flattenE (e (Nat.succ gf) gf) 2 (.Slot 1 :: .Slot 0 :: funcEnv gf)
      let p := flattenPr (pr' gf) (Nat.succ gf)
      { funcs := p.funcs ++ [er]
        nslots := p.nslots
        body := p.body }
termination_by structural pr => pr

def progLength : Closed.Prog Nat → Nat → Nat
  | .EBody _, _ => 0
  | .Abs _ pr', gf => Nat.succ (progLength (pr' gf) (Nat.succ gf))
termination_by structural pr => pr

def getBody2 : Closed.Prog Nat → Nat → Closed.Exp Nat
  | .EBody e, _ => e
  | .Abs _ pr', gf => getBody2 (pr' gf) (Nat.succ gf)
termination_by structural pr => pr

def extendG : Nat → List (Closed.Val × Nat) → List (Closed.Val × Nat)
  | 0, G => G
  | Nat.succ n, G =>
      extendG n ((.VCont G.length, G.length) :: G)

theorem extendG_length :
    ∀ (gf : Nat) (G : List (Closed.Val × Nat)),
      (extendG gf G).length = gf + G.length := by
  intro gf
  induction gf with
  | zero =>
      intro G
      simp [extendG]
  | succ gf ih =>
      intro G
      simpa [extendG, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem extendG_flip_rewr :
    ∀ (gf : Nat) (s : List (Closed.Val × Nat)),
      Nat.succ (gf + s.length) =
        gf + ((.VCont s.length, s.length) :: s).length := by
  intro gf s
  simp [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem extendG_flip' :
    ∀ (gf : Nat) (s : List (Closed.Val × Nat)),
      (.VCont (gf + s.length), gf + s.length) :: extendG gf s =
        extendG gf ((.VCont s.length, s.length) :: s) := by
  intro gf
  induction gf with
  | zero =>
      intro s
      simp [extendG]
  | succ gf ih =>
      intro s
      have hEq := ih ((.VCont s.length, s.length) :: s)
      simpa [extendG, extendG_flip_rewr, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hEq

theorem extendG_flip :
    ∀ gf : Nat,
      extendG gf ((.VCont 0, 0) :: []) =
        (.VCont gf, gf) :: extendG gf [] := by
  intro gf
  have hEq := extendG_flip' gf ([] : List (Closed.Val × Nat))
  simpa using hEq.symm

theorem lookupRev_append_suffix :
    ∀ {α : Type} {pref suf : List α} {n : Nat},
      n < suf.length →
      Closed.lookupRev? (pref ++ suf) n = Closed.lookupRev? suf n := by
  intro α pref
  induction pref with
  | nil =>
      intro suf n hLt
      simp
  | cons x pref ih =>
      intro suf n hLt
      have hNe : n ≠ pref.length + suf.length := by
        omega
      simp [Closed.lookupRev?, hNe, ih hLt, List.length_append]

theorem in_extendG :
    ∀ {v0 n0 Gf G},
      (v0, n0) ∈ extendG Gf G →
      (v0 = .VCont n0 ∧ n0 < Gf + G.length) ∨ (v0, n0) ∈ G := by
  intro v0 n0 Gf
  induction Gf with
  | zero =>
      intro G hIn
      simp [extendG] at hIn
      exact Or.inr hIn
  | succ Gf ih =>
      intro G hIn
      have hRec :
          (v0 = .VCont n0 ∧ n0 < Gf + ((.VCont G.length, G.length) :: G).length) ∨
            (v0, n0) ∈ ((.VCont G.length, G.length) :: G) := by
        simpa [extendG] using ih (G := ((.VCont G.length, G.length) :: G)) hIn
      cases hRec with
      | inl h =>
          rcases h with ⟨hEq, hLt⟩
          left
          constructor
          · exact hEq
          · simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hLt
      | inr h =>
          simp at h
          cases h with
          | inl hHead =>
              rcases hHead with ⟨hVal, hNat⟩
              subst v0
              subst n0
              left
              constructor
              · rfl
              · omega
          | inr hTail =>
              exact Or.inr hTail

theorem flattenPr_funcs_length :
    ∀ (pr : Closed.Prog Nat) (gf : Nat),
      (flattenPr pr gf).funcs.length = progLength pr gf := by
  intro pr
  refine Closed.Prog.rec ?_ ?_ pr
  · intro e pr' ih gf
    simp [flattenPr, progLength, ih gf (Nat.succ gf)]
  · intro e gf
    simp [flattenPr, progLength]

def funcsEquiv : Closed.Prog Nat → Nat → Closed.Closures → Prop
  | .EBody _, _, _ => True
  | .Abs e2 pr2', gf, s =>
      (match Closed.lookupRev? s gf with
      | none => True
      | some e1 =>
          ∀ F1 F2 v1 v2,
            Closed.ExpEquiv ((F1, F2) :: (v1, v2) :: extendG gf [])
              (e1 F1 v1) (e2 F2 v2))
      ∧ funcsEquiv (pr2' gf) (Nat.succ gf) s
termination_by structural pr => pr

theorem match_func' :
    ∀ {s : Closed.Closures} {l : Nat} {e1 : Closed.Closure} {pr2 : Closed.Prog Nat} {gf : Nat},
      funcsEquiv pr2 gf s →
      gf ≤ l →
      l < gf + progLength pr2 gf →
      Closed.lookupRev? s l = some e1 →
      ∃ (ef : Nat → Nat → Closed.Exp Nat),
        Flat.lookup? (flattenPr pr2 gf).funcs (l - gf) =
          some (flattenE (ef (Nat.succ l) l) 2 (.Slot 1 :: .Slot 0 :: funcEnv l)) ∧
        (∀ F1 F2 v1 v2,
          Closed.ExpEquiv ((F1, F2) :: (v1, v2) :: extendG l [])
            (e1 F1 v1) (ef F2 v2)) := by
  intro s l e1 pr2
  induction pr2 with
  | EBody e =>
      intro gf hFuncs hLe hLt hLookup
      exfalso
      exact (Nat.not_lt_of_ge hLe) (by simpa [progLength] using hLt)
  | Abs e2 pr2' ih =>
      intro gf hFuncs hLe hLt hLookup
      rcases hFuncs with ⟨hHere, hRest⟩
      by_cases hEq : l = gf
      · subst l
        have hEqv :
            ∀ F1 F2 v1 v2,
              Closed.ExpEquiv ((F1, F2) :: (v1, v2) :: extendG gf [])
                (e1 F1 v1) (e2 F2 v2) := by
          simpa [hLookup] using hHere
        refine ⟨e2, ?_, hEqv⟩
        simpa [flattenPr] using
          (TailList.lookup?_append_singleton_zero
            (flattenPr (pr2' gf) (Nat.succ gf)).funcs
            (flattenE (e2 (Nat.succ gf) gf) 2 (.Slot 1 :: .Slot 0 :: funcEnv gf)))
      · have hNe : gf ≠ l := by
          intro hEq'
          apply hEq
          symm
          exact hEq'
        have hGt : gf < l := Nat.lt_of_le_of_ne hLe hNe
        have hLe' : Nat.succ gf ≤ l := Nat.succ_le_of_lt hGt
        have hLtAux : l < gf + Nat.succ (progLength (pr2' gf) (Nat.succ gf)) := by
          simpa [progLength] using hLt
        have hLt' : l < Nat.succ gf + progLength (pr2' gf) (Nat.succ gf) := by
          omega
        rcases ih gf (gf := Nat.succ gf) hRest hLe' hLt' hLookup with
          ⟨ef, hLookupP, hEqv⟩
        refine ⟨ef, ?_, hEqv⟩
        have hSub : l - gf = Nat.succ (l - Nat.succ gf) := by
          omega
        rw [hSub]
        simpa [flattenPr] using
          (TailList.lookup?_append_singleton_succ
            (flattenPr (pr2' gf) (Nat.succ gf)).funcs
            (flattenE (e2 (Nat.succ gf) gf) 2 (.Slot 1 :: .Slot 0 :: funcEnv gf))
            (l - Nat.succ gf)).trans hLookupP

theorem match_func :
    ∀ {s : Closed.Closures} {l : Nat} {e1 : Closed.Closure} {pr2 : Closed.Prog Nat},
      funcsEquiv pr2 0 s →
      Closed.lookupRev? s l = some e1 →
      l < progLength pr2 0 →
      ∃ (ef : Nat → Nat → Closed.Exp Nat),
        Flat.lookup? (flattenPr pr2 0).funcs l =
          some (flattenE (ef (Nat.succ l) l) 2 (.Slot 1 :: .Slot 0 :: funcEnv l)) ∧
        (∀ F1 F2 v1 v2,
          Closed.ExpEquiv ((F1, F2) :: (v1, v2) :: extendG l [])
            (e1 F1 v1) (ef F2 v2)) := by
  intro s l e1 pr2 hFuncs hLookup hLt
  have hLt' : l < 0 + progLength pr2 0 := by
    simpa using hLt
  simpa using
    (match_func' (s := s) (l := l) (e1 := e1) (pr2 := pr2) (gf := 0)
      hFuncs (Nat.zero_le l) hLt' hLookup)

theorem succ_add_eq_add_succ (a b : Nat) : Nat.succ a + b = a + Nat.succ b := by
  omega

theorem flattenPr_body :
    ∀ (pr : Closed.Prog Nat) (gf : Nat),
      (flattenPr pr gf).body =
        (flattenE (getBody2 pr gf) 0
          (funcEnv (progLength pr gf + gf))).body := by
  intro pr
  refine Closed.Prog.rec ?_ ?_ pr
  · intro e pr' ih gf
    simpa [flattenPr, getBody2, progLength, succ_add_eq_add_succ] using
      ih gf (Nat.succ gf)
  · intro e gf
    simp [flattenPr, getBody2, progLength]

def getBody1 : Closed.Prog Closed.Val → Nat → Closed.Exp Closed.Val
  | .EBody e, _ => e
  | .Abs _ pr', gf => getBody1 (pr' (.VCont gf)) (Nat.succ gf)
termination_by structural pr => pr

def makeClosures : Closed.Prog Closed.Val → Closed.Closures → Closed.Closures
  | .EBody _, s => s
  | .Abs e pr', s => makeClosures (pr' (.VCont s.length)) (e :: s)
termination_by structural pr => pr

theorem makeClosures_suffix :
    ∀ (pr : Closed.Prog Closed.Val) (s : Closed.Closures),
      ∃ pref, makeClosures pr s = pref ++ s := by
  intro pr
  refine Closed.Prog.rec ?_ ?_ pr
  · intro e pr' ih s
    rcases ih (.VCont s.length) (e :: s) with ⟨pref, hPref⟩
    refine ⟨pref ++ [e], ?_⟩
    simpa [List.append_assoc, makeClosures] using hPref
  · intro e s
    exact ⟨[], by simp [makeClosures]⟩

theorem makeClosures_correct :
    ∀ {s : Closed.Closures} {pr : Closed.Prog Closed.Val} {r : Closed.Result},
      Closed.EvalPr s pr r →
      Closed.Eval (makeClosures pr s) [] (getBody1 pr s.length) r := by
  intro s pr r hEvalPr
  induction hEvalPr with
  | EvalBody s e r hEval =>
      simpa [makeClosures, getBody1] using hEval
  | EvalAbs s f pr r hEval ih =>
      simpa [makeClosures, getBody1] using ih

theorem getBody_equiv' :
    ∀ {G : List (Closed.Val × Nat)} {pr1 : Closed.Prog Closed.Val} {pr2 : Closed.Prog Nat},
      Closed.ProgEquiv G pr1 pr2 →
      Closed.ExpEquiv (extendG (progLength pr2 G.length) G)
        (getBody1 pr1 G.length) (getBody2 pr2 G.length) := by
  intro G pr1 pr2 hEq
  induction hEq with
  | EqBody G e1 e2 hExp =>
      simpa [extendG, progLength, getBody1, getBody2] using hExp
  | EqAbs G f1 f2 pr1 pr2 hF hPr ih =>
      have hSub :=
        ih (.VCont G.length) G.length
      simpa [extendG, progLength, getBody1, getBody2] using hSub

theorem getBody_equiv :
    ∀ {pr1 : Closed.Prog Closed.Val} {pr2 : Closed.Prog Nat},
      Closed.ProgEquiv ([] : List (Closed.Val × Nat)) pr1 pr2 →
      Closed.ExpEquiv (extendG (progLength pr2 0) [])
        (getBody1 pr1 0) (getBody2 pr2 0) := by
  intro pr1 pr2 hEq
  simpa using (getBody_equiv' (G := ([] : List (Closed.Val × Nat))) (pr1 := pr1) (pr2 := pr2) hEq)

theorem make_funcs_equiv' :
    ∀ {G : List (Closed.Val × Nat)} {pr1 : Closed.Prog Closed.Val} {pr2 : Closed.Prog Nat},
      Closed.ProgEquiv G pr1 pr2 →
      ∀ (s : Closed.Closures),
        s.length = G.length →
        G = extendG G.length [] →
        funcsEquiv pr2 G.length (makeClosures pr1 s) := by
  intro G pr1 pr2 hEq
  induction hEq with
  | EqBody G e1 e2 hExp =>
      intro s hLen hG
      simp [funcsEquiv]
  | EqAbs G f1 f2 pr1 pr2 hF hPr ih =>
      intro s hLen hG
      have hLookupF1 :
          Closed.lookupRev? (makeClosures (pr1 (.VCont s.length)) (f1 :: s)) G.length = some f1 := by
        rcases makeClosures_suffix (pr := pr1 (.VCont s.length)) (s := f1 :: s) with ⟨pref, hPref⟩
        rw [hPref]
        have hLt : G.length < (f1 :: s).length := by
          simpa [hLen]
        rw [lookupRev_append_suffix (pref := pref) (suf := f1 :: s) (n := G.length) hLt]
        simpa [Closed.lookupRev?, hLen]
      have hHead :
          match Closed.lookupRev? (makeClosures (pr1 (.VCont s.length)) (f1 :: s)) G.length with
          | none => True
          | some e1 =>
              ∀ F1 F2 v1 v2,
                Closed.ExpEquiv ((F1, F2) :: (v1, v2) :: extendG G.length [])
                  (e1 F1 v1) (f2 F2 v2) := by
        rw [hLookupF1]
        intro F1 F2 v1 v2
        have hEqv := hF F1 F2 v1 v2
        rw [hG] at hEqv
        exact hEqv
      have hLen' :
          (f1 :: s).length = ((.VCont s.length, G.length) :: G).length := by
        simpa [hLen]
      have hG' :
          ((.VCont s.length, G.length) :: G) =
            extendG ((.VCont s.length, G.length) :: G).length [] := by
        calc
          ((.VCont s.length, G.length) :: G)
              = ((.VCont G.length, G.length) :: G) := by
                  simpa [hLen]
          _ = ((.VCont G.length, G.length) :: extendG G.length []) := by
                  exact congrArg (fun t => ((.VCont G.length, G.length) :: t)) hG
          _ = extendG (Nat.succ G.length) [] := by
                  simpa [extendG] using (extendG_flip G.length).symm
          _ = extendG ((.VCont s.length, G.length) :: G).length [] := by
                  have hLenCons : ((.VCont s.length, G.length) :: G).length = Nat.succ G.length := by
                    simpa [hLen]
                  rw [hLenCons]
      have hTail :
          funcsEquiv (pr2 G.length) ((.VCont s.length, G.length) :: G).length
            (makeClosures (pr1 (.VCont s.length)) (f1 :: s)) := by
        exact ih (.VCont s.length) G.length (f1 :: s) hLen' hG'
      simpa [funcsEquiv, makeClosures, hLen] using And.intro hHead hTail

theorem make_funcs_equiv :
    ∀ {pr1 : Closed.Prog Closed.Val} {pr2 : Closed.Prog Nat},
      Closed.ProgEquiv ([] : List (Closed.Val × Nat)) pr1 pr2 →
      funcsEquiv pr2 0 (makeClosures pr1 []) := by
  intro pr1 pr2 hEq
  have hLen : ([] : Closed.Closures).length = (([] : List (Closed.Val × Nat))).length := by
    simp
  have hG : ([] : List (Closed.Val × Nat)) = extendG (([] : List (Closed.Val × Nat)).length) [] := by
    simp [extendG]
  exact make_funcs_equiv' (G := ([] : List (Closed.Val × Nat))) (pr1 := pr1) (pr2 := pr2) hEq [] hLen hG

theorem makeClosures_progLength :
    ∀ {G : List (Closed.Val × Nat)} {pr1 : Closed.Prog Closed.Val} {pr2 : Closed.Prog Nat},
      Closed.ProgEquiv G pr1 pr2 →
      ∀ (s : Closed.Closures),
        (makeClosures pr1 s).length = progLength pr2 s.length + s.length := by
  intro G pr1 pr2 hEq
  induction hEq with
  | EqBody G e1 e2 hExp =>
      intro s
      simp [makeClosures, progLength]
  | EqAbs G f1 f2 pr1 pr2 hF hPr ih =>
      intro s
      have hRec :=
        ih (.VCont s.length) s.length (f1 :: s)
      simp [makeClosures, progLength] at hRec ⊢
      omega

theorem flatten_progLength :
    ∀ {G : List (Closed.Val × Nat)} {pr1 : Closed.Prog Closed.Val} {pr2 : Closed.Prog Nat},
      Closed.ProgEquiv G pr1 pr2 →
      ∀ {l : Nat} {e : Closed.Closure},
        Closed.lookupRev? (makeClosures pr1 []) l = some e →
        l < progLength pr2 0 := by
  intro G pr1 pr2 hEq l e hLookup
  have hLen :
      (makeClosures pr1 []).length = progLength pr2 0 := by
    simpa using (makeClosures_progLength (G := G) (pr1 := pr1) (pr2 := pr2) hEq [])
  have hLtLen : l < (makeClosures pr1 []).length := Closed.lookupRev?_some_lt hLookup
  simpa [hLen] using hLtLen

theorem flattenPr_nslots :
    ∀ (pr : Closed.Prog Nat) (gf : Nat),
      (flattenPr pr gf).nslots =
        (flattenE (getBody2 pr gf) 0
          (funcEnv (progLength pr gf + gf))).nslots := by
  intro pr
  refine Closed.Prog.rec ?_ ?_ pr
  · intro e pr' ih gf
    simpa [flattenPr, getBody2, progLength, succ_add_eq_add_succ] using
      ih gf (Nat.succ gf)
  · intro e gf
    simp [flattenPr, getBody2, progLength]

theorem flatten_nslots :
    ∀ (pr : Closed.Prog Nat),
      (Flat.filler (flattenPr pr 0).nslots).length ≥
        (flattenE (getBody2 pr 0) 0
          (funcEnv (progLength pr 0))).nslots := by
  intro pr
  rw [Flat.filler_length]
  have hEq :
      (flattenPr pr 0).nslots =
        (flattenE (getBody2 pr 0) 0
          (funcEnv (progLength pr 0))).nslots := by
    simpa using (flattenPr_nslots pr 0)
  rw [hEq]
  exact Nat.le_refl _

theorem Flatten_varOk :
    ∀ {sls : List (Option Flat.Val)} {v : Closed.Val} {n gf : Nat},
      (v, n) ∈ extendG gf [] →
      varOk sls (funcEnv gf) v n := by
  intro sls v n gf hIn
  rcases in_extendG hIn with hCont | hNil
  · rcases hCont with ⟨hEq, hLt⟩
    subst v
    have hLookup : lookup (funcEnv gf) n = .FuncVar n := by
      exact lookup_funcEnv_idx hLt
    refine ⟨.VProc n, ?_, ?_⟩
    · simpa [Flat.get, hLookup]
    · exact Comp.CompCont n
  · simpa using hNil

theorem Flatten_bound :
    ∀ {gf : Nat} {v : Closed.Val} {n : Nat},
      (v, n) ∈ extendG gf [] →
      n < (funcEnv gf).length := by
  intro gf v n hIn
  rcases in_extendG hIn with hCont | hNil
  · rcases hCont with ⟨_hEq, hLt⟩
    have hLtGf : n < gf := by
      simpa using hLt
    simpa [length_funcEnv] using hLtGf
  · simpa using hNil

theorem Flatten_slotOk :
    ∀ {gf : Nat} {v : Closed.Val} {n : Nat},
      (v, n) ∈ extendG gf [] →
      slotOk 0 (funcEnv gf) n := by
  intro gf v n hIn
  rcases in_extendG hIn with hCont | hNil
  · rcases hCont with ⟨_hEq, hLt⟩
    have hLtGf : n < gf := by
      simpa using hLt
    have hLookup : lookup (funcEnv gf) n = .FuncVar n := by
      exact lookup_funcEnv_idx hLtGf
    simp [slotOk, hLookup]
  · simpa using hNil

theorem nslots_call :
    ∀ (nslots : Nat) (F x : Option Flat.Val),
      (Flat.filler (Nat.pred (Nat.pred nslots)) ++ [F, x]).length ≥ nslots := by
  intro nslots F x
  simp [Flat.filler_length]
  omega

theorem varOk_call :
    ∀ {F1 v1 : Closed.Val} {F2 v2 : Flat.Val} {Gf nslots : Nat} {v0 : Closed.Val} {n : Nat},
      (v0, n) ∈ ((F1, Nat.succ Gf) :: (v1, Gf) :: extendG Gf []) →
      Comp F1 F2 →
      Comp v1 v2 →
      varOk (Flat.filler (Nat.pred (Nat.pred nslots)) ++ [some F2, some v2])
        (.Slot 1 :: .Slot 0 :: funcEnv Gf) v0 n := by
  intro F1 v1 F2 v2 Gf nslots v0 n hIn hF hV
  simp at hIn
  cases hIn with
  | inl hHead =>
      rcases hHead with ⟨rfl, rfl⟩
      refine ⟨F2, ?_, hF⟩
      have hLookupF : lookup (.Slot 1 :: .Slot 0 :: funcEnv Gf) (Nat.succ Gf) = .Slot 1 := by
        exact lookup_funcEnv2 (.Slot 1) (.Slot 0) Gf
      have hSlot1 :
          Flat.lookup? (Flat.filler (Nat.pred (Nat.pred nslots)) ++ [some F2, some v2]) 1 =
            some (some F2) := by
        calc
          Flat.lookup? (Flat.filler (Nat.pred (Nat.pred nslots)) ++ [some F2, some v2]) 1
              = Flat.lookup? (Flat.filler (Nat.pred (Nat.pred nslots)) ++ [some F2]) 0 := by
                  simpa [List.append_assoc] using
                    (TailList.lookup?_append_singleton_succ
                      (Flat.filler (Nat.pred (Nat.pred nslots)) ++ [some F2]) (some v2) 0)
          _ = some (some F2) := by
              simpa using
                (TailList.lookup?_append_singleton_zero
                  (Flat.filler (Nat.pred (Nat.pred nslots))) (some F2))
      rw [hLookupF]
      rw [Flat.get, hSlot1]
  | inr hTail =>
      cases hTail with
      | inl hHead2 =>
          rcases hHead2 with ⟨rfl, rfl⟩
          refine ⟨v2, ?_, hV⟩
          have hLookupX : lookup (.Slot 1 :: .Slot 0 :: funcEnv n) n = .Slot 0 := by
            exact lookup_funcEnv (.Slot 1) (.Slot 0) n
          have hSlot0 :
              Flat.lookup? (Flat.filler (Nat.pred (Nat.pred nslots)) ++ [some F2, some v2]) 0 =
                some (some v2) := by
            simpa [List.append_assoc] using
              (TailList.lookup?_append_singleton_zero
                (Flat.filler (Nat.pred (Nat.pred nslots)) ++ [some F2]) (some v2))
          rw [hLookupX]
          rw [Flat.get, hSlot0]
      | inr hExt =>
          rcases in_extendG hExt with hCont | hNil
          · rcases hCont with ⟨hEq, hLt⟩
            rcases hEq with rfl
            have hLookup : lookup (.Slot 1 :: .Slot 0 :: funcEnv Gf) n = .FuncVar n := by
              exact lookup_funcEnv_cons (.Slot 1) (.Slot 0) n Gf hLt
            refine ⟨.VProc n, ?_, Comp.CompCont n⟩
            rw [hLookup]
            simp [Flat.get]
          · simpa using hNil

theorem bound_call :
    ∀ {F v : Closed.Val} {Gf : Nat} {v0 : Closed.Val} {n : Nat},
      (v0, n) ∈ ((F, Nat.succ Gf) :: (v, Gf) :: extendG Gf []) →
      n < (.Slot 1 :: .Slot 0 :: funcEnv Gf).length := by
  intro F v Gf v0 n hIn
  simp at hIn
  cases hIn with
  | inl hHead =>
      rcases hHead with ⟨_hv, hn⟩
      subst n
      simp [length_funcEnv]
  | inr hTail =>
      cases hTail with
      | inl hHead2 =>
          rcases hHead2 with ⟨_hv, hn⟩
          subst n
          have hLen : (.Slot 1 :: .Slot 0 :: funcEnv Gf).length = Gf + 2 := by
            simp [length_funcEnv]
          rw [hLen]
          omega
      | inr hExt =>
          rcases in_extendG hExt with hCont | hNil
          · rcases hCont with ⟨_hEq, hLt⟩
            have hLtGf : n < Gf := by simpa using hLt
            simp [length_funcEnv]
            omega
          · simpa using hNil

theorem slotOk_call :
    ∀ {F v : Closed.Val} {Gf : Nat} {v0 : Closed.Val} {n : Nat},
      (v0, n) ∈ ((F, Nat.succ Gf) :: (v, Gf) :: extendG Gf []) →
      slotOk 2 (.Slot 1 :: .Slot 0 :: funcEnv Gf) n := by
  intro F v Gf v0 n hIn
  simp at hIn
  cases hIn with
  | inl hHead =>
      rcases hHead with ⟨_hv, hn⟩
      subst n
      have hLookupF : lookup (.Slot 1 :: .Slot 0 :: funcEnv Gf) (Nat.succ Gf) = .Slot 1 := by
        exact lookup_funcEnv2 (.Slot 1) (.Slot 0) Gf
      rw [slotOk, hLookupF]
      simp
  | inr hTail =>
      cases hTail with
      | inl hHead2 =>
          rcases hHead2 with ⟨_hv, hn⟩
          subst n
          have hLookupX : lookup (.Slot 1 :: .Slot 0 :: funcEnv Gf) Gf = .Slot 0 := by
            exact lookup_funcEnv (.Slot 1) (.Slot 0) Gf
          rw [slotOk, hLookupX]
          simp
      | inr hExt =>
          rcases in_extendG hExt with hCont | hNil
          · rcases hCont with ⟨_hEq, hLt⟩
            have hLtGf : n < Gf := by simpa using hLt
            have hLookup : lookup (.Slot 1 :: .Slot 0 :: funcEnv Gf) n = .FuncVar n := by
              exact lookup_funcEnv_cons (.Slot 1) (.Slot 0) n Gf hLtGf
            rw [slotOk, hLookup]
            simp
          · simpa using hNil

theorem flattenE_correct :
    ∀ {pr2 : Closed.Prog Nat} {s h1 e1 r1},
      Closed.Eval s h1 e1 r1 →
      ∀ {G e2 gbase env h2 sls},
        Closed.ExpEquiv G e1 e2 →
        funcsEquiv pr2 0 s →
        (∀ l e, Closed.lookupRev? s l = some e → l < progLength pr2 0) →
        HeapComp h1 h2 →
        sls.length ≥ (flattenE e2 gbase env).nslots →
        (∀ v n, (v, n) ∈ G → varOk sls env v n) →
        (∀ v n, (v, n) ∈ G → n < env.length) →
        (∀ v n, (v, n) ∈ G → slotOk gbase env n) →
        ∃ r2, Flat.Eval (flattenPr pr2 0).funcs h2 sls (flattenE e2 gbase env).body r2 ∧ CompR r1 r2 := by
  intro pr2 s h1 e1 r1 hEval
  induction hEval with
  | EvalHalt h v =>
      intro G e2 gbase env h2 sls hEq _hFuncs _hBound _hHeap _hNslots hVar _hEnvBound _hSlot
      cases hEq with
      | EqHalt _ _ n hIn =>
          rcases use_varOk (hVar v n hIn) with ⟨v2, hGet, hComp⟩
          refine ⟨.Ans v2, ?_, ?_⟩
          · simpa [flattenE] using
              (Flat.Eval.EvalHalt (funcs := (flattenPr pr2 0).funcs) (h := h2) (sls := sls)
                (x := lookup env n) (v := v2) hGet)
          · exact CompR.CompAns v v2 hComp
  | EvalApp h1 l v f r hLookup hCall ih =>
      intro G e2 gbase env h2 sls hEq hFuncs hBound hHeap _hNslots hVar hEnvBound hSlot
      cases hEq with
      | EqApp _ _ _ f2 x2 hFIn hXIn =>
          rcases use_varOk (hVar (.VCont l) f2 hFIn) with ⟨vf, hGetF, hCompF⟩
          rcases use_varOk (hVar v x2 hXIn) with ⟨vx, hGetX, hCompX⟩
          have hvf : vf = .VProc l := by
            simpa [toFlatVal] using (comp_toFlatVal_eq (v := .VCont l) (v2 := vf) hCompF)
          have hGetF' : Flat.get sls (lookup env f2) = some (.VProc l) := by
            simpa [hvf] using hGetF
          have hLt : l < progLength pr2 0 := hBound l f hLookup
          rcases match_func (s := s) (l := l) (e1 := f) (pr2 := pr2) hFuncs hLookup hLt with
            ⟨ef, hGrabF, hEqF⟩
          have hEqBody :
              Closed.ExpEquiv ((.VCont l, Nat.succ l) :: (v, l) :: extendG l [])
                (f (.VCont l) v) (ef (Nat.succ l) l) := by
            exact hEqF (.VCont l) (Nat.succ l) v l
          have hNslotsCall :
              (Flat.filler (Nat.pred (Nat.pred
                  (flattenE (ef (Nat.succ l) l) 2 (.Slot 1 :: .Slot 0 :: funcEnv l)).nslots)) ++
                [some (.VProc l), some vx]).length ≥
                (flattenE (ef (Nat.succ l) l) 2 (.Slot 1 :: .Slot 0 :: funcEnv l)).nslots := by
            exact nslots_call
              (nslots := (flattenE (ef (Nat.succ l) l) 2 (.Slot 1 :: .Slot 0 :: funcEnv l)).nslots)
              (F := some (.VProc l)) (x := some vx)
          rcases ih (G := ((.VCont l, Nat.succ l) :: (v, l) :: extendG l []))
              (e2 := ef (Nat.succ l) l) (gbase := 2)
              (env := (.Slot 1 :: .Slot 0 :: funcEnv l))
              (h2 := h2)
              (sls := Flat.filler (Nat.pred (Nat.pred
                  (flattenE (ef (Nat.succ l) l) 2 (.Slot 1 :: .Slot 0 :: funcEnv l)).nslots)) ++
                [some (.VProc l), some vx])
              hEqBody hFuncs hBound hHeap hNslotsCall
              (by
                intro v0 n hIn
                exact varOk_call
                  (F1 := .VCont l) (v1 := v)
                  (F2 := .VProc l) (v2 := vx)
                  (Gf := l)
                  (nslots := (flattenE (ef (Nat.succ l) l) 2 (.Slot 1 :: .Slot 0 :: funcEnv l)).nslots)
                  (v0 := v0) (n := n)
                  hIn (Comp.CompCont l) hCompX)
              (by
                intro v0 n hIn
                exact bound_call (F := .VCont l) (v := v) (Gf := l) (v0 := v0) (n := n) hIn)
              (by
                intro v0 n hIn
                exact slotOk_call (F := .VCont l) (v := v) (Gf := l) (v0 := v0) (n := n) hIn)
              with ⟨r2, hEval2, hComp2⟩
          refine ⟨r2, ?_, hComp2⟩
          simpa [flattenE] using
            (Flat.Eval.EvalCall (funcs := (flattenPr pr2 0).funcs) (h := h2) (sls := sls)
              (f := lookup env f2) (fn := l)
              (fc := flattenE (ef (Nat.succ l) l) 2 (.Slot 1 :: .Slot 0 :: funcEnv l))
              (x := lookup env x2) (xv := vx) (r := r2)
              hGetF' hGetX hGrabF hEval2)
  | EvalBind h1 p e h2' v1 r hPrim hEval ih =>
      intro G e2 gbase env h2 sls hEq hFuncs hBound hHeap hNslots hVar hEnvBound hSlot
      cases hEq with
      | EqBind _ _ p2 _ e2' hEqP hEqE =>
          rcases flattenP_correct (h1 := h1) (p1 := p) (h1' := h2') (v1 := v1)
              (G := G) (p2 := p2) (env := env) (h2 := h2) (sls := sls)
              hPrim hEqP hHeap hVar with ⟨h3, v3, hEvalP, hHeap3, hComp3⟩
          have hNslotsBind :
              sls.length ≥ (flattenE (e2' env.length) (Nat.succ gbase) (.Slot gbase :: env)).nslots := by
            simpa [flattenE] using hNslots
          have hMono :
              (flattenE (e2' env.length) (Nat.succ gbase) (.Slot gbase :: env)).nslots ≥ Nat.succ gbase := by
            exact flattenE_monotone (e2' env.length) (Nat.succ gbase) (.Slot gbase :: env)
          have hGbase : gbase < sls.length := by
            omega
          have hNslots' :
              (Flat.updateAt sls gbase (some v3)).length ≥
                (flattenE (e2' env.length) (Nat.succ gbase) (.Slot gbase :: env)).nslots := by
            simpa [Flat.updateAt_length] using hNslotsBind
          have hEqCont :
              Closed.ExpEquiv ((v1, env.length) :: G) (e v1) (e2' env.length) := by
            exact hEqE v1 env.length
          rcases ih (G := ((v1, env.length) :: G))
              (e2 := e2' env.length) (gbase := Nat.succ gbase)
              (env := (.Slot gbase :: env))
              (h2 := h3) (sls := Flat.updateAt sls gbase (some v3))
              hEqCont hFuncs hBound hHeap3 hNslots'
              (by
                intro v0 n hIn
                exact varOk_push
                  (v1 := v1) (v2 := v3) (G := G)
                  (sls := sls) (env := env) (n' := gbase)
                  hComp3 hVar hEnvBound hSlot hGbase v0 n hIn)
              (by
                intro v0 n hIn
                exact bound_push (G := G) (env := env) (v1 := v1) hEnvBound v0 n hIn)
              (by
                intro v0 n hIn
                exact slotOk_push (G := G)
                  (gbase := gbase) (env := env) (v1 := v1) hSlot v0 n hIn)
              with ⟨r2, hEval2, hComp2⟩
          refine ⟨r2, ?_, hComp2⟩
          simpa [flattenE] using
            (Flat.Eval.EvalAssign (funcs := (flattenPr pr2 0).funcs) (sls := sls)
              (h1 := h2) (p := flattenP p2 env) (h2 := h3) (v := v3)
              (sl := gbase) (e := (flattenE (e2' env.length) (Nat.succ gbase) (.Slot gbase :: env)).body)
              (r := r2) hEvalP hGbase hEval2)
  | EvalCaseL h1 v e1 e2 r hEval ih =>
      intro G e2' gbase env h2 sls hEq hFuncs hBound hHeap hNslots hVar hEnvBound hSlot
      cases hEq with
      | EqCase _ _ x2 _ e1' _ e2'' hX hEqL hEqR =>
          rcases use_varOk (hVar (.VInl v) x2 hX) with ⟨vv, hGetV, hCompV⟩
          cases hCompV with
          | CompInl _ vFlat hCompInner =>
              let er1 := flattenE (e1' env.length) (Nat.succ gbase) (.Slot gbase :: env)
              let er2 := flattenE (e2'' env.length) (Nat.succ er1.nslots) (.Slot er1.nslots :: env)
              have hMono1 : er1.nslots ≥ Nat.succ gbase := by
                simpa [er1] using
                  flattenE_monotone (e1' env.length) (Nat.succ gbase) (.Slot gbase :: env)
              have hMono2 : er2.nslots ≥ Nat.succ er1.nslots := by
                simpa [er2] using
                  flattenE_monotone (e2'' env.length) (Nat.succ er1.nslots) (.Slot er1.nslots :: env)
              have hNslotsCase : sls.length ≥ er2.nslots := by
                simpa [flattenE, er1, er2] using hNslots
              have hGbase : gbase < sls.length := by
                omega
              have hLeEr1Er2 : er1.nslots ≤ er2.nslots := by
                exact Nat.le_trans (Nat.le_succ er1.nslots) hMono2
              have hNslotsL :
                  (Flat.updateAt sls gbase (some vFlat)).length ≥ er1.nslots := by
                have hLen :
                    (Flat.updateAt sls gbase (some vFlat)).length = sls.length := by
                  simpa using Flat.updateAt_length sls gbase (some vFlat)
                omega
              have hEqCaseL :
                  Closed.ExpEquiv ((v, env.length) :: G) (e1 v) (e1' env.length) := by
                exact hEqL v env.length
              rcases ih (G := ((v, env.length) :: G))
                  (e2 := e1' env.length) (gbase := Nat.succ gbase)
                  (env := (.Slot gbase :: env))
                  (h2 := h2) (sls := Flat.updateAt sls gbase (some vFlat))
                  hEqCaseL hFuncs hBound hHeap hNslotsL
                  (by
                    intro v0 n hIn
                    exact varOk_push
                      (v1 := v) (v2 := vFlat) (G := G)
                      (sls := sls) (env := env) (n' := gbase)
                      hCompInner
                      hVar hEnvBound hSlot hGbase v0 n hIn)
                  (by
                    intro v0 n hIn
                    exact bound_push (G := G) (env := env) (v1 := v) hEnvBound v0 n hIn)
                  (by
                    intro v0 n hIn
                    exact slotOk_push (G := G)
                      (gbase := gbase) (env := env) (v1 := v) hSlot v0 n hIn)
                  with ⟨r2, hEval2, hComp2⟩
              refine ⟨r2, ?_, hComp2⟩
              simpa [flattenE, er1, er2] using
                (Flat.Eval.EvalCaseL (funcs := (flattenPr pr2 0).funcs) (sls := sls)
                  (x := lookup env x2) (v := vFlat) (h := h2)
                  (sl1 := gbase) (e1 := er1.body) (r := r2)
                  (sl2 := er1.nslots) (e2 := er2.body)
                  hGetV hGbase hEval2)
  | EvalCaseR h1 v e1 e2 r hEval ih =>
      intro G e2' gbase env h2 sls hEq hFuncs hBound hHeap hNslots hVar hEnvBound hSlot
      cases hEq with
      | EqCase _ _ x2 _ e1' _ e2'' hX hEqL hEqR =>
          rcases use_varOk (hVar (.VInr v) x2 hX) with ⟨vv, hGetV, hCompV⟩
          cases hCompV with
          | CompInr _ vFlat hCompInner =>
              let sr := (flattenE (e1' env.length) (Nat.succ gbase) (.Slot gbase :: env)).nslots
              have hMono1 : sr ≥ Nat.succ gbase := by
                simpa [sr] using
                  flattenE_monotone (e1' env.length) (Nat.succ gbase) (.Slot gbase :: env)
              have hMono2 :
                  (flattenE (e2'' env.length) (Nat.succ sr) (.Slot sr :: env)).nslots ≥ Nat.succ sr := by
                exact flattenE_monotone (e2'' env.length) (Nat.succ sr) (.Slot sr :: env)
              have hNslotsCase :
                  sls.length ≥ (flattenE (e2'' env.length) (Nat.succ sr) (.Slot sr :: env)).nslots := by
                simpa [flattenE, sr] using hNslots
              have hSr : sr < sls.length := by
                omega
              have hSlotSr : ∀ v0 n, (v0, n) ∈ G → slotOk sr env n := by
                intro v0 n hIn
                have hOld : slotOk gbase env n := hSlot v0 n hIn
                have hLe : gbase ≤ sr := by
                  exact Nat.le_trans (Nat.le_succ gbase) hMono1
                exact slotOk_monotone hOld hLe
              have hNslotsR :
                  (Flat.updateAt sls sr (some vFlat)).length ≥
                    (flattenE (e2'' env.length) (Nat.succ sr) (.Slot sr :: env)).nslots := by
                simpa [Flat.updateAt_length] using hNslotsCase
              have hEqCaseR :
                  Closed.ExpEquiv ((v, env.length) :: G) (e2 v) (e2'' env.length) := by
                exact hEqR v env.length
              rcases ih (G := ((v, env.length) :: G))
                  (e2 := e2'' env.length) (gbase := Nat.succ sr)
                  (env := (.Slot sr :: env))
                  (h2 := h2) (sls := Flat.updateAt sls sr (some vFlat))
                  hEqCaseR hFuncs hBound hHeap hNslotsR
                  (by
                    intro v0 n hIn
                    exact varOk_push
                      (v1 := v) (v2 := vFlat) (G := G)
                      (sls := sls) (env := env) (n' := sr)
                      hCompInner
                      hVar hEnvBound hSlotSr hSr v0 n hIn)
                  (by
                    intro v0 n hIn
                    exact bound_push (G := G) (env := env) (v1 := v) hEnvBound v0 n hIn)
                  (by
                    intro v0 n hIn
                    exact slotOk_push (G := G)
                      (gbase := sr) (env := env) (v1 := v) hSlotSr v0 n hIn)
                  with ⟨r2, hEval2, hComp2⟩
              refine ⟨r2, ?_, hComp2⟩
              simpa [flattenE, sr] using
                (Flat.Eval.EvalCaseR (funcs := (flattenPr pr2 0).funcs) (sls := sls)
                  (x := lookup env x2) (v := vFlat) (h := h2)
                  (sl1 := gbase)
                  (e1 := (flattenE (e1' env.length) (Nat.succ gbase) (.Slot gbase :: env)).body)
                  (r := r2)
                  (sl2 := sr)
                  (e2 := (flattenE (e2'' env.length) (Nat.succ sr) (.Slot sr :: env)).body)
                  hGetV hSr hEval2)
  | EvalUncaught h v =>
      intro G e2 gbase env h2 sls hEq _hFuncs _hBound _hHeap _hNslots hVar _hEnvBound _hSlot
      cases hEq with
      | EqUncaught _ _ n hIn =>
          rcases use_varOk (hVar v n hIn) with ⟨v2, hGet, hComp⟩
          refine ⟨.Ex v2, ?_, ?_⟩
          · simpa [flattenE] using
              (Flat.Eval.EvalUncaught (funcs := (flattenPr pr2 0).funcs) (h := h2) (sls := sls)
                (x := lookup env n) (v := v2) hGet)
          · exact CompR.CompEx v v2 hComp

def FlattenProg (P : Closed.ProgClosed) : Flat.Prog :=
  flattenPr (P Nat) 0

theorem FlattenProg_correct :
  ∀ (P : Closed.ProgClosed) (r : Closed.Result),
    Closed.EvalPr [] (P Closed.Val) r →
    Closed.ProgWf P →
      Flat.evalPr (FlattenProg P) (toFlatResult r) := by
  intro P r hEvalPr hWf
  have hProgEq :
      Closed.ProgEquiv ([] : List (Closed.Val × Nat)) (P Closed.Val) (P Nat) :=
    hWf Closed.Val Nat
  have hEvalBody :
      Closed.Eval (makeClosures (P Closed.Val) []) [] (getBody1 (P Closed.Val) 0) r := by
    simpa using (makeClosures_correct (s := []) (pr := P Closed.Val) (r := r) hEvalPr)
  have hBodyEq :
      Closed.ExpEquiv (extendG (progLength (P Nat) 0) [])
        (getBody1 (P Closed.Val) 0) (getBody2 (P Nat) 0) :=
    getBody_equiv (pr1 := P Closed.Val) (pr2 := P Nat) hProgEq
  have hFuncsEq : funcsEquiv (P Nat) 0 (makeClosures (P Closed.Val) []) :=
    make_funcs_equiv (pr1 := P Closed.Val) (pr2 := P Nat) hProgEq
  have hFunBound :
      ∀ l e, Closed.lookupRev? (makeClosures (P Closed.Val) []) l = some e →
        l < progLength (P Nat) 0 := by
    intro l e hLookup
    exact flatten_progLength (G := ([] : List (Closed.Val × Nat)))
      (pr1 := P Closed.Val) (pr2 := P Nat) hProgEq hLookup
  have hNslots :
      (Flat.filler (flattenPr (P Nat) 0).nslots).length ≥
        (flattenE (getBody2 (P Nat) 0) 0
          (funcEnv (progLength (P Nat) 0))).nslots := by
    exact flatten_nslots (P Nat)
  have hVar :
      ∀ v n,
        (v, n) ∈ extendG (progLength (P Nat) 0) [] →
        varOk (Flat.filler (flattenPr (P Nat) 0).nslots)
          (funcEnv (progLength (P Nat) 0)) v n := by
    intro v n hIn
    exact Flatten_varOk
      (sls := Flat.filler (flattenPr (P Nat) 0).nslots)
      (v := v) (n := n) (gf := progLength (P Nat) 0) hIn
  have hBound :
      ∀ v n,
        (v, n) ∈ extendG (progLength (P Nat) 0) [] →
        n < (funcEnv (progLength (P Nat) 0)).length := by
    intro v n hIn
    exact Flatten_bound
      (gf := progLength (P Nat) 0) (v := v) (n := n) hIn
  have hSlot :
      ∀ v n,
        (v, n) ∈ extendG (progLength (P Nat) 0) [] →
        slotOk 0 (funcEnv (progLength (P Nat) 0)) n := by
    intro v n hIn
    exact Flatten_slotOk
      (gf := progLength (P Nat) 0) (v := v) (n := n) hIn
  rcases flattenE_correct
      (pr2 := P Nat)
      (s := makeClosures (P Closed.Val) [])
      (h1 := ([] : Closed.Heap))
      (e1 := getBody1 (P Closed.Val) 0)
      (r1 := r)
      hEvalBody
      (G := extendG (progLength (P Nat) 0) [])
      (e2 := getBody2 (P Nat) 0)
      (gbase := 0)
      (env := funcEnv (progLength (P Nat) 0))
      (h2 := ([] : List Flat.Val))
      (sls := Flat.filler (flattenPr (P Nat) 0).nslots)
      hBodyEq hFuncsEq hFunBound HeapComp.nil hNslots hVar hBound hSlot with
    ⟨r2, hEvalFlat, hCompR⟩
  have hEvalPrR2 : Flat.evalPr (FlattenProg P) r2 := by
    unfold Flat.evalPr FlattenProg
    simpa [flattenPr_body] using hEvalFlat
  have hEqR2 : r2 = toFlatResult r := compR_toFlatResult_eq hCompR
  simpa [hEqR2] using hEvalPrR2

end LeanCompiler.Untyped.Flatten
