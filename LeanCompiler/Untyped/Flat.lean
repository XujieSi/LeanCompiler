import LeanCompiler.Untyped.Base

namespace LeanCompiler.Untyped.Flat

open LeanCompiler.Untyped.Base

inductive Var : Type where
  | Slot : Nat → Var
  | FuncVar : Nat → Var
  deriving DecidableEq, Repr, Inhabited

inductive Primop : Type where
  | Unit : Primop
  | Pair : Var → Var → Primop
  | EFst : Var → Primop
  | ESnd : Var → Primop
  | EInl : Var → Primop
  | EInr : Var → Primop
  | New : Var → Primop
  | Read : Var → Primop
  | Write : Var → Var → Primop
  | Const : Base → Primop
  | Eq : Var → Var → Primop
  deriving DecidableEq, Repr, Inhabited

inductive Exp : Type where
  | EHalt : Var → Exp
  | Call : Var → Var → Exp
  | Assign : Nat → Primop → Exp → Exp
  | ECase : Var → Nat → Exp → Nat → Exp → Exp
  | EUncaught : Var → Exp
  deriving DecidableEq, Repr, Inhabited

structure Func : Type where
  nslots : Nat
  body : Exp
  deriving DecidableEq, Repr, Inhabited

structure Prog : Type where
  funcs : List Func
  nslots : Nat
  body : Exp
  deriving DecidableEq, Repr, Inhabited

inductive Val : Type where
  | VProc : Nat → Val
  | VUnit : Val
  | VPair : Val → Val → Val
  | VInl : Val → Val
  | VInr : Val → Val
  | VRef : Nat → Val
  | VBase : Base → Val
  deriving DecidableEq, Repr, Inhabited

@[simp] def updateAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: updateAt xs n v

@[simp] theorem updateAt_length {α : Type} (xs : List α) (n : Nat) (v : α) :
    (updateAt xs n v).length = xs.length := by
  induction xs generalizing n with
  | nil =>
      cases n <;> simp [updateAt]
  | cons x xs ih =>
      cases n <;> simp [updateAt, ih]

@[simp] def lookup? {α : Type} (xs : List α) (n : Nat) : Option α :=
  xs[n]?

@[simp] def lookupRev? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: xs, n =>
      if n = xs.length then
        some x
      else
        lookupRev? xs n

theorem lookup?_updateAt_eq_of_lt {α : Type} :
    ∀ {xs : List α} {n : Nat} {v : α},
      n < xs.length →
        lookup? (updateAt xs n v) n = some v := by
  intro xs
  induction xs with
  | nil =>
      intro n v h
      cases h
  | cons x xs ih =>
      intro n v h
      cases n with
      | zero =>
          simp [lookup?, updateAt]
      | succ n =>
          simp at h
          simpa [lookup?, updateAt] using ih (n := n) (v := v) h

theorem lookup?_updateAt_ne {α : Type} :
    ∀ {xs : List α} {n m : Nat} {v : α},
      n ≠ m →
        lookup? (updateAt xs m v) n = lookup? xs n := by
  intro xs
  induction xs with
  | nil =>
      intro n m v hne
      cases n <;> cases m <;> simp [lookup?, updateAt] at *
  | cons x xs ih =>
      intro n m v hne
      cases n with
      | zero =>
          cases m with
          | zero =>
              contradiction
          | succ m =>
              simp [lookup?, updateAt]
      | succ n =>
          cases m with
          | zero =>
              simp [lookup?, updateAt]
          | succ m =>
              have hne' : n ≠ m := by
                intro hEq
                apply hne
                simp [hEq]
              simpa [lookup?, updateAt] using ih (n := n) (m := m) (v := v) hne'

@[simp] def get (slots : List (Option Val)) (x : Var) : Option Val :=
  match x with
  | .Slot f =>
      match lookup? slots f with
      | some o => o
      | none => none
  | .FuncVar f => some (.VProc f)

theorem get_updateAt_slot_eq_of_lt
    {slots : List (Option Val)} {n : Nat} {v : Option Val}
    (h : n < slots.length) :
    get (updateAt slots n v) (.Slot n) = v := by
  have hLookup : (updateAt slots n v)[n]? = some v := by
    simpa [lookup?] using
      (lookup?_updateAt_eq_of_lt (xs := slots) (n := n) (v := v) h)
  simp [get, hLookup]

theorem get_updateAt_slot_ne
    {slots : List (Option Val)} {n m : Nat} {v : Option Val}
    (h : n ≠ m) :
    get (updateAt slots m v) (.Slot n) = get slots (.Slot n) := by
  have hLookup : (updateAt slots m v)[n]? = slots[n]? := by
    simpa [lookup?] using
      (lookup?_updateAt_ne (xs := slots) (n := n) (m := m) (v := v) h)
  simp [get, hLookup]

inductive EvalP (slots : List (Option Val)) : List Val → Primop → List Val → Val → Prop where
  | EvalUnit : ∀ h,
      EvalP slots h .Unit h .VUnit

  | EvalPair : ∀ h x1 x2 v1 v2,
      get slots x1 = some v1 →
      get slots x2 = some v2 →
      EvalP slots h (.Pair x1 x2) h (.VPair v1 v2)
  | EvalFst : ∀ h x v1 v2,
      get slots x = some (.VPair v1 v2) →
      EvalP slots h (.EFst x) h v1
  | EvalSnd : ∀ h x v1 v2,
      get slots x = some (.VPair v1 v2) →
      EvalP slots h (.ESnd x) h v2

  | EvalInl : ∀ h x v,
      get slots x = some v →
      EvalP slots h (.EInl x) h (.VInl v)
  | EvalInr : ∀ h x v,
      get slots x = some v →
      EvalP slots h (.EInr x) h (.VInr v)

  | EvalNew : ∀ h x v,
      get slots x = some v →
      EvalP slots h (.New x) (v :: h) (.VRef h.length)
  | EvalRead : ∀ h x l v,
      get slots x = some (.VRef l) →
      lookup? h l = some v →
      EvalP slots h (.Read x) h v
  | EvalWrite : ∀ h x1 x2 l v,
      get slots x1 = some (.VRef l) →
      get slots x2 = some v →
      EvalP slots h (.Write x1 x2) (updateAt h l v) .VUnit

  | EvalConst : ∀ h b,
      EvalP slots h (.Const b) h (.VBase b)
  | EvalEqT : ∀ h x1 x2 b,
      get slots x1 = some (.VBase b) →
      get slots x2 = some (.VBase b) →
      EvalP slots h (.Eq x1 x2) h (.VInr .VUnit)
  | EvalEqF : ∀ h x1 x2 b1 b2,
      get slots x1 = some (.VBase b1) →
      get slots x2 = some (.VBase b2) →
      b1 ≠ b2 →
      EvalP slots h (.Eq x1 x2) h (.VInl .VUnit)

@[simp] def filler : Nat → List (Option Val)
  | 0 => []
  | n + 1 => none :: filler n

@[simp] theorem filler_length (n : Nat) :
    (filler n).length = n := by
  induction n with
  | zero =>
      simp [filler]
  | succ n ih =>
      simp [filler, ih]

@[simp] theorem get_filler_slot (n m : Nat) :
    get (filler n) (.Slot m) = none := by
  induction n generalizing m with
  | zero =>
      simp [filler, get, lookup?]
  | succ n ih =>
      cases m with
      | zero =>
          simp [filler, get, lookup?]
      | succ m =>
          simpa [filler, get, lookup?] using ih m

inductive Result : Type where
  | Ans : Val → Result
  | Ex : Val → Result
  deriving DecidableEq, Repr, Inhabited

inductive Eval (funcs : List Func) : List Val → List (Option Val) → Exp → Result → Prop where
  | EvalHalt : ∀ h sls x v,
      get sls x = some v →
      Eval funcs h sls (.EHalt x) (.Ans v)
  | EvalCall : ∀ h sls f fn fc x xv r,
      get sls f = some (.VProc fn) →
      get sls x = some xv →
      lookup? funcs fn = some fc →
      Eval funcs h
        ([some xv, some (.VProc fn)] ++ filler (Nat.pred (Nat.pred fc.nslots)))
        fc.body r →
      Eval funcs h sls (.Call f x) r
  | EvalAssign : ∀ sls h1 p h2 v sl e r,
      EvalP sls h1 p h2 v →
      sl < sls.length →
      Eval funcs h2 (updateAt sls sl (some v)) e r →
      Eval funcs h1 sls (.Assign sl p e) r
  | EvalCaseL : ∀ sls x v h sl1 e1 r sl2 e2,
      get sls x = some (.VInl v) →
      sl1 < sls.length →
      Eval funcs h (updateAt sls sl1 (some v)) e1 r →
      Eval funcs h sls (.ECase x sl1 e1 sl2 e2) r
  | EvalCaseR : ∀ sls x v h sl1 e1 r sl2 e2,
      get sls x = some (.VInr v) →
      sl2 < sls.length →
      Eval funcs h (updateAt sls sl2 (some v)) e2 r →
      Eval funcs h sls (.ECase x sl1 e1 sl2 e2) r
  | EvalUncaught : ∀ h sls x v,
      get sls x = some v →
      Eval funcs h sls (.EUncaught x) (.Ex v)

def evalPr (pr : Prog) (r : Result) : Prop :=
  Eval pr.funcs [] (filler pr.nslots) pr.body r

theorem evalP_det :
    ∀ {sls h1 p h2 v},
      EvalP sls h1 p h2 v →
        ∀ {h2' v'},
          EvalP sls h1 p h2' v' →
            h2 = h2' ∧ v = v' := by
  intro sls h1 p h2 v hEval1 h2' v' hEval2
  cases hEval1 <;> cases hEval2 <;> simp_all

theorem eval_det :
    ∀ {funcs h sls e r1},
      Eval funcs h sls e r1 →
        ∀ {r2},
          Eval funcs h sls e r2 →
            r1 = r2 := by
  intro funcs h sls e r1 hEval1
  induction hEval1 with
  | EvalHalt h sls x v hGet =>
      intro r2 hEval2
      cases hEval2 with
      | EvalHalt _ _ _ v2 hGet2 =>
          rw [hGet] at hGet2
          cases hGet2
          rfl
  | EvalCall h sls f fn fc x xv r hGetF hGetX hLookup hBody ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalCall _ _ _ fn2 fc2 _ xv2 _ hGetF2 hGetX2 hLookup2 hBody2 =>
          rw [hGetF] at hGetF2
          cases hGetF2
          rw [hGetX] at hGetX2
          cases hGetX2
          rw [hLookup] at hLookup2
          cases hLookup2
          exact ih hBody2
  | EvalAssign sls h1 p h2 v sl e r hPrim hlt hCont ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalAssign _ _ _ _ _ _ _ _ hPrim2 hlt2 hCont2 =>
          rcases evalP_det hPrim hPrim2 with ⟨hh, hv⟩
          cases hh
          cases hv
          exact ih hCont2
  | EvalCaseL sls x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalCaseL _ _ _ _ _ _ _ _ _ hGet2 hlt2 hCont2 =>
          rw [hGet] at hGet2
          cases hGet2
          exact ih hCont2
      | EvalCaseR _ _ v2 _ _ _ _ _ _ hGet2 _ _ =>
          rw [hGet] at hGet2
          cases hGet2
  | EvalCaseR sls x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      intro r2 hEval2
      cases hEval2 with
      | EvalCaseL _ _ v2 _ _ _ _ _ _ hGet2 _ _ =>
          rw [hGet] at hGet2
          cases hGet2
      | EvalCaseR _ _ _ _ _ _ _ _ _ hGet2 hlt2 hCont2 =>
          rw [hGet] at hGet2
          cases hGet2
          exact ih hCont2
  | EvalUncaught h sls x v hGet =>
      intro r2 hEval2
      cases hEval2 with
      | EvalUncaught _ _ _ v2 hGet2 =>
          rw [hGet] at hGet2
          cases hGet2
          rfl

theorem evalPr_det :
    ∀ {pr r1},
      evalPr pr r1 →
        ∀ {r2},
          evalPr pr r2 →
            r1 = r2 := by
  intro pr r1 hEval1 r2 hEval2
  exact eval_det hEval1 hEval2

end LeanCompiler.Untyped.Flat
