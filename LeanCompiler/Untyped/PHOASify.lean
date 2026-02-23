import LeanCompiler.Untyped.Source
import LeanCompiler.Untyped.Core

namespace LeanCompiler.Untyped.PHOASify

abbrev Env (var : Type) (n : Nat) : Type := Fin n → var

def emptyEnv {var : Type} : Env var 0 :=
  fun i => nomatch i

@[simp] def extend1 {var : Type} {n : Nat} (env : Env var n) (x : var) : Env var (n + 1)
  | ⟨0, _⟩ => x
  | ⟨Nat.succ k, hk⟩ => env ⟨k, Nat.lt_of_succ_lt_succ hk⟩

@[simp] def extend2 {var : Type} {n : Nat} (env : Env var n) (f x : var) : Env var (n + 2)
  | ⟨0, _⟩ => f
  | ⟨1, _⟩ => x
  | ⟨Nat.succ (Nat.succ k), hk⟩ =>
      env ⟨k, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)⟩

@[simp] def phoasify {var : Type} : Source.Exp n → Env var n → Core.Exp var
  | .Var i, env => .Var (env i)
  | .App e1 e2, env => .App (phoasify e1 env) (phoasify e2 env)
  | .Abs e, env => .Abs (fun f x => phoasify e (extend2 env f x))
  | .ELet e1 e2, env => .ELet (phoasify e1 env) (fun x => phoasify e2 (extend1 env x))
  | .Unit, _ => .Unit
  | .Pair e1 e2, env => .Pair (phoasify e1 env) (phoasify e2 env)
  | .EFst e, env => .EFst (phoasify e env)
  | .ESnd e, env => .ESnd (phoasify e env)
  | .EInl e, env => .EInl (phoasify e env)
  | .EInr e, env => .EInr (phoasify e env)
  | .ECase e e1 e2, env =>
      .ECase (phoasify e env)
        (fun x => phoasify e1 (extend1 env x))
        (fun y => phoasify e2 (extend1 env y))
  | .New e, env => .New (phoasify e env)
  | .Read e, env => .Read (phoasify e env)
  | .Write e1 e2, env => .Write (phoasify e1 env) (phoasify e2 env)
  | .EThrow e, env => .EThrow (phoasify e env)
  | .ECatch e e2, env =>
      .ECatch (phoasify e env) (fun x => phoasify e2 (extend1 env x))
  | .Const b, _ => .Const b
  | .Eq e1 e2, env => .Eq (phoasify e1 env) (phoasify e2 env)
  | .Value _, _ => .Unit

/-- Translation from source de Bruijn syntax to Core PHOAS. -/
def Phoasify (e : Source.ExpClosed) : Core.ExpClosed :=
  fun var => phoasify e (emptyEnv (var := var))

abbrev EnvCompat {n : Nat} {var1 var2 : Type}
    (G : Core.Ctxt var1 var2) (env1 : Env var1 n) (env2 : Env var2 n) : Prop :=
  ∀ i, (env1 i, env2 i) ∈ G

theorem envCompat_extend1
    {n : Nat} {var1 var2 : Type}
    {G : Core.Ctxt var1 var2}
    {env1 : Env var1 n} {env2 : Env var2 n}
    (hCompat : EnvCompat G env1 env2)
    (x1 : var1) (x2 : var2) :
    EnvCompat ((x1, x2) :: G) (extend1 env1 x1) (extend1 env2 x2) := by
  intro i
  cases i with
  | mk i hi =>
      cases i with
      | zero =>
          simp [extend1]
      | succ k =>
          have hk : k < n := Nat.lt_of_succ_lt_succ hi
          have hMem : (env1 ⟨k, hk⟩, env2 ⟨k, hk⟩) ∈ G := hCompat ⟨k, hk⟩
          exact List.mem_cons_of_mem _ (by simpa [extend1] using hMem)

theorem envCompat_extend2
    {n : Nat} {var1 var2 : Type}
    {G : Core.Ctxt var1 var2}
    {env1 : Env var1 n} {env2 : Env var2 n}
    (hCompat : EnvCompat G env1 env2)
    (F1 : var1) (F2 : var2) (x1 : var1) (x2 : var2) :
    EnvCompat ((x1, x2) :: (F1, F2) :: G) (extend2 env1 F1 x1) (extend2 env2 F2 x2) := by
  intro i
  cases i with
  | mk i hi =>
      cases i with
      | zero =>
          simp [extend2]
      | succ j =>
          cases j with
          | zero =>
              simp [extend2]
          | succ k =>
              have hk : k < n := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
              have hMem : (env1 ⟨k, hk⟩, env2 ⟨k, hk⟩) ∈ G := hCompat ⟨k, hk⟩
              have hMem' : (env1 ⟨k, hk⟩, env2 ⟨k, hk⟩) ∈ (F1, F2) :: G :=
                List.mem_cons_of_mem _ hMem
              exact List.mem_cons_of_mem _ (by simpa [extend2] using hMem')

theorem phoasify_equiv
    {n : Nat} {var1 var2 : Type}
    (e : Source.Exp n)
    (env1 : Env var1 n) (env2 : Env var2 n)
    (G : Core.Ctxt var1 var2) :
    EnvCompat G env1 env2 →
    Core.ExpEquiv G (phoasify e env1) (phoasify e env2) := by
  intro hCompat
  exact Source.Exp.rec
    (motive_1 := fun n e =>
      ∀ {var1 var2 : Type},
        (env1 : Env var1 n) →
        (env2 : Env var2 n) →
        (G : Core.Ctxt var1 var2) →
        EnvCompat G env1 env2 →
        Core.ExpEquiv G (phoasify e env1) (phoasify e env2))
    (motive_2 := fun _ => True)
    (Var := by
      intro n i var1 var2 env1 env2 G hCompat
      exact .EqVar (hCompat i))
    (App := by
      intro n e1 e2 ih1 ih2 var1 var2 env1 env2 G hCompat
      exact .EqApp
        (ih1 (var1 := var1) (var2 := var2) env1 env2 G hCompat)
        (ih2 (var1 := var1) (var2 := var2) env1 env2 G hCompat))
    (Abs := by
      intro n e ih var1 var2 env1 env2 G hCompat
      refine .EqAbs ?_
      intro F1 F2 v1 v2
      exact ih
        (var1 := var1) (var2 := var2)
        (extend2 env1 F1 v1)
        (extend2 env2 F2 v2)
        ((v1, v2) :: (F1, F2) :: G)
        (envCompat_extend2 (hCompat := hCompat) (F1 := F1) (F2 := F2) (x1 := v1) (x2 := v2)))
    (ELet := by
      intro n e1 e2 ih1 ih2 var1 var2 env1 env2 G hCompat
      refine .EqLet
        (ih1 (var1 := var1) (var2 := var2) env1 env2 G hCompat)
        ?_
      intro v1 v2
      exact ih2
        (var1 := var1) (var2 := var2)
        (extend1 env1 v1)
        (extend1 env2 v2)
        ((v1, v2) :: G)
        (envCompat_extend1 (hCompat := hCompat) (x1 := v1) (x2 := v2)))
    (Unit := by
      intro n var1 var2 env1 env2 G hCompat
      exact .EqUnit)
    (Pair := by
      intro n e1 e2 ih1 ih2 var1 var2 env1 env2 G hCompat
      exact .EqPair
        (ih1 (var1 := var1) (var2 := var2) env1 env2 G hCompat)
        (ih2 (var1 := var1) (var2 := var2) env1 env2 G hCompat))
    (EFst := by
      intro n e ih var1 var2 env1 env2 G hCompat
      exact .EqFst (ih (var1 := var1) (var2 := var2) env1 env2 G hCompat))
    (ESnd := by
      intro n e ih var1 var2 env1 env2 G hCompat
      exact .EqSnd (ih (var1 := var1) (var2 := var2) env1 env2 G hCompat))
    (EInl := by
      intro n e ih var1 var2 env1 env2 G hCompat
      exact .EqInl (ih (var1 := var1) (var2 := var2) env1 env2 G hCompat))
    (EInr := by
      intro n e ih var1 var2 env1 env2 G hCompat
      exact .EqInr (ih (var1 := var1) (var2 := var2) env1 env2 G hCompat))
    (ECase := by
      intro n e e1 e2 ih ih1 ih2 var1 var2 env1 env2 G hCompat
      refine .EqCase
        (ih (var1 := var1) (var2 := var2) env1 env2 G hCompat)
        ?_ ?_
      · intro v1 v2
        exact ih1
          (var1 := var1) (var2 := var2)
          (extend1 env1 v1)
          (extend1 env2 v2)
          ((v1, v2) :: G)
          (envCompat_extend1 (hCompat := hCompat) (x1 := v1) (x2 := v2))
      · intro v1 v2
        exact ih2
          (var1 := var1) (var2 := var2)
          (extend1 env1 v1)
          (extend1 env2 v2)
          ((v1, v2) :: G)
          (envCompat_extend1 (hCompat := hCompat) (x1 := v1) (x2 := v2)))
    (New := by
      intro n e ih var1 var2 env1 env2 G hCompat
      exact .EqNew (ih (var1 := var1) (var2 := var2) env1 env2 G hCompat))
    (Read := by
      intro n e ih var1 var2 env1 env2 G hCompat
      exact .EqRead (ih (var1 := var1) (var2 := var2) env1 env2 G hCompat))
    (Write := by
      intro n e1 e2 ih1 ih2 var1 var2 env1 env2 G hCompat
      exact .EqWrite
        (ih1 (var1 := var1) (var2 := var2) env1 env2 G hCompat)
        (ih2 (var1 := var1) (var2 := var2) env1 env2 G hCompat))
    (EThrow := by
      intro n e ih var1 var2 env1 env2 G hCompat
      exact .EqThrow (ih (var1 := var1) (var2 := var2) env1 env2 G hCompat))
    (ECatch := by
      intro n e1 e2 ih1 ih2 var1 var2 env1 env2 G hCompat
      refine .EqCatch
        (ih1 (var1 := var1) (var2 := var2) env1 env2 G hCompat)
        ?_
      intro v1 v2
      exact ih2
        (var1 := var1) (var2 := var2)
        (extend1 env1 v1)
        (extend1 env2 v2)
        ((v1, v2) :: G)
        (envCompat_extend1 (hCompat := hCompat) (x1 := v1) (x2 := v2)))
    (Const := by
      intro n b var1 var2 env1 env2 G hCompat
      exact .EqConst)
    (Eq := by
      intro n e1 e2 ih1 ih2 var1 var2 env1 env2 G hCompat
      exact .EqEq
        (ih1 (var1 := var1) (var2 := var2) env1 env2 G hCompat)
        (ih2 (var1 := var1) (var2 := var2) env1 env2 G hCompat))
    (Value := by
      intro n v _ var1 var2 env1 env2 G hCompat
      exact .EqUnit)
    (VFunc := by
      intro f hf
      trivial)
    (VUnit := by
      trivial)
    (VPair := by
      intro v1 v2 hv1 hv2
      trivial)
    (VInl := by
      intro v hv
      trivial)
    (VInr := by
      intro v hv
      trivial)
    (VRef := by
      intro l
      trivial)
    (VBase := by
      intro b
      trivial)
    e (var1 := var1) (var2 := var2) env1 env2 G hCompat

theorem Phoasify_wf (e : Source.ExpClosed) :
    Core.ExpWf (Phoasify e) := by
  intro var1 var2
  have hCompat :
      EnvCompat ([] : Core.Ctxt var1 var2)
        (emptyEnv (var := var1))
        (emptyEnv (var := var2)) := by
    intro i
    nomatch i
  simpa [Phoasify] using
    (phoasify_equiv (e := e)
      (env1 := emptyEnv (var := var1))
      (env2 := emptyEnv (var := var2))
      (G := ([] : Core.Ctxt var1 var2))
      hCompat)

mutual

@[simp] def same (s : Core.Closures) : Source.Exp n → Core.Exp Core.Val → Env Core.Val n → Prop
  | .Var i, .Var v, env => env i = v
  | .App e1 e2, .App e1' e2', env =>
      same s e1 e1' env ∧ same s e2 e2' env
  | .Abs e, .Abs e', env =>
      ∀ F x, same s e (e' F x) (extend2 env F x)
  | .ELet e1 e2, .ELet e1' e2', env =>
      same s e1 e1' env ∧ ∀ x, same s e2 (e2' x) (extend1 env x)
  | .Unit, .Unit, _ => True
  | .Pair e1 e2, .Pair e1' e2', env =>
      same s e1 e1' env ∧ same s e2 e2' env
  | .EFst e, .EFst e', env => same s e e' env
  | .ESnd e, .ESnd e', env => same s e e' env
  | .EInl e, .EInl e', env => same s e e' env
  | .EInr e, .EInr e', env => same s e e' env
  | .ECase e e1 e2, .ECase e' e1' e2', env =>
      same s e e' env ∧
      (∀ x, same s e1 (e1' x) (extend1 env x)) ∧
      (∀ x, same s e2 (e2' x) (extend1 env x))
  | .New e, .New e', env => same s e e' env
  | .Read e, .Read e', env => same s e e' env
  | .Write e1 e2, .Write e1' e2', env =>
      same s e1 e1' env ∧ same s e2 e2' env
  | .EThrow e, .EThrow e', env => same s e e' env
  | .ECatch e1 e2, .ECatch e1' e2', env =>
      same s e1 e1' env ∧ ∀ x, same s e2 (e2' x) (extend1 env x)
  | .Const b1, .Const b2, _ => b1 = b2
  | .Eq e1 e2, .Eq e1' e2', env =>
      same s e1 e1' env ∧ same s e2 e2' env
  | .Value v1, .Var v2, _ => cr s v1 v2
  | _, _, _ => False

@[simp] def cr (s : Core.Closures) : Source.Val → Core.Val → Prop
  | .VFunc e1, .VFunc l =>
      match Core.lookupClosure? s l with
      | none => False
      | some e2 =>
          ∀ F x, same s e1 (e2 F x) (extend2 (emptyEnv (var := Core.Val)) F x)
  | .VUnit, .VUnit => True
  | .VPair v1 v2, .VPair v1' v2' => cr s v1 v1' ∧ cr s v2 v2'
  | .VInl v1, .VInl v2 => cr s v1 v2
  | .VInr v1, .VInr v2 => cr s v1 v2
  | .VRef l, .VRef l' => l = l'
  | .VBase b, .VBase b' => b = b'
  | _, _ => False

end

/-- Variable-replacement relation used to reason about `Source.substExp` under `same`. -/
def VarRep (s : Core.Closures) (σ : Fin n → Source.Exp m)
    (env1 : Env Core.Val n) (env2 : Env Core.Val m) : Prop :=
  ∀ i,
    match σ i with
    | .Var j => env2 j = env1 i
    | .Value v => cr s v (env1 i)
    | _ => False

theorem varRep_liftSub1 {s : Core.Closures} {n m : Nat}
    {σ : Fin n → Source.Exp m} {env1 : Env Core.Val n} {env2 : Env Core.Val m}
    (hRep : VarRep s σ env1 env2) (x : Core.Val) :
    VarRep s (Source.liftSub1 σ) (extend1 env1 x) (extend1 env2 x) := by
  intro i
  cases i with
  | mk i hi =>
      cases i with
      | zero =>
          rfl
      | succ k =>
          have hk : k < n := Nat.lt_of_succ_lt_succ hi
          have hRepK := hRep ⟨k, hk⟩
          cases hσ : σ ⟨k, hk⟩ <;>
            simp [VarRep, Source.liftSub1, Source.rename, extend1, hσ] at hRepK ⊢
          · exact hRepK
          · exact hRepK

theorem varRep_liftSub2 {s : Core.Closures} {n m : Nat}
    {σ : Fin n → Source.Exp m} {env1 : Env Core.Val n} {env2 : Env Core.Val m}
    (hRep : VarRep s σ env1 env2) (F x : Core.Val) :
    VarRep s (Source.liftSub2 σ) (extend2 env1 F x) (extend2 env2 F x) := by
  intro i
  cases i with
  | mk i hi =>
      cases i with
      | zero =>
          rfl
      | succ j =>
          cases j with
          | zero =>
              rfl
          | succ k =>
              have hk : k < n := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
              have hRepK := hRep ⟨k, hk⟩
              cases hσ : σ ⟨k, hk⟩ <;>
                simp [VarRep, Source.liftSub2, Source.rename, Source.shift2, extend2, hσ] at hRepK ⊢
              · exact hRepK
              · exact hRepK

theorem same_substExp :
    ∀ {n : Nat} (e1 : Source.Exp n),
      ∀ {m : Nat} (σ : Fin n → Source.Exp m)
        {s : Core.Closures} {e2 : Core.Exp Core.Val}
        {env1 : Env Core.Val n} {env2 : Env Core.Val m},
        same s e1 e2 env1 →
        VarRep s σ env1 env2 →
        same s (Source.substExp σ e1) e2 env2 := by
  refine Source.Exp.rec
    (motive_1 := fun n e =>
      ∀ {m : Nat} (σ : Fin n → Source.Exp m)
        {s : Core.Closures} {e2 : Core.Exp Core.Val}
        {env1 : Env Core.Val n} {env2 : Env Core.Val m},
        same s e e2 env1 →
        VarRep s σ env1 env2 →
        same s (Source.substExp σ e) e2 env2)
    (motive_2 := fun _ => True)
    (Var := by
      intro n i m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same] at hSame ⊢
      have hRepI := hRep i
      cases hσ : σ i <;> simp [VarRep, Source.substExp, same, hσ] at hRepI ⊢
      · simpa [hSame] using hRepI
      · simpa [hSame] using hRepI)
    (App := by
      intro n e1 e2 ih1 ih2 m σ s e env1 env2 hSame hRep
      cases e <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      exact ⟨ih1 σ h1 hRep, ih2 σ h2 hRep⟩)
    (Abs := by
      intro n e ih m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same] at hSame ⊢
      intro F x
      exact ih (Source.liftSub2 σ) (hSame F x) (varRep_liftSub2 (hRep := hRep) (F := F) (x := x)))
    (ELet := by
      intro n e1 e2 ih1 ih2 m σ s e env1 env2 hSame hRep
      cases e <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      refine ⟨ih1 σ h1 hRep, ?_⟩
      intro x
      exact ih2 (Source.liftSub1 σ) (h2 x) (varRep_liftSub1 (hRep := hRep) (x := x)))
    (Unit := by
      intro n m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same] at hSame ⊢)
    (Pair := by
      intro n e1 e2 ih1 ih2 m σ s e env1 env2 hSame hRep
      cases e <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      exact ⟨ih1 σ h1 hRep, ih2 σ h2 hRep⟩)
    (EFst := by
      intro n e ih m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same] at hSame ⊢
      exact ih σ hSame hRep)
    (ESnd := by
      intro n e ih m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same] at hSame ⊢
      exact ih σ hSame hRep)
    (EInl := by
      intro n e ih m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same] at hSame ⊢
      exact ih σ hSame hRep)
    (EInr := by
      intro n e ih m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same] at hSame ⊢
      exact ih σ hSame hRep)
    (ECase := by
      intro n e e1 e2 ih ih1 ih2 m σ s e' env1 env2 hSame hRep
      cases e' <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h, h1, h2⟩
      refine ⟨ih σ h hRep, ?_, ?_⟩
      · intro x
        exact ih1 (Source.liftSub1 σ) (h1 x) (varRep_liftSub1 (hRep := hRep) (x := x))
      · intro x
        exact ih2 (Source.liftSub1 σ) (h2 x) (varRep_liftSub1 (hRep := hRep) (x := x)))
    (New := by
      intro n e ih m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same] at hSame ⊢
      exact ih σ hSame hRep)
    (Read := by
      intro n e ih m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same] at hSame ⊢
      exact ih σ hSame hRep)
    (Write := by
      intro n e1 e2 ih1 ih2 m σ s e env1 env2 hSame hRep
      cases e <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      exact ⟨ih1 σ h1 hRep, ih2 σ h2 hRep⟩)
    (EThrow := by
      intro n e ih m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same] at hSame ⊢
      exact ih σ hSame hRep)
    (ECatch := by
      intro n e1 e2 ih1 ih2 m σ s e env1 env2 hSame hRep
      cases e <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      refine ⟨ih1 σ h1 hRep, ?_⟩
      intro x
      exact ih2 (Source.liftSub1 σ) (h2 x) (varRep_liftSub1 (hRep := hRep) (x := x)))
    (Const := by
      intro n b m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same] at hSame ⊢
      exact hSame)
    (Eq := by
      intro n e1 e2 ih1 ih2 m σ s e env1 env2 hSame hRep
      cases e <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      exact ⟨ih1 σ h1 hRep, ih2 σ h2 hRep⟩)
    (Value := by
      intro n v hv m σ s e2 env1 env2 hSame hRep
      cases e2 <;> simp [same, Source.substExp] at hSame ⊢
      exact hSame)
    (VFunc := by
      intro f hf
      trivial)
    (VUnit := by
      trivial)
    (VPair := by
      intro v1 v2 hv1 hv2
      trivial)
    (VInl := by
      intro v hv
      trivial)
    (VInr := by
      intro v hv
      trivial)
    (VRef := by
      intro l
      trivial)
    (VBase := by
      intro b
      trivial)

theorem same_subst :
    ∀ {s : Core.Closures} {n : Nat} {e1 : Source.Exp (n + 1)} {e2 : Core.Exp Core.Val}
      {env : Env Core.Val n} {v1 : Source.Val} {v2 : Core.Val},
      same s e1 e2 (extend1 env v2) →
      cr s v1 v2 →
      same s (Source.subst e1 v1) e2 env := by
  intro s n e1 e2 env v1 v2 hSame hCr
  let σ : Fin (n + 1) → Source.Exp n :=
    fun
      | ⟨0, _⟩ => .Value v1
      | ⟨Nat.succ k, hk⟩ => .Var ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  have hRep : VarRep s σ (extend1 env v2) env := by
    intro i
    cases i with
    | mk i hi =>
        cases i with
        | zero =>
            simpa [VarRep, σ, extend1] using hCr
        | succ k =>
            simp [VarRep, σ, extend1]
  simpa [Source.subst, σ] using
    (same_substExp (e1 := e1) (σ := σ) (s := s) (e2 := e2)
      (env1 := extend1 env v2) (env2 := env) hSame hRep)

theorem extend2_eq_extend1_extend1 {n : Nat} (env : Env Core.Val n) (F x : Core.Val) :
    extend2 env F x = extend1 (extend1 env x) F := by
  funext i
  cases i with
  | mk i hi =>
      cases i with
      | zero =>
          simp [extend2, extend1]
      | succ j =>
          cases j with
          | zero =>
              simp [extend2, extend1]
          | succ k =>
              simp [extend2, extend1]

theorem same_substA {s : Core.Closures} {e1 : Source.Exp 2} {e2 : Core.Exp Core.Val}
    {F1 : Source.Val} {F2 : Core.Val} {v1 : Source.Val} {v2 : Core.Val} :
    same s e1 e2 (extend2 (emptyEnv (var := Core.Val)) F2 v2) →
    cr s F1 F2 →
    cr s v1 v2 →
    same s (Source.subst (Source.subst e1 F1) v1) e2 (emptyEnv (var := Core.Val)) := by
  intro hSame hCrF hCrV
  have hSame' : same s e1 e2 (extend1 (extend1 (emptyEnv (var := Core.Val)) v2) F2) := by
    simpa [extend2_eq_extend1_extend1] using hSame
  have hSubF : same s (Source.subst e1 F1) e2 (extend1 (emptyEnv (var := Core.Val)) v2) :=
    same_subst (s := s) (e1 := e1) (e2 := e2)
      (env := extend1 (emptyEnv (var := Core.Val)) v2) (v1 := F1) (v2 := F2)
      hSame' hCrF
  exact same_subst (s := s) (e1 := Source.subst e1 F1) (e2 := e2)
    (env := emptyEnv (var := Core.Val)) (v1 := v1) (v2 := v2) hSubF hCrV

theorem phoasify_same :
    ∀ {n : Nat} (e : Source.Exp n) (env : Env Core.Val n),
      Source.isSource e →
      same [] e (phoasify e env) env := by
  refine Source.Exp.rec
    (motive_1 := fun n e =>
      ∀ env : Env Core.Val n, Source.isSource e → same [] e (phoasify e env) env)
    (motive_2 := fun _ => True)
    (Var := by
      intro n i env hSrc
      simp [same, phoasify])
    (App := by
      intro n e1 e2 ih1 ih2 env hSrc
      rcases hSrc with ⟨h1, h2⟩
      exact ⟨ih1 env h1, ih2 env h2⟩)
    (Abs := by
      intro n e ih env hSrc
      intro F x
      exact ih (extend2 env F x) hSrc)
    (ELet := by
      intro n e1 e2 ih1 ih2 env hSrc
      rcases hSrc with ⟨h1, h2⟩
      refine ⟨ih1 env h1, ?_⟩
      intro x
      exact ih2 (extend1 env x) h2)
    (Unit := by
      intro n env hSrc
      trivial)
    (Pair := by
      intro n e1 e2 ih1 ih2 env hSrc
      rcases hSrc with ⟨h1, h2⟩
      exact ⟨ih1 env h1, ih2 env h2⟩)
    (EFst := by
      intro n e ih env hSrc
      exact ih env hSrc)
    (ESnd := by
      intro n e ih env hSrc
      exact ih env hSrc)
    (EInl := by
      intro n e ih env hSrc
      exact ih env hSrc)
    (EInr := by
      intro n e ih env hSrc
      exact ih env hSrc)
    (ECase := by
      intro n e e1 e2 ih ih1 ih2 env hSrc
      rcases hSrc with ⟨he, he1, he2⟩
      refine ⟨ih env he, ?_, ?_⟩
      · intro x
        exact ih1 (extend1 env x) he1
      · intro x
        exact ih2 (extend1 env x) he2)
    (New := by
      intro n e ih env hSrc
      exact ih env hSrc)
    (Read := by
      intro n e ih env hSrc
      exact ih env hSrc)
    (Write := by
      intro n e1 e2 ih1 ih2 env hSrc
      rcases hSrc with ⟨h1, h2⟩
      exact ⟨ih1 env h1, ih2 env h2⟩)
    (EThrow := by
      intro n e ih env hSrc
      exact ih env hSrc)
    (ECatch := by
      intro n e1 e2 ih1 ih2 env hSrc
      rcases hSrc with ⟨h1, h2⟩
      refine ⟨ih1 env h1, ?_⟩
      intro x
      exact ih2 (extend1 env x) h2)
    (Const := by
      intro n b env hSrc
      rfl)
    (Eq := by
      intro n e1 e2 ih1 ih2 env hSrc
      rcases hSrc with ⟨h1, h2⟩
      exact ⟨ih1 env h1, ih2 env h2⟩)
    (Value := by
      intro n v hv env hSrc
      contradiction)
    (VFunc := by
      intro f hf
      trivial)
    (VUnit := by
      trivial)
    (VPair := by
      intro v1 v2 hv1 hv2
      trivial)
    (VInl := by
      intro v hv
      trivial)
    (VInr := by
      intro v hv
      trivial)
    (VRef := by
      intro l
      trivial)
    (VBase := by
      intro b
      trivial)

@[simp] def crR (s : Core.Closures) : Source.Result → Core.Result → Prop
  | .Ans v1, .Ans v2 => cr s v1 v2
  | .Ex v1, .Ex v2 => cr s v1 v2
  | _, _ => False

theorem crR_ans_inv {s : Core.Closures} {v1 : Source.Val} {r2 : Core.Result} :
    crR s (.Ans v1) r2 →
    ∃ v2, r2 = .Ans v2 ∧ cr s v1 v2 := by
  intro h
  cases r2 with
  | Ans v2 =>
      exact ⟨v2, rfl, by simpa [crR] using h⟩
  | Ex v2 =>
      simp [crR] at h

theorem crR_ex_inv {s : Core.Closures} {v1 : Source.Val} {r2 : Core.Result} :
    crR s (.Ex v1) r2 →
    ∃ v2, r2 = .Ex v2 ∧ cr s v1 v2 := by
  intro h
  cases r2 with
  | Ans v2 =>
      simp [crR] at h
  | Ex v2 =>
      exact ⟨v2, rfl, by simpa [crR] using h⟩

def Extends (s s' : Core.Closures) : Prop :=
  ∀ l f, Core.lookupClosure? s l = some f → Core.lookupClosure? s' l = some f

theorem extends_refl (s : Core.Closures) : Extends s s := by
  intro l f h
  exact h

theorem extends_trans {s1 s2 s3 : Core.Closures} :
    Extends s1 s2 → Extends s2 s3 → Extends s1 s3 := by
  intro h12 h23 l f h
  exact h23 l f (h12 l f h)

theorem lookupClosure?_eq_some_lt_length
    {s : Core.Closures} {l : Nat} {f : Core.Closure} :
    Core.lookupClosure? s l = some f →
    l < s.length := by
  intro hLookup
  induction s with
  | nil =>
      simp [Core.lookupClosure?] at hLookup
  | cons g s ih =>
      by_cases hEq : l = s.length
      · subst hEq
        simp [Core.lookupClosure?] at hLookup
        simpa
      · have hLookup' : Core.lookupClosure? s l = some f := by
          simpa [Core.lookupClosure?, hEq] using hLookup
        have hLt : l < s.length := ih hLookup'
        exact Nat.lt_trans hLt (Nat.lt_succ_self _)

theorem extends_cons (f : Core.Closure) (s : Core.Closures) :
    Extends s (f :: s) := by
  intro l g hLookup
  have hLt : l < s.length := lookupClosure?_eq_some_lt_length hLookup
  have hNe : l ≠ s.length := Nat.ne_of_lt hLt
  simpa [Core.lookupClosure?, hNe] using hLookup

mutual

theorem same_monotone :
    ∀ {n : Nat} {e1 : Source.Exp n} {e2 : Core.Exp Core.Val} {env : Env Core.Val n}
      {s s' : Core.Closures},
      Extends s s' →
      same s e1 e2 env →
      same s' e1 e2 env
  | _, .Var i, e2, env, s, s', _hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      exact hSame
  | _, .App e11 e12, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      exact ⟨same_monotone (s := s) (s' := s') hExt h1, same_monotone (s := s) (s' := s') hExt h2⟩
  | _, .Abs e1, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      intro F x
      exact same_monotone (s := s) (s' := s') hExt (hSame F x)
  | _, .ELet e11 e12, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      refine ⟨same_monotone (s := s) (s' := s') hExt h1, ?_⟩
      intro x
      exact same_monotone (s := s) (s' := s') hExt (h2 x)
  | _, .Unit, e2, env, s, s', _hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
  | _, .Pair e11 e12, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      exact ⟨same_monotone (s := s) (s' := s') hExt h1, same_monotone (s := s) (s' := s') hExt h2⟩
  | _, .EFst e1, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      exact same_monotone (s := s) (s' := s') hExt hSame
  | _, .ESnd e1, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      exact same_monotone (s := s) (s' := s') hExt hSame
  | _, .EInl e1, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      exact same_monotone (s := s) (s' := s') hExt hSame
  | _, .EInr e1, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      exact same_monotone (s := s) (s' := s') hExt hSame
  | _, .ECase e1 e11 e12, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h, h1, h2⟩
      refine ⟨same_monotone (s := s) (s' := s') hExt h, ?_, ?_⟩
      · intro x
        exact same_monotone (s := s) (s' := s') hExt (h1 x)
      · intro x
        exact same_monotone (s := s) (s' := s') hExt (h2 x)
  | _, .New e1, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      exact same_monotone (s := s) (s' := s') hExt hSame
  | _, .Read e1, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      exact same_monotone (s := s) (s' := s') hExt hSame
  | _, .Write e11 e12, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      exact ⟨same_monotone (s := s) (s' := s') hExt h1, same_monotone (s := s) (s' := s') hExt h2⟩
  | _, .EThrow e1, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      exact same_monotone (s := s) (s' := s') hExt hSame
  | _, .ECatch e11 e12, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      refine ⟨same_monotone (s := s) (s' := s') hExt h1, ?_⟩
      intro x
      exact same_monotone (s := s) (s' := s') hExt (h2 x)
  | _, .Const b1, e2, env, s, s', _hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      exact hSame
  | _, .Eq e11 e12, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      rcases hSame with ⟨h1, h2⟩
      exact ⟨same_monotone (s := s) (s' := s') hExt h1, same_monotone (s := s) (s' := s') hExt h2⟩
  | _, .Value v1, e2, env, s, s', hExt, hSame => by
      cases e2 <;> simp [same] at hSame ⊢
      exact cr_monotone (s := s) (s' := s') hExt hSame

theorem cr_monotone :
    ∀ {v1 : Source.Val} {v2 : Core.Val} {s s' : Core.Closures},
      Extends s s' →
      cr s v1 v2 →
      cr s' v1 v2
  | .VFunc e1, v2, s, s', hExt, hcr => by
      cases v2 with
      | VFunc l =>
          cases hs : Core.lookupClosure? s l with
          | none =>
              rw [cr, hs] at hcr
              exact False.elim hcr
          | some clo =>
              have hs' : Core.lookupClosure? s' l = some clo := hExt l clo hs
              rw [cr, hs] at hcr
              have hBody : ∀ F x, same s e1 (clo F x) (extend2 (emptyEnv (var := Core.Val)) F x) := hcr
              have hBody' : ∀ F x, same s' e1 (clo F x) (extend2 (emptyEnv (var := Core.Val)) F x) := by
                intro F x
                exact same_monotone (s := s) (s' := s') hExt (hBody F x)
              rw [cr, hs']
              exact hBody'
      | VUnit =>
          simpa [cr] using hcr
      | VPair x y =>
          simpa [cr] using hcr
      | VInl v =>
          simpa [cr] using hcr
      | VInr v =>
          simpa [cr] using hcr
      | VRef l =>
          simpa [cr] using hcr
      | VBase b =>
          simpa [cr] using hcr
  | .VUnit, v2, s, s', _hExt, hcr => by
      cases v2 <;> simp [cr] at hcr ⊢
  | .VPair v1 v2, v2', s, s', hExt, hcr => by
      cases v2' <;> simp [cr] at hcr ⊢
      rcases hcr with ⟨h1, h2⟩
      exact ⟨cr_monotone (s := s) (s' := s') hExt h1, cr_monotone (s := s) (s' := s') hExt h2⟩
  | .VInl v, v2, s, s', hExt, hcr => by
      cases v2 <;> simp [cr] at hcr ⊢
      exact cr_monotone (s := s) (s' := s') hExt hcr
  | .VInr v, v2, s, s', hExt, hcr => by
      cases v2 <;> simp [cr] at hcr ⊢
      exact cr_monotone (s := s) (s' := s') hExt hcr
  | .VRef l, v2, s, s', _hExt, hcr => by
      cases v2 <;> simp [cr] at hcr ⊢
      exact hcr
  | .VBase b, v2, s, s', _hExt, hcr => by
      cases v2 <;> simp [cr] at hcr ⊢
      exact hcr

end

def refOk (s : Core.Closures) (h1 : Source.Heap) (h2 : Core.Heap) (rf : Nat) : Prop :=
  ∀ v1, Source.lookup? h1 rf = some v1 →
    ∃ v2, Core.lookup? h2 rf = some v2 ∧ cr s v1 v2

theorem refOk_monotone {s s' : Core.Closures} {h1 : Source.Heap} {h2 : Core.Heap} {rf : Nat} :
    refOk s h1 h2 rf →
    Extends s s' →
    refOk s' h1 h2 rf := by
  intro hRef hExt v1 hLookup
  rcases hRef v1 hLookup with ⟨v2, hLookup2, hCr⟩
  exact ⟨v2, hLookup2, cr_monotone (s := s) (s' := s') hExt hCr⟩

theorem refOk_nil (rf : Nat) : refOk [] [] [] rf := by
  intro v1 hLookup
  simp [Source.lookup?] at hLookup

theorem refOk_push {s : Core.Closures} {h1 : Source.Heap} {h2 : Core.Heap}
    {v1 : Source.Val} {v2 : Core.Val} :
    (∀ rf, refOk s h1 h2 rf) →
    cr s v1 v2 →
    h1.length = h2.length →
    ∀ rf, refOk s (v1 :: h1) (v2 :: h2) rf := by
  intro hRef hCr _hLen rf
  cases rf with
  | zero =>
      intro x hLookup
      have hx : v1 = x := by
        simpa [Source.lookup?] using hLookup
      cases hx
      refine ⟨v2, ?_, hCr⟩
      simp [Core.lookup?]
  | succ rf =>
      intro x hLookup
      have hLookup' : Source.lookup? h1 rf = some x := by
        simpa [Source.lookup?] using hLookup
      rcases hRef rf x hLookup' with ⟨y, hLookupY, hCry⟩
      refine ⟨y, ?_, hCry⟩
      simpa [Core.lookup?] using hLookupY

@[simp] theorem source_updateAt_length (xs : Source.Heap) (n : Nat) (v : Source.Val) :
    (Source.updateAt xs n v).length = xs.length := by
  induction xs generalizing n with
  | nil =>
      cases n <;> simp [Source.updateAt]
  | cons x xs ih =>
      cases n <;> simp [Source.updateAt, ih]

@[simp] theorem core_updateAt_length (xs : Core.Heap) (n : Nat) (v : Core.Val) :
    (Core.updateAt xs n v).length = xs.length := by
  induction xs generalizing n with
  | nil =>
      cases n <;> simp [Core.updateAt]
  | cons x xs ih =>
      cases n <;> simp [Core.updateAt, ih]

theorem source_lookup?_updateAt_eq_of_lt :
    ∀ {xs : Source.Heap} {n : Nat} {v : Source.Val},
      n < xs.length →
        Source.lookup? (Source.updateAt xs n v) n = some v := by
  intro xs
  induction xs with
  | nil =>
      intro n v h
      cases h
  | cons x xs ih =>
      intro n v h
      cases n with
      | zero =>
          simp [Source.lookup?, Source.updateAt]
      | succ n =>
          simp at h
          simpa [Source.lookup?, Source.updateAt] using ih (n := n) (v := v) h

theorem core_lookup?_updateAt_eq_of_lt :
    ∀ {xs : Core.Heap} {n : Nat} {v : Core.Val},
      n < xs.length →
        Core.lookup? (Core.updateAt xs n v) n = some v := by
  intro xs
  induction xs with
  | nil =>
      intro n v h
      cases h
  | cons x xs ih =>
      intro n v h
      cases n with
      | zero =>
          simp [Core.lookup?, Core.updateAt]
      | succ n =>
          simp at h
          simpa [Core.lookup?, Core.updateAt] using ih (n := n) (v := v) h

theorem source_lookup?_updateAt_ne :
    ∀ {xs : Source.Heap} {n m : Nat} {v : Source.Val},
      n ≠ m →
        Source.lookup? (Source.updateAt xs m v) n = Source.lookup? xs n := by
  intro xs
  induction xs with
  | nil =>
      intro n m v hne
      cases n <;> cases m <;> simp [Source.lookup?, Source.updateAt] at *
  | cons x xs ih =>
      intro n m v hne
      cases n with
      | zero =>
          cases m with
          | zero =>
              contradiction
          | succ m =>
              simp [Source.lookup?, Source.updateAt]
      | succ n =>
          cases m with
          | zero =>
              simp [Source.lookup?, Source.updateAt]
          | succ m =>
              have hne' : n ≠ m := by
                intro hEq
                apply hne
                simp [hEq]
              simpa [Source.lookup?, Source.updateAt] using
                ih (n := n) (m := m) (v := v) hne'

theorem core_lookup?_updateAt_ne :
    ∀ {xs : Core.Heap} {n m : Nat} {v : Core.Val},
      n ≠ m →
        Core.lookup? (Core.updateAt xs m v) n = Core.lookup? xs n := by
  intro xs
  induction xs with
  | nil =>
      intro n m v hne
      cases n <;> cases m <;> simp [Core.lookup?, Core.updateAt] at *
  | cons x xs ih =>
      intro n m v hne
      cases n with
      | zero =>
          cases m with
          | zero =>
              contradiction
          | succ m =>
              simp [Core.lookup?, Core.updateAt]
      | succ n =>
          cases m with
          | zero =>
              simp [Core.lookup?, Core.updateAt]
          | succ m =>
              have hne' : n ≠ m := by
                intro hEq
                apply hne
                simp [hEq]
              simpa [Core.lookup?, Core.updateAt] using
                ih (n := n) (m := m) (v := v) hne'

theorem refOk_write {s : Core.Closures} {h1 : Source.Heap} {h2 : Core.Heap}
    {v1 : Source.Val} {v2 : Core.Val} {l : Nat} :
    (∀ rf, refOk s h1 h2 rf) →
    cr s v1 v2 →
    h1.length = h2.length →
    ∀ rf, refOk s (Source.updateAt h1 l v1) (Core.updateAt h2 l v2) rf := by
  intro hRef hCr hLen rf x hLookup
  by_cases hEq : rf = l
  · subst rf
    have hSome :
        ∃ hlt : l < (Source.updateAt h1 l v1).length,
          (Source.updateAt h1 l v1)[l] = x := by
      exact (List.getElem?_eq_some_iff).1 (by simpa [Source.lookup?] using hLookup)
    rcases hSome with ⟨hLtUpd, _⟩
    have hLt1 : l < h1.length := by
      simpa [source_updateAt_length] using hLtUpd
    have hLt2 : l < h2.length := by
      simpa [hLen] using hLt1
    have hLookupV1 : Source.lookup? (Source.updateAt h1 l v1) l = some v1 :=
      source_lookup?_updateAt_eq_of_lt (xs := h1) (n := l) (v := v1) hLt1
    have hxv1 : x = v1 := by
      rw [hLookupV1] at hLookup
      cases hLookup
      rfl
    refine ⟨v2, core_lookup?_updateAt_eq_of_lt (xs := h2) (n := l) (v := v2) hLt2, ?_⟩
    simpa [hxv1] using hCr
  · have hLookupOrig : Source.lookup? h1 rf = some x := by
      rw [source_lookup?_updateAt_ne (xs := h1) (n := rf) (m := l) (v := v1) hEq] at hLookup
      exact hLookup
    rcases hRef rf x hLookupOrig with ⟨y, hLookupY, hCry⟩
    refine ⟨y, ?_, hCry⟩
    rw [core_lookup?_updateAt_ne (xs := h2) (n := rf) (m := l) (v := v2) hEq]
    exact hLookupY

theorem cr_VFunc {s : Core.Closures} {e1 : Source.Exp 2} {l : Nat} {e2 : Core.Closure} :
    Core.lookupClosure? s l = some e2 →
    (∀ F x, same s e1 (e2 F x) (extend2 (emptyEnv (var := Core.Val)) F x)) →
    cr s (.VFunc e1) (.VFunc l) := by
  intro hLookup hBody
  rw [cr, hLookup]
  exact hBody

theorem phoasify_follow :
    ∀ {h1 : Source.Heap} {e1 : Source.ExpClosed} {h1' : Source.Heap} {r : Source.Result},
      Source.Eval h1 e1 h1' r →
      ∀ {s : Core.Closures} {e2 : Core.Exp Core.Val} {h2 : Core.Heap},
        same s e1 e2 (emptyEnv (var := Core.Val)) →
        (∀ rf, refOk s h1 h2 rf) →
        h1.length = h2.length →
        ∃ s' h2' r',
          Core.Eval s h2 e2 s' h2' r' ∧
          Extends s s' ∧
          crR s' r r' ∧
          (∀ rf, refOk s' h1' h2' rf) ∧
          h1'.length = h2'.length := by
  intro h1 e1 h1' r hEval
  induction hEval with
  | EvalApp eA eB h1 hA f hB vArg hOut rOut hEvalA hEvalB hEvalBody ihA ihB ihBody =>
      intro s eCore h2 hSame hRef hLen
      cases eCore with
      | App eA' eB' =>
          simp [same] at hSame
          rcases hSame with ⟨hSameA, hSameB⟩
          rcases ihA (s := s) (e2 := eA') (h2 := h2) hSameA hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨vA, hrAEq, hCrA⟩
          subst hrAEq
          cases vA with
          | VFunc l =>
              have hcrFun : cr s2 (.VFunc f) (.VFunc l) := by
                simpa using hCrA
              cases hLookup : Core.lookupClosure? s2 l with
              | none =>
                  simp [cr, hLookup] at hcrFun
              | some clo =>
                  have hBodySame : ∀ F x, same s2 f (clo F x) (extend2 (emptyEnv (var := Core.Val)) F x) := by
                    simpa [cr, hLookup] using hcrFun
                  have hSameB2 : same s2 eB eB' (emptyEnv (var := Core.Val)) := by
                    exact same_monotone (s := s) (s' := s2) hExt12 hSameB
                  rcases ihB (s := s2) (e2 := eB') (h2 := h2a) hSameB2 hRef2 hLen2 with
                    ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
                  rcases crR_ans_inv hcrRB with ⟨vB, hrBEq, hCrB⟩
                  subst hrBEq
                  have hBodySame3 :
                      same s3 f (clo (.VFunc l) vB)
                        (extend2 (emptyEnv (var := Core.Val)) (.VFunc l) vB) := by
                    exact same_monotone (s := s2) (s' := s3) hExt23 (hBodySame (.VFunc l) vB)
                  have hcrFun3 : cr s3 (.VFunc f) (.VFunc l) := by
                    exact cr_monotone (s := s2) (s' := s3) hExt23 hcrFun
                  have hSubSame :
                      same s3 (Source.subst (Source.subst f (.VFunc f)) vArg)
                        (clo (.VFunc l) vB) (emptyEnv (var := Core.Val)) := by
                    exact same_substA (s := s3) (e1 := f) (e2 := clo (.VFunc l) vB)
                      (F1 := .VFunc f) (F2 := .VFunc l) (v1 := vArg) (v2 := vB)
                      hBodySame3 hcrFun3 hCrB
                  rcases ihBody (s := s3) (e2 := clo (.VFunc l) vB) (h2 := h2b)
                    hSubSame hRef3 hLen3 with
                    ⟨s4, h2c, rC, hCoreC, hExt34, hcrRC, hRef4, hLen4⟩
                  refine ⟨s4, h2c, rC, ?_, ?_, hcrRC, hRef4, hLen4⟩
                  · exact Core.Eval.EvalApp
                      (e1 := eA') (e2 := eB')
                      (s1 := s) (h1 := h2)
                      (s2 := s2) (h2 := h2a)
                      (l := l) (f := clo)
                      (s3 := s3) (h3 := h2b)
                      (v1 := vB)
                      (s4 := s4) (h4 := h2c)
                      (v2 := rC)
                      hCoreA hLookup hCoreB hCoreC
                  · exact extends_trans hExt12 (extends_trans hExt23 hExt34)
          | VUnit =>
              simp [cr] at hCrA
          | VPair x y =>
              simp [cr] at hCrA
          | VInl v =>
              simp [cr] at hCrA
          | VInr v =>
              simp [cr] at hCrA
          | VRef l =>
              simp [cr] at hCrA
          | VBase b =>
              simp [cr] at hCrA
      | _ =>
          simp [same] at hSame
  | EvalAppEx1 eA eB h1 hA v hEvalA ihA =>
      intro s eCore h2 hSame hRef hLen
      cases eCore with
      | App eA' eB' =>
          simp [same] at hSame
          rcases hSame with ⟨hSameA, _⟩
          rcases ihA (s := s) (e2 := eA') (h2 := h2) hSameA hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', ?_, hExt12, ?_, hRef2, hLen2⟩
          · exact Core.Eval.EvalAppEx1
              (e1 := eA') (e2 := eB')
              (s1 := s) (h1 := h2)
              (s2 := s2) (h2 := h2a)
              (v := v') hCoreA
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalAppEx2 eA eB h1 hA f hB v hEvalA hEvalB ihA ihB =>
      intro s eCore h2 hSame hRef hLen
      cases eCore with
      | App eA' eB' =>
          simp [same] at hSame
          rcases hSame with ⟨hSameA, hSameB⟩
          rcases ihA (s := s) (e2 := eA') (h2 := h2) hSameA hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨vA, hrAEq, hCrA⟩
          subst hrAEq
          cases vA with
          | VFunc l =>
              have hSameB2 : same s2 eB eB' (emptyEnv (var := Core.Val)) := by
                exact same_monotone (s := s) (s' := s2) hExt12 hSameB
              rcases ihB (s := s2) (e2 := eB') (h2 := h2a) hSameB2 hRef2 hLen2 with
                ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
              rcases crR_ex_inv hcrRB with ⟨v', hrBEq, hCrB⟩
              subst hrBEq
              refine ⟨s3, h2b, .Ex v', ?_, ?_, ?_, hRef3, hLen3⟩
              · exact Core.Eval.EvalAppEx2
                  (e1 := eA') (e2 := eB')
                  (s1 := s) (h1 := h2)
                  (s2 := s2) (h2 := h2a)
                  (l := l)
                  (s3 := s3) (h3 := h2b)
                  (v := v') hCoreA hCoreB
              · exact extends_trans hExt12 hExt23
              · simpa [crR] using hCrB
          | VUnit =>
              simp [cr] at hCrA
          | VPair x y =>
              simp [cr] at hCrA
          | VInl v =>
              simp [cr] at hCrA
          | VInr v =>
              simp [cr] at hCrA
          | VRef l =>
              simp [cr] at hCrA
          | VBase b =>
              simp [cr] at hCrA
      | _ =>
          simp [same] at hSame
  | EvalAbs h eBody =>
      intro s eCore h2 hSame hRef hLen
      cases eCore with
      | Abs clo =>
          simp [same] at hSame
          have hCore : Core.Eval s h2 (.Abs clo) (clo :: s) h2 (.Ans (.VFunc s.length)) :=
            Core.Eval.EvalAbs (s := s) (h := h2) (e1 := clo)
          have hLookup : Core.lookupClosure? (clo :: s) s.length = some clo := by
            simp [Core.lookupClosure?]
          have hcrFun : cr (clo :: s) (.VFunc eBody) (.VFunc s.length) := by
            apply cr_VFunc (s := clo :: s) (e1 := eBody) (l := s.length) (e2 := clo)
            · exact hLookup
            · intro F x
              exact same_monotone (s := s) (s' := clo :: s) (extends_cons clo s) (hSame F x)
          refine ⟨clo :: s, h2, .Ans (.VFunc s.length), hCore, extends_cons clo s, ?_, ?_, ?_⟩
          · simpa [crR] using hcrFun
          · intro rf
            exact refOk_monotone (rf := rf) (hRef rf) (extends_cons clo s)
          · simpa [hLen]
      | _ =>
          simp [same] at hSame
  | EvalLet h1 eA hA v hOut eB r hEvalA hEvalB ihA ihB =>
      intro s eCore h2 hSame hRef hLen
      cases eCore with
      | ELet eA' eB' =>
          simp [same] at hSame
          rcases hSame with ⟨hSameA, hSameB⟩
          rcases ihA (s := s) (e2 := eA') (h2 := h2) hSameA hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v', hrAEq, hCrA⟩
          subst hrAEq
          have hBodySame0 : same s2 eB (eB' v') (extend1 (emptyEnv (var := Core.Val)) v') := by
            exact same_monotone (s := s) (s' := s2) hExt12 (hSameB v')
          have hBodySame : same s2 (Source.subst eB v) (eB' v') (emptyEnv (var := Core.Val)) := by
            exact same_subst (s := s2) (e1 := eB) (e2 := eB' v')
              (env := emptyEnv (var := Core.Val)) (v1 := v) (v2 := v') hBodySame0 hCrA
          rcases ihB (s := s2) (e2 := eB' v') (h2 := h2a) hBodySame hRef2 hLen2 with
            ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
          refine ⟨s3, h2b, rB, Core.Eval.EvalLet
            (s1 := s) (h1 := h2) (e1 := eA') (s2 := s2) (h2 := h2a) (v := v')
            (s3 := s3) (h3 := h2b) (e2 := eB') (r := rB) hCoreA hCoreB,
            extends_trans hExt12 hExt23,
            hcrRB, hRef3, hLen3⟩
      | _ =>
          simp [same] at hSame
  | EvalLetEx h1 eA hA v eB hEvalA ihA =>
      intro s eCore h2 hSame hRef hLen
      cases eCore with
      | ELet eA' eB' =>
          simp [same] at hSame
          rcases hSame with ⟨hSameA, _⟩
          rcases ihA (s := s) (e2 := eA') (h2 := h2) hSameA hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalLetEx
            (s1 := s) (h1 := h2) (e1 := eA')
            (s2 := s2) (h2 := h2a) (v := v') (e2 := eB') hCoreA,
            hExt12, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalUnit h =>
      intro s eCore h2 hSame hRef hLen
      cases eCore with
      | Unit =>
          simp [same] at hSame
          refine ⟨s, h2, .Ans .VUnit, Core.Eval.EvalUnit (s := s) (h := h2), extends_refl s, ?_, ?_, hLen⟩
          · simp [crR, cr]
          · exact hRef
      | _ =>
          simp [same] at hSame
  | EvalPair h1 eA hA v1 eB hOut v2 hEvalA hEvalB ihA ihB =>
      intro s eCore h2 hSame hRef hLen
      cases eCore with
      | Pair eA' eB' =>
          simp [same] at hSame
          rcases hSame with ⟨hSameA, hSameB⟩
          rcases ihA (s := s) (e2 := eA') (h2 := h2) hSameA hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v1', hrAEq, hCr1⟩
          subst hrAEq
          have hSameB2 : same s2 eB eB' (emptyEnv (var := Core.Val)) := by
            exact same_monotone (s := s) (s' := s2) hExt12 hSameB
          rcases ihB (s := s2) (e2 := eB') (h2 := h2a) hSameB2 hRef2 hLen2 with
            ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
          rcases crR_ans_inv hcrRB with ⟨v2', hrBEq, hCr2⟩
          subst hrBEq
          have hCr1' : cr s3 v1 v1' := cr_monotone (s := s2) (s' := s3) hExt23 hCr1
          refine ⟨s3, h2b, .Ans (.VPair v1' v2'), Core.Eval.EvalPair
            (s1 := s) (h1 := h2) (e1 := eA')
            (s2 := s2) (h2 := h2a) (v1 := v1')
            (e2 := eB') (s3 := s3) (h3 := h2b) (v2 := v2')
            hCoreA hCoreB,
            extends_trans hExt12 hExt23, ?_, hRef3, hLen3⟩
          simpa [crR, cr] using And.intro hCr1' hCr2
      | _ =>
          simp [same] at hSame
  | EvalPairEx1 h1 eA hA v eB hEvalA ihA =>
      intro s eCore h2 hSame hRef hLen
      cases eCore with
      | Pair eA' eB' =>
          simp [same] at hSame
          rcases hSame with ⟨hSameA, _⟩
          rcases ihA (s := s) (e2 := eA') (h2 := h2) hSameA hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalPairEx1
            (s1 := s) (h1 := h2) (e1 := eA')
            (s2 := s2) (h2 := h2a) (v := v') (e2 := eB') hCoreA,
            hExt12, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalPairEx2 h1 eA hA v1 eB hOut v2 hEvalA hEvalB ihA ihB =>
      intro s eCore h2 hSame hRef hLen
      cases eCore with
      | Pair eA' eB' =>
          simp [same] at hSame
          rcases hSame with ⟨hSameA, hSameB⟩
          rcases ihA (s := s) (e2 := eA') (h2 := h2) hSameA hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v1', hrAEq, hCr1⟩
          subst hrAEq
          have hSameB2 : same s2 eB eB' (emptyEnv (var := Core.Val)) := by
            exact same_monotone (s := s) (s' := s2) hExt12 hSameB
          rcases ihB (s := s2) (e2 := eB') (h2 := h2a) hSameB2 hRef2 hLen2 with
            ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
          rcases crR_ex_inv hcrRB with ⟨v', hrBEq, hCr⟩
          subst hrBEq
          refine ⟨s3, h2b, .Ex v', Core.Eval.EvalPairEx2
            (s1 := s) (h1 := h2) (e1 := eA')
            (s2 := s2) (h2 := h2a) (v1 := v1')
            (e2 := eB') (s3 := s3) (h3 := h2b) (v2 := v')
            hCoreA hCoreB,
            extends_trans hExt12 hExt23, ?_, hRef3, hLen3⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalFst h1 e h2 v1 v2 hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | EFst e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          cases v' with
          | VPair x y =>
              rcases hCr with ⟨hCr1, _⟩
              refine ⟨s2, h2a, .Ans x, Core.Eval.EvalFst
                (s1 := s) (h1 := hCore) (e := e')
                (s2 := s2) (h2 := h2a) (v1 := x) (v2 := y) hCoreA,
                hExt, ?_, hRef2, hLen2⟩
              simpa [crR] using hCr1
          | VFunc l =>
              simp [cr] at hCr
          | VUnit =>
              simp [cr] at hCr
          | VInl v =>
              simp [cr] at hCr
          | VInr v =>
              simp [cr] at hCr
          | VRef l =>
              simp [cr] at hCr
          | VBase b =>
              simp [cr] at hCr
      | _ =>
          simp [same] at hSame
  | EvalFstEx h1 e h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | EFst e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalFstEx
            (s1 := s) (h1 := hCore) (e := e')
            (s2 := s2) (h2 := h2a) (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalSnd h1 e h2 v1 v2 hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | ESnd e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          cases v' with
          | VPair x y =>
              rcases hCr with ⟨_, hCr2⟩
              refine ⟨s2, h2a, .Ans y, Core.Eval.EvalSnd
                (s1 := s) (h1 := hCore) (e := e')
                (s2 := s2) (h2 := h2a) (v1 := x) (v2 := y) hCoreA,
                hExt, ?_, hRef2, hLen2⟩
              simpa [crR] using hCr2
          | VFunc l =>
              simp [cr] at hCr
          | VUnit =>
              simp [cr] at hCr
          | VInl v =>
              simp [cr] at hCr
          | VInr v =>
              simp [cr] at hCr
          | VRef l =>
              simp [cr] at hCr
          | VBase b =>
              simp [cr] at hCr
      | _ =>
          simp [same] at hSame
  | EvalSndEx h1 e h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | ESnd e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalSndEx
            (s1 := s) (h1 := hCore) (e := e')
            (s2 := s2) (h2 := h2a) (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalInl h1 e h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | EInl e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ans (.VInl v'), Core.Eval.EvalInl
            (s1 := s) (h1 := hCore) (e := e')
            (s2 := s2) (h2 := h2a) (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR, cr] using hCr
      | _ =>
          simp [same] at hSame
  | EvalInlEx h1 e h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | EInl e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalInlEx
            (s1 := s) (h1 := hCore) (e := e')
            (s2 := s2) (h2 := h2a) (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalInr h1 e h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | EInr e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ans (.VInr v'), Core.Eval.EvalInr
            (s1 := s) (h1 := hCore) (e := e')
            (s2 := s2) (h2 := h2a) (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR, cr] using hCr
      | _ =>
          simp [same] at hSame
  | EvalInrEx h1 e h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | EInr e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalInrEx
            (s1 := s) (h1 := hCore) (e := e')
            (s2 := s2) (h2 := h2a) (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalCaseL h1 e e1 e2 h2 v h3 r hEval1 hEval2 ih1 ih2 =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | ECase e' e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSameE, hSameL, _⟩
          rcases ih1 (s := s) (e2 := e') (h2 := hCore) hSameE hRef hLen with
            ⟨s2, h2a, rE, hCoreE, hExt12, hcrRE, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRE with ⟨vE, hrEq, hCrE⟩
          subst hrEq
          cases vE with
          | VInl v' =>
              have hCrV : cr s2 v v' := by simpa [cr] using hCrE
              have hSameL2 : same s2 e1 (e1' v') (extend1 (emptyEnv (var := Core.Val)) v') := by
                exact same_monotone (s := s) (s' := s2) hExt12 (hSameL v')
              have hSub : same s2 (Source.subst e1 v) (e1' v') (emptyEnv (var := Core.Val)) := by
                exact same_subst (s := s2) (e1 := e1) (e2 := e1' v')
                  (env := emptyEnv (var := Core.Val)) (v1 := v) (v2 := v') hSameL2 hCrV
              rcases ih2 (s := s2) (e2 := e1' v') (h2 := h2a) hSub hRef2 hLen2 with
                ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
              refine ⟨s3, h2b, rB, Core.Eval.EvalCaseL
                (s1 := s) (h1 := hCore) (e := e')
                (e1 := e1') (e2 := e2')
                (s2 := s2) (h2 := h2a) (v := v')
                (s3 := s3) (h3 := h2b) (r := rB)
                hCoreE hCoreB,
                extends_trans hExt12 hExt23, hcrRB, hRef3, hLen3⟩
          | VFunc l =>
              simp [cr] at hCrE
          | VUnit =>
              simp [cr] at hCrE
          | VPair x y =>
              simp [cr] at hCrE
          | VInr v' =>
              simp [cr] at hCrE
          | VRef l =>
              simp [cr] at hCrE
          | VBase b =>
              simp [cr] at hCrE
      | _ =>
          simp [same] at hSame
  | EvalCaseR h1 e e1 e2 h2 v h3 r hEval1 hEval2 ih1 ih2 =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | ECase e' e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSameE, _, hSameR⟩
          rcases ih1 (s := s) (e2 := e') (h2 := hCore) hSameE hRef hLen with
            ⟨s2, h2a, rE, hCoreE, hExt12, hcrRE, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRE with ⟨vE, hrEq, hCrE⟩
          subst hrEq
          cases vE with
          | VInr v' =>
              have hCrV : cr s2 v v' := by simpa [cr] using hCrE
              have hSameR2 : same s2 e2 (e2' v') (extend1 (emptyEnv (var := Core.Val)) v') := by
                exact same_monotone (s := s) (s' := s2) hExt12 (hSameR v')
              have hSub : same s2 (Source.subst e2 v) (e2' v') (emptyEnv (var := Core.Val)) := by
                exact same_subst (s := s2) (e1 := e2) (e2 := e2' v')
                  (env := emptyEnv (var := Core.Val)) (v1 := v) (v2 := v') hSameR2 hCrV
              rcases ih2 (s := s2) (e2 := e2' v') (h2 := h2a) hSub hRef2 hLen2 with
                ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
              refine ⟨s3, h2b, rB, Core.Eval.EvalCaseR
                (s1 := s) (h1 := hCore) (e := e')
                (e1 := e1') (e2 := e2')
                (s2 := s2) (h2 := h2a) (v := v')
                (s3 := s3) (h3 := h2b) (r := rB)
                hCoreE hCoreB,
                extends_trans hExt12 hExt23, hcrRB, hRef3, hLen3⟩
          | VFunc l =>
              simp [cr] at hCrE
          | VUnit =>
              simp [cr] at hCrE
          | VPair x y =>
              simp [cr] at hCrE
          | VInl v' =>
              simp [cr] at hCrE
          | VRef l =>
              simp [cr] at hCrE
          | VBase b =>
              simp [cr] at hCrE
      | _ =>
          simp [same] at hSame
  | EvalCaseEx h1 e e1 e2 h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | ECase e' e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSameE, _, _⟩
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSameE hRef hLen with
            ⟨s2, h2a, rE, hCoreE, hExt, hcrRE, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRE with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalCaseEx
            (s1 := s) (h1 := hCore) (e := e')
            (e1 := e1') (e2 := e2')
            (s2 := s2) (h2 := h2a) (v := v') hCoreE,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalNew h1 e h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | New e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rE, hCoreE, hExt, hcrRE, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRE with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, v' :: h2a, .Ans (.VRef h2a.length), Core.Eval.EvalNew
            (s1 := s) (h1 := hCore) (e := e')
            (s2 := s2) (h2 := h2a) (v := v') hCoreE,
            hExt, ?_, ?_, ?_⟩
          · simpa [crR, cr, hLen2]
          · exact refOk_push (s := s2) (h1 := h2) (h2 := h2a) (v1 := v) (v2 := v')
              hRef2 hCr hLen2
          · simpa [hLen2]
      | _ =>
          simp [same] at hSame
  | EvalNewEx h1 e h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | New e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalNewEx
            (s1 := s) (h1 := hCore) (e := e')
            (s2 := s2) (h2 := h2a) (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalRead h1 e h2 r v hEval hLookup ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | Read e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rE, hCoreE, hExt, hcrRE, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRE with ⟨vRef, hrEq, hCrRef⟩
          subst hrEq
          cases vRef with
          | VRef r' =>
              have hrEq : r = r' := by simpa [cr] using hCrRef
              subst r'
              rcases hRef2 r v hLookup with ⟨v2, hLookup2, hCrV⟩
              refine ⟨s2, h2a, .Ans v2, Core.Eval.EvalRead
                (s1 := s) (h1 := hCore) (e := e')
                (s2 := s2) (h2 := h2a) (r := r) (v := v2)
                hCoreE hLookup2,
                hExt, ?_, hRef2, hLen2⟩
              simpa [crR] using hCrV
          | VFunc l =>
              simp [cr] at hCrRef
          | VUnit =>
              simp [cr] at hCrRef
          | VPair x y =>
              simp [cr] at hCrRef
          | VInl v =>
              simp [cr] at hCrRef
          | VInr v =>
              simp [cr] at hCrRef
          | VBase b =>
              simp [cr] at hCrRef
      | _ =>
          simp [same] at hSame
  | EvalReadEx h1 e h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | Read e' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalReadEx
            (s1 := s) (h1 := hCore) (e := e')
            (s2 := s2) (h2 := h2a) (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalWrite h1 e1 h2 e2 r h3 v hEval1 hEval2 ih1 ih2 =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | Write e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSame1, hSame2⟩
          rcases ih1 (s := s) (e2 := e1') (h2 := hCore) hSame1 hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨vRef, hrAEq, hCrRef⟩
          subst hrAEq
          cases vRef with
          | VRef r' =>
              have hrEq : r = r' := by simpa [cr] using hCrRef
              subst r'
              have hSame2' : same s2 e2 e2' (emptyEnv (var := Core.Val)) := by
                exact same_monotone (s := s) (s' := s2) hExt12 hSame2
              rcases ih2 (s := s2) (e2 := e2') (h2 := h2a) hSame2' hRef2 hLen2 with
                ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
              rcases crR_ans_inv hcrRB with ⟨v', hrBEq, hCrV⟩
              subst hrBEq
              refine ⟨s3, Core.updateAt h2b r v', .Ans .VUnit, Core.Eval.EvalWrite
                (s1 := s) (h1 := hCore) (e1 := e1')
                (s2 := s2) (h2 := h2a) (e2 := e2')
                (r := r) (s3 := s3) (h3 := h2b) (v := v')
                hCoreA hCoreB,
                extends_trans hExt12 hExt23, ?_, ?_, ?_⟩
              · simp [crR, cr]
              · exact refOk_write (s := s3) (h1 := h3) (h2 := h2b) (v1 := v) (v2 := v') (l := r)
                  hRef3 hCrV hLen3
              · simpa [source_updateAt_length, core_updateAt_length] using hLen3
          | VFunc l =>
              simp [cr] at hCrRef
          | VUnit =>
              simp [cr] at hCrRef
          | VPair x y =>
              simp [cr] at hCrRef
          | VInl v =>
              simp [cr] at hCrRef
          | VInr v =>
              simp [cr] at hCrRef
          | VBase b =>
              simp [cr] at hCrRef
      | _ =>
          simp [same] at hSame
  | EvalWriteEx1 h1 e1 h2 e2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | Write e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSame1, _⟩
          rcases ih (s := s) (e2 := e1') (h2 := hCore) hSame1 hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalWriteEx1
            (s1 := s) (h1 := hCore) (e1 := e1')
            (s2 := s2) (h2 := h2a) (e2 := e2') (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalWriteEx2 h1 e1 h2 e2 r h3 v hEval1 hEval2 ih1 ih2 =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | Write e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSame1, hSame2⟩
          rcases ih1 (s := s) (e2 := e1') (h2 := hCore) hSame1 hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨vRef, hrAEq, hCrRef⟩
          subst hrAEq
          cases vRef with
          | VRef r' =>
              have hrEq : r = r' := by simpa [cr] using hCrRef
              subst r'
              have hSame2' : same s2 e2 e2' (emptyEnv (var := Core.Val)) := by
                exact same_monotone (s := s) (s' := s2) hExt12 hSame2
              rcases ih2 (s := s2) (e2 := e2') (h2 := h2a) hSame2' hRef2 hLen2 with
                ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
              rcases crR_ex_inv hcrRB with ⟨v', hrBEq, hCr⟩
              subst hrBEq
              refine ⟨s3, h2b, .Ex v', Core.Eval.EvalWriteEx2
                (s1 := s) (h1 := hCore) (e1 := e1')
                (s2 := s2) (h2 := h2a) (e2 := e2')
                (r := r) (s3 := s3) (h3 := h2b) (v := v')
                hCoreA hCoreB,
                extends_trans hExt12 hExt23, ?_, hRef3, hLen3⟩
              simpa [crR] using hCr
          | VFunc l =>
              simp [cr] at hCrRef
          | VUnit =>
              simp [cr] at hCrRef
          | VPair x y =>
              simp [cr] at hCrRef
          | VInl v =>
              simp [cr] at hCrRef
          | VInr v =>
              simp [cr] at hCrRef
          | VBase b =>
              simp [cr] at hCrRef
      | _ =>
          simp [same] at hSame
  | EvalThrow h1 e1 h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | EThrow e1' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e1') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalThrow
            (s1 := s) (h1 := hCore) (e1 := e1')
            (s2 := s2) (h2 := h2a) (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalThrowEx h1 e1 h2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | EThrow e1' =>
          simp [same] at hSame
          rcases ih (s := s) (e2 := e1') (h2 := hCore) hSame hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalThrowEx
            (s1 := s) (h1 := hCore) (e1 := e1')
            (s2 := s2) (h2 := h2a) (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalCatch h1 e1 h2 v e2 hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | ECatch e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSame1, _⟩
          rcases ih (s := s) (e2 := e1') (h2 := hCore) hSame1 hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ans v', Core.Eval.EvalCatch
            (s1 := s) (h1 := hCore) (e1 := e1')
            (s2 := s2) (h2 := h2a) (v := v') (e2 := e2') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalCatchEx h1 e1 h2 v e2 h3 r hEval1 hEval2 ih1 ih2 =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | ECatch e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSame1, hSame2⟩
          rcases ih1 (s := s) (e2 := e1') (h2 := hCore) hSame1 hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrAEq, hCrV⟩
          subst hrAEq
          have hSame2' : same s2 e2 (e2' v') (extend1 (emptyEnv (var := Core.Val)) v') := by
            exact same_monotone (s := s) (s' := s2) hExt12 (hSame2 v')
          have hSub : same s2 (Source.subst e2 v) (e2' v') (emptyEnv (var := Core.Val)) := by
            exact same_subst (s := s2) (e1 := e2) (e2 := e2' v')
              (env := emptyEnv (var := Core.Val)) (v1 := v) (v2 := v') hSame2' hCrV
          rcases ih2 (s := s2) (e2 := e2' v') (h2 := h2a) hSub hRef2 hLen2 with
            ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
          refine ⟨s3, h2b, rB, Core.Eval.EvalCatchEx
            (s1 := s) (h1 := hCore) (e1 := e1')
            (s2 := s2) (h2 := h2a) (v := v') (e2 := e2')
            (s3 := s3) (h3 := h2b) (r := rB)
            hCoreA hCoreB,
            extends_trans hExt12 hExt23, hcrRB, hRef3, hLen3⟩
      | _ =>
          simp [same] at hSame
  | EvalConst h b =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | Const b' =>
          simp [same] at hSame
          refine ⟨s, hCore, .Ans (.VBase b'), Core.Eval.EvalConst (s := s) (h := hCore) (b := b'),
            extends_refl s, ?_, hRef, hLen⟩
          simpa [crR, cr, hSame]
      | _ =>
          simp [same] at hSame
  | EvalEqT e1 e2 h1 h2 b h3 hEval1 hEval2 ih1 ih2 =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | Eq e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSame1, hSame2⟩
          rcases ih1 (s := s) (e2 := e1') (h2 := hCore) hSame1 hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v1', hrAEq, hCr1⟩
          subst hrAEq
          cases v1' with
          | VBase b1 =>
              have hb1 : b = b1 := by simpa [cr] using hCr1
              subst b1
              have hSame2' : same s2 e2 e2' (emptyEnv (var := Core.Val)) := by
                exact same_monotone (s := s) (s' := s2) hExt12 hSame2
              rcases ih2 (s := s2) (e2 := e2') (h2 := h2a) hSame2' hRef2 hLen2 with
                ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
              rcases crR_ans_inv hcrRB with ⟨v2', hrBEq, hCr2⟩
              subst hrBEq
              cases v2' with
              | VBase b2 =>
                  have hb2 : b = b2 := by simpa [cr] using hCr2
                  subst b2
                  refine ⟨s3, h2b, .Ans (.VInr .VUnit), Core.Eval.EvalEqT
                    (s1 := s) (h1 := hCore) (e1 := e1')
                    (s2 := s2) (h2 := h2a) (e2 := e2')
                    (b := b) (s3 := s3) (h3 := h2b)
                    hCoreA hCoreB,
                    extends_trans hExt12 hExt23, ?_, hRef3, hLen3⟩
                  simp [crR, cr]
              | VFunc l =>
                  simp [cr] at hCr2
              | VUnit =>
                  simp [cr] at hCr2
              | VPair x y =>
                  simp [cr] at hCr2
              | VInl v =>
                  simp [cr] at hCr2
              | VInr v =>
                  simp [cr] at hCr2
              | VRef l =>
                  simp [cr] at hCr2
          | VFunc l =>
              simp [cr] at hCr1
          | VUnit =>
              simp [cr] at hCr1
          | VPair x y =>
              simp [cr] at hCr1
          | VInl v =>
              simp [cr] at hCr1
          | VInr v =>
              simp [cr] at hCr1
          | VRef l =>
              simp [cr] at hCr1
      | _ =>
          simp [same] at hSame
  | EvalEqF e1 e2 h1 h2 b1 h3 b2 hEval1 hEval2 hNe ih1 ih2 =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | Eq e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSame1, hSame2⟩
          rcases ih1 (s := s) (e2 := e1') (h2 := hCore) hSame1 hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v1', hrAEq, hCr1⟩
          subst hrAEq
          cases v1' with
          | VBase b1' =>
              have hb1' : b1 = b1' := by simpa [cr] using hCr1
              subst b1'
              have hSame2' : same s2 e2 e2' (emptyEnv (var := Core.Val)) := by
                exact same_monotone (s := s) (s' := s2) hExt12 hSame2
              rcases ih2 (s := s2) (e2 := e2') (h2 := h2a) hSame2' hRef2 hLen2 with
                ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
              rcases crR_ans_inv hcrRB with ⟨v2', hrBEq, hCr2⟩
              subst hrBEq
              cases v2' with
              | VBase b2' =>
                  have hb2' : b2 = b2' := by simpa [cr] using hCr2
                  subst b2'
                  refine ⟨s3, h2b, .Ans (.VInl .VUnit), Core.Eval.EvalEqF
                    (s1 := s) (h1 := hCore) (e1 := e1')
                    (s2 := s2) (h2 := h2a) (e2 := e2')
                    (b1 := b1) (s3 := s3) (h3 := h2b) (b2 := b2)
                    hCoreA hCoreB hNe,
                    extends_trans hExt12 hExt23, ?_, hRef3, hLen3⟩
                  simp [crR, cr]
              | VFunc l =>
                  simp [cr] at hCr2
              | VUnit =>
                  simp [cr] at hCr2
              | VPair x y =>
                  simp [cr] at hCr2
              | VInl v =>
                  simp [cr] at hCr2
              | VInr v =>
                  simp [cr] at hCr2
              | VRef l =>
                  simp [cr] at hCr2
          | VFunc l =>
              simp [cr] at hCr1
          | VUnit =>
              simp [cr] at hCr1
          | VPair x y =>
              simp [cr] at hCr1
          | VInl v =>
              simp [cr] at hCr1
          | VInr v =>
              simp [cr] at hCr1
          | VRef l =>
              simp [cr] at hCr1
      | _ =>
          simp [same] at hSame
  | EvalEqEx1 h1 e1 h2 e2 v hEval ih =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | Eq e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSame1, _⟩
          rcases ih (s := s) (e2 := e1') (h2 := hCore) hSame1 hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt, hcrRA, hRef2, hLen2⟩
          rcases crR_ex_inv hcrRA with ⟨v', hrEq, hCr⟩
          subst hrEq
          refine ⟨s2, h2a, .Ex v', Core.Eval.EvalEqEx1
            (s1 := s) (h1 := hCore) (e1 := e1')
            (s2 := s2) (h2 := h2a) (e2 := e2') (v := v') hCoreA,
            hExt, ?_, hRef2, hLen2⟩
          simpa [crR] using hCr
      | _ =>
          simp [same] at hSame
  | EvalEqEx2 h1 e1 h2 e2 b h3 v hEval1 hEval2 ih1 ih2 =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | Eq e1' e2' =>
          simp [same] at hSame
          rcases hSame with ⟨hSame1, hSame2⟩
          rcases ih1 (s := s) (e2 := e1') (h2 := hCore) hSame1 hRef hLen with
            ⟨s2, h2a, rA, hCoreA, hExt12, hcrRA, hRef2, hLen2⟩
          rcases crR_ans_inv hcrRA with ⟨v1', hrAEq, hCr1⟩
          subst hrAEq
          cases v1' with
          | VBase b' =>
              have hb' : b = b' := by simpa [cr] using hCr1
              subst b'
              have hSame2' : same s2 e2 e2' (emptyEnv (var := Core.Val)) := by
                exact same_monotone (s := s) (s' := s2) hExt12 hSame2
              rcases ih2 (s := s2) (e2 := e2') (h2 := h2a) hSame2' hRef2 hLen2 with
                ⟨s3, h2b, rB, hCoreB, hExt23, hcrRB, hRef3, hLen3⟩
              rcases crR_ex_inv hcrRB with ⟨v', hrBEq, hCr⟩
              subst hrBEq
              refine ⟨s3, h2b, .Ex v', Core.Eval.EvalEqEx2
                (s1 := s) (h1 := hCore) (e1 := e1')
                (s2 := s2) (h2 := h2a) (e2 := e2')
                (b := b) (s3 := s3) (h3 := h2b) (v := v')
                hCoreA hCoreB,
                extends_trans hExt12 hExt23, ?_, hRef3, hLen3⟩
              simpa [crR] using hCr
          | VFunc l =>
              simp [cr] at hCr1
          | VUnit =>
              simp [cr] at hCr1
          | VPair x y =>
              simp [cr] at hCr1
          | VInl v =>
              simp [cr] at hCr1
          | VInr v =>
              simp [cr] at hCr1
          | VRef l =>
              simp [cr] at hCr1
      | _ =>
          simp [same] at hSame
  | EvalValue h v =>
      intro s eCore hCore hSame hRef hLen
      cases eCore with
      | Var v' =>
          simp [same] at hSame
          refine ⟨s, hCore, .Ans v', Core.Eval.EvalVar (s := s) (h := hCore) (v := v'),
            extends_refl s, ?_, hRef, hLen⟩
          simpa [crR] using hSame
      | _ =>
          simp [same] at hSame

inductive Comp : Source.Val → Core.Val → Prop where
  | CompFunc : ∀ l v,
      Comp (.VFunc l) v
  | CompUnit :
      Comp .VUnit .VUnit
  | CompPair : ∀ x1 y1 x2 y2,
      Comp x1 x2 →
      Comp y1 y2 →
      Comp (.VPair x1 y1) (.VPair x2 y2)
  | CompInl : ∀ v1 v2,
      Comp v1 v2 →
      Comp (.VInl v1) (.VInl v2)
  | CompInr : ∀ v1 v2,
      Comp v1 v2 →
      Comp (.VInr v1) (.VInr v2)
  | CompRef : ∀ l v,
      Comp (.VRef l) v
  | CompBase : ∀ b,
      Comp (.VBase b) (.VBase b)

inductive CompR : Source.Result → Core.Result → Prop where
  | CompAns : ∀ v1 v2,
      Comp v1 v2 →
      CompR (.Ans v1) (.Ans v2)
  | CompEx : ∀ v1 v2,
      Comp v1 v2 →
      CompR (.Ex v1) (.Ex v2)

theorem cr_to_comp {s : Core.Closures} :
    ∀ {v1 : Source.Val} {v2 : Core.Val},
      cr s v1 v2 → Comp v1 v2
  | .VFunc f, v2, h => by
      cases v2 with
      | VFunc l =>
          exact Comp.CompFunc f (.VFunc l)
      | VUnit =>
          simpa [cr] using h
      | VPair x y =>
          simpa [cr] using h
      | VInl v =>
          simpa [cr] using h
      | VInr v =>
          simpa [cr] using h
      | VRef l =>
          simpa [cr] using h
      | VBase b =>
          simpa [cr] using h
  | .VUnit, v2, h => by
      cases v2 with
      | VUnit =>
          exact Comp.CompUnit
      | VFunc l =>
          simpa [cr] using h
      | VPair x y =>
          simpa [cr] using h
      | VInl v =>
          simpa [cr] using h
      | VInr v =>
          simpa [cr] using h
      | VRef l =>
          simpa [cr] using h
      | VBase b =>
          simpa [cr] using h
  | .VPair x y, v2, h => by
      cases v2 with
      | VPair x' y' =>
          rcases h with ⟨hx, hy⟩
          exact Comp.CompPair x y x' y' (cr_to_comp hx) (cr_to_comp hy)
      | VFunc l =>
          simpa [cr] using h
      | VUnit =>
          simpa [cr] using h
      | VInl v =>
          simpa [cr] using h
      | VInr v =>
          simpa [cr] using h
      | VRef l =>
          simpa [cr] using h
      | VBase b =>
          simpa [cr] using h
  | .VInl v, v2, h => by
      cases v2 with
      | VInl v' =>
          exact Comp.CompInl v v' (cr_to_comp h)
      | VFunc l =>
          simpa [cr] using h
      | VUnit =>
          simpa [cr] using h
      | VPair x y =>
          simpa [cr] using h
      | VInr v' =>
          simpa [cr] using h
      | VRef l =>
          simpa [cr] using h
      | VBase b =>
          simpa [cr] using h
  | .VInr v, v2, h => by
      cases v2 with
      | VInr v' =>
          exact Comp.CompInr v v' (cr_to_comp h)
      | VFunc l =>
          simpa [cr] using h
      | VUnit =>
          simpa [cr] using h
      | VPair x y =>
          simpa [cr] using h
      | VInl v' =>
          simpa [cr] using h
      | VRef l =>
          simpa [cr] using h
      | VBase b =>
          simpa [cr] using h
  | .VRef l, v2, h => by
      cases v2 with
      | VRef l' =>
          exact Comp.CompRef l (.VRef l')
      | VFunc l' =>
          simpa [cr] using h
      | VUnit =>
          simpa [cr] using h
      | VPair x y =>
          simpa [cr] using h
      | VInl v =>
          simpa [cr] using h
      | VInr v =>
          simpa [cr] using h
      | VBase b =>
          simpa [cr] using h
  | .VBase b, v2, h => by
      cases v2 with
      | VBase b' =>
          cases h
          exact Comp.CompBase b
      | VFunc l =>
          simpa [cr] using h
      | VUnit =>
          simpa [cr] using h
      | VPair x y =>
          simpa [cr] using h
      | VInl v =>
          simpa [cr] using h
      | VInr v =>
          simpa [cr] using h
      | VRef l =>
          simpa [cr] using h

theorem crR_to_compR {s : Core.Closures} :
    ∀ {r1 : Source.Result} {r2 : Core.Result},
      crR s r1 r2 → CompR r1 r2
  | .Ans v1, .Ans v2, h =>
      CompR.CompAns v1 v2 (cr_to_comp h)
  | .Ans _, .Ex _, h =>
      False.elim (by simpa [crR] using h)
  | .Ex _, .Ans _, h =>
      False.elim (by simpa [crR] using h)
  | .Ex v1, .Ex v2, h =>
      CompR.CompEx v1 v2 (cr_to_comp h)

theorem Phoasify_correct_cr :
  ∀ (e : Source.ExpClosed) (hOut : Source.Heap) (r : Source.Result),
    Source.Eval [] e hOut r →
    Source.isSource e →
    ∃ (s : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (Phoasify e Core.Val) s hCore rCore ∧
      crR s r rCore := by
  intro e hOut r hEval hSrc
  have hSame :
      same ([] : Core.Closures) e (Phoasify e Core.Val) (emptyEnv (var := Core.Val)) := by
    simpa [Phoasify] using
      (phoasify_same (e := e) (env := emptyEnv (var := Core.Val)) hSrc)
  have hRef0 : ∀ rf, refOk ([] : Core.Closures) ([] : Source.Heap) ([] : Core.Heap) rf := by
    intro rf
    exact refOk_nil rf
  rcases phoasify_follow (h1 := []) (e1 := e) (h1' := hOut) (r := r) hEval
    (s := []) (e2 := Phoasify e Core.Val) (h2 := [])
    hSame hRef0 rfl with
    ⟨s, hCore, rCore, hCoreEval, _hExt, hcrR, _hRef, _hLen⟩
  exact ⟨s, hCore, rCore, hCoreEval, hcrR⟩

theorem Phoasify_correct :
  ∀ (e : Source.ExpClosed) (hOut : Source.Heap) (r : Source.Result),
    Source.Eval [] e hOut r →
    Source.isSource e →
    ∃ (s : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (Phoasify e Core.Val) s hCore rCore ∧
      CompR r rCore := by
  intro e hOut r hEval hSrc
  rcases Phoasify_correct_cr e hOut r hEval hSrc with ⟨s, hCore, rCore, hCoreEval, hcrR⟩
  exact ⟨s, hCore, rCore, hCoreEval, crR_to_compR hcrR⟩

end LeanCompiler.Untyped.PHOASify
