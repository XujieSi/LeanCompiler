import LeanCompiler.Untyped.CC

namespace LeanCompiler.Untyped.CC.Full

open LeanCompiler.Untyped.CPS
open LeanCompiler.Untyped.Closed

section Helpers

variable {var1 var2 : Type}

abbrev CtxExtends (Γ Δ : List (var1 × var2)) : Prop :=
  ∀ p, p ∈ Γ → p ∈ Δ

theorem ctxExtends_refl (Γ : List (var1 × var2)) : CtxExtends Γ Γ := by
  intro p hMem
  exact hMem

theorem ctxExtends_cons {Γ Δ : List (var1 × var2)} {x1 : var1} {x2 : var2} :
    CtxExtends Γ Δ →
    CtxExtends Γ ((x1, x2) :: Δ) := by
  intro hExt p hMem
  exact List.mem_cons_of_mem _ (hExt p hMem)

theorem ctxExtends_tail {Γ Δ : List (var1 × var2)} {x1 : var1} {x2 : var2} :
    CtxExtends ((x1, x2) :: Γ) Δ →
    CtxExtends Γ Δ := by
  intro hExt p hMem
  exact hExt p (List.mem_cons_of_mem _ hMem)

theorem ctxExtends_trans {Γ Δ Ξ : List (var1 × var2)} :
    CtxExtends Γ Δ →
    CtxExtends Δ Ξ →
    CtxExtends Γ Ξ := by
  intro hLeft hRight p hMem
  exact hRight p (hLeft p hMem)

/--
List-based analogue of the dependent `CCWf.v` environment relation:
`EnvRel ue Γ e1 e2` means `e1`/`e2` enumerate exactly the variables selected by
usage mask `ue`, and every paired position is related by `Γ`.
-/
inductive EnvRel : Fvs → List (var1 × var2) → List var1 → List var2 → Prop where
  | nil :
      EnvRel [] Γ [] []
  | consFalse :
      EnvRel ue Γ e1 e2 →
      EnvRel (false :: ue) Γ e1 e2
  | consTrue :
      (x1, x2) ∈ Γ →
      EnvRel ue Γ e1 e2 →
      EnvRel (true :: ue) Γ (x1 :: e1) (x2 :: e2)

theorem envRel_weaken
    {ue : Fvs} {Γ Δ : List (var1 × var2)} {e1 : List var1} {e2 : List var2} :
    CtxExtends Γ Δ →
    EnvRel ue Γ e1 e2 →
    EnvRel ue Δ e1 e2 := by
  intro hExt hRel
  induction hRel generalizing Δ with
  | nil =>
      exact EnvRel.nil
  | consFalse hRel ih =>
      exact EnvRel.consFalse (ih hExt)
  | consTrue hMem hRel ih =>
      exact EnvRel.consTrue (hExt _ hMem) (ih hExt)

theorem envRel_nil_inv
    {Γ : List (var1 × var2)} {e1 : List var1} {e2 : List var2} :
    EnvRel ([] : Fvs) Γ e1 e2 →
    e1 = [] ∧ e2 = [] := by
  intro hRel
  cases hRel
  exact ⟨rfl, rfl⟩

@[simp] theorem oneFvs_length (x : Nat) :
    ∀ G, (oneFvs x G).length = G := by
  intro G
  induction G with
  | zero =>
      rfl
  | succ G ih =>
      simp [oneFvs, ih]

@[simp] theorem noneFvs_length :
    ∀ G, (noneFvs G).length = G := by
  intro G
  induction G with
  | zero =>
      rfl
  | succ G ih =>
      simp [noneFvs, ih]

theorem mergeFvs_length_of_eq :
    ∀ {ue1 ue2 : Fvs},
      ue1.length = ue2.length →
      (mergeFvs ue1 ue2).length = ue1.length := by
  intro ue1 ue2 hLen
  induction ue1 generalizing ue2 with
  | nil =>
      cases ue2 with
      | nil =>
          rfl
      | cons _ _ =>
          cases hLen
  | cons b1 ue1 ih =>
      cases ue2 with
      | nil =>
          cases hLen
      | cons b2 ue2 =>
          simp at hLen
          simp [mergeFvs, ih hLen]

theorem fvs_eq_nil_of_length_zero :
    ∀ {ue : Fvs}, ue.length = 0 → ue = [] := by
  intro ue hLen
  cases ue with
  | nil =>
      rfl
  | cons b ue =>
      simp at hLen

mutual
  theorem usedP_length :
      ∀ (G : Nat) (p : CPS.Primop Nat),
        (usedP G p).length = G := by
    intro G p
    cases p with
    | Abs e =>
        have hLen : (usedE (G + 2) (e (G + 1) G)).length = G + 2 :=
          usedE_length (G + 2) (e (G + 1) G)
        simp [usedP, hLen] at *
    | Unit =>
        simp [usedP]
    | Pair x1 x2 =>
        simp [usedP, mergeFvs_length_of_eq, oneFvs_length]
    | EFst x =>
        simp [usedP, oneFvs_length]
    | ESnd x =>
        simp [usedP, oneFvs_length]
    | EInl x =>
        simp [usedP, oneFvs_length]
    | EInr x =>
        simp [usedP, oneFvs_length]
    | New x =>
        simp [usedP, oneFvs_length]
    | Read x =>
        simp [usedP, oneFvs_length]
    | Write x1 x2 =>
        simp [usedP, mergeFvs_length_of_eq, oneFvs_length]
    | Const b =>
        simp [usedP]
    | Eq x1 x2 =>
        simp [usedP, mergeFvs_length_of_eq, oneFvs_length]

  theorem usedE_length :
      ∀ (G : Nat) (e : CPS.Exp Nat),
        (usedE G e).length = G := by
    intro G e
    cases e with
    | EHalt x =>
        simp [usedE, oneFvs_length]
    | EUncaught x =>
        simp [usedE, oneFvs_length]
    | Call f x =>
        simp [usedE, mergeFvs_length_of_eq, oneFvs_length]
    | Bind p e =>
        have hP : (usedP G p).length = G := usedP_length G p
        have hE : (usedE (G + 1) (e G)).length = G + 1 := usedE_length (G + 1) (e G)
        have hDrop : ((usedE (G + 1) (e G)).drop 1).length = G := by
          simp [hE] at *
        have hMerge :
            (mergeFvs (usedP G p) ((usedE (G + 1) (e G)).drop 1)).length =
              (usedP G p).length :=
          mergeFvs_length_of_eq (ue1 := usedP G p) (ue2 := (usedE (G + 1) (e G)).drop 1)
            (hP.trans hDrop.symm)
        simpa [usedE, hP] using hMerge
    | ECase x e1 e2 =>
        have h1 : ((usedE (G + 1) (e1 G)).drop 1).length = G := by
          have hLen : (usedE (G + 1) (e1 G)).length = G + 1 := usedE_length (G + 1) (e1 G)
          simp [hLen] at *
        have h2 : ((usedE (G + 1) (e2 G)).drop 1).length = G := by
          have hLen : (usedE (G + 1) (e2 G)).length = G + 1 := usedE_length (G + 1) (e2 G)
          simp [hLen] at *
        have hInner :
            (mergeFvs ((usedE (G + 1) (e1 G)).drop 1) ((usedE (G + 1) (e2 G)).drop 1)).length =
              ((usedE (G + 1) (e1 G)).drop 1).length :=
          mergeFvs_length_of_eq
            (ue1 := (usedE (G + 1) (e1 G)).drop 1)
            (ue2 := (usedE (G + 1) (e2 G)).drop 1)
            (h1.trans h2.symm)
        have hOuter :
            (mergeFvs (oneFvs x G)
              (mergeFvs ((usedE (G + 1) (e1 G)).drop 1) ((usedE (G + 1) (e2 G)).drop 1))).length =
                (oneFvs x G).length :=
          mergeFvs_length_of_eq
            (ue1 := oneFvs x G)
            (ue2 := mergeFvs ((usedE (G + 1) (e1 G)).drop 1) ((usedE (G + 1) (e2 G)).drop 1))
            (by
              calc
                (oneFvs x G).length = G := oneFvs_length x G
                _ = ((usedE (G + 1) (e1 G)).drop 1).length := h1.symm
                _ =
                    (mergeFvs ((usedE (G + 1) (e1 G)).drop 1)
                      ((usedE (G + 1) (e2 G)).drop 1)).length := hInner.symm)
        simpa [usedE, oneFvs_length] using hOuter
end

theorem envRel_unmerge1 :
    ∀ {ue1 ue2 : Fvs} {Γ : List (var1 × var2)} {e1 : List var1} {e2 : List var2},
      ue1.length = ue2.length →
      EnvRel (mergeFvs ue1 ue2) Γ e1 e2 →
      EnvRel ue1 Γ (unmerge1 ue1 ue2 e1) (unmerge1 ue1 ue2 e2) := by
  intro ue1
  induction ue1 with
  | nil =>
      intro ue2 Γ e1 e2 hLen hRel
      have hNil : ue2 = [] := by
        cases ue2 with
        | nil => rfl
        | cons _ _ => cases hLen
      subst hNil
      exact EnvRel.nil
  | cons b1 ue1 ih =>
      intro ue2 Γ e1 e2 hLen hRel
      cases ue2 with
      | nil =>
          cases hLen
      | cons b2 ue2 =>
          simp at hLen
          cases b1 <;> cases b2
          · cases hRel with
            | consFalse hTail =>
                simpa [unmerge1] using EnvRel.consFalse (ih hLen hTail)
          · cases hRel with
            | consTrue hMem hTail =>
                simpa [unmerge1] using EnvRel.consFalse (ih hLen hTail)
          · cases hRel with
            | consTrue hMem hTail =>
                simpa [unmerge1] using EnvRel.consTrue hMem (ih hLen hTail)
          · cases hRel with
            | consTrue hMem hTail =>
                simpa [unmerge1] using EnvRel.consTrue hMem (ih hLen hTail)

theorem envRel_unmerge2 :
    ∀ {ue1 ue2 : Fvs} {Γ : List (var1 × var2)} {e1 : List var1} {e2 : List var2},
      ue1.length = ue2.length →
      EnvRel (mergeFvs ue1 ue2) Γ e1 e2 →
      EnvRel ue2 Γ (unmerge2 ue1 ue2 e1) (unmerge2 ue1 ue2 e2) := by
  intro ue1
  induction ue1 with
  | nil =>
      intro ue2 Γ e1 e2 hLen hRel
      have hNil : ue2 = [] := by
        cases ue2 with
        | nil => rfl
        | cons _ _ => cases hLen
      subst hNil
      exact EnvRel.nil
  | cons b1 ue1 ih =>
      intro ue2 Γ e1 e2 hLen hRel
      cases ue2 with
      | nil =>
          cases hLen
      | cons b2 ue2 =>
          simp at hLen
          cases b1 <;> cases b2
          · cases hRel with
            | consFalse hTail =>
                simpa [unmerge2] using EnvRel.consFalse (ih hLen hTail)
          · cases hRel with
            | consTrue hMem hTail =>
                simpa [unmerge2] using EnvRel.consTrue hMem (ih hLen hTail)
          · cases hRel with
            | consTrue hMem hTail =>
                simpa [unmerge2] using EnvRel.consFalse (ih hLen hTail)
          · cases hRel with
            | consTrue hMem hTail =>
                simpa [unmerge2] using EnvRel.consTrue hMem (ih hLen hTail)

theorem envRel_pushHead
    {ue : Fvs} {Γ : List (var1 × var2)}
    {x1 : var1} {x2 : var2} {e1 : List var1} {e2 : List var2} :
    EnvRel (ue.drop 1) Γ e1 e2 →
    EnvRel ue ((x1, x2) :: Γ) (pushEnv x1 (headFlag ue) e1) (pushEnv x2 (headFlag ue) e2) := by
  intro hRel
  cases ue with
  | nil =>
      simpa [headFlag, pushEnv] using envRel_weaken (Γ := Γ) (Δ := (x1, x2) :: Γ) (ctxExtends_cons (ctxExtends_refl Γ)) hRel
  | cons b ue =>
      cases b with
      | false =>
          simpa [headFlag, pushEnv] using
            EnvRel.consFalse
              (envRel_weaken (Γ := Γ) (Δ := (x1, x2) :: Γ) (ctxExtends_cons (ctxExtends_refl Γ)) hRel)
      | true =>
          simpa [headFlag, pushEnv] using
            EnvRel.consTrue (Γ := (x1, x2) :: Γ) (by simp)
              (envRel_weaken (Γ := Γ) (Δ := (x1, x2) :: Γ) (ctxExtends_cons (ctxExtends_refl Γ)) hRel)

theorem envRel_pushMember
    {ue : Fvs} {Γ : List (var1 × var2)}
    {x1 : var1} {x2 : var2} {e1 : List var1} {e2 : List var2} :
    (x1, x2) ∈ Γ →
    EnvRel (ue.drop 1) Γ e1 e2 →
    EnvRel ue Γ (pushEnv x1 (headFlag ue) e1) (pushEnv x2 (headFlag ue) e2) := by
  intro hMem hRel
  cases ue with
  | nil =>
      simpa [headFlag, pushEnv] using hRel
  | cons b ue =>
      cases b with
      | false =>
          simpa [headFlag, pushEnv] using EnvRel.consFalse hRel
      | true =>
          simpa [headFlag, pushEnv] using EnvRel.consTrue hMem hRel

theorem oneE?_envRel :
    ∀ {ue : Fvs} {Γ : List (var1 × var2)} {e1 : List var1} {e2 : List var2},
      EnvRel ue Γ e1 e2 →
      ∀ x,
      match oneE? x ue e1, oneE? x ue e2 with
      | some v1, some v2 => (v1, v2) ∈ Γ
      | none, none => True
      | _, _ => False
  | [], Γ, [], [], .nil, x => by
      simp [oneE?]
  | false :: ue, Γ, e1, e2, .consFalse hRel, x => by
      by_cases hEq : x = ue.length
      · simp [oneE?, hEq]
      · simpa [oneE?, hEq] using oneE?_envRel hRel x
  | true :: ue, Γ, x1 :: e1, x2 :: e2, .consTrue hMem hRel, x => by
      by_cases hEq : x = ue.length
      · simpa [oneE?, hEq] using hMem
      · simpa [oneE?, hEq] using oneE?_envRel hRel x

def ValKRel
    (Γ : List (var1 × var2))
    (k1 : var1 → Closed.Exp var1)
    (k2 : var2 → Closed.Exp var2) : Prop :=
  ∀ {Δ : List (var1 × var2)} {v1 : var1} {v2 : var2},
    CtxExtends Γ Δ →
    (v1, v2) ∈ Δ →
      Closed.ExpEquiv Δ (k1 v1) (k2 v2)

def ExpKRel
    (ue : Fvs)
    (Γ : List (var1 × var2))
    (k1 : List var1 → Closed.Exp var1)
    (k2 : List var2 → Closed.Exp var2) : Prop :=
  ∀ {Δ : List (var1 × var2)} {e1 : List var1} {e2 : List var2},
    CtxExtends Γ Δ →
    EnvRel ue Δ e1 e2 →
      Closed.ExpEquiv Δ (k1 e1) (k2 e2)

def PrimopExpKRel
    (ue : Fvs)
    (Γ : List (var1 × var2))
    (k1 : List var1 → (var1 → Closed.Exp var1) → Closed.Exp var1)
    (k2 : List var2 → (var2 → Closed.Exp var2) → Closed.Exp var2) : Prop :=
  ∀ {Δ : List (var1 × var2)} {e1 : List var1} {e2 : List var2},
    CtxExtends Γ Δ →
    EnvRel ue Δ e1 e2 →
    ∀ {vk1 : var1 → Closed.Exp var1} {vk2 : var2 → Closed.Exp var2},
      ValKRel Δ vk1 vk2 →
        Closed.ExpEquiv Δ (k1 e1 vk1) (k2 e2 vk2)

def ProgKRel
    (ue : Fvs)
    (Γ : List (var1 × var2))
    (k1 : (List var1 → Closed.Exp var1) → Closed.Prog var1)
    (k2 : (List var2 → Closed.Exp var2) → Closed.Prog var2) : Prop :=
  ∀ {Δ : List (var1 × var2)}
    {k1' : List var1 → Closed.Exp var1}
    {k2' : List var2 → Closed.Exp var2},
    CtxExtends Γ Δ →
    ExpKRel ue Δ k1' k2' →
      Closed.ProgEquiv Δ (k1 k1') (k2 k2')

def PrimopKRel
    (ue : Fvs)
    (Γ : List (var1 × var2))
    (k1 :
      (List var1 → (var1 → Closed.Exp var1) → Closed.Exp var1) → Closed.Prog var1)
    (k2 :
      (List var2 → (var2 → Closed.Exp var2) → Closed.Exp var2) → Closed.Prog var2) : Prop :=
  ∀ {Δ : List (var1 × var2)}
    {k1' : List var1 → (var1 → Closed.Exp var1) → Closed.Exp var1}
    {k2' : List var2 → (var2 → Closed.Exp var2) → Closed.Exp var2},
    CtxExtends Γ Δ →
    PrimopExpKRel ue Δ k1' k2' →
      Closed.ProgEquiv Δ (k1 k1') (k2 k2')

def CcExpRel
    (ue : Fvs)
    (Γ : List (var1 × var2))
    (k1 :
      ((List var1 → Closed.Exp var1) → Closed.Prog var1) → Closed.Prog var1)
    (k2 :
      ((List var2 → Closed.Exp var2) → Closed.Prog var2) → Closed.Prog var2) : Prop :=
  ∀ {Δ : List (var1 × var2)}
    {k1' : (List var1 → Closed.Exp var1) → Closed.Prog var1}
    {k2' : (List var2 → Closed.Exp var2) → Closed.Prog var2},
    CtxExtends Γ Δ →
    ProgKRel ue Δ k1' k2' →
      Closed.ProgEquiv Δ (k1 k1') (k2 k2')

def CcPrimopRel
    (ue : Fvs)
    (Γ : List (var1 × var2))
    (k1 :
      (((List var1 → (var1 → Closed.Exp var1) → Closed.Exp var1) → Closed.Prog var1) →
        Closed.Prog var1))
    (k2 :
      (((List var2 → (var2 → Closed.Exp var2) → Closed.Exp var2) → Closed.Prog var2) →
        Closed.Prog var2)) : Prop :=
  ∀ {Δ : List (var1 × var2)}
    {k1' : ((List var1 → (var1 → Closed.Exp var1) → Closed.Exp var1) → Closed.Prog var1)}
    {k2' : ((List var2 → (var2 → Closed.Exp var2) → Closed.Exp var2) → Closed.Prog var2)},
    CtxExtends Γ Δ →
    PrimopKRel ue Δ k1' k2' →
      Closed.ProgEquiv Δ (k1 k1') (k2 k2')

theorem expKRel_tail_false
    {ue : Fvs} {Γ : List (var1 × var2)}
    {k1 : List var1 → Closed.Exp var1}
    {k2 : List var2 → Closed.Exp var2} :
    ExpKRel (false :: ue) Γ k1 k2 →
    ExpKRel ue Γ k1 k2 := by
  intro hK Δ e1 e2 hExt hRel
  exact hK hExt (EnvRel.consFalse hRel)

theorem bodyProgKRel_nil (Γ : List (var1 × var2)) :
    ProgKRel ([] : Fvs) Γ
      (fun k1 => Closed.Prog.EBody (k1 []))
      (fun k2 => Closed.Prog.EBody (k2 [])) := by
  intro Δ k1 k2 hExt hK
  exact Closed.ProgEquiv.EqBody
    (G := Δ)
    (e1 := k1 [])
    (e2 := k2 [])
    (hK (ctxExtends_refl Δ) EnvRel.nil)

theorem withOneE_wf
    {x : Nat} {ue : Fvs} {Γ : List (var1 × var2)}
    {e1 : List var1} {e2 : List var2}
    {k1 : var1 → Closed.Exp var1}
    {k2 : var2 → Closed.Exp var2} :
    EnvRel ue Γ e1 e2 →
    ValKRel Γ k1 k2 →
      Closed.ExpEquiv Γ (withOneE x ue e1 k1) (withOneE x ue e2 k2) := by
  intro hRel hK
  have hLookup := oneE?_envRel (ue := ue) (Γ := Γ) (e1 := e1) (e2 := e2) hRel x
  cases h1 : oneE? x ue e1 <;> cases h2 : oneE? x ue e2 <;> simp [withOneE, h1, h2] at hLookup ⊢
  · exact Closed.ExpEquiv.EqBind
      (G := Γ)
      (p1 := Closed.Primop.Unit)
      (p2 := Closed.Primop.Unit)
      (e1 := k1)
      (e2 := k2)
      (Closed.PrimopEquiv.EqUnit Γ)
      (fun x1 x2 => hK (ctxExtends_cons (ctxExtends_refl Γ)) (by simp))
  · exact hK (ctxExtends_refl Γ) hLookup

theorem withTwoE_wf
    {x1 x2 : Nat} {ue1 ue2 : Fvs} {Γ : List (var1 × var2)}
    {e1 : List var1} {e2 : List var2}
    {k1 : var1 → var1 → Closed.Exp var1}
    {k2 : var2 → var2 → Closed.Exp var2} :
    ue1.length = ue2.length →
    EnvRel (mergeFvs ue1 ue2) Γ e1 e2 →
    (∀ {Δ : List (var1 × var2)}
      {v11 : var1} {v12 : var2} {v21 : var1} {v22 : var2},
      CtxExtends Γ Δ →
      (v11, v12) ∈ Δ →
      (v21, v22) ∈ Δ →
        Closed.ExpEquiv Δ (k1 v11 v21) (k2 v12 v22)) →
      Closed.ExpEquiv Γ (withTwoE x1 ue1 x2 ue2 e1 k1) (withTwoE x1 ue1 x2 ue2 e2 k2) := by
  intro hLen hRel hK
  have hRel1 :
      EnvRel ue1 Γ (unmerge1 ue1 ue2 e1) (unmerge1 ue1 ue2 e2) :=
    envRel_unmerge1 hLen hRel
  have hRel2 :
      EnvRel ue2 Γ (unmerge2 ue1 ue2 e1) (unmerge2 ue1 ue2 e2) :=
    envRel_unmerge2 hLen hRel
  refine withOneE_wf
    (x := x1)
    (ue := ue1)
    (Γ := Γ)
    (e1 := unmerge1 ue1 ue2 e1)
    (e2 := unmerge1 ue1 ue2 e2)
    hRel1
    ?_
  intro Δ v11 v12 hExt hMem1
  refine withOneE_wf
    (x := x2)
    (ue := ue2)
    (Γ := Δ)
    (e1 := unmerge2 ue1 ue2 e1)
    (e2 := unmerge2 ue1 ue2 e2)
    (envRel_weaken hExt hRel2)
    ?_
  intro Δ' v21 v22 hExt' hMem2
  exact hK (ctxExtends_trans hExt hExt') (hExt' _ hMem1) hMem2

theorem makeEnv_wf :
    ∀ {ue : Fvs} {Γ : List (var1 × var2)} {e1 : List var1} {e2 : List var2}
      {k1 : var1 → Closed.Exp var1} {k2 : var2 → Closed.Exp var2},
      EnvRel ue Γ e1 e2 →
      ValKRel Γ k1 k2 →
        Closed.ExpEquiv Γ (makeEnv ue e1 k1) (makeEnv ue e2 k2)
  | [], Γ, [], [], k1, k2, .nil, hK => by
      exact Closed.ExpEquiv.EqBind
        (G := Γ)
        (p1 := Closed.Primop.Unit)
        (p2 := Closed.Primop.Unit)
        (e1 := k1)
        (e2 := k2)
        (Closed.PrimopEquiv.EqUnit Γ)
        (fun x1 x2 => hK (ctxExtends_cons (ctxExtends_refl Γ)) (by simp))
  | false :: ue, Γ, e1, e2, k1, k2, .consFalse hRel, hK => by
      simpa [makeEnv] using makeEnv_wf (k1 := k1) (k2 := k2) hRel hK
  | true :: ue, Γ, x1 :: e1, x2 :: e2, k1, k2, .consTrue hMem hRel, hK => by
      have hK' :
          ValKRel Γ
            (fun p1 => Closed.Exp.Bind (Closed.Primop.Pair x1 p1) (fun p => k1 p))
            (fun p2 => Closed.Exp.Bind (Closed.Primop.Pair x2 p2) (fun p => k2 p)) := by
        intro Δ p1 p2 hExt hMemP
        exact Closed.ExpEquiv.EqBind
          (G := Δ)
          (p1 := Closed.Primop.Pair x1 p1)
          (p2 := Closed.Primop.Pair x2 p2)
          (e1 := k1)
          (e2 := k2)
          (Closed.PrimopEquiv.EqPair
            (G := Δ)
            (x := x1) (y := p1)
            (x' := x2) (y' := p2)
            (hExt _ hMem)
            hMemP)
          (fun y1 y2 => hK (ctxExtends_cons hExt) (by simp))
      simpa [makeEnv] using
        makeEnv_wf
          (k1 := fun p1 => Closed.Exp.Bind (Closed.Primop.Pair x1 p1) (fun p => k1 p))
          (k2 := fun p2 => Closed.Exp.Bind (Closed.Primop.Pair x2 p2) (fun p => k2 p))
          hRel
          hK'

theorem supplyEnv_wf :
    ∀ {ue : Fvs} {Γ : List (var1 × var2)}
      {x1 : var1} {x2 : var2}
      {k1 : List var1 → Closed.Exp var1}
      {k2 : List var2 → Closed.Exp var2},
      (x1, x2) ∈ Γ →
      ExpKRel ue Γ k1 k2 →
        Closed.ExpEquiv Γ (supplyEnv ue x1 k1) (supplyEnv ue x2 k2) := by
  intro ue Γ x1 x2 k1 k2 hMem hK
  induction ue generalizing Γ x1 x2 k1 k2 with
  | nil =>
      simpa [supplyEnv] using hK (ctxExtends_refl Γ) EnvRel.nil
  | cons b ue ih =>
      cases b with
      | false =>
          simpa [supplyEnv] using ih hMem (expKRel_tail_false hK)
      | true =>
          apply Closed.ExpEquiv.EqBind
            (G := Γ)
            (p1 := Closed.Primop.EFst x1)
            (p2 := Closed.Primop.EFst x2)
            (e1 := fun v1 =>
              Closed.Exp.Bind (Closed.Primop.ESnd x1) (fun p1 =>
                supplyEnv ue p1 (fun e1 => k1 (v1 :: e1))))
            (e2 := fun v2 =>
              Closed.Exp.Bind (Closed.Primop.ESnd x2) (fun p2 =>
                supplyEnv ue p2 (fun e2 => k2 (v2 :: e2))))
            (Closed.PrimopEquiv.EqFst (G := Γ) (v := x1) (v' := x2) hMem)
          intro v1 v2
          apply Closed.ExpEquiv.EqBind
            (G := (v1, v2) :: Γ)
            (p1 := Closed.Primop.ESnd x1)
            (p2 := Closed.Primop.ESnd x2)
            (e1 := fun p1 =>
              supplyEnv ue p1 (fun e1 => k1 (v1 :: e1)))
            (e2 := fun p2 =>
              supplyEnv ue p2 (fun e2 => k2 (v2 :: e2)))
            (Closed.PrimopEquiv.EqSnd
              (G := (v1, v2) :: Γ)
              (v := x1) (v' := x2)
              (List.mem_cons_of_mem _ hMem))
          intro p1 p2
          have hK' :
              ExpKRel ue ((p1, p2) :: (v1, v2) :: Γ)
                (fun e1 => k1 (v1 :: e1))
                (fun e2 => k2 (v2 :: e2)) := by
            intro Δ e1 e2 hExt hRel
            apply hK
            · exact ctxExtends_tail (ctxExtends_tail hExt)
            · exact EnvRel.consTrue (hExt _ (by simp)) hRel
          simpa using
            ih
              (Γ := (p1, p2) :: (v1, v2) :: Γ)
              (x1 := p1)
              (x2 := p2)
              (k1 := fun e1 => k1 (v1 :: e1))
              (k2 := fun e2 => k2 (v2 :: e2))
              (by simp)
              hK'

theorem ccExp_halt_wf
    (G x : Nat) {Γ : List (var1 × var2)} :
    CcExpRel (usedE G (.EHalt x)) Γ
      (ccExp G (.EHalt x) (var := var1))
      (ccExp G (.EHalt x) (var := var2)) := by
  intro Δ k1 k2 hExt hK
  simpa [ccExp] using
    hK (ctxExtends_refl Δ) (by
      intro Ξ e1 e2 hExt' hRel
      simpa [usedE] using
        (withOneE_wf
          (x := x)
          (Γ := Ξ)
          (e1 := e1)
          (e2 := e2)
          hRel
          (by
            intro Ω v1 v2 hExt'' hMem
            exact Closed.ExpEquiv.EqHalt (G := Ω) (v1 := v1) (v2 := v2) hMem)))

theorem ccExp_uncaught_wf
    (G x : Nat) {Γ : List (var1 × var2)} :
    CcExpRel (usedE G (.EUncaught x)) Γ
      (ccExp G (.EUncaught x) (var := var1))
      (ccExp G (.EUncaught x) (var := var2)) := by
  intro Δ k1 k2 hExt hK
  simpa [ccExp] using
    hK (ctxExtends_refl Δ) (by
      intro Ξ e1 e2 hExt' hRel
      simpa [usedE] using
        (withOneE_wf
          (x := x)
          (Γ := Ξ)
          (e1 := e1)
          (e2 := e2)
          hRel
          (by
            intro Ω v1 v2 hExt'' hMem
            exact Closed.ExpEquiv.EqUncaught (G := Ω) (v1 := v1) (v2 := v2) hMem)))

theorem ccExp_call_wf
    (G f x : Nat) {Γ : List (var1 × var2)} :
    CcExpRel (usedE G (.Call f x)) Γ
      (ccExp G (.Call f x) (var := var1))
      (ccExp G (.Call f x) (var := var2)) := by
  intro Δ k1 k2 hExt hK
  simpa [ccExp] using
    hK (ctxExtends_refl Δ) (by
      intro Ξ e1 e2 hExt' hRel
      simpa [usedE, withTwoE] using
        (withTwoE_wf
          (x1 := f)
          (x2 := x)
          (ue1 := oneFvs f G)
          (ue2 := oneFvs x G)
          (Γ := Ξ)
          (e1 := e1)
          (e2 := e2)
          (by simp)
          hRel
          (by
            intro Ω fv1 fv2 xv1 xv2 hExt'' hMemF hMemX
            apply Closed.ExpEquiv.EqBind
              (G := Ω)
              (p1 := Closed.Primop.EFst fv1)
              (p2 := Closed.Primop.EFst fv2)
              (e1 := fun env1 =>
                Closed.Exp.Bind (Closed.Primop.ESnd fv1) (fun f1 =>
                  Closed.Exp.Bind (Closed.Primop.Pair env1 xv1) (fun p1 =>
                    Closed.Exp.Call f1 p1)))
              (e2 := fun env2 =>
                Closed.Exp.Bind (Closed.Primop.ESnd fv2) (fun f2 =>
                  Closed.Exp.Bind (Closed.Primop.Pair env2 xv2) (fun p2 =>
                    Closed.Exp.Call f2 p2)))
              (Closed.PrimopEquiv.EqFst (G := Ω) (v := fv1) (v' := fv2) hMemF)
            intro env1 env2
            apply Closed.ExpEquiv.EqBind
              (G := (env1, env2) :: Ω)
              (p1 := Closed.Primop.ESnd fv1)
              (p2 := Closed.Primop.ESnd fv2)
              (e1 := fun f1 =>
                Closed.Exp.Bind (Closed.Primop.Pair env1 xv1) (fun p1 =>
                  Closed.Exp.Call f1 p1))
              (e2 := fun f2 =>
                Closed.Exp.Bind (Closed.Primop.Pair env2 xv2) (fun p2 =>
                  Closed.Exp.Call f2 p2))
              (Closed.PrimopEquiv.EqSnd
                (G := (env1, env2) :: Ω)
                (v := fv1) (v' := fv2)
                (List.mem_cons_of_mem _ hMemF))
            intro f1 f2
            apply Closed.ExpEquiv.EqBind
              (G := (f1, f2) :: (env1, env2) :: Ω)
              (p1 := Closed.Primop.Pair env1 xv1)
              (p2 := Closed.Primop.Pair env2 xv2)
              (e1 := fun p1 => Closed.Exp.Call f1 p1)
              (e2 := fun p2 => Closed.Exp.Call f2 p2)
              (Closed.PrimopEquiv.EqPair
                (G := (f1, f2) :: (env1, env2) :: Ω)
                (x := env1) (y := xv1)
                (x' := env2) (y' := xv2)
                (by simp)
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hMemX)))
            intro p1 p2
            exact Closed.ExpEquiv.EqApp
              (G := (p1, p2) :: (f1, f2) :: (env1, env2) :: Ω)
              (f1 := f1) (x1 := p1)
              (f2 := f2) (x2 := p2)
              (List.mem_cons_of_mem _ (by simp))
              (by simp))))

theorem ccPrimop_unit_wf
    (G : Nat) {Γ : List (var1 × var2)} :
    CcPrimopRel (usedP G .Unit) Γ
      (ccPrimop G .Unit (var := var1))
      (ccPrimop G .Unit (var := var2)) := by
  intro Δ k1 k2 hExt hK
  simpa [ccPrimop] using
    hK (ctxExtends_refl Δ) (by
      intro Ξ e1 e2 hExt' hRel vk1 vk2 hValK
      simpa [usedP] using
        (Closed.ExpEquiv.EqBind
          (G := Ξ)
          (p1 := Closed.Primop.Unit)
          (p2 := Closed.Primop.Unit)
          (e1 := vk1)
          (e2 := vk2)
          (Closed.PrimopEquiv.EqUnit Ξ)
          (fun y1 y2 => hValK (ctxExtends_cons (ctxExtends_refl Ξ)) (by simp))))

theorem ccPrimop_const_wf
    (G : Nat) (b : LeanCompiler.Untyped.Base.Base) {Γ : List (var1 × var2)} :
    CcPrimopRel (usedP G (.Const b)) Γ
      (ccPrimop G (.Const b) (var := var1))
      (ccPrimop G (.Const b) (var := var2)) := by
  intro Δ k1 k2 hExt hK
  simpa [ccPrimop] using
    hK (ctxExtends_refl Δ) (by
      intro Ξ e1 e2 hExt' hRel vk1 vk2 hValK
      simpa [usedP] using
        (Closed.ExpEquiv.EqBind
          (G := Ξ)
          (p1 := Closed.Primop.Const b)
          (p2 := Closed.Primop.Const b)
          (e1 := vk1)
          (e2 := vk2)
          (Closed.PrimopEquiv.EqConst Ξ b)
          (fun y1 y2 => hValK (ctxExtends_cons (ctxExtends_refl Ξ)) (by simp))))

theorem ccPrimop_pair_wf
    (G x1 x2 : Nat) {Γ : List (var1 × var2)} :
    CcPrimopRel (usedP G (.Pair x1 x2)) Γ
      (ccPrimop G (.Pair x1 x2) (var := var1))
      (ccPrimop G (.Pair x1 x2) (var := var2)) := by
  intro Δ k1 k2 hExt hK
  simpa [ccPrimop] using
    hK (ctxExtends_refl Δ) (by
      intro Ξ e1 e2 hExt' hRel vk1 vk2 hValK
      simpa [usedP] using
        (withTwoE_wf
          (x1 := x1)
          (x2 := x2)
          (ue1 := oneFvs x1 G)
          (ue2 := oneFvs x2 G)
          (Γ := Ξ)
          (e1 := e1)
          (e2 := e2)
          (by simp)
          hRel
          (by
            intro Ω v11 v12 v21 v22 hExt'' hMem1 hMem2
            exact Closed.ExpEquiv.EqBind
              (G := Ω)
              (p1 := Closed.Primop.Pair v11 v21)
              (p2 := Closed.Primop.Pair v12 v22)
              (e1 := vk1)
              (e2 := vk2)
              (Closed.PrimopEquiv.EqPair
                (G := Ω)
                (x := v11) (y := v21)
                (x' := v12) (y' := v22)
                hMem1 hMem2)
              (fun y1 y2 => hValK (ctxExtends_cons hExt'') (by simp)))))

theorem ccPrimop_unary_lookup_wf
    (G x : Nat)
    {Γ : List (var1 × var2)}
    (mk1 : var1 → Closed.Primop var1)
    (mk2 : var2 → Closed.Primop var2)
    (hMk :
      ∀ {Δ : List (var1 × var2)} {v1 : var1} {v2 : var2},
        (v1, v2) ∈ Δ →
          Closed.PrimopEquiv Δ (mk1 v1) (mk2 v2)) :
    CcPrimopRel (oneFvs x G) Γ
      (fun k1 =>
        k1 (fun e1 vk1 =>
          withOneE x (oneFvs x G) e1 (fun v1 =>
            Closed.Exp.Bind (mk1 v1) vk1)))
      (fun k2 =>
        k2 (fun e2 vk2 =>
          withOneE x (oneFvs x G) e2 (fun v2 =>
            Closed.Exp.Bind (mk2 v2) vk2))) := by
  intro Δ k1 k2 hExt hK
  simpa using
    hK (ctxExtends_refl Δ) (by
      intro Ξ e1 e2 hExt' hRel vk1 vk2 hValK
      exact withOneE_wf
        (x := x)
        (ue := oneFvs x G)
        (Γ := Ξ)
        (e1 := e1)
        (e2 := e2)
        hRel
        (by
          intro Ω v1 v2 hExt'' hMem
          exact Closed.ExpEquiv.EqBind
            (G := Ω)
            (p1 := mk1 v1)
            (p2 := mk2 v2)
            (e1 := vk1)
            (e2 := vk2)
            (hMk hMem)
            (fun y1 y2 => hValK (ctxExtends_cons hExt'') (by simp))))

end Helpers

end LeanCompiler.Untyped.CC.Full
