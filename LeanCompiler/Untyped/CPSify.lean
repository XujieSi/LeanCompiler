import LeanCompiler.Untyped.Core
import LeanCompiler.Untyped.CPS

namespace LeanCompiler.Untyped.CPSify

open LeanCompiler.Untyped.Core
open LeanCompiler.Untyped.CPS

section CpsExp

variable {var : Type}

local notation:76 x " <-# " p "; " e => CPS.Exp.Bind p (fun x => e)

def cpsFunc'
    (cpsExp : Core.Exp var → (var → CPS.Exp var) → (var → CPS.Exp var) → CPS.Exp var)
    (e' : var → var → Core.Exp var) :
    var → var → CPS.Exp var :=
  fun F p =>
    x <-# CPS.Primop.EFst p;
    p' <-# CPS.Primop.ESnd p;
    k <-# CPS.Primop.EFst p';
    ke <-# CPS.Primop.ESnd p';
    cpsExp (e' F x) (fun r => .Call k r) (fun r => .Call ke r)

def cpsExp :
    Core.Exp var → (var → CPS.Exp var) → (var → CPS.Exp var) → CPS.Exp var
  | .Var x, k, _ => k x

  | .App e1 e2, k, ke =>
      cpsExp e1
        (fun f =>
          cpsExp e2
            (fun x =>
              k' <-# CPS.Primop.Abs (fun _ r => k r);
              ke' <-# CPS.Primop.Abs (fun _ r => ke r);
              p' <-# CPS.Primop.Pair k' ke';
              p <-# CPS.Primop.Pair x p';
              .Call f p)
            ke)
        ke
  | .Abs e', k, _ =>
      .Bind
        (.Abs (fun F p =>
          x <-# CPS.Primop.EFst p;
          p' <-# CPS.Primop.ESnd p;
          k' <-# CPS.Primop.EFst p';
          ke' <-# CPS.Primop.ESnd p';
          cpsExp (e' F x) (fun r => .Call k' r) (fun r => .Call ke' r)))
        k

  | .ELet e1 e2, k, ke =>
      cpsExp e1 (fun x => cpsExp (e2 x) k ke) ke

  | .Unit, k, _ =>
      x <-# CPS.Primop.Unit;
      k x

  | .Pair e1 e2, k, ke =>
      cpsExp e1
        (fun x =>
          cpsExp e2
            (fun y =>
              p <-# CPS.Primop.Pair x y;
              k p)
            ke)
        ke
  | .EFst e, k, ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.EFst x;
          k y)
        ke
  | .ESnd e, k, ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.ESnd x;
          k y)
        ke

  | .EInl e, k, ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.EInl x;
          k y)
        ke
  | .EInr e, k, ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.EInr x;
          k y)
        ke
  | .ECase e e1 e2, k, ke =>
      cpsExp e
        (fun x => .ECase x (fun xl => cpsExp (e1 xl) k ke) (fun yr => cpsExp (e2 yr) k ke))
        ke

  | .New e, k, ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.New x;
          k y)
        ke
  | .Read e, k, ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.Read x;
          k y)
        ke
  | .Write e1 e2, k, ke =>
      cpsExp e1
        (fun r =>
          cpsExp e2
            (fun x =>
              u <-# CPS.Primop.Write r x;
              k u)
            ke)
        ke

  | .EThrow e1, _k, ke =>
      cpsExp e1 ke ke
  | .ECatch e1 e2, k, ke =>
      cpsExp e1 k (fun x => cpsExp (e2 x) k ke)

  | .Const b, k, _ =>
      x <-# CPS.Primop.Const b;
      k x

  | .Eq e1 e2, k, ke =>
      cpsExp e1
        (fun x =>
          cpsExp e2
            (fun y =>
              p <-# CPS.Primop.Eq x y;
              k p)
            ke)
        ke
termination_by structural e => e

def cpsFunc (e' : var → var → Core.Exp var) : var → var → CPS.Exp var :=
  cpsFunc' cpsExp e'

end CpsExp

def CpsExp (E : Core.ExpClosed) : CPS.ExpClosed :=
  fun var => cpsExp (E var) CPS.Exp.EHalt CPS.Exp.EUncaught

theorem cpsExp_wf :
    ∀ {var1 var2 : Type}
      {G : List (var1 × var2)}
      {e1 : Core.Exp var1} {e2 : Core.Exp var2},
      Core.ExpEquiv G e1 e2 →
      ∀ {k1 : var1 → CPS.Exp var1}
        {k2 : var2 → CPS.Exp var2}
        {ke1 : var1 → CPS.Exp var1}
        {ke2 : var2 → CPS.Exp var2}
        {G' : List (var1 × var2)},
        (∀ p, p ∈ G → p ∈ G') →
        (∀ {G'' : List (var1 × var2)} {x1 : var1} {x2 : var2},
          (∀ p, p ∈ G' → p ∈ G'') →
          (x1, x2) ∈ G'' →
          CPS.ExpEquiv G'' (k1 x1) (k2 x2)) →
        (∀ {G'' : List (var1 × var2)} {x1 : var1} {x2 : var2},
          (∀ p, p ∈ G' → p ∈ G'') →
          (x1, x2) ∈ G'' →
          CPS.ExpEquiv G'' (ke1 x1) (ke2 x2)) →
        CPS.ExpEquiv G' (cpsExp e1 k1 ke1) (cpsExp e2 k2 ke2) := by
  intro var1 var2 G e1 e2 hEq
  induction hEq with
  | EqVar hIn =>
      intro k1 k2 ke1 ke2 G' hMap hk _hke
      simpa [cpsExp] using hk (G'' := G') (x1 := _) (x2 := _)
        (by intro p hp; exact hp) (hMap _ hIn)
  | EqApp hEqf hEqx ihf ihx =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ihf
      · intro p hp
        exact hMap p hp
      · intro G'' f1 f2 hSub hFIn
        apply ihx
          (k1 := fun x1 =>
            CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => k1 r)) (fun kf1 =>
              CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => ke1 r)) (fun keF1 =>
                CPS.Exp.Bind (CPS.Primop.Pair kf1 keF1) (fun p1 =>
                  CPS.Exp.Bind (CPS.Primop.Pair x1 p1) (fun p =>
                    CPS.Exp.Call f1 p)))))
          (k2 := fun x2 =>
            CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => k2 r)) (fun kf2 =>
              CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => ke2 r)) (fun keF2 =>
                CPS.Exp.Bind (CPS.Primop.Pair kf2 keF2) (fun p2 =>
                  CPS.Exp.Bind (CPS.Primop.Pair x2 p2) (fun p =>
                    CPS.Exp.Call f2 p)))))
          (ke1 := ke1) (ke2 := ke2)
          (G' := G'')
        · intro p hp
          exact hSub p (hMap p hp)
        · intro G''' x1 x2 hSub' hInX
          apply CPS.ExpEquiv.EqBind
          · apply CPS.PrimopEquiv.EqAbs
            intro F1 F2 r1 r2
            exact hk
              (G'' := (F1, F2) :: (r1, r2) :: G''')
              (x1 := r1) (x2 := r2)
              (by
                intro p hp
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hSub' p (hSub p hp))))
              (by simp)
          · intro kf1 kf2
            apply CPS.ExpEquiv.EqBind
            · apply CPS.PrimopEquiv.EqAbs
              intro F1 F2 r1 r2
              exact hke
                (G'' := (F1, F2) :: (r1, r2) :: (kf1, kf2) :: G''')
                (x1 := r1) (x2 := r2)
                (by
                  intro p hp
                  exact List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (hSub' p (hSub p hp))))
                )
                (by simp)
            · intro keF1 keF2
              apply CPS.ExpEquiv.EqBind
              · exact CPS.PrimopEquiv.EqPair
                  ((keF1, keF2) :: (kf1, kf2) :: G''')
                  kf1 keF1 kf2 keF2
                  (by simp)
                  (by simp)
              · intro p1 p2
                apply CPS.ExpEquiv.EqBind
                · exact CPS.PrimopEquiv.EqPair
                    ((p1, p2) :: (keF1, keF2) :: (kf1, kf2) :: G''')
                    x1 p1 x2 p2
                    (by simp [hInX])
                    (by simp)
                · intro pL pR
                  exact CPS.ExpEquiv.EqApp
                    ((pL, pR) :: (p1, p2) :: (keF1, keF2) :: (kf1, kf2) :: G''')
                    f1 pL f2 pR
                    (by
                      exact List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _
                              (hSub' _ hFIn))))
                    )
                    (by simp)
        · intro G''' y1 y2 hSub' hIn'
          exact hke
            (G'' := G''')
            (x1 := y1) (x2 := y2)
            (by
              intro p hp
              exact hSub' p (hSub p hp))
            hIn'
      · intro G'' y1 y2 hSub hIn
        exact hke
          (G'' := G'')
          (x1 := y1) (x2 := y2)
          hSub
          hIn
  | EqAbs hEq ih =>
      rename_i G0 f1 f2
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply CPS.ExpEquiv.EqBind
      · apply CPS.PrimopEquiv.EqAbs
        intro F1 F2 p1 p2
        apply CPS.ExpEquiv.EqBind
        · exact CPS.PrimopEquiv.EqFst _ p1 p2 (by simp)
        · intro x1 x2
          apply CPS.ExpEquiv.EqBind
          · exact CPS.PrimopEquiv.EqSnd _ p1 p2 (by simp)
          · intro p1' p2'
            apply CPS.ExpEquiv.EqBind
            · exact CPS.PrimopEquiv.EqFst _ p1' p2' (by simp)
            · intro kf1 kf2
              apply CPS.ExpEquiv.EqBind
              · exact CPS.PrimopEquiv.EqSnd _ p1' p2' (by simp)
              · intro keF1 keF2
                exact ih F1 F2 x1 x2
                  (k1 := fun r => CPS.Exp.Call kf1 r)
                  (k2 := fun r => CPS.Exp.Call kf2 r)
                  (ke1 := fun r => CPS.Exp.Call keF1 r)
                  (ke2 := fun r => CPS.Exp.Call keF2 r)
                  (G' := (keF1, keF2) :: (kf1, kf2) :: (p1', p2') ::
                    (x1, x2) :: (F1, F2) :: (p1, p2) :: G')
                  (by
                    intro p hp
                    simp at hp
                    rcases hp with hX | hF | hTail
                    · simpa [hX]
                    · simpa [hF]
                    · exact by
                        simp [hMap p hTail])
                  (by
                    intro G'' y1 y2 hSub hIn
                    exact CPS.ExpEquiv.EqApp G'' kf1 y1 kf2 y2
                      (hSub _ (by simp))
                      hIn)
                  (by
                    intro G'' y1 y2 hSub hIn
                    exact CPS.ExpEquiv.EqApp G'' keF1 y1 keF2 y2
                      (hSub _ (by simp))
                      hIn)
      · intro v1 v2
        exact hk
          (G'' := (v1, v2) :: G')
          (x1 := v1) (x2 := v2)
          (by
            intro p hp
            exact List.mem_cons_of_mem _ hp)
          (by simp)
  | EqLet hEq1 hEq2 ih1 ih2 =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih1
      · intro p hp
        exact hMap p hp
      · intro G'' x1 x2 hSub hIn
        exact ih2 x1 x2
          (k1 := k1) (k2 := k2) (ke1 := ke1) (ke2 := ke2)
          (G' := G'')
          (by
            intro p hp
            simp at hp
            cases hp with
            | inl hEq =>
                simpa [hEq] using hIn
            | inr hTail =>
                exact hSub p (hMap p hTail))
          (by
            intro G''' y1 y2 hSub' hIn'
            exact hk (G'' := G''') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact hSub' p (hSub p hp))
              hIn')
          (by
            intro G''' y1 y2 hSub' hIn'
            exact hke (G'' := G''') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact hSub' p (hSub p hp))
              hIn')
      · intro G'' x1 x2 hSub hIn
        exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn
  | EqUnit =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply CPS.ExpEquiv.EqBind
      · exact CPS.PrimopEquiv.EqUnit G'
      · intro x1 x2
        exact hk
          (G'' := (x1, x2) :: G')
          (x1 := x1) (x2 := x2)
          (by
            intro p hp
            exact List.mem_cons_of_mem _ hp)
          (by simp)
  | EqPair hEq1 hEq2 ih1 ih2 =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih1
      · intro p hp
        exact hMap p hp
      · intro G'' x1 x2 hSub hIn
        exact ih2
          (k1 := fun y1 =>
            CPS.Exp.Bind (.Pair x1 y1) (fun p => k1 p))
          (k2 := fun y2 =>
            CPS.Exp.Bind (.Pair x2 y2) (fun p => k2 p))
          (ke1 := ke1) (ke2 := ke2)
          (G' := G'')
          (by
            intro p hp
            exact hSub p (hMap p hp))
          (by
            intro G''' y1 y2 hSub' hIn'
            exact CPS.ExpEquiv.EqBind
              (G := G''')
              (p1 := CPS.Primop.Pair x1 y1)
              (p2 := CPS.Primop.Pair x2 y2)
              (e1 := fun p1 => k1 p1)
              (e2 := fun p2 => k2 p2)
              (CPS.PrimopEquiv.EqPair G''' x1 y1 x2 y2
                (hSub' _ hIn) hIn')
              (fun p1 p2 =>
                hk (G'' := (p1, p2) :: G''') (x1 := p1) (x2 := p2)
                  (by
                    intro p hp
                    exact List.mem_cons_of_mem _ (hSub' p (hSub p hp)))
                  (by simp))
            )
          (by
            intro G''' y1 y2 hSub' hIn'
            exact hke (G'' := G''') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact hSub' p (hSub p hp))
              hIn')
      · intro G'' x1 x2 hSub hIn
        exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn
  | EqFst hEq ih =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih
      · intro p hp
        exact hMap p hp
      · intro G'' x1 x2 hSub hIn
        exact CPS.ExpEquiv.EqBind
          (G := G'')
          (p1 := CPS.Primop.EFst x1)
          (p2 := CPS.Primop.EFst x2)
          (e1 := fun y1 => k1 y1)
          (e2 := fun y2 => k2 y2)
          (CPS.PrimopEquiv.EqFst G'' x1 x2 hIn)
          (fun y1 y2 =>
            hk (G'' := (y1, y2) :: G'') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact List.mem_cons_of_mem _ (hSub p hp))
              (by simp))
      · intro G'' x1 x2 hSub hIn
        exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn
  | EqSnd hEq ih =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih
      · intro p hp
        exact hMap p hp
      · intro G'' x1 x2 hSub hIn
        exact CPS.ExpEquiv.EqBind
          (G := G'')
          (p1 := CPS.Primop.ESnd x1)
          (p2 := CPS.Primop.ESnd x2)
          (e1 := fun y1 => k1 y1)
          (e2 := fun y2 => k2 y2)
          (CPS.PrimopEquiv.EqSnd G'' x1 x2 hIn)
          (fun y1 y2 =>
            hk (G'' := (y1, y2) :: G'') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact List.mem_cons_of_mem _ (hSub p hp))
              (by simp))
      · intro G'' x1 x2 hSub hIn
        exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn
  | EqInl hEq ih =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih
      · intro p hp
        exact hMap p hp
      · intro G'' x1 x2 hSub hIn
        exact CPS.ExpEquiv.EqBind
          (G := G'')
          (p1 := CPS.Primop.EInl x1)
          (p2 := CPS.Primop.EInl x2)
          (e1 := fun y1 => k1 y1)
          (e2 := fun y2 => k2 y2)
          (CPS.PrimopEquiv.EqInl G'' x1 x2 hIn)
          (fun y1 y2 =>
            hk (G'' := (y1, y2) :: G'') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact List.mem_cons_of_mem _ (hSub p hp))
              (by simp))
      · intro G'' x1 x2 hSub hIn
        exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn
  | EqInr hEq ih =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih
      · intro p hp
        exact hMap p hp
      · intro G'' x1 x2 hSub hIn
        exact CPS.ExpEquiv.EqBind
          (G := G'')
          (p1 := CPS.Primop.EInr x1)
          (p2 := CPS.Primop.EInr x2)
          (e1 := fun y1 => k1 y1)
          (e2 := fun y2 => k2 y2)
          (CPS.PrimopEquiv.EqInr G'' x1 x2 hIn)
          (fun y1 y2 =>
            hk (G'' := (y1, y2) :: G'') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact List.mem_cons_of_mem _ (hSub p hp))
              (by simp))
      · intro G'' x1 x2 hSub hIn
        exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn
  | EqCase hEq hEq1 hEq2 ih ih1 ih2 =>
      rename_i G0 e0 e0' f1 f1' f2 f2'
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih
      · intro p hp
        exact hMap p hp
      · intro G'' x1 x2 hSub hIn
        exact CPS.ExpEquiv.EqCase
          (G := G'')
          (v := x1) (v' := x2)
          (e1 := fun xl => cpsExp (f1 xl) k1 ke1)
          (e1' := fun xl => cpsExp (f1' xl) k2 ke2)
          (e2 := fun xr => cpsExp (f2 xr) k1 ke1)
          (e2' := fun xr => cpsExp (f2' xr) k2 ke2)
          hIn
          (fun v1 v2 =>
            ih1 v1 v2
              (k1 := k1) (k2 := k2) (ke1 := ke1) (ke2 := ke2)
              (G' := (v1, v2) :: G'')
              (by
                intro p hp
                simp at hp
                cases hp with
                | inl hEqv =>
                    simpa [hEqv]
                | inr hTail =>
                    exact List.mem_cons_of_mem _ (hSub p (hMap p hTail)))
              (by
                intro G''' y1 y2 hSub' hIn'
                exact hk (G'' := G''') (x1 := y1) (x2 := y2)
                  (by
                    intro p hp
                    exact hSub' p (List.mem_cons_of_mem _ (hSub p hp)))
                  hIn')
              (by
                intro G''' y1 y2 hSub' hIn'
                exact hke (G'' := G''') (x1 := y1) (x2 := y2)
                  (by
                    intro p hp
                    exact hSub' p (List.mem_cons_of_mem _ (hSub p hp)))
                  hIn'))
          (fun v1 v2 =>
            ih2 v1 v2
              (k1 := k1) (k2 := k2) (ke1 := ke1) (ke2 := ke2)
              (G' := (v1, v2) :: G'')
              (by
                intro p hp
                simp at hp
                cases hp with
                | inl hEqv =>
                    simpa [hEqv]
                | inr hTail =>
                    exact List.mem_cons_of_mem _ (hSub p (hMap p hTail)))
              (by
                intro G''' y1 y2 hSub' hIn'
                exact hk (G'' := G''') (x1 := y1) (x2 := y2)
                  (by
                    intro p hp
                    exact hSub' p (List.mem_cons_of_mem _ (hSub p hp)))
                  hIn')
              (by
                intro G''' y1 y2 hSub' hIn'
                exact hke (G'' := G''') (x1 := y1) (x2 := y2)
                  (by
                    intro p hp
                    exact hSub' p (List.mem_cons_of_mem _ (hSub p hp)))
                  hIn'))
      · intro G'' x1 x2 hSub hIn
        exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn
  | EqNew hEq ih =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih
      · intro p hp
        exact hMap p hp
      · intro G'' x1 x2 hSub hIn
        exact CPS.ExpEquiv.EqBind
          (G := G'')
          (p1 := CPS.Primop.New x1)
          (p2 := CPS.Primop.New x2)
          (e1 := fun y1 => k1 y1)
          (e2 := fun y2 => k2 y2)
          (CPS.PrimopEquiv.EqNew G'' x1 x2 hIn)
          (fun y1 y2 =>
            hk (G'' := (y1, y2) :: G'') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact List.mem_cons_of_mem _ (hSub p hp))
              (by simp))
      · intro G'' x1 x2 hSub hIn
        exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn
  | EqRead hEq ih =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih
      · intro p hp
        exact hMap p hp
      · intro G'' x1 x2 hSub hIn
        exact CPS.ExpEquiv.EqBind
          (G := G'')
          (p1 := CPS.Primop.Read x1)
          (p2 := CPS.Primop.Read x2)
          (e1 := fun y1 => k1 y1)
          (e2 := fun y2 => k2 y2)
          (CPS.PrimopEquiv.EqRead G'' x1 x2 hIn)
          (fun y1 y2 =>
            hk (G'' := (y1, y2) :: G'') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact List.mem_cons_of_mem _ (hSub p hp))
              (by simp))
      · intro G'' x1 x2 hSub hIn
        exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn
  | EqWrite hEq1 hEq2 ih1 ih2 =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih1
      · intro p hp
        exact hMap p hp
      · intro G'' r1 r2 hSub hIn
        exact ih2
          (k1 := fun x1 =>
            CPS.Exp.Bind (.Write r1 x1) (fun u => k1 u))
          (k2 := fun x2 =>
            CPS.Exp.Bind (.Write r2 x2) (fun u => k2 u))
          (ke1 := ke1) (ke2 := ke2)
          (G' := G'')
          (by
            intro p hp
            exact hSub p (hMap p hp))
          (by
            intro G''' x1 x2 hSub' hIn'
            exact CPS.ExpEquiv.EqBind
              (G := G''')
              (p1 := CPS.Primop.Write r1 x1)
              (p2 := CPS.Primop.Write r2 x2)
              (e1 := fun u1 => k1 u1)
              (e2 := fun u2 => k2 u2)
              (CPS.PrimopEquiv.EqWrite G''' r1 x1 r2 x2
                (hSub' _ hIn) hIn')
              (fun u1 u2 =>
                hk (G'' := (u1, u2) :: G''') (x1 := u1) (x2 := u2)
                  (by
                    intro p hp
                    exact List.mem_cons_of_mem _ (hSub' p (hSub p hp)))
                  (by simp))
            )
          (by
            intro G''' y1 y2 hSub' hIn'
            exact hke (G'' := G''') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact hSub' p (hSub p hp))
              hIn')
      · intro G'' x1 x2 hSub hIn
        exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn
  | EqThrow hEq ih =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simpa [cpsExp] using
        (ih (k1 := ke1) (k2 := ke2) (ke1 := ke1) (ke2 := ke2) (G' := G')
          hMap
          (by
            intro G'' x1 x2 hSub hIn
            exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn)
          (by
            intro G'' x1 x2 hSub hIn
            exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn))
  | EqCatch hEq1 hEq2 ih1 ih2 =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih1
      · intro p hp
        exact hMap p hp
      · intro G'' x1 x2 hSub hIn
        exact hk (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn
      · intro G'' x1 x2 hSub hIn
        exact ih2 x1 x2
          (k1 := k1) (k2 := k2) (ke1 := ke1) (ke2 := ke2)
          (G' := G'')
          (by
            intro p hp
            simp at hp
            cases hp with
            | inl hEq =>
                simpa [hEq] using hIn
            | inr hTail =>
                exact hSub p (hMap p hTail))
          (by
            intro G''' y1 y2 hSub' hIn'
            exact hk (G'' := G''') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact hSub' p (hSub p hp))
              hIn')
          (by
            intro G''' y1 y2 hSub' hIn'
            exact hke (G'' := G''') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact hSub' p (hSub p hp))
              hIn')
  | EqConst =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply CPS.ExpEquiv.EqBind
      · exact CPS.PrimopEquiv.EqConst G' _
      · intro x1 x2
        exact hk
          (G'' := (x1, x2) :: G')
          (x1 := x1) (x2 := x2)
          (by
            intro p hp
            exact List.mem_cons_of_mem _ hp)
          (by simp)
  | EqEq hEq1 hEq2 ih1 ih2 =>
      intro k1 k2 ke1 ke2 G' hMap hk hke
      simp [cpsExp]
      apply ih1
      · intro p hp
        exact hMap p hp
      · intro G'' r1 r2 hSub hIn
        exact ih2
          (k1 := fun x1 =>
            CPS.Exp.Bind (.Eq r1 x1) (fun p => k1 p))
          (k2 := fun x2 =>
            CPS.Exp.Bind (.Eq r2 x2) (fun p => k2 p))
          (ke1 := ke1) (ke2 := ke2)
          (G' := G'')
          (by
            intro p hp
            exact hSub p (hMap p hp))
          (by
            intro G''' x1 x2 hSub' hIn'
            exact CPS.ExpEquiv.EqBind
              (G := G''')
              (p1 := CPS.Primop.Eq r1 x1)
              (p2 := CPS.Primop.Eq r2 x2)
              (e1 := fun u1 => k1 u1)
              (e2 := fun u2 => k2 u2)
              (CPS.PrimopEquiv.EqEq G''' r1 x1 r2 x2
                (hSub' _ hIn) hIn')
              (fun u1 u2 =>
                hk (G'' := (u1, u2) :: G''') (x1 := u1) (x2 := u2)
                  (by
                    intro p hp
                    exact List.mem_cons_of_mem _ (hSub' p (hSub p hp)))
                  (by simp))
            )
          (by
            intro G''' y1 y2 hSub' hIn'
            exact hke (G'' := G''') (x1 := y1) (x2 := y2)
              (by
                intro p hp
                exact hSub' p (hSub p hp))
              hIn')
      · intro G'' x1 x2 hSub hIn
        exact hke (G'' := G'') (x1 := x1) (x2 := x2) hSub hIn

theorem CpsExp_wf :
    ∀ E,
      Core.ExpWf E →
      CPS.ExpWf (CpsExp E) := by
  intro E hWf var1 var2
  exact cpsExp_wf
    (G := ([] : List (var1 × var2)))
    (e1 := E var1) (e2 := E var2)
    (hWf var1 var2)
    (k1 := CPS.Exp.EHalt) (k2 := CPS.Exp.EHalt)
    (ke1 := CPS.Exp.EUncaught) (ke2 := CPS.Exp.EUncaught)
    (G' := ([] : List (var1 × var2)))
    (by
      intro p hIn
      cases hIn)
    (by
      intro G'' x1 x2 _hSub hIn
      exact CPS.ExpEquiv.EqHalt G'' x1 x2 hIn)
    (by
      intro G'' x1 x2 _hSub hIn
      exact CPS.ExpEquiv.EqUncaught G'' x1 x2 hIn)

-- Initial theorem shell; semantic refinement comes next.
theorem CpsExp_correct :
  ∀ (_E : Core.ExpClosed), True
  | _ => trivial

end LeanCompiler.Untyped.CPSify
