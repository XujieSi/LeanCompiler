import LeanCompiler.STLCPlus.Source
import LeanCompiler.STLCPlus.CPS

namespace LeanCompiler.STLCPlus.CPSify

open LeanCompiler.STLCPlus.Source
open LeanCompiler.STLCPlus.CPS

local notation:76 x " <-# " p "; " e => PTerm.bind p (fun x => e)

@[simp] def cpsType : Ty → PType
  | .bool => .bool
  | .arrow t1 t2 => .cont (.prod (cpsType t1) (.cont (cpsType t2)))
  | .unit => .unit
  | .prod t1 t2 => .prod (cpsType t1) (cpsType t2)
  | .sum t1 t2 => .sum (cpsType t1) (cpsType t2)
  | .nat => .nat
  | .list t => .list (cpsType t)

mutual
  @[simp] def splice {var : PType → Type} {result1 result2 : PType} :
      PTerm var result1 → (var result1 → PTerm var result2) → PTerm var result2
    | .halt v, e2 => e2 v
    | .app f x, _ => .app f x
    | .bind p e, e2 => .bind (splicePrim p e2) (fun x => splice (e x) e2)
    | .case x a1 a2, e2 =>
        .case x (fun y1 => splice (a1 y1) e2) (fun y2 => splice (a2 y2) e2)
    | .natCase x a1 a2, e2 =>
        .natCase x (splice a1 e2) (fun y => splice (a2 y) e2)

  @[simp] def splicePrim {var : PType → Type} {result1 result2 : PType} {t : PType} :
      PPrimop var result1 t → (var result1 → PTerm var result2) → PPrimop var result2 t
    | .var v, _ => .var v
    | .tru, _ => .tru
    | .fals, _ => .fals
    | .abs e, e2 => .abs (fun x => splice (e x) e2)
    | .unitIntro, _ => .unitIntro
    | .pair v1 v2, _ => .pair v1 v2
    | .fst v, _ => .fst v
    | .snd v, _ => .snd v
    | .inl v, _ => .inl v
    | .inr v, _ => .inr v
    | .zero, _ => .zero
    | .succ v, _ => .succ v
    | .nil, _ => .nil
    | .cons h t, _ => .cons h t
    | .fold, _ => .fold
end

@[simp] def cpsTerm {var : PType → Type} :
    {t : Ty} → Term (fun t => var (cpsType t)) t → PTerm var (cpsType t)
  | _, .var v => .halt v
  | _, .tru => .bind .tru (fun x => .halt x)
  | _, .fals => .bind .fals (fun x => .halt x)
  | _, .app e1 e2 =>
      splice (cpsTerm e1) (fun f =>
        splice (cpsTerm e2) (fun x =>
          .bind (.abs (fun r => .halt r)) (fun k =>
            .bind (.pair x k) (fun p =>
              .app f p))))
  | _, .abs e =>
      .bind (.abs (fun p =>
        .bind (.fst p) (fun x =>
          .bind (.snd p) (fun k =>
            splice (cpsTerm (e x)) (fun r => .app k r))))) (fun f =>
          .halt f)
  | _, .unitIntro =>
      .bind .unitIntro (fun x => .halt x)
  | _, .pair e1 e2 =>
      splice (cpsTerm e1) (fun x1 =>
        splice (cpsTerm e2) (fun x2 =>
          .bind (.pair x1 x2) (fun p =>
            .halt p)))
  | _, .fst e =>
      splice (cpsTerm e) (fun x =>
        .bind (.fst x) (fun x1 =>
          .halt x1))
  | _, .snd e =>
      splice (cpsTerm e) (fun x =>
        .bind (.snd x) (fun x2 =>
          .halt x2))
  | _, .inl e =>
      splice (cpsTerm e) (fun x =>
        .bind (.inl (t2 := cpsType _) x) (fun s =>
          .halt s))
  | _, .inr e =>
      splice (cpsTerm e) (fun x =>
        .bind (.inr (t1 := cpsType _) x) (fun s =>
          .halt s))
  | _, .case e e1 e2 =>
      splice (cpsTerm e) (fun x =>
        .case x (fun y1 => cpsTerm (e1 y1)) (fun y2 => cpsTerm (e2 y2)))
  | _, .zero =>
      .bind .zero (fun x => .halt x)
  | _, .succ e =>
      splice (cpsTerm e) (fun x =>
        .bind (.succ x) (fun x' =>
          .halt x'))
  | _, .natCase e e1 e2 =>
      splice (cpsTerm e) (fun x =>
        .natCase x (cpsTerm e1) (fun y => cpsTerm (e2 y)))
  | _, .nil =>
      .bind .nil (fun x => .halt x)
  | _, .cons e1 e2 =>
      splice (cpsTerm e1) (fun h =>
        splice (cpsTerm e2) (fun t =>
          .bind (.cons h t) (fun x =>
            .halt x)))
  | _, .fold (tls := tls) (tst := tst) =>
      fold <-# .abs (fun p1 =>
        f <-# .fst p1;
        k1 <-# .snd p1;
        f' <-# .abs (fun fp1 =>
          ak <-# .snd fp1;
          fp2 <-# .fst fp1;
          ast <-# .snd fp2;
          al <-# .fst fp2;
          fa1 <-# .abs (fun ak1 =>
            p <-# .pair ast ak;
            .app ak1 p);
          p <-# .pair al fa1;
          .app f p);
        a1 <-# .abs (fun p2 =>
          s <-# .fst p2;
          k2 <-# .snd p2;
          a2 <-# .abs (fun p3 =>
            l <-# .fst p3;
            k3 <-# .snd p3;
            xfold <-# (.fold (tls := cpsType tls) (tst := cpsType tst));
            fa1 <-# .pair f' s;
            fa2 <-# .pair fa1 l;
            fa3 <-# .pair fa2 k3;
            .app xfold fa3);
          .app k2 a2);
        .app k1 a1);
      .halt fold

abbrev CpsTerm {t : Ty} (E : TermClosed t) : PTermClosed (cpsType t) :=
  fun var => cpsTerm (var := var) (E (fun s => var (cpsType s)))

inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : All2 R [] []
  | cons : R a b → All2 R xs ys → All2 R (a :: xs) (b :: ys)

@[simp] def LR : (t : Ty) → Ty.denote t → PType.denote (cpsType t) → Prop
  | .bool, b1, b2 => b1 = b2
  | .arrow t1 t2, f1, f2 =>
      ∀ x1 x2, LR t1 x1 x2 →
        ∀ k, ∃ r,
          f2 (x2, k) = k r ∧
          LR t2 (f1 x1) r
  | .unit, _, _ => True
  | .prod t1 t2, p1, p2 =>
      LR t1 p1.1 p2.1 ∧ LR t2 p1.2 p2.2
  | .sum t1 t2, s1, s2 =>
      match s1, s2 with
      | .inl x1, .inl x2 => LR t1 x1 x2
      | .inr y1, .inr y2 => LR t2 y1 y2
      | _, _ => False
  | .nat, n1, n2 => n1 = n2
  | .list t, ls1, ls2 => All2 (LR t) ls1 ls2

theorem kfoldLeft_correct
    {Tst Tls Tcst Tcls : Type}
    (f : Tls → Tst → Tst)
    (cf : ((Tcls × Tcst) × (Tcst → Bool)) → Bool)
    (Rst : Tst → Tcst → Prop)
    (Rls : Tls → Tcls → Prop)
    (hStep :
      ∀ (el : Tls) (st : Tst) (cel : Tcls) (cst : Tcst) (ck : Tcst → Bool),
        Rls el cel →
        Rst st cst →
        ∃ r, cf ((cel, cst), ck) = ck r ∧ Rst (f el st) r) :
    ∀ (ls : List Tls) (st : Tst) (cls : List Tcls) (cst : Tcst) (ck : Tcst → Bool),
      All2 Rls ls cls →
      Rst st cst →
      ∃ r, kfoldLeft cf cst cls ck = ck r ∧
        Rst (List.foldl (fun acc el => f el acc) st ls) r := by
  intro ls
  induction ls with
  | nil =>
      intro st cls cst ck hAll hSt
      cases hAll with
      | nil =>
          refine ⟨cst, ?_, ?_⟩
          · simp [kfoldLeft]
          · simpa using hSt
  | cons el ls ih =>
      intro st cls cst ck hAll hSt
      cases hAll with
      | cons hRel hTail =>
          rename_i cel clsTail
          rcases hStep el st cel cst (fun cst' => kfoldLeft cf cst' clsTail ck) hRel hSt with
            ⟨r1, hRun1, hR1⟩
          rcases ih (st := f el st) (cls := clsTail) (cst := r1) (ck := ck) hTail hR1 with
            ⟨r2, hRun2, hR2⟩
          refine ⟨r2, ?_, ?_⟩
          · calc
              kfoldLeft cf cst (cel :: clsTail) ck
                  = cf ((cel, cst), fun cst' => kfoldLeft cf cst' clsTail ck) := by
                      simp [kfoldLeft]
              _ = (fun cst' => kfoldLeft cf cst' clsTail ck) r1 := hRun1
              _ = kfoldLeft cf r1 clsTail ck := rfl
              _ = ck r2 := hRun2
          · simpa [List.foldl] using hR2

theorem splice_correct :
  ∀ {result1 result2 : PType}
    (e1 : PTerm PType.denote result1)
    (e2 : PType.denote result1 → PTerm PType.denote result2)
    (k : PType.denote result2 → Bool),
    PTerm.denote (splice e1 e2) k =
      PTerm.denote e1 (fun r => PTerm.denote (e2 r) k) := by
  intro result1 result2 e1 e2 k
  let motiveTerm : PTerm PType.denote result1 → Prop :=
    fun e =>
      ∀ {result2 : PType}
        (e2 : PType.denote result1 → PTerm PType.denote result2)
        (k : PType.denote result2 → Bool),
        PTerm.denote (splice e e2) k =
          PTerm.denote e (fun r => PTerm.denote (e2 r) k)
  let motivePrim : (t : PType) → PPrimop PType.denote result1 t → Prop :=
    fun _ p =>
      ∀ {result2 : PType}
        (e2 : PType.denote result1 → PTerm PType.denote result2)
        (k : PType.denote result2 → Bool),
        PPrimop.denote (splicePrim p e2) k =
          PPrimop.denote p (fun r => PTerm.denote (e2 r) k)
  exact
    (PTerm.rec
      (motive_1 := motiveTerm)
      (motive_2 := motivePrim)
      (fun v => by
        intro result2 e2 k
        rfl)
      (fun f x => by
        intro result2 e2 k
        rfl)
      (fun p e ihp ihe => by
        intro result2 e2 k
        have hPrim := ihp (result2 := result2) e2 k
        have hBody := ihe (PPrimop.denote p (fun r => PTerm.denote (e2 r) k)) (result2 := result2) e2 k
        simpa [splice, hPrim] using hBody)
      (fun x a1 a2 ih1 ih2 => by
        intro result2 e2 k
        cases x with
        | inl y1 =>
            simpa [splice, PTerm.denote] using ih1 y1 (result2 := result2) e2 k
        | inr y2 =>
            simpa [splice, PTerm.denote] using ih2 y2 (result2 := result2) e2 k)
      (fun x a1 a2 ih1 ih2 => by
        intro result2 e2 k
        cases x with
        | zero =>
            simpa [splice, PTerm.denote] using ih1 (result2 := result2) e2 k
        | succ y =>
            simpa [splice, PTerm.denote] using ih2 y (result2 := result2) e2 k)
      (fun v => by
        intro result2 e2 k
        rfl)
      (by
        intro result2 e2 k
        rfl)
      (by
        intro result2 e2 k
        rfl)
      (fun e ihe => by
        intro result2 e2 k
        funext x
        simpa [splicePrim] using ihe x (result2 := result2) e2 k)
      (by
        intro result2 e2 k
        rfl)
      (fun x y => by
        intro result2 e2 k
        rfl)
      (fun x => by
        intro result2 e2 k
        rfl)
      (fun x => by
        intro result2 e2 k
        rfl)
      (fun x => by
        intro result2 e2 k
        rfl)
      (fun x => by
        intro result2 e2 k
        rfl)
      (by
        intro result2 e2 k
        rfl)
      (fun x => by
        intro result2 e2 k
        rfl)
      (fun t => by
        simp [splicePrim, PPrimop.denote])
      (fun h t => by
        intro result2 e2 k
        rfl)
      (fun tls tst => by
        simp [splicePrim, PPrimop.denote])
      e1)
      (e2 := e2) (k := k)

abbrev CVar (t : Ty) : Type := PType.denote (cpsType t)

@[simp] def foldTy (tls tst : Ty) : Ty :=
  (tls ==> tst ==> tst) ==> tst ==> .list tls ==> tst

@[simp] def foldClosed (tls tst : Ty) : TermClosed (foldTy tls tst) :=
  fun _ => .fold

theorem cpsFold_correct :
    ∀ {tls tst : Ty} (k : PType.denote (cpsType (foldTy tls tst)) → Bool),
      ∃ r,
        PTermClosed.denote (CpsTerm (foldClosed tls tst)) k = k r ∧
        LR (foldTy tls tst) (TermClosed.denote (foldClosed tls tst)) r := by
  intro tls tst k
  let r : PType.denote (cpsType (foldTy tls tst)) :=
    fun p1 =>
      let f := p1.1
      let k1 := p1.2
      let f' :
          ((PType.denote (cpsType tls) × PType.denote (cpsType tst)) ×
              (PType.denote (cpsType tst) → Bool)) → Bool :=
        fun fp1 =>
          let ak := fp1.2
          let fp2 := fp1.1
          let ast := fp2.2
          let al := fp2.1
          f (al, fun rf => rf (ast, ak))
      let a1 : PType.denote (cpsType (tst ==> .list tls ==> tst)) :=
        fun p2 =>
          let s := p2.1
          let k2 := p2.2
          let a2 : PType.denote (cpsType (.list tls ==> tst)) :=
            fun p3 =>
              let l := p3.1
              let k3 := p3.2
              kfoldLeft f' s l k3
          k2 a2
      k1 a1
  refine ⟨r, ?_, ?_⟩
  · simp [PTermClosed.denote, CpsTerm, foldClosed, cpsTerm, r]
  · intro f1 f2 hLRf k1
    let cf :
        ((PType.denote (cpsType tls) × PType.denote (cpsType tst)) ×
            (PType.denote (cpsType tst) → Bool)) → Bool :=
      fun fp1 =>
        let ck := fp1.2
        let fp2 := fp1.1
        let cst := fp2.2
        let cel := fp2.1
        f2 (cel, fun rf => rf (cst, ck))
    let a1 : PType.denote (cpsType (tst ==> .list tls ==> tst)) :=
      fun p2 =>
        let cst := p2.1
        let k2 := p2.2
        let a2 : PType.denote (cpsType (.list tls ==> tst)) :=
          fun p3 =>
            let cls := p3.1
            let k3 := p3.2
            kfoldLeft cf cst cls k3
        k2 a2
    refine ⟨a1, ?_, ?_⟩
    · simp [r, a1, cf]
    · intro st cst hLRst k2
      let a2 : PType.denote (cpsType (.list tls ==> tst)) :=
        fun p3 =>
          let cls := p3.1
          let k3 := p3.2
          kfoldLeft cf cst cls k3
      refine ⟨a2, ?_, ?_⟩
      · simp [a1, a2]
      · intro ls cls hLRls k3
        have hStep :
            ∀ (el : Ty.denote tls) (st' : Ty.denote tst)
              (cel : PType.denote (cpsType tls)) (cst' : PType.denote (cpsType tst))
              (ck : PType.denote (cpsType tst) → Bool),
              LR tls el cel →
              LR tst st' cst' →
              ∃ r',
                cf ((cel, cst'), ck) = ck r' ∧
                LR tst (f1 el st') r' := by
          intro el st' cel cst' ck hLRel hLRst'
          rcases hLRf el cel hLRel (fun rf => rf (cst', ck)) with ⟨rf, hRunf, hLRrf⟩
          rcases hLRrf st' cst' hLRst' ck with ⟨r', hRunr', hLRr'⟩
          refine ⟨r', ?_, hLRr'⟩
          calc
            cf ((cel, cst'), ck) = (fun rf => rf (cst', ck)) rf := by
              simpa [cf] using hRunf
            _ = rf (cst', ck) := rfl
            _ = ck r' := hRunr'
        rcases
          kfoldLeft_correct (f := fun el st' => f1 el st') (cf := cf)
            (Rst := LR tst) (Rls := LR tls) hStep ls st cls cst k3 hLRls hLRst with
            ⟨r', hRun, hLRr'⟩
        refine ⟨r', ?_, ?_⟩
        · simpa [a2] using hRun
        · simpa [foldClosed, TermClosed.denote, Term.denote, foldStep] using hLRr'

theorem cpsTerm_correct_of_equiv :
    ∀ {t : Ty} {G : Source.Ctxt Ty.denote CVar}
      {e1 : Term Ty.denote t} {e2 : Term CVar t},
      TermEquiv (var1 := Ty.denote) (var2 := CVar) G e1 e2 →
      (∀ {t : Ty} {v1 : Ty.denote t} {v2 : CVar t},
        Source.mkPair v1 v2 ∈ G → LR t v1 v2) →
      ∀ k, ∃ r,
        PTerm.denote (cpsTerm (var := PType.denote) e2) k = k r ∧
        LR t (Term.denote e1) r := by
  intro t G e1 e2 hEq
  induction hEq
  case var G' t' v1 v2 hMem =>
    intro hRel k
    refine ⟨v2, ?_, ?_⟩
    · simp [cpsTerm]
    · exact hRel hMem
  case tru G' =>
    intro hRel k
    refine ⟨true, ?_, ?_⟩
    · simp [cpsTerm]
    · simp [LR]
  case fals G' =>
    intro hRel k
    refine ⟨false, ?_, ?_⟩
    · simp [cpsTerm]
    · simp [LR]
  case app G' t1 t2 f1 x1 f2 x2 hEqf hEqx ihf ihx =>
    intro hRel k
    let kf : PType.denote (cpsType (t1 ==> t2)) → Bool :=
      fun f => PTerm.denote (cpsTerm (var := PType.denote) x2) (fun x => f (x, fun r => k r))
    rcases ihf hRel kf with ⟨rf, hrf, hLRf⟩
    rcases ihx hRel (fun x => rf (x, fun r => k r)) with ⟨rx, hrx, hLRx⟩
    rcases hLRf (Term.denote x1) rx hLRx (fun r => k r) with ⟨r, hrfRun, hLR⟩
    refine ⟨r, ?_, hLR⟩
    calc
      PTerm.denote (cpsTerm (var := PType.denote) (.app f2 x2)) k
          = PTerm.denote (cpsTerm (var := PType.denote) f2)
              (fun f => PTerm.denote (cpsTerm (var := PType.denote) x2) (fun x => f (x, fun r => k r))) := by
                simp [cpsTerm, splice_correct]
      _ = PTerm.denote (cpsTerm (var := PType.denote) x2) (fun x => rf (x, fun r => k r)) := by
            simpa [kf] using hrf
      _ = rf (rx, fun r => k r) := by
            simpa using hrx
      _ = k r := hrfRun
  case abs G' t1 t2 f1 f2 hEqBody ihBody =>
    intro hRel k
    let rf : PType.denote (cpsType (t1 ==> t2)) :=
      fun p => PTerm.denote (cpsTerm (var := PType.denote) (f2 p.1)) (fun r => p.2 r)
    refine ⟨rf, ?_, ?_⟩
    · simp [cpsTerm, splice_correct, rf]
    · intro x1 x2 hLRx k2
      have hRel' :
          ∀ {t : Ty} {v1 : Ty.denote t} {v2 : CVar t},
            Source.mkPair v1 v2 ∈ (Source.mkPair x1 x2 :: G') → LR t v1 v2 := by
        intro t v1 v2 hIn
        rcases List.mem_cons.mp hIn with hHead | hTail
        · cases hHead
          simpa using hLRx
        · exact hRel hTail
      rcases ihBody x1 x2 hRel' k2 with ⟨r2, hRun, hLR2⟩
      refine ⟨r2, ?_, hLR2⟩
      simpa [rf] using hRun
  case unitIntro G' =>
    intro hRel k
    refine ⟨PUnit.unit, ?_, ?_⟩
    · simp [cpsTerm]
    · simp [LR]
  case pair G' t1 t2 x1 y1 x2 y2 hEqx hEqy ihx ihy =>
    intro hRel k
    let kx : PType.denote (cpsType t1) → Bool :=
      fun x => PTerm.denote (cpsTerm (var := PType.denote) y2) (fun y => k (x, y))
    rcases ihx hRel kx with ⟨rx, hrx, hLRx⟩
    let ky : PType.denote (cpsType t2) → Bool := fun y => k (rx, y)
    rcases ihy hRel ky with ⟨ry, hry, hLRy⟩
    refine ⟨(rx, ry), ?_, ?_⟩
    · calc
        PTerm.denote (cpsTerm (var := PType.denote) (.pair x2 y2)) k
            = PTerm.denote (cpsTerm (var := PType.denote) x2)
                (fun x => PTerm.denote (cpsTerm (var := PType.denote) y2) (fun y => k (x, y))) := by
                    simp [cpsTerm, splice_correct]
        _ = PTerm.denote (cpsTerm (var := PType.denote) y2) (fun y => k (rx, y)) := by
              simpa [kx] using hrx
        _ = k (rx, ry) := by
              simpa [ky] using hry
    · simpa [LR, Term.denote] using And.intro hLRx hLRy
  case fst G' t1 t2 e1 e2 hEqe ihe =>
    intro hRel k
    let kx : PType.denote (cpsType (.prod t1 t2)) → Bool := fun x => k x.1
    rcases ihe hRel kx with ⟨rp, hrp, hLRp⟩
    have hLRp' : LR t1 (Term.denote e1).1 rp.1 ∧ LR t2 (Term.denote e1).2 rp.2 := by
      simpa [LR] using hLRp
    refine ⟨rp.1, ?_, ?_⟩
    · calc
        PTerm.denote (cpsTerm (var := PType.denote) (.fst e2)) k
            = PTerm.denote (cpsTerm (var := PType.denote) e2) (fun x => k x.1) := by
                simp [cpsTerm, splice_correct]
        _ = (fun x => k x.1) rp := by
              simpa [kx] using hrp
        _ = k rp.1 := rfl
    · simpa [Term.denote] using hLRp'.1
  case snd G' t1 t2 e1 e2 hEqe ihe =>
    intro hRel k
    let kx : PType.denote (cpsType (.prod t1 t2)) → Bool := fun x => k x.2
    rcases ihe hRel kx with ⟨rp, hrp, hLRp⟩
    have hLRp' : LR t1 (Term.denote e1).1 rp.1 ∧ LR t2 (Term.denote e1).2 rp.2 := by
      simpa [LR] using hLRp
    refine ⟨rp.2, ?_, ?_⟩
    · calc
        PTerm.denote (cpsTerm (var := PType.denote) (.snd e2)) k
            = PTerm.denote (cpsTerm (var := PType.denote) e2) (fun x => k x.2) := by
                simp [cpsTerm, splice_correct]
        _ = (fun x => k x.2) rp := by
              simpa [kx] using hrp
        _ = k rp.2 := rfl
    · simpa [Term.denote] using hLRp'.2
  case inl G' t1 t2 e1 e2 hEqe ihe =>
    intro hRel k
    let kx : PType.denote (cpsType t1) → Bool := fun x => k (Sum.inl x)
    rcases ihe hRel kx with ⟨rx, hrx, hLRx⟩
    refine ⟨Sum.inl rx, ?_, ?_⟩
    · calc
        PTerm.denote (cpsTerm (var := PType.denote) (.inl (t2 := t2) e2)) k
            = PTerm.denote (cpsTerm (var := PType.denote) e2) (fun x => k (Sum.inl x)) := by
                simp [cpsTerm, splice_correct]
        _ = (fun x => k (Sum.inl x)) rx := by
              simpa [kx] using hrx
        _ = k (Sum.inl rx) := rfl
    · simpa [LR, Term.denote] using hLRx
  case inr G' t1 t2 e1 e2 hEqe ihe =>
    intro hRel k
    let kx : PType.denote (cpsType t2) → Bool := fun x => k (Sum.inr x)
    rcases ihe hRel kx with ⟨rx, hrx, hLRx⟩
    refine ⟨Sum.inr rx, ?_, ?_⟩
    · calc
        PTerm.denote (cpsTerm (var := PType.denote) (.inr (t1 := t1) e2)) k
            = PTerm.denote (cpsTerm (var := PType.denote) e2) (fun x => k (Sum.inr x)) := by
                simp [cpsTerm, splice_correct]
        _ = (fun x => k (Sum.inr x)) rx := by
              simpa [kx] using hrx
        _ = k (Sum.inr rx) := rfl
    · simpa [LR, Term.denote] using hLRx
  case case G' t1 t2 t e1 e11 e21 e2 e12 e22 hEqe hEq11 hEq21 ihe ih11 ih21 =>
    intro hRel k
    let ks : PType.denote (cpsType (.sum t1 t2)) → Bool :=
      fun s =>
        match s with
        | .inl y1 => PTerm.denote (cpsTerm (var := PType.denote) (e2 y1)) k
        | .inr y2 => PTerm.denote (cpsTerm (var := PType.denote) (e22 y2)) k
    rcases ihe hRel ks with ⟨rs, hrs, hLRs⟩
    cases hs : Term.denote e1 with
    | inl sx =>
        cases hrsv : rs with
        | inl sy =>
            have hLRxy : LR t1 sx sy := by
              simpa [LR, hs, hrsv] using hLRs
            have hRel' :
                ∀ {t' : Ty} {v1 : Ty.denote t'} {v2 : CVar t'},
                  Source.mkPair v1 v2 ∈ (Source.mkPair sx sy :: G') → LR t' v1 v2 := by
              intro t' v1 v2 hIn
              rcases List.mem_cons.mp hIn with hHead | hTail
              · cases hHead
                simpa using hLRxy
              · exact hRel hTail
            rcases ih11 sx sy hRel' k with ⟨r, hRun, hLRr⟩
            refine ⟨r, ?_, ?_⟩
            have hCont :
                (fun r =>
                  PTerm.denote
                    (PTerm.case r
                      (fun y1 => cpsTerm (var := PType.denote) (e2 y1))
                      (fun y2 => cpsTerm (var := PType.denote) (e22 y2)))
                    k) = ks := by
              funext r
              cases r <;> rfl
            · calc
                PTerm.denote (cpsTerm (var := PType.denote) (.case e11 e2 e22)) k
                    = PTerm.denote (cpsTerm (var := PType.denote) e11)
                        (fun r =>
                          PTerm.denote
                            (PTerm.case r
                              (fun y1 => cpsTerm (var := PType.denote) (e2 y1))
                              (fun y2 => cpsTerm (var := PType.denote) (e22 y2)))
                            k) := by
                              simp [cpsTerm, splice_correct]
                _ = PTerm.denote (cpsTerm (var := PType.denote) e11) ks := by
                      exact congrArg
                        (fun f => PTerm.denote (cpsTerm (var := PType.denote) e11) f)
                        hCont
                _ = (fun s =>
                      match s with
                      | Sum.inl y1 => PTerm.denote (cpsTerm (var := PType.denote) (e2 y1)) k
                      | Sum.inr y2 => PTerm.denote (cpsTerm (var := PType.denote) (e22 y2)) k) rs := by
                        simpa [ks] using hrs
                _ = PTerm.denote (cpsTerm (var := PType.denote) (e2 sy)) k := by
                      simp [hrsv]
                _ = k r := hRun
            · simpa [Term.denote, hs] using hLRr
        | inr sy =>
            have : False := by
              have hLRs' := hLRs
              simp [LR, hs, hrsv] at hLRs'
            exact False.elim this
    | inr sx =>
        cases hrsv : rs with
        | inl sy =>
            have : False := by
              have hLRs' := hLRs
              simp [LR, hs, hrsv] at hLRs'
            exact False.elim this
        | inr sy =>
            have hLRxy : LR t2 sx sy := by
              simpa [LR, hs, hrsv] using hLRs
            have hRel' :
                ∀ {t' : Ty} {v1 : Ty.denote t'} {v2 : CVar t'},
                  Source.mkPair v1 v2 ∈ (Source.mkPair sx sy :: G') → LR t' v1 v2 := by
              intro t' v1 v2 hIn
              rcases List.mem_cons.mp hIn with hHead | hTail
              · cases hHead
                simpa using hLRxy
              · exact hRel hTail
            rcases ih21 sx sy hRel' k with ⟨r, hRun, hLRr⟩
            refine ⟨r, ?_, ?_⟩
            have hCont :
                (fun r =>
                  PTerm.denote
                    (PTerm.case r
                      (fun y1 => cpsTerm (var := PType.denote) (e2 y1))
                      (fun y2 => cpsTerm (var := PType.denote) (e22 y2)))
                    k) = ks := by
              funext r
              cases r <;> rfl
            · calc
                PTerm.denote (cpsTerm (var := PType.denote) (.case e11 e2 e22)) k
                    = PTerm.denote (cpsTerm (var := PType.denote) e11)
                        (fun r =>
                          PTerm.denote
                            (PTerm.case r
                              (fun y1 => cpsTerm (var := PType.denote) (e2 y1))
                              (fun y2 => cpsTerm (var := PType.denote) (e22 y2)))
                            k) := by
                              simp [cpsTerm, splice_correct]
                _ = PTerm.denote (cpsTerm (var := PType.denote) e11) ks := by
                      exact congrArg
                        (fun f => PTerm.denote (cpsTerm (var := PType.denote) e11) f)
                        hCont
                _ = (fun s =>
                      match s with
                      | Sum.inl y1 => PTerm.denote (cpsTerm (var := PType.denote) (e2 y1)) k
                      | Sum.inr y2 => PTerm.denote (cpsTerm (var := PType.denote) (e22 y2)) k) rs := by
                        simpa [ks] using hrs
                _ = PTerm.denote (cpsTerm (var := PType.denote) (e22 sy)) k := by
                      simp [hrsv]
                _ = k r := hRun
            · simpa [Term.denote, hs] using hLRr
  case zero G' =>
    intro hRel k
    refine ⟨Nat.zero, ?_, ?_⟩
    · simp [cpsTerm]
    · simp [LR]
  case succ G' e1 e2 hEqe ihe =>
    intro hRel k
    let kx : PType.denote (cpsType .nat) → Bool := fun x => k (Nat.succ x)
    rcases ihe hRel kx with ⟨rx, hrx, hLRx⟩
    refine ⟨Nat.succ rx, ?_, ?_⟩
    · calc
        PTerm.denote (cpsTerm (var := PType.denote) (.succ e2)) k
            = PTerm.denote (cpsTerm (var := PType.denote) e2) (fun x => k (Nat.succ x)) := by
                simp [cpsTerm, splice_correct]
        _ = (fun x => k (Nat.succ x)) rx := by
              simpa [kx] using hrx
        _ = k (Nat.succ rx) := rfl
    · simpa [LR, Term.denote, hLRx]
  case natCase G' t e1 e11 e21 e2 e12 e22 hEqe hEq11 hEq21 ihe ih11 ih21 =>
    intro hRel k
    let ks : PType.denote (cpsType .nat) → Bool :=
      fun n =>
        match n with
        | Nat.zero => PTerm.denote (cpsTerm (var := PType.denote) e2) k
        | Nat.succ m => PTerm.denote (cpsTerm (var := PType.denote) (e22 m)) k
    rcases ihe hRel ks with ⟨rn, hrn, hLRn⟩
    cases hn : Term.denote e1 with
    | zero =>
        have hEqn : rn = Nat.zero := by
          simpa [LR, hn] using hLRn.symm
        rcases ih11 hRel k with ⟨r, hRun, hLRr⟩
        refine ⟨r, ?_, ?_⟩
        have hCont :
            (fun n =>
              PTerm.denote
                (PTerm.natCase n
                  (cpsTerm (var := PType.denote) e2)
                  (fun y => cpsTerm (var := PType.denote) (e22 y)))
                k) = ks := by
          funext n
          cases n <;> rfl
        · calc
            PTerm.denote (cpsTerm (var := PType.denote) (.natCase e11 e2 e22)) k
                = PTerm.denote (cpsTerm (var := PType.denote) e11)
                    (fun n =>
                      PTerm.denote
                        (PTerm.natCase n
                          (cpsTerm (var := PType.denote) e2)
                          (fun y => cpsTerm (var := PType.denote) (e22 y)))
                        k) := by
                          simp [cpsTerm, splice_correct]
            _ = PTerm.denote (cpsTerm (var := PType.denote) e11) ks := by
                  exact congrArg
                    (fun f => PTerm.denote (cpsTerm (var := PType.denote) e11) f)
                    hCont
            _ = (fun n =>
                  match n with
                  | Nat.zero => PTerm.denote (cpsTerm (var := PType.denote) e2) k
                  | Nat.succ m => PTerm.denote (cpsTerm (var := PType.denote) (e22 m)) k) rn := by
                    simpa [ks] using hrn
            _ = PTerm.denote (cpsTerm (var := PType.denote) e2) k := by
                  simp [hEqn]
            _ = k r := hRun
        · simpa [Term.denote, hn] using hLRr
    | succ sn =>
        have hEqn : rn = Nat.succ sn := by
          simpa [LR, hn] using hLRn.symm
        rcases ih21 sn sn (by
          intro t' v1 v2 hIn
          rcases List.mem_cons.mp hIn with hHead | hTail
          · cases hHead
            simp [LR]
          · exact hRel hTail) k with ⟨r, hRun, hLRr⟩
        refine ⟨r, ?_, ?_⟩
        have hCont :
            (fun n =>
              PTerm.denote
                (PTerm.natCase n
                  (cpsTerm (var := PType.denote) e2)
                  (fun y => cpsTerm (var := PType.denote) (e22 y)))
                k) = ks := by
          funext n
          cases n <;> rfl
        · calc
            PTerm.denote (cpsTerm (var := PType.denote) (.natCase e11 e2 e22)) k
                = PTerm.denote (cpsTerm (var := PType.denote) e11)
                    (fun n =>
                      PTerm.denote
                        (PTerm.natCase n
                          (cpsTerm (var := PType.denote) e2)
                          (fun y => cpsTerm (var := PType.denote) (e22 y)))
                        k) := by
                          simp [cpsTerm, splice_correct]
            _ = PTerm.denote (cpsTerm (var := PType.denote) e11) ks := by
                  exact congrArg
                    (fun f => PTerm.denote (cpsTerm (var := PType.denote) e11) f)
                    hCont
            _ = (fun n =>
                  match n with
                  | Nat.zero => PTerm.denote (cpsTerm (var := PType.denote) e2) k
                  | Nat.succ m => PTerm.denote (cpsTerm (var := PType.denote) (e22 m)) k) rn := by
                    simpa [ks] using hrn
            _ = PTerm.denote (cpsTerm (var := PType.denote) (e22 sn)) k := by
                  simp [hEqn]
            _ = k r := hRun
        · simpa [Term.denote, hn] using hLRr
  case nil G' t =>
    intro hRel k
    refine ⟨[], ?_, ?_⟩
    · simp [cpsTerm]
    · simpa [LR] using All2.nil
  case cons G' t h1 h2 t1 t2 hEqh hEqt ihh iht =>
    intro hRel k
    let kh : PType.denote (cpsType t) → Bool :=
      fun h => PTerm.denote (cpsTerm (var := PType.denote) t2) (fun tl => k (h :: tl))
    rcases ihh hRel kh with ⟨rh, hrh, hLRh⟩
    let kt : PType.denote (cpsType (.list t)) → Bool := fun tl => k (rh :: tl)
    rcases iht hRel kt with ⟨rt, hrt, hLRt⟩
    refine ⟨rh :: rt, ?_, ?_⟩
    · calc
        PTerm.denote (cpsTerm (var := PType.denote) (.cons h2 t2)) k
            = PTerm.denote (cpsTerm (var := PType.denote) h2)
                (fun h => PTerm.denote (cpsTerm (var := PType.denote) t2) (fun tl => k (h :: tl))) := by
                    simp [cpsTerm, splice_correct]
        _ = PTerm.denote (cpsTerm (var := PType.denote) t2) (fun tl => k (rh :: tl)) := by
              simpa [kh] using hrh
        _ = k (rh :: rt) := by
              simpa [kt] using hrt
    · simpa [LR, Term.denote] using All2.cons hLRh hLRt
  case fold G' tst tls =>
    intro hRel k
    simpa [foldTy, foldClosed] using
      (cpsFold_correct (tls := tls) (tst := tst) (k := k))

theorem CpsTerm_correct [TermParametricity] :
  ∀ {t : Ty} (E : TermClosed t) (k : PType.denote (cpsType t) → Bool),
    ∃ r,
      PTermClosed.denote (CpsTerm E) k = k r ∧
      LR t (TermClosed.denote E) r := by
  intro t E k
  have hEq :
      TermEquiv (var1 := Ty.denote) (var2 := CVar)
        ([] : Source.Ctxt Ty.denote CVar) (E Ty.denote) (E CVar) :=
    termEquivClosed (E := E) (var1 := Ty.denote) (var2 := CVar)
  have hRelNil :
      ∀ {t : Ty} {v1 : Ty.denote t} {v2 : CVar t},
        Source.mkPair v1 v2 ∈ ([] : Source.Ctxt Ty.denote CVar) → LR t v1 v2 := by
    intro t v1 v2 hIn
    cases hIn
  simpa [PTermClosed.denote, CpsTerm, TermClosed.denote]
    using cpsTerm_correct_of_equiv (e1 := E Ty.denote) (e2 := E CVar) hEq hRelNil k

theorem CpsTerm_correct_bool [TermParametricity] :
  ∀ (E : TermClosed .bool) (k : Bool → Bool),
    PTermClosed.denote (CpsTerm E) k = k (TermClosed.denote E) := by
  intro E k
  rcases CpsTerm_correct (E := E) (k := k) with ⟨r, hk, hrel⟩
  simp [LR] at hrel
  simpa [hrel] using hk

end LeanCompiler.STLCPlus.CPSify
