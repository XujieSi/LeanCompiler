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

class CpsTermCorrectness : Prop where
  correct :
    ∀ [TermParametricity] {t : Ty} (E : TermClosed t) (k : PType.denote (cpsType t) → Bool),
      ∃ r,
        PTermClosed.denote (CpsTerm E) k = k r ∧
        LR t (TermClosed.denote E) r

theorem CpsTerm_correct [TermParametricity] [CpsTermCorrectness] :
  ∀ {t : Ty} (E : TermClosed t) (k : PType.denote (cpsType t) → Bool),
    ∃ r,
      PTermClosed.denote (CpsTerm E) k = k r ∧
      LR t (TermClosed.denote E) r :=
  CpsTermCorrectness.correct

theorem CpsTerm_correct_bool [TermParametricity] [CpsTermCorrectness] :
  ∀ (E : TermClosed .bool) (k : Bool → Bool),
    PTermClosed.denote (CpsTerm E) k = k (TermClosed.denote E) := by
  intro E k
  rcases CpsTerm_correct (E := E) (k := k) with ⟨r, hk, hrel⟩
  simp [LR] at hrel
  simpa [hrel] using hk

end LeanCompiler.STLCPlus.CPSify
