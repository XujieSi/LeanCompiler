import LeanCompiler.STLC.Source
import LeanCompiler.STLC.CPS

namespace LeanCompiler.STLC.CPSify

open LeanCompiler.STLC.Source
open LeanCompiler.STLC.CPS

@[simp] def cpsType : Ty → PType
  | .bool => .bool
  | .arrow t1 t2 => .cont (.prod (cpsType t1) (.cont (cpsType t2)))

mutual
  @[simp] def splice {var : PType → Type} {result1 result2 : PType} :
      PTerm var result1 → (var result1 → PTerm var result2) → PTerm var result2
    | .halt v, e2 => e2 v
    | .app f x, _ => .app f x
    | .bind p e, e2 => .bind (splicePrim p e2) (fun x => splice (e x) e2)

  @[simp] def splicePrim {var : PType → Type} {result1 result2 : PType} {t : PType} :
      PPrimop var result1 t → (var result1 → PTerm var result2) → PPrimop var result2 t
    | .var v, _ => .var v
    | .tru, _ => .tru
    | .fals, _ => .fals
    | .abs e, e2 => .abs (fun x => splice (e x) e2)
    | .pair v1 v2, _ => .pair v1 v2
    | .fst v, _ => .fst v
    | .snd v, _ => .snd v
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

abbrev CpsTerm {t : Ty} (E : TermClosed t) : PTermClosed (cpsType t) :=
  fun var => cpsTerm (var := var) (E (fun s => var (cpsType s)))

@[simp] def LR : (t : Ty) → Ty.denote t → PType.denote (cpsType t) → Prop
  | .bool, n1, n2 => n1 = n2
  | .arrow t1 t2, f1, f2 =>
      ∀ x1 x2, LR t1 x1 x2 →
        ∀ k, ∃ r,
          f2 (x2, k) = k r ∧
          LR t2 (f1 x1) r

axiom splice_correct :
  ∀ {result1 result2 : PType}
    (e1 : PTerm PType.denote result1)
    (e2 : PType.denote result1 → PTerm PType.denote result2)
    (k : PType.denote result2 → Bool),
    PTerm.denote (splice e1 e2) k =
      PTerm.denote e1 (fun r => PTerm.denote (e2 r) k)

axiom CpsTerm_correct :
  ∀ {t : Ty} (E : TermClosed t) (k : PType.denote (cpsType t) → Bool),
    ∃ r,
      PTermClosed.denote (CpsTerm E) k = k r ∧
      LR t (TermClosed.denote E) r

axiom CpsTerm_correct_bool :
  ∀ (E : TermClosed .bool) (k : Bool → Bool),
    PTermClosed.denote (CpsTerm E) k = k (TermClosed.denote E)

end LeanCompiler.STLC.CPSify
