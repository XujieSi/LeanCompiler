import LeanCompiler.SysF.Source
import LeanCompiler.SysF.CPS

namespace LeanCompiler.SysF.CPSify

open LeanCompiler.SysF.Source
open LeanCompiler.SysF.CPS

local notation:76 x " <-# " p "; " e => PTerm.bind p (fun x => e)

@[simp] def cpsType : Ty tvar → PType tvar
  | .bool => .bool
  | .var x => .var x
  | .arrow t1 t2 => .cont (.prod (cpsType t1) (.cont (cpsType t2)))
  | .all t' => .all (fun T => .cont (.cont (cpsType (t' T))))

theorem cpsSubst {tvar : Type} {t1 : tvar → Ty tvar} {t2 t1' : Ty tvar} :
    Subst t1 t2 t1' →
    PSubst (fun x => cpsType (t1 x)) (cpsType t2) (cpsType t1') := by
  intro hSub
  induction hSub with
  | bool =>
      exact .bool _
  | varEq =>
      exact .varEq _
  | varNeq v t =>
      exact .varNeq v (cpsType t)
  | @arrow t1 t2 t1' t2' t h1 h2 ih1 ih2 =>
      exact .cont (.prod ih1 (.cont ih2))
  | @all t1 t1' t hRec ihRec =>
      refine .all ?_
      intro v
      exact .cont (.cont (ihRec v))

theorem cpsSubst_double_cont {tvar : Type} {t1 : tvar → Ty tvar} {t2 t1' : Ty tvar} :
    Subst t1 t2 t1' →
    PSubst (fun x => .cont (.cont (cpsType (t1 x)))) (cpsType t2) (.cont (.cont (cpsType t1'))) := by
  intro hSub
  exact .cont (.cont (cpsSubst hSub))

mutual
  @[simp] def splice {tvar : Type} {var : PType tvar → Type} {result1 result2 : PType tvar} :
      PTerm var result1 → (var result1 → PTerm var result2) → PTerm var result2
    | .halt v, e2 => e2 v
    | .app f x, _ => .app f x
    | .bind p e, e2 => .bind (splicePrim p e2) (fun x => splice (e x) e2)

  @[simp] def splicePrim {tvar : Type} {var : PType tvar → Type} {result1 result2 : PType tvar}
      {t : PType tvar} :
      PPrimop var result1 t → (var result1 → PTerm var result2) → PPrimop var result2 t
    | .var v, _ => .var v
    | .tru, _ => .tru
    | .fals, _ => .fals
    | .abs e, e2 => .abs (fun x => splice (e x) e2)
    | .pair v1 v2, _ => .pair v1 v2
    | .fst v, _ => .fst v
    | .snd v, _ => .snd v
    | .tApp v t2 hSub, _ => .tApp v t2 hSub
    | .tAbs p', e2 => .tAbs (fun T => splicePrim (p' T) e2)
end

local notation:76 x " <--# " e1 "; " e2 => splice e1 (fun x => e2)

@[simp] def cpsTerm {tvar : Type} {var : PType tvar → Type} :
    {t : Ty tvar} → Term (fun t => var (cpsType t)) t → PTerm var (cpsType t)
  | _, .var v => .halt v
  | _, .tru =>
      x <-# .tru;
      .halt x
  | _, .fals =>
      x <-# .fals;
      .halt x
  | _, .app e1 e2 =>
      f <--# cpsTerm e1;
      x <--# cpsTerm e2;
      k <-# .abs (fun r => .halt r);
      p <-# .pair x k;
      .app f p
  | _, .abs e =>
      f <-# .abs (fun p =>
        x <-# .fst p;
        k <-# .snd p;
        r <--# cpsTerm (e x);
        .app k r);
      .halt f
  | _, .tApp e t2 hSub =>
      f <--# cpsTerm e;
      fi <-# .tApp f (cpsType t2) (cpsSubst_double_cont hSub);
      k <-# .abs (fun r => .halt r);
      .app fi k
  | _, .tAbs e =>
      r <-# .tAbs (fun T =>
        .abs (fun k =>
          v <--# cpsTerm (e T);
          .app k v));
      .halt r

abbrev CpsTyp (T : Typ) : PTyp :=
  fun tvar => cpsType (T tvar)

abbrev CpsTerm {T : Typ} (E : TermClosed T) : PTermClosed (CpsTyp T) :=
  fun tvar var => cpsTerm (var := var) (E tvar (fun t => var (cpsType t)))

end LeanCompiler.SysF.CPSify
