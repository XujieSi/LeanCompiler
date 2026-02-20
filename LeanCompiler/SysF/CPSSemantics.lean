import LeanCompiler.SysF.CPSify
import LeanCompiler.SysF.Semantics

namespace LeanCompiler.SysF.CPSSemantics

open LeanCompiler.SysF.Source
open LeanCompiler.SysF.CPS
open LeanCompiler.SysF.CPSify
open LeanCompiler.SysF.Semantics

@[simp] def interpPType (M : Model) : PType M.Ty → M.Ty
  | .bool => M.bool
  | .var v => v
  | .cont t => M.arr (interpPType M t) M.bool
  | .prod t1 t2 => M.prod (interpPType M t1) (interpPType M t2)
  | .all t' => M.all (fun A => interpPType M (t' A))

abbrev CVar (M : Model) (t : PType M.Ty) : Type := M.El (interpPType M t)

theorem interpPType_subst (M : Model) :
    ∀ {t1 : M.Ty → PType M.Ty} {t2 t1' : PType M.Ty},
      PSubst t1 t2 t1' →
      interpPType M (t1 (interpPType M t2)) = interpPType M t1' := by
  intro t1 t2 t1' hSub
  induction hSub with
  | bool =>
      simp [interpPType]
  | varEq =>
      simp [interpPType]
  | varNeq =>
      simp [interpPType]
  | cont h ih =>
      simp [interpPType, ih]
  | prod h1 h2 ih1 ih2 =>
      simp [interpPType, ih1, ih2]
  | all hRec ihRec =>
      rename_i t1fun t1fun' tsub
      have hfun :
          (fun A => interpPType M (t1fun (interpPType M tsub) A)) =
          (fun A => interpPType M (t1fun' A)) := by
        funext A
        exact ihRec A
      exact congrArg M.all hfun

@[simp] noncomputable def interpPTerm (M : Model) :
    {result : PType M.Ty} →
    PTerm (CVar M) result →
    (CVar M result → M.El M.bool) →
    M.El M.bool := by
  intro result e
  let motiveTerm : PTerm (CVar M) result → Sort _ :=
    fun _ => (CVar M result → M.El M.bool) → M.El M.bool
  let motivePrim :
      (t : PType M.Ty) →
      PPrimop (CVar M) result t →
      Sort _ :=
    fun t _ => (CVar M result → M.El M.bool) → CVar M t
  exact
    (PTerm.rec
      (motive_1 := motiveTerm)
      (motive_2 := motivePrim)
      (fun v => fun k => k v)
      (fun {t} (f : CVar M (.cont t)) (x : CVar M t) => fun _ =>
        M.app (a := interpPType M t) (b := M.bool) f x)
      (fun _p e ihp ihe => fun k => ihe (ihp k) k)
      (fun v => fun _ => v)
      (fun _ => M.trueVal)
      (fun _ => M.falseVal)
      (fun e ihe => fun k => M.lam (fun x => ihe x k))
      (fun x y => fun _ => M.pair x y)
      (fun x => fun _ => M.fst x)
      (fun x => fun _ => M.snd x)
      (fun {t1} (v : CVar M (.all t1)) (t2 : PType M.Ty) {t1'} (hSub : PSubst t1 t2 t1') => fun _ =>
        cast (congrArg M.El (interpPType_subst (M := M) (t1 := t1) (t2 := t2) (t1' := t1') hSub))
          (M.tapp (F := fun A => interpPType M (t1 A)) v (interpPType M t2)))
      (fun p ih => fun k => M.tabs (fun T => ih T k))
      e)

@[simp] noncomputable def interpPPrimop (M : Model) :
    {result t : PType M.Ty} →
    PPrimop (CVar M) result t →
    (CVar M result → M.El M.bool) →
    CVar M t := by
  intro result t p
  let motiveTerm : PTerm (CVar M) result → Sort _ :=
    fun _ => (CVar M result → M.El M.bool) → M.El M.bool
  let motivePrim :
      (t : PType M.Ty) →
      PPrimop (CVar M) result t →
      Sort _ :=
    fun t _ => (CVar M result → M.El M.bool) → CVar M t
  exact
    (PPrimop.rec
      (motive_1 := motiveTerm)
      (motive_2 := motivePrim)
      (fun v => fun k => k v)
      (fun {t} (f : CVar M (.cont t)) (x : CVar M t) => fun _ =>
        M.app (a := interpPType M t) (b := M.bool) f x)
      (fun _p e ihp ihe => fun k => ihe (ihp k) k)
      (fun v => fun _ => v)
      (fun _ => M.trueVal)
      (fun _ => M.falseVal)
      (fun e ihe => fun k => M.lam (fun x => ihe x k))
      (fun x y => fun _ => M.pair x y)
      (fun x => fun _ => M.fst x)
      (fun x => fun _ => M.snd x)
      (fun {t1} (v : CVar M (.all t1)) (t2 : PType M.Ty) {t1'} (hSub : PSubst t1 t2 t1') => fun _ =>
        cast (congrArg M.El (interpPType_subst (M := M) (t1 := t1) (t2 := t2) (t1' := t1') hSub))
          (M.tapp (F := fun A => interpPType M (t1 A)) v (interpPType M t2)))
      (fun p ih => fun k => M.tabs (fun T => ih T k))
      p)

class SpliceCorrectness (M : Model) : Prop where
  splice_correct :
    ∀ {result1 result2 : PType M.Ty}
      (e1 : PTerm (CVar M) result1)
      (e2 : CVar M result1 → PTerm (CVar M) result2)
      (k : CVar M result2 → M.El M.bool),
      interpPTerm M (splice e1 e2) k =
        interpPTerm M e1 (fun r => interpPTerm M (e2 r) k)

theorem splice_correct (M : Model) [SpliceCorrectness M] :
    ∀ {result1 result2 : PType M.Ty}
      (e1 : PTerm (CVar M) result1)
      (e2 : CVar M result1 → PTerm (CVar M) result2)
      (k : CVar M result2 → M.El M.bool),
      interpPTerm M (splice e1 e2) k =
        interpPTerm M e1 (fun r => interpPTerm M (e2 r) k) :=
  SpliceCorrectness.splice_correct (M := M)

@[simp] noncomputable def PTermClosed.interp (M : Model) {T : PTyp}
    (E : PTermClosed T)
    (k : CVar M (T M.Ty) → M.El M.bool) : M.El M.bool :=
  interpPTerm M (E M.Ty (CVar M)) k

end LeanCompiler.SysF.CPSSemantics
