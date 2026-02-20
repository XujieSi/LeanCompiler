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

theorem splice_correct (M : Model) :
    ∀ {result1 result2 : PType M.Ty}
      (e1 : PTerm (CVar M) result1)
      (e2 : CVar M result1 → PTerm (CVar M) result2)
      (k : CVar M result2 → M.El M.bool),
      interpPTerm M (splice e1 e2) k =
        interpPTerm M e1 (fun r => interpPTerm M (e2 r) k) := by
  intro result1 result2 e1 e2 k
  let motiveTerm : PTerm (CVar M) result1 → Prop :=
    fun e =>
      ∀ {result2 : PType M.Ty}
        (e2 : CVar M result1 → PTerm (CVar M) result2)
        (k : CVar M result2 → M.El M.bool),
        interpPTerm M (splice e e2) k =
          interpPTerm M e (fun r => interpPTerm M (e2 r) k)
  let motivePrim : (t : PType M.Ty) → PPrimop (CVar M) result1 t → Prop :=
    fun _ p =>
      ∀ {result2 : PType M.Ty}
        (e2 : CVar M result1 → PTerm (CVar M) result2)
        (k : CVar M result2 → M.El M.bool),
        interpPPrimop M (splicePrim p e2) k =
          interpPPrimop M p (fun r => interpPTerm M (e2 r) k)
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
        have hPrim :
            interpPPrimop M (splicePrim p e2) k =
              interpPPrimop M p (fun r => interpPTerm M (e2 r) k) :=
          ihp (result2 := result2) e2 k
        calc
          interpPTerm M (splice (.bind p e) e2) k
              = interpPTerm M (splice (e (interpPPrimop M (splicePrim p e2) k)) e2) k := by
                  rfl
          _ = interpPTerm M (splice (e (interpPPrimop M p (fun r => interpPTerm M (e2 r) k))) e2) k := by
                rw [hPrim]
          _ = interpPTerm M (e (interpPPrimop M p (fun r => interpPTerm M (e2 r) k)))
                (fun r => interpPTerm M (e2 r) k) := by
                exact ihe (interpPPrimop M p (fun r => interpPTerm M (e2 r) k))
                  (result2 := result2) e2 k
          _ = interpPTerm M (.bind p e) (fun r => interpPTerm M (e2 r) k) := by
                rfl)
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
        exact congrArg (fun f => M.lam f) (funext (fun x => ihe x (result2 := result2) e2 k)))
      (fun x y => by
        intro result2 e2 k
        rfl)
      (fun x => by
        intro result2 e2 k
        rfl)
      (fun x => by
        intro result2 e2 k
        rfl)
      (fun {t1} (v : CVar M (.all t1)) (t2 : PType M.Ty) {t1'} (hSub : PSubst t1 t2 t1') => by
        intro result2 e2 k
        rfl)
      (fun p ih => by
        intro result2 e2 k
        exact congrArg (fun f => M.tabs f) (funext (fun T => ih T (result2 := result2) e2 k)))
      e1)
      (e2 := e2) (k := k)

@[simp] noncomputable def PTermClosed.interp (M : Model) {T : PTyp}
    (E : PTermClosed T)
    (k : CVar M (T M.Ty) → M.El M.bool) : M.El M.bool :=
  interpPTerm M (E M.Ty (CVar M)) k

end LeanCompiler.SysF.CPSSemantics
