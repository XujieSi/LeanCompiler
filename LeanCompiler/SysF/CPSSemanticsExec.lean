import LeanCompiler.SysF.CPSSemantics

namespace LeanCompiler.SysF.CPSSemanticsExec

open LeanCompiler.SysF.Source
open LeanCompiler.SysF.CPS
open LeanCompiler.SysF.CPSify
open LeanCompiler.SysF.Semantics
open LeanCompiler.SysF.CPSSemantics (interpPType interpPType_subst CVar)

class DefaultEl (M : Model) : Type where
  default : ∀ t, M.El t

instance (M : Model) [DefaultEl M] (t : M.Ty) : Inhabited (M.El t) :=
  ⟨DefaultEl.default (M := M) t⟩

mutual
  partial def interpPTerm (M : Model) [DefaultEl M] :
      {result : PType M.Ty} →
      PTerm (CVar M) result →
      (CVar M result → M.El M.bool) →
      M.El M.bool
    | _, .halt v, k => k v
    | _, .app (t := t) f x, _ => M.app (a := interpPType M t) (b := M.bool) f x
    | _, .bind p e, k => interpPTerm M (e (interpPPrimop M p k)) k

  partial def interpPPrimop (M : Model) [DefaultEl M] :
      {result t : PType M.Ty} →
      PPrimop (CVar M) result t →
      (CVar M result → M.El M.bool) →
      CVar M t
    | _, _, .var v, _ => v
    | _, _, .tru, _ => M.trueVal
    | _, _, .fals, _ => M.falseVal
    | _, _, .abs e, k => M.lam (fun x => interpPTerm M (e x) k)
    | _, _, .pair x y, _ => M.pair x y
    | _, _, .fst x, _ => M.fst x
    | _, _, .snd x, _ => M.snd x
    | _, _, .tApp (t1 := t1) v t2 (t1' := t1') hSub, _ =>
        cast (congrArg M.El (interpPType_subst (M := M) (t1 := t1) (t2 := t2) (t1' := t1') hSub))
          (M.tapp (F := fun A => interpPType M (t1 A)) v (interpPType M t2))
    | _, _, .tAbs p, k => M.tabs (fun T => interpPPrimop M (p T) k)
end

@[simp] def PTermClosed.interp (M : Model) [DefaultEl M] {T : PTyp}
    (E : PTermClosed T)
    (k : CVar M (T M.Ty) → M.El M.bool) : M.El M.bool :=
  interpPTerm M (E M.Ty (CVar M)) k

end LeanCompiler.SysF.CPSSemanticsExec
