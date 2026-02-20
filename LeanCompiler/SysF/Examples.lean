import LeanCompiler.SysF.CPSSemantics

namespace LeanCompiler.SysF.Examples

open LeanCompiler.SysF.Source
open LeanCompiler.SysF.CPS
open LeanCompiler.SysF.CPSify
open LeanCompiler.SysF.Semantics
open LeanCompiler.SysF.CPSSemantics

abbrev IdentTy : Typ :=
  fun tvar => Ty.all (fun T : tvar => Ty.arrow (Ty.var T) (Ty.var T))

def ident : TermClosed IdentTy :=
  fun _ _ => .tAbs (fun _ => .abs (fun x => .var x))

theorem ident_subst {tvar : Type} (t : Ty tvar) :
    Subst (fun T : tvar => Ty.arrow (Ty.var T) (Ty.var T)) t (Ty.arrow t t) := by
  exact .arrow (.varEq t) (.varEq t)

def identOnTrue : TermClosed (fun _ => Ty.bool) :=
  fun tvar var =>
    .app
      (.tApp (e := ident tvar var) Ty.bool (ident_subst (tvar := tvar) Ty.bool))
      .tru

def identOnFalse : TermClosed (fun _ => Ty.bool) :=
  fun tvar var =>
    .app
      (.tApp (e := ident tvar var) Ty.bool (ident_subst (tvar := tvar) Ty.bool))
      .fals

abbrev NatTy : Typ :=
  fun tvar => Ty.all (fun T : tvar => Ty.arrow (Ty.var T) (Ty.arrow (Ty.arrow (Ty.var T) (Ty.var T)) (Ty.var T)))

def zero : TermClosed NatTy :=
  fun _ _ => .tAbs (fun _ => .abs (fun z => .abs (fun _o => .var z)))

theorem nat_subst {tvar : Type} (t : Ty tvar) :
    Subst
      (fun T : tvar => Ty.arrow (Ty.var T) (Ty.arrow (Ty.arrow (Ty.var T) (Ty.var T)) (Ty.var T)))
      t
      (Ty.arrow t (Ty.arrow (Ty.arrow t t) t)) := by
  exact .arrow (.varEq t) (.arrow (.arrow (.varEq t) (.varEq t)) (.varEq t))

def succ : TermClosed (fun tvar => Ty.arrow (NatTy tvar) (NatTy tvar)) :=
  fun tvar _ =>
    .abs (fun n =>
      .tAbs (fun T =>
        .abs (fun z =>
          .abs (fun o =>
            .app (.var o)
              (.app
                (.app
                  (.tApp (e := .var n) (.var T) (nat_subst (tvar := tvar) (.var T)))
                  (.var z))
                (.var o))))))

def zeroAtBoolFalse : TermClosed (fun _ => Ty.bool) :=
  fun tvar var =>
    .app
      (.app
        (.tApp (e := zero tvar var) Ty.bool (nat_subst (tvar := tvar) Ty.bool))
        .tru)
      (.abs (fun _ => .fals))

def succZeroAtBoolFalse : TermClosed (fun _ => Ty.bool) :=
  fun tvar var =>
    .app
      (.app
        (.tApp
          (e := .app (succ tvar var) (zero tvar var))
          Ty.bool
          (nat_subst (tvar := tvar) Ty.bool))
        .tru)
      (.abs (fun _ => .fals))

def succZeroAtBoolId : TermClosed (fun _ => Ty.bool) :=
  fun tvar var =>
    .app
      (.app
        (.tApp
          (e := .app (succ tvar var) (zero tvar var))
          Ty.bool
          (nat_subst (tvar := tvar) Ty.bool))
        .tru)
      (.abs (fun x => .var x))

theorem ident_source_true (M : Model) :
    TermClosed.interp M identOnTrue = M.trueVal := by
  simp [TermClosed.interp, identOnTrue, ident]

theorem ident_source_false (M : Model) :
    TermClosed.interp M identOnFalse = M.falseVal := by
  simp [TermClosed.interp, identOnFalse, ident]

theorem zero_source_correct (M : Model) :
    TermClosed.interp M zeroAtBoolFalse = M.trueVal := by
  simp [TermClosed.interp, zeroAtBoolFalse, zero]

theorem succ_source_false (M : Model) :
    TermClosed.interp M succZeroAtBoolFalse = M.falseVal := by
  simp [TermClosed.interp, succZeroAtBoolFalse, succ, zero]

theorem succ_source_true (M : Model) :
    TermClosed.interp M succZeroAtBoolId = M.trueVal := by
  simp [TermClosed.interp, succZeroAtBoolId, succ, zero]

theorem ident_cps_true (M : Model) :
    PTermClosed.interp M (CpsTerm identOnTrue) (fun x => x) = M.trueVal := by
  simp [PTermClosed.interp, CpsTerm, identOnTrue, ident]

theorem ident_cps_false (M : Model) :
    PTermClosed.interp M (CpsTerm identOnFalse) (fun x => x) = M.falseVal := by
  simp [PTermClosed.interp, CpsTerm, identOnFalse, ident]

theorem zero_cps_correct (M : Model) :
    PTermClosed.interp M (CpsTerm zeroAtBoolFalse) (fun x => x) = M.trueVal := by
  simp [PTermClosed.interp, CpsTerm, zeroAtBoolFalse, zero]

theorem succ_cps_false (M : Model) :
    PTermClosed.interp M (CpsTerm succZeroAtBoolFalse) (fun x => x) = M.falseVal := by
  simp [PTermClosed.interp, CpsTerm, succZeroAtBoolFalse, succ, zero]

theorem succ_cps_true (M : Model) :
    PTermClosed.interp M (CpsTerm succZeroAtBoolId) (fun x => x) = M.trueVal := by
  simp [PTermClosed.interp, CpsTerm, succZeroAtBoolId, succ, zero]

end LeanCompiler.SysF.Examples
