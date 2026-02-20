namespace LeanCompiler.SysF.Source

inductive Ty (tvar : Type) : Type where
  | bool : Ty tvar
  | var : tvar → Ty tvar
  | arrow : Ty tvar → Ty tvar → Ty tvar
  | all : (tvar → Ty tvar) → Ty tvar

infixr:60 " ==> " => Ty.arrow

inductive Subst {tvar : Type} : (tvar → Ty tvar) → Ty tvar → Ty tvar → Prop where
  | bool (t : Ty tvar) : Subst (fun _ => .bool) t .bool
  | varEq (t : Ty tvar) : Subst Ty.var t t
  | varNeq (v : tvar) (t : Ty tvar) : Subst (fun _ => .var v) t (.var v)
  | arrow {t1 t2 : tvar → Ty tvar} {t1' t2' t : Ty tvar} :
      Subst t1 t t1' →
      Subst t2 t t2' →
      Subst (fun v => .arrow (t1 v) (t2 v)) t (.arrow t1' t2')
  | all {t1 : tvar → tvar → Ty tvar} {t1' : tvar → Ty tvar} {t : Ty tvar} :
      (∀ v', Subst (fun v => t1 v v') t (t1' v')) →
      Subst (fun v => .all (t1 v)) t (.all t1')

inductive Term {tvar : Type} (var : Ty tvar → Type) : Ty tvar → Type where
  | var {t : Ty tvar} : var t → Term var t
  | tru : Term var .bool
  | fals : Term var .bool
  | app {t1 t2 : Ty tvar} : Term var (t1 ==> t2) → Term var t1 → Term var t2
  | abs {t1 t2 : Ty tvar} : (var t1 → Term var t2) → Term var (t1 ==> t2)
  | tApp {t1 : tvar → Ty tvar} (e : Term var (.all t1)) (t2 : Ty tvar) {t1' : Ty tvar} :
      Subst t1 t2 t1' →
      Term var t1'
  | tAbs {t1 : tvar → Ty tvar} :
      (∀ v, Term var (t1 v)) →
      Term var (.all t1)

abbrev Typ := (tvar : Type) → Ty tvar
abbrev TermClosed (T : Typ) :=
  (tvar : Type) → (var : Ty tvar → Type) → Term var (T tvar)

end LeanCompiler.SysF.Source
