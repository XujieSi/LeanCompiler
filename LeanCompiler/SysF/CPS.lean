namespace LeanCompiler.SysF.CPS

inductive PType (tvar : Type) : Type where
  | bool : PType tvar
  | var : tvar → PType tvar
  | cont : PType tvar → PType tvar
  | prod : PType tvar → PType tvar → PType tvar
  | all : (tvar → PType tvar) → PType tvar

inductive PSubst {tvar : Type} : (tvar → PType tvar) → PType tvar → PType tvar → Prop where
  | bool (t : PType tvar) : PSubst (fun _ => .bool) t .bool
  | varEq (t : PType tvar) : PSubst PType.var t t
  | varNeq (v : tvar) (t : PType tvar) : PSubst (fun _ => .var v) t (.var v)
  | cont {t1 : tvar → PType tvar} {t1' t : PType tvar} :
      PSubst t1 t t1' →
      PSubst (fun v => .cont (t1 v)) t (.cont t1')
  | prod {t1 t2 : tvar → PType tvar} {t1' t2' t : PType tvar} :
      PSubst t1 t t1' →
      PSubst t2 t t2' →
      PSubst (fun v => .prod (t1 v) (t2 v)) t (.prod t1' t2')
  | all {t1 : tvar → tvar → PType tvar} {t1' : tvar → PType tvar} {t : PType tvar} :
      (∀ v', PSubst (fun v => t1 v v') t (t1' v')) →
      PSubst (fun v => .all (t1 v)) t (.all t1')

mutual
  inductive PTerm {tvar : Type} (var : PType tvar → Type) (result : PType tvar) : Type where
    | halt : var result → PTerm var result
    | app : var (.cont t) → var t → PTerm var result
    | bind : PPrimop var result t → (var t → PTerm var result) → PTerm var result

  inductive PPrimop {tvar : Type} (var : PType tvar → Type) (result : PType tvar) : PType tvar → Type where
    | var : var t → PPrimop var result t
    | tru : PPrimop var result .bool
    | fals : PPrimop var result .bool
    | abs : (var t → PTerm var result) → PPrimop var result (.cont t)
    | pair : var t1 → var t2 → PPrimop var result (.prod t1 t2)
    | fst : var (.prod t1 t2) → PPrimop var result t1
    | snd : var (.prod t1 t2) → PPrimop var result t2
    | tApp {t1 : tvar → PType tvar} (v : var (.all t1)) (t2 : PType tvar) {t1' : PType tvar} :
        PSubst t1 t2 t1' →
        PPrimop var result t1'
    | tAbs {t1 : tvar → PType tvar} :
        (∀ v, PPrimop var result (t1 v)) →
        PPrimop var result (.all t1)
end

abbrev PTyp := (tvar : Type) → PType tvar
abbrev PTermClosed (T : PTyp) :=
  (tvar : Type) → (var : PType tvar → Type) → PTerm var (T tvar)

end LeanCompiler.SysF.CPS
