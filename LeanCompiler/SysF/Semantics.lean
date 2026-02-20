import LeanCompiler.SysF.Source

namespace LeanCompiler.SysF.Semantics

open LeanCompiler.SysF.Source

universe u v

structure Iso (A : Type u) (B : Type v) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

attribute [simp] Iso.left_inv Iso.right_inv

structure Model where
  Ty : Type u
  El : Ty → Type v
  bool : Ty
  arr : Ty → Ty → Ty
  prod : Ty → Ty → Ty
  all : (Ty → Ty) → Ty
  trueVal : El bool
  falseVal : El bool
  arrIso : ∀ {a b : Ty}, Iso (El (arr a b)) (El a → El b)
  prodIso : ∀ {a b : Ty}, Iso (El (prod a b)) (El a × El b)
  allIso : ∀ {F : Ty → Ty}, Iso (El (all F)) (∀ A : Ty, El (F A))

namespace Model

variable (M : Model)

@[simp] def app {a b : M.Ty} (f : M.El (M.arr a b)) (x : M.El a) : M.El b :=
  (M.arrIso (a := a) (b := b)).toFun f x

@[simp] def lam {a b : M.Ty} (f : M.El a → M.El b) : M.El (M.arr a b) :=
  (M.arrIso (a := a) (b := b)).invFun f

@[simp] def tapp {F : M.Ty → M.Ty} (f : M.El (M.all F)) (A : M.Ty) : M.El (F A) :=
  (M.allIso (F := F)).toFun f A

@[simp] def tabs {F : M.Ty → M.Ty} (f : ∀ A : M.Ty, M.El (F A)) : M.El (M.all F) :=
  (M.allIso (F := F)).invFun f

@[simp] def pair {a b : M.Ty} (x : M.El a) (y : M.El b) : M.El (M.prod a b) :=
  (M.prodIso (a := a) (b := b)).invFun (x, y)

@[simp] def fst {a b : M.Ty} (p : M.El (M.prod a b)) : M.El a :=
  ((M.prodIso (a := a) (b := b)).toFun p).1

@[simp] def snd {a b : M.Ty} (p : M.El (M.prod a b)) : M.El b :=
  ((M.prodIso (a := a) (b := b)).toFun p).2

@[simp] theorem app_lam {a b : M.Ty} (f : M.El a → M.El b) (x : M.El a) :
    M.app (M.lam f) x = f x := by
  exact congrArg (fun g => g x) ((M.arrIso (a := a) (b := b)).right_inv f)

@[simp] theorem tapp_tabs {F : M.Ty → M.Ty} (f : ∀ A : M.Ty, M.El (F A)) (A : M.Ty) :
    M.tapp (M.tabs f) A = f A := by
  exact congrArg (fun g => g A) ((M.allIso (F := F)).right_inv f)

@[simp] theorem fst_pair {a b : M.Ty} (x : M.El a) (y : M.El b) :
    M.fst (M.pair x y) = x := by
  exact congrArg Prod.fst ((M.prodIso (a := a) (b := b)).right_inv (x, y))

@[simp] theorem snd_pair {a b : M.Ty} (x : M.El a) (y : M.El b) :
    M.snd (M.pair x y) = y := by
  exact congrArg Prod.snd ((M.prodIso (a := a) (b := b)).right_inv (x, y))

end Model

@[simp] def interpTy (M : Model) : Ty M.Ty → M.Ty
  | .bool => M.bool
  | .var v => v
  | .arrow t1 t2 => M.arr (interpTy M t1) (interpTy M t2)
  | .all t' => M.all (fun A => interpTy M (t' A))

theorem interpTy_subst (M : Model) :
    ∀ {t1 : M.Ty → Ty M.Ty} {t2 t1' : Ty M.Ty},
      Subst t1 t2 t1' →
      interpTy M (t1 (interpTy M t2)) = interpTy M t1' := by
  intro t1 t2 t1' hSub
  induction hSub with
  | bool =>
      simp [interpTy]
  | varEq =>
      simp [interpTy]
  | varNeq =>
      simp [interpTy]
  | arrow h1 h2 ih1 ih2 =>
      simp [interpTy, ih1, ih2]
  | all hRec ihRec =>
      rename_i t1fun t1fun' tsub
      have hfun :
          (fun A => interpTy M (t1fun (interpTy M tsub) A)) =
          (fun A => interpTy M (t1fun' A)) := by
        funext A
        exact ihRec A
      exact congrArg M.all hfun

@[simp] def interpTerm (M : Model) :
    {t : Ty M.Ty} → Term (fun t => M.El (interpTy M t)) t → M.El (interpTy M t)
  | _, .var v => v
  | _, .tru => M.trueVal
  | _, .fals => M.falseVal
  | _, .app e1 e2 => M.app (interpTerm M e1) (interpTerm M e2)
  | _, .abs e => M.lam (fun x => interpTerm M (e x))
  | _, .tApp (t1 := t1) (t1' := t1') e t2 hSub =>
      cast (congrArg M.El (interpTy_subst (M := M) (t1 := t1) (t2 := t2) (t1' := t1') hSub))
        (M.tapp (interpTerm M e) (interpTy M t2))
  | _, .tAbs e => M.tabs (fun A => interpTerm M (e A))

abbrev ClosedTy (M : Model) := Ty M.Ty
abbrev ClosedTerm (M : Model) (t : ClosedTy M) := Term (fun t => M.El (interpTy M t)) t

@[simp] def TermClosed.interp (M : Model) {T : Typ} (E : TermClosed T) :
    M.El (interpTy M (T M.Ty)) :=
  interpTerm M (E M.Ty (fun t => M.El (interpTy M t)))

end LeanCompiler.SysF.Semantics
