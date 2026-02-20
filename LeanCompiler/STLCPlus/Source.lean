namespace LeanCompiler.STLCPlus.Source

inductive Ty : Type where
  | bool : Ty
  | arrow : Ty → Ty → Ty
  | unit : Ty
  | prod : Ty → Ty → Ty
  | sum : Ty → Ty → Ty
  | nat : Ty
  | list : Ty → Ty
  deriving DecidableEq, Repr

infixr:60 " ==> " => Ty.arrow

@[simp] def Ty.denote : Ty → Type
  | .bool => Bool
  | .arrow t1 t2 => Ty.denote t1 → Ty.denote t2
  | .unit => PUnit
  | .prod t1 t2 => Ty.denote t1 × Ty.denote t2
  | .sum t1 t2 => Sum (Ty.denote t1) (Ty.denote t2)
  | .nat => Nat
  | .list t => List (Ty.denote t)

inductive Term (var : Ty → Type) : Ty → Type where
  | var : var t → Term var t
  | tru : Term var .bool
  | fals : Term var .bool
  | app : Term var (t1 ==> t2) → Term var t1 → Term var t2
  | abs : (var t1 → Term var t2) → Term var (t1 ==> t2)
  | unitIntro : Term var .unit
  | pair : Term var t1 → Term var t2 → Term var (.prod t1 t2)
  | fst : Term var (.prod t1 t2) → Term var t1
  | snd : Term var (.prod t1 t2) → Term var t2
  | inl : Term var t1 → Term var (.sum t1 t2)
  | inr : Term var t2 → Term var (.sum t1 t2)
  | case : Term var (.sum t1 t2) →
      (var t1 → Term var t) → (var t2 → Term var t) → Term var t
  | zero : Term var .nat
  | succ : Term var .nat → Term var .nat
  | natCase : Term var .nat → Term var t → (var .nat → Term var t) → Term var t
  | nil : Term var (.list t)
  | cons : Term var t → Term var (.list t) → Term var (.list t)
  | fold : Term var ((tls ==> tst ==> tst) ==> tst ==> .list tls ==> tst)

abbrev TermClosed (t : Ty) := (var : Ty → Type) → Term var t

@[simp] def foldStep {a b : Type} (f : a → b → b) (st : b) (xs : List a) : b :=
  xs.foldl (fun acc x => f x acc) st

@[simp] def Term.denote : {t : Ty} → Term Ty.denote t → Ty.denote t
  | _, .var v => v
  | _, .tru => true
  | _, .fals => false
  | _, .app e1 e2 => (Term.denote e1) (Term.denote e2)
  | _, .abs e => fun x => Term.denote (e x)
  | _, .unitIntro => PUnit.unit
  | _, .pair e1 e2 => (Term.denote e1, Term.denote e2)
  | _, .fst e => (Term.denote e).1
  | _, .snd e => (Term.denote e).2
  | _, .inl e => Sum.inl (Term.denote e)
  | _, .inr e => Sum.inr (Term.denote e)
  | _, .case e e1 e2 =>
      match Term.denote e with
      | .inl x => Term.denote (e1 x)
      | .inr y => Term.denote (e2 y)
  | _, .zero => Nat.zero
  | _, .succ e => Nat.succ (Term.denote e)
  | _, .natCase e e1 e2 =>
      match Term.denote e with
      | Nat.zero => Term.denote e1
      | Nat.succ n => Term.denote (e2 n)
  | _, .nil => []
  | _, .cons h t => Term.denote h :: Term.denote t
  | _, .fold => fun f s xs => foldStep f s xs

@[simp] def TermClosed.denote {t : Ty} (e : TermClosed t) : Ty.denote t :=
  Term.denote (e Ty.denote)

structure VarPair (var1 var2 : Ty → Type) where
  t : Ty
  v1 : var1 t
  v2 : var2 t

abbrev Ctxt (var1 var2 : Ty → Type) : Type := List (VarPair var1 var2)

@[simp] def mkPair {var1 var2 : Ty → Type} {t : Ty} (v1 : var1 t) (v2 : var2 t) :
    VarPair var1 var2 :=
  ⟨t, v1, v2⟩

inductive TermEquiv {var1 var2 : Ty → Type} :
    Ctxt var1 var2 → {t : Ty} → Term var1 t → Term var2 t → Prop where
  | var {G t} {v1 : var1 t} {v2 : var2 t} :
      mkPair v1 v2 ∈ G →
      TermEquiv G (.var v1) (.var v2)
  | tru {G} :
      TermEquiv G (.tru (var := var1)) (.tru (var := var2))
  | fals {G} :
      TermEquiv G (.fals (var := var1)) (.fals (var := var2))
  | app {G t1 t2}
      {f1 : Term var1 (t1 ==> t2)} {x1 : Term var1 t1}
      {f2 : Term var2 (t1 ==> t2)} {x2 : Term var2 t1} :
      TermEquiv G f1 f2 →
      TermEquiv G x1 x2 →
      TermEquiv G (.app f1 x1) (.app f2 x2)
  | abs {G t1 t2} {f1 : var1 t1 → Term var1 t2} {f2 : var2 t1 → Term var2 t2} :
      (∀ v1 v2, TermEquiv (mkPair v1 v2 :: G) (f1 v1) (f2 v2)) →
      TermEquiv G (.abs f1) (.abs f2)
  | unitIntro {G} :
      TermEquiv G (.unitIntro (var := var1)) (.unitIntro (var := var2))
  | pair {G t1 t2}
      {x1 : Term var1 t1} {y1 : Term var1 t2}
      {x2 : Term var2 t1} {y2 : Term var2 t2} :
      TermEquiv G x1 x2 →
      TermEquiv G y1 y2 →
      TermEquiv G (.pair x1 y1) (.pair x2 y2)
  | fst {G t1 t2}
      {e1 : Term var1 (.prod t1 t2)} {e2 : Term var2 (.prod t1 t2)} :
      TermEquiv G e1 e2 →
      TermEquiv G (.fst e1) (.fst e2)
  | snd {G t1 t2}
      {e1 : Term var1 (.prod t1 t2)} {e2 : Term var2 (.prod t1 t2)} :
      TermEquiv G e1 e2 →
      TermEquiv G (.snd e1) (.snd e2)
  | inl {G t1 t2}
      {e1 : Term var1 t1} {e2 : Term var2 t1} :
      TermEquiv G e1 e2 →
      TermEquiv G (.inl (t2 := t2) e1) (.inl (t2 := t2) e2)
  | inr {G t1 t2}
      {e1 : Term var1 t2} {e2 : Term var2 t2} :
      TermEquiv G e1 e2 →
      TermEquiv G (.inr (t1 := t1) e1) (.inr (t1 := t1) e2)
  | case {G t1 t2 t}
      {e1 : Term var1 (.sum t1 t2)} {e2 : Term var2 (.sum t1 t2)}
      {e11 : var1 t1 → Term var1 t} {e12 : var2 t1 → Term var2 t}
      {e21 : var1 t2 → Term var1 t} {e22 : var2 t2 → Term var2 t} :
      TermEquiv G e1 e2 →
      (∀ v1 v2, TermEquiv (mkPair v1 v2 :: G) (e11 v1) (e12 v2)) →
      (∀ v1 v2, TermEquiv (mkPair v1 v2 :: G) (e21 v1) (e22 v2)) →
      TermEquiv G (.case e1 e11 e21) (.case e2 e12 e22)
  | zero {G} :
      TermEquiv G (.zero (var := var1)) (.zero (var := var2))
  | succ {G}
      {e1 : Term var1 .nat} {e2 : Term var2 .nat} :
      TermEquiv G e1 e2 →
      TermEquiv G (.succ e1) (.succ e2)
  | natCase {G t}
      {e1 : Term var1 .nat} {e2 : Term var2 .nat}
      {e11 : Term var1 t} {e12 : Term var2 t}
      {e21 : var1 .nat → Term var1 t} {e22 : var2 .nat → Term var2 t} :
      TermEquiv G e1 e2 →
      TermEquiv G e11 e12 →
      (∀ v1 v2, TermEquiv (mkPair v1 v2 :: G) (e21 v1) (e22 v2)) →
      TermEquiv G (.natCase e1 e11 e21) (.natCase e2 e12 e22)
  | nil {G t} :
      TermEquiv G (.nil (var := var1) (t := t)) (.nil (var := var2) (t := t))
  | cons {G t}
      {h1 : Term var1 t} {h2 : Term var2 t}
      {t1 : Term var1 (.list t)} {t2 : Term var2 (.list t)} :
      TermEquiv G h1 h2 →
      TermEquiv G t1 t2 →
      TermEquiv G (.cons h1 t1) (.cons h2 t2)
  | fold {G tst tls} :
      TermEquiv G
        (.fold (var := var1) (tst := tst) (tls := tls))
        (.fold (var := var2) (tst := tst) (tls := tls))

class TermParametricity : Prop where
  closed :
    ∀ {t : Ty} (E : TermClosed t) (var1 var2 : Ty → Type),
      TermEquiv ([] : Ctxt var1 var2) (E var1) (E var2)

theorem termEquivClosed [TermParametricity] :
  ∀ {t : Ty} (E : TermClosed t) (var1 var2 : Ty → Type),
    TermEquiv ([] : Ctxt var1 var2) (E var1) (E var2) :=
  TermParametricity.closed

end LeanCompiler.STLCPlus.Source
