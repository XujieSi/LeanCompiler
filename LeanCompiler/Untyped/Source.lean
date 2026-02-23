import LeanCompiler.Untyped.Base

namespace LeanCompiler.Untyped.Source

open LeanCompiler.Untyped.Base

mutual

inductive Exp : Nat → Type where
  | Var : Fin n → Exp n
  | App : Exp n → Exp n → Exp n
  | Abs : Exp (n + 2) → Exp n
  | ELet : Exp n → Exp (n + 1) → Exp n
  | Unit : Exp n
  | Pair : Exp n → Exp n → Exp n
  | EFst : Exp n → Exp n
  | ESnd : Exp n → Exp n
  | EInl : Exp n → Exp n
  | EInr : Exp n → Exp n
  | ECase : Exp n → Exp (n + 1) → Exp (n + 1) → Exp n
  | New : Exp n → Exp n
  | Read : Exp n → Exp n
  | Write : Exp n → Exp n → Exp n
  | EThrow : Exp n → Exp n
  | ECatch : Exp n → Exp (n + 1) → Exp n
  | Const : Base → Exp n
  | Eq : Exp n → Exp n → Exp n
  | Value : Val → Exp n
  deriving Repr, DecidableEq

inductive Val : Type where
  | VFunc : Exp 2 → Val
  | VUnit : Val
  | VPair : Val → Val → Val
  | VInl : Val → Val
  | VInr : Val → Val
  | VRef : Nat → Val
  | VBase : Base → Val
  deriving Repr, DecidableEq

end

abbrev ExpClosed : Type := Exp 0
abbrev Heap : Type := List Val

inductive Result : Type where
  | Ans : Val → Result
  | Ex : Val → Result
  deriving Repr, DecidableEq

@[simp] def liftRen1 {n m : Nat} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1)
  | ⟨0, _⟩ => ⟨0, Nat.succ_pos m⟩
  | ⟨Nat.succ k, hk⟩ =>
      Fin.succ (ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

@[simp] def liftRen2 {n m : Nat} (ρ : Fin n → Fin m) : Fin (n + 2) → Fin (m + 2)
  | ⟨0, _⟩ => ⟨0, Nat.succ_pos (m + 1)⟩
  | ⟨1, _⟩ => ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩
  | ⟨Nat.succ (Nat.succ k), hk⟩ =>
      Fin.succ (Fin.succ (ρ ⟨k, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)⟩))

@[simp] def rename {n m : Nat} (ρ : Fin n → Fin m) : Exp n → Exp m
  | .Var i => .Var (ρ i)
  | .App e1 e2 => .App (rename ρ e1) (rename ρ e2)
  | .Abs e => .Abs (rename (liftRen2 ρ) e)
  | .ELet e1 e2 => .ELet (rename ρ e1) (rename (liftRen1 ρ) e2)
  | .Unit => .Unit
  | .Pair e1 e2 => .Pair (rename ρ e1) (rename ρ e2)
  | .EFst e => .EFst (rename ρ e)
  | .ESnd e => .ESnd (rename ρ e)
  | .EInl e => .EInl (rename ρ e)
  | .EInr e => .EInr (rename ρ e)
  | .ECase e e1 e2 => .ECase (rename ρ e) (rename (liftRen1 ρ) e1) (rename (liftRen1 ρ) e2)
  | .New e => .New (rename ρ e)
  | .Read e => .Read (rename ρ e)
  | .Write e1 e2 => .Write (rename ρ e1) (rename ρ e2)
  | .EThrow e => .EThrow (rename ρ e)
  | .ECatch e e2 => .ECatch (rename ρ e) (rename (liftRen1 ρ) e2)
  | .Const b => .Const b
  | .Eq e1 e2 => .Eq (rename ρ e1) (rename ρ e2)
  | .Value v => .Value v

@[simp] def shift2 {m : Nat} : Fin m → Fin (m + 2) :=
  fun i => Fin.succ (Fin.succ i)

@[simp] def liftSub1 {n m : Nat} (σ : Fin n → Exp m) : Fin (n + 1) → Exp (m + 1)
  | ⟨0, _⟩ => .Var ⟨0, Nat.succ_pos m⟩
  | ⟨Nat.succ k, hk⟩ =>
      rename Fin.succ (σ ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

@[simp] def liftSub2 {n m : Nat} (σ : Fin n → Exp m) : Fin (n + 2) → Exp (m + 2)
  | ⟨0, _⟩ => .Var ⟨0, Nat.succ_pos (m + 1)⟩
  | ⟨1, _⟩ => .Var ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩
  | ⟨Nat.succ (Nat.succ k), hk⟩ =>
      rename shift2 (σ ⟨k, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)⟩)

@[simp] def substExp {n m : Nat} (σ : Fin n → Exp m) : Exp n → Exp m
  | .Var i => σ i
  | .App e1 e2 => .App (substExp σ e1) (substExp σ e2)
  | .Abs e => .Abs (substExp (liftSub2 σ) e)
  | .ELet e1 e2 => .ELet (substExp σ e1) (substExp (liftSub1 σ) e2)
  | .Unit => .Unit
  | .Pair e1 e2 => .Pair (substExp σ e1) (substExp σ e2)
  | .EFst e => .EFst (substExp σ e)
  | .ESnd e => .ESnd (substExp σ e)
  | .EInl e => .EInl (substExp σ e)
  | .EInr e => .EInr (substExp σ e)
  | .ECase e e1 e2 => .ECase (substExp σ e) (substExp (liftSub1 σ) e1) (substExp (liftSub1 σ) e2)
  | .New e => .New (substExp σ e)
  | .Read e => .Read (substExp σ e)
  | .Write e1 e2 => .Write (substExp σ e1) (substExp σ e2)
  | .EThrow e => .EThrow (substExp σ e)
  | .ECatch e e2 => .ECatch (substExp σ e) (substExp (liftSub1 σ) e2)
  | .Const b => .Const b
  | .Eq e1 e2 => .Eq (substExp σ e1) (substExp σ e2)
  | .Value v => .Value v

/-- Substitute the newest variable in an expression with a source value. -/
@[simp] def subst {n : Nat} (e : Exp (n + 1)) (v : Val) : Exp n :=
  substExp
    (fun
      | ⟨0, _⟩ => .Value v
      | ⟨Nat.succ k, hk⟩ => .Var ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
    e

@[simp] def updateAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: updateAt xs n v

@[simp] def lookup? {α : Type} (xs : List α) (n : Nat) : Option α :=
  xs[n]?

inductive Eval : Heap → ExpClosed → Heap → Result → Prop where
  | EvalApp : ∀ e1 e2 h1 h2 f h3 v1 h4 v2,
      Eval h1 e1 h2 (.Ans (.VFunc f)) →
      Eval h2 e2 h3 (.Ans v1) →
      Eval h3 (subst (subst f (.VFunc f)) v1) h4 v2 →
      Eval h1 (.App e1 e2) h4 v2
  | EvalAppEx1 : ∀ e1 e2 h1 h2 v,
      Eval h1 e1 h2 (.Ex v) →
      Eval h1 (.App e1 e2) h2 (.Ex v)
  | EvalAppEx2 : ∀ e1 e2 h1 h2 f h3 v,
      Eval h1 e1 h2 (.Ans (.VFunc f)) →
      Eval h2 e2 h3 (.Ex v) →
      Eval h1 (.App e1 e2) h3 (.Ex v)

  | EvalAbs : ∀ h e1,
      Eval h (.Abs e1) h (.Ans (.VFunc e1))

  | EvalLet : ∀ h1 e1 h2 v h3 e2 r,
      Eval h1 e1 h2 (.Ans v) →
      Eval h2 (subst e2 v) h3 r →
      Eval h1 (.ELet e1 e2) h3 r
  | EvalLetEx : ∀ h1 e1 h2 v e2,
      Eval h1 e1 h2 (.Ex v) →
      Eval h1 (.ELet e1 e2) h2 (.Ex v)

  | EvalUnit : ∀ h,
      Eval h .Unit h (.Ans .VUnit)

  | EvalPair : ∀ h1 e1 h2 v1 e2 h3 v2,
      Eval h1 e1 h2 (.Ans v1) →
      Eval h2 e2 h3 (.Ans v2) →
      Eval h1 (.Pair e1 e2) h3 (.Ans (.VPair v1 v2))
  | EvalPairEx1 : ∀ h1 e1 h2 v e2,
      Eval h1 e1 h2 (.Ex v) →
      Eval h1 (.Pair e1 e2) h2 (.Ex v)
  | EvalPairEx2 : ∀ h1 e1 h2 v1 e2 h3 v2,
      Eval h1 e1 h2 (.Ans v1) →
      Eval h2 e2 h3 (.Ex v2) →
      Eval h1 (.Pair e1 e2) h3 (.Ex v2)

  | EvalFst : ∀ h1 e h2 v1 v2,
      Eval h1 e h2 (.Ans (.VPair v1 v2)) →
      Eval h1 (.EFst e) h2 (.Ans v1)
  | EvalFstEx : ∀ h1 e h2 v,
      Eval h1 e h2 (.Ex v) →
      Eval h1 (.EFst e) h2 (.Ex v)
  | EvalSnd : ∀ h1 e h2 v1 v2,
      Eval h1 e h2 (.Ans (.VPair v1 v2)) →
      Eval h1 (.ESnd e) h2 (.Ans v2)
  | EvalSndEx : ∀ h1 e h2 v,
      Eval h1 e h2 (.Ex v) →
      Eval h1 (.ESnd e) h2 (.Ex v)

  | EvalInl : ∀ h1 e h2 v,
      Eval h1 e h2 (.Ans v) →
      Eval h1 (.EInl e) h2 (.Ans (.VInl v))
  | EvalInlEx : ∀ h1 e h2 v,
      Eval h1 e h2 (.Ex v) →
      Eval h1 (.EInl e) h2 (.Ex v)
  | EvalInr : ∀ h1 e h2 v,
      Eval h1 e h2 (.Ans v) →
      Eval h1 (.EInr e) h2 (.Ans (.VInr v))
  | EvalInrEx : ∀ h1 e h2 v,
      Eval h1 e h2 (.Ex v) →
      Eval h1 (.EInr e) h2 (.Ex v)

  | EvalCaseL : ∀ h1 e e1 e2 h2 v h3 r,
      Eval h1 e h2 (.Ans (.VInl v)) →
      Eval h2 (subst e1 v) h3 r →
      Eval h1 (.ECase e e1 e2) h3 r
  | EvalCaseR : ∀ h1 e e1 e2 h2 v h3 r,
      Eval h1 e h2 (.Ans (.VInr v)) →
      Eval h2 (subst e2 v) h3 r →
      Eval h1 (.ECase e e1 e2) h3 r
  | EvalCaseEx : ∀ h1 e e1 e2 h2 v,
      Eval h1 e h2 (.Ex v) →
      Eval h1 (.ECase e e1 e2) h2 (.Ex v)

  | EvalNew : ∀ h1 e h2 v,
      Eval h1 e h2 (.Ans v) →
      Eval h1 (.New e) (v :: h2) (.Ans (.VRef h2.length))
  | EvalNewEx : ∀ h1 e h2 v,
      Eval h1 e h2 (.Ex v) →
      Eval h1 (.New e) h2 (.Ex v)

  | EvalRead : ∀ h1 e h2 r v,
      Eval h1 e h2 (.Ans (.VRef r)) →
      lookup? h2 r = some v →
      Eval h1 (.Read e) h2 (.Ans v)
  | EvalReadEx : ∀ h1 e h2 v,
      Eval h1 e h2 (.Ex v) →
      Eval h1 (.Read e) h2 (.Ex v)

  | EvalWrite : ∀ h1 e1 h2 e2 r h3 v,
      Eval h1 e1 h2 (.Ans (.VRef r)) →
      Eval h2 e2 h3 (.Ans v) →
      Eval h1 (.Write e1 e2) (updateAt h3 r v) (.Ans .VUnit)
  | EvalWriteEx1 : ∀ h1 e1 h2 e2 v,
      Eval h1 e1 h2 (.Ex v) →
      Eval h1 (.Write e1 e2) h2 (.Ex v)
  | EvalWriteEx2 : ∀ h1 e1 h2 e2 r h3 v,
      Eval h1 e1 h2 (.Ans (.VRef r)) →
      Eval h2 e2 h3 (.Ex v) →
      Eval h1 (.Write e1 e2) h3 (.Ex v)

  | EvalThrow : ∀ h1 e1 h2 v,
      Eval h1 e1 h2 (.Ans v) →
      Eval h1 (.EThrow e1) h2 (.Ex v)
  | EvalThrowEx : ∀ h1 e1 h2 v,
      Eval h1 e1 h2 (.Ex v) →
      Eval h1 (.EThrow e1) h2 (.Ex v)

  | EvalCatch : ∀ h1 e1 h2 v e2,
      Eval h1 e1 h2 (.Ans v) →
      Eval h1 (.ECatch e1 e2) h2 (.Ans v)
  | EvalCatchEx : ∀ h1 e1 h2 v e2 h3 r,
      Eval h1 e1 h2 (.Ex v) →
      Eval h2 (subst e2 v) h3 r →
      Eval h1 (.ECatch e1 e2) h3 r

  | EvalConst : ∀ h b,
      Eval h (.Const b) h (.Ans (.VBase b))

  | EvalEqT : ∀ e1 e2 h1 h2 b h3,
      Eval h1 e1 h2 (.Ans (.VBase b)) →
      Eval h2 e2 h3 (.Ans (.VBase b)) →
      Eval h1 (.Eq e1 e2) h3 (.Ans (.VInr .VUnit))
  | EvalEqF : ∀ e1 e2 h1 h2 b1 h3 b2,
      Eval h1 e1 h2 (.Ans (.VBase b1)) →
      Eval h2 e2 h3 (.Ans (.VBase b2)) →
      b1 ≠ b2 →
      Eval h1 (.Eq e1 e2) h3 (.Ans (.VInl .VUnit))
  | EvalEqEx1 : ∀ h1 e1 h2 e2 v,
      Eval h1 e1 h2 (.Ex v) →
      Eval h1 (.Eq e1 e2) h2 (.Ex v)
  | EvalEqEx2 : ∀ h1 e1 h2 e2 b h3 v,
      Eval h1 e1 h2 (.Ans (.VBase b)) →
      Eval h2 e2 h3 (.Ex v) →
      Eval h1 (.Eq e1 e2) h3 (.Ex v)

  | EvalValue : ∀ h v,
      Eval h (.Value v) h (.Ans v)

@[simp] def isSource : Exp n → Prop
  | .Var _ => True
  | .App e1 e2 => isSource e1 ∧ isSource e2
  | .Abs e => isSource e
  | .ELet e1 e2 => isSource e1 ∧ isSource e2
  | .Unit => True
  | .Pair e1 e2 => isSource e1 ∧ isSource e2
  | .EFst e => isSource e
  | .ESnd e => isSource e
  | .EInl e => isSource e
  | .EInr e => isSource e
  | .ECase e1 e2 e3 => isSource e1 ∧ isSource e2 ∧ isSource e3
  | .New e => isSource e
  | .Read e => isSource e
  | .Write e1 e2 => isSource e1 ∧ isSource e2
  | .EThrow e => isSource e
  | .ECatch e1 e2 => isSource e1 ∧ isSource e2
  | .Const _ => True
  | .Eq e1 e2 => isSource e1 ∧ isSource e2
  | .Value _ => False

end LeanCompiler.Untyped.Source
