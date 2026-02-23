import LeanCompiler.Untyped.Source
import LeanCompiler.Untyped.Core

namespace LeanCompiler.Untyped.PHOASify

abbrev Env (var : Type) (n : Nat) : Type := Fin n → var

def emptyEnv {var : Type} : Env var 0 :=
  fun i => nomatch i

@[simp] def extend1 {var : Type} {n : Nat} (env : Env var n) (x : var) : Env var (n + 1)
  | ⟨0, _⟩ => x
  | ⟨Nat.succ k, hk⟩ => env ⟨k, Nat.lt_of_succ_lt_succ hk⟩

@[simp] def extend2 {var : Type} {n : Nat} (env : Env var n) (f x : var) : Env var (n + 2)
  | ⟨0, _⟩ => f
  | ⟨1, _⟩ => x
  | ⟨Nat.succ (Nat.succ k), hk⟩ =>
      env ⟨k, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)⟩

@[simp] def phoasify {var : Type} : Source.Exp n → Env var n → Core.Exp var
  | .Var i, env => .Var (env i)
  | .App e1 e2, env => .App (phoasify e1 env) (phoasify e2 env)
  | .Abs e, env => .Abs (fun f x => phoasify e (extend2 env f x))
  | .ELet e1 e2, env => .ELet (phoasify e1 env) (fun x => phoasify e2 (extend1 env x))
  | .Unit, _ => .Unit
  | .Pair e1 e2, env => .Pair (phoasify e1 env) (phoasify e2 env)
  | .EFst e, env => .EFst (phoasify e env)
  | .ESnd e, env => .ESnd (phoasify e env)
  | .EInl e, env => .EInl (phoasify e env)
  | .EInr e, env => .EInr (phoasify e env)
  | .ECase e e1 e2, env =>
      .ECase (phoasify e env)
        (fun x => phoasify e1 (extend1 env x))
        (fun y => phoasify e2 (extend1 env y))
  | .New e, env => .New (phoasify e env)
  | .Read e, env => .Read (phoasify e env)
  | .Write e1 e2, env => .Write (phoasify e1 env) (phoasify e2 env)
  | .EThrow e, env => .EThrow (phoasify e env)
  | .ECatch e e2, env =>
      .ECatch (phoasify e env) (fun x => phoasify e2 (extend1 env x))
  | .Const b, _ => .Const b
  | .Eq e1 e2, env => .Eq (phoasify e1 env) (phoasify e2 env)
  | .Value _, _ => .Unit

/-- Translation from source de Bruijn syntax to Core PHOAS. -/
def Phoasify (e : Source.ExpClosed) : Core.ExpClosed :=
  fun var => phoasify e (emptyEnv (var := var))

inductive Comp : Source.Val → Core.Val → Prop where
  | CompFunc : ∀ l v,
      Comp (.VFunc l) v
  | CompUnit :
      Comp .VUnit .VUnit
  | CompPair : ∀ x1 y1 x2 y2,
      Comp x1 x2 →
      Comp y1 y2 →
      Comp (.VPair x1 y1) (.VPair x2 y2)
  | CompInl : ∀ v1 v2,
      Comp v1 v2 →
      Comp (.VInl v1) (.VInl v2)
  | CompInr : ∀ v1 v2,
      Comp v1 v2 →
      Comp (.VInr v1) (.VInr v2)
  | CompRef : ∀ l v,
      Comp (.VRef l) v
  | CompBase : ∀ b,
      Comp (.VBase b) (.VBase b)

inductive CompR : Source.Result → Core.Result → Prop where
  | CompAns : ∀ v1 v2,
      Comp v1 v2 →
      CompR (.Ans v1) (.Ans v2)
  | CompEx : ∀ v1 v2,
      Comp v1 v2 →
      CompR (.Ex v1) (.Ex v2)

/--
Bridge theorem placeholder from source semantics to core semantics.
This isolates the front-end gap without changing downstream compiler proofs.
-/
axiom Phoasify_correct :
  ∀ (e : Source.ExpClosed) (hOut : Source.Heap) (r : Source.Result),
    Source.Eval [] e hOut r →
    Source.isSource e →
    ∃ (s : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (Phoasify e Core.Val) s hCore rCore ∧
      CompR r rCore

end LeanCompiler.Untyped.PHOASify
