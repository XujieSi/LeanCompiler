import LeanCompiler.Untyped.Closed
import LeanCompiler.Untyped.Flat

namespace LeanCompiler.Untyped.Flatten

open LeanCompiler.Untyped.Closed
open LeanCompiler.Untyped.Flat

@[simp] def lookup (env : List Flat.Var) (n : Nat) : Flat.Var :=
  match Flat.lookup? env n with
  | some v => v
  | none => .Slot 0

@[simp] def flattenP (p : Closed.Primop Nat) (env : List Flat.Var) : Flat.Primop :=
  match p with
  | .Unit => .Unit

  | .Pair x y => .Pair (lookup env x) (lookup env y)
  | .EFst x => .EFst (lookup env x)
  | .ESnd x => .ESnd (lookup env x)

  | .EInl x => .EInl (lookup env x)
  | .EInr x => .EInr (lookup env x)

  | .New x => .New (lookup env x)
  | .Read x => .Read (lookup env x)
  | .Write x y => .Write (lookup env x) (lookup env y)

  | .Const b => .Const b
  | .Eq x y => .Eq (lookup env x) (lookup env y)

partial def flattenE (gbase : Nat) (e : Closed.Exp Nat) (env : List Flat.Var) : Flat.Func :=
  match e with
  | .EHalt x =>
      { nslots := gbase
        body := .EHalt (lookup env x) }
  | .Call f x =>
      { nslots := gbase
        body := .Call (lookup env f) (lookup env x) }
  | .Bind p e' =>
      let er := flattenE (Nat.succ gbase) (e' env.length) (.Slot gbase :: env)
      { nslots := er.nslots
        body := .Assign gbase (flattenP p env) er.body }
  | .ECase x e1 e2 =>
      let er1 := flattenE (Nat.succ gbase) (e1 env.length) (.Slot gbase :: env)
      let er2 := flattenE (Nat.succ er1.nslots) (e2 env.length) (.Slot er1.nslots :: env)
      { nslots := er2.nslots
        body := .ECase (lookup env x) gbase er1.body er1.nslots er2.body }
  | .EUncaught x =>
      { nslots := gbase
        body := .EUncaught (lookup env x) }

@[simp] def funcEnv : Nat → List Flat.Var
  | 0 => []
  | n + 1 => .FuncVar n :: funcEnv n

partial def flattenPr (gf : Nat) (pr : Closed.Prog Nat) : Flat.Prog :=
  match pr with
  | .EBody e =>
      let er := flattenE 0 e (funcEnv gf)
      { funcs := []
        nslots := er.nslots
        body := er.body }
  | .Abs e pr' =>
      let er := flattenE 2 (e (Nat.succ gf) gf) (.Slot 1 :: .Slot 0 :: funcEnv gf)
      let p := flattenPr (Nat.succ gf) (pr' gf)
      { funcs := p.funcs ++ [er]
        nslots := p.nslots
        body := p.body }

def FlattenProg (P : Closed.ProgClosed) : Flat.Prog :=
  flattenPr 0 (P Nat)

-- Placeholder theorem surface.
axiom FlattenProg_correct :
  ∀ (P : Closed.ProgClosed) (r : Flat.Result),
    Flat.evalPr (FlattenProg P) r →
      True

end LeanCompiler.Untyped.Flatten
