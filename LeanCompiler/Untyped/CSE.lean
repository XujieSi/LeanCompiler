import LeanCompiler.Untyped.Closed

namespace LeanCompiler.Untyped.CSE

open LeanCompiler.Untyped.Closed

inductive SVal : Type where
  | SVar : Nat → SVal
  | SUnit : SVal
  | SPair : SVal → SVal → SVal
  | SInl : SVal → SVal
  | SInr : SVal → SVal
  | SBase : LeanCompiler.Untyped.Base.Base → SVal
  deriving DecidableEq, Repr

def csePrimop {var : Type} (p : Closed.Primop (var × SVal)) : Closed.Primop var × Option SVal :=
  match p with
  | .Unit => (.Unit, some .SUnit)

  | .Pair x1 x2 => (.Pair x1.1 x2.1, some (.SPair x1.2 x2.2))
  | .EFst x =>
      (.EFst x.1,
        match x.2 with
        | .SPair sv _ => some sv
        | _ => none)
  | .ESnd x =>
      (.ESnd x.1,
        match x.2 with
        | .SPair _ sv => some sv
        | _ => none)

  | .EInl x => (.EInl x.1, some (.SInl x.2))
  | .EInr x => (.EInr x.1, some (.SInr x.2))

  | .New x => (.New x.1, none)
  | .Read x => (.Read x.1, none)
  | .Write x1 x2 => (.Write x1.1 x2.1, none)

  | .Const b => (.Const b, some (.SBase b))
  | .Eq x1 x2 => (.Eq x1.1 x2.1, none)

@[simp] def lookup {var : Type} (sv : SVal) : List (var × SVal) → Option var
  | [] => none
  | (x, sv') :: xs =>
      if sv' = sv then
        some x
      else
        lookup sv xs

partial def cseExp {var : Type} (e : Closed.Exp (var × SVal)) (xs : List (var × SVal)) : Closed.Exp var :=
  match e with
  | .EHalt x => .EHalt x.1
  | .EUncaught x => .EUncaught x.1

  | .Call f x => .Call f.1 x.1

  | .Bind p e' =>
      let (p', svo) := csePrimop p
      match svo with
      | none =>
          .Bind p' (fun x =>
            let x' : var × SVal := (x, .SVar xs.length)
            cseExp (e' x') (x' :: xs))
      | some sv =>
          match lookup sv xs with
          | none =>
              .Bind p' (fun x =>
                let x' : var × SVal := (x, sv)
                cseExp (e' x') (x' :: xs))
          | some x' =>
              cseExp (e' (x', sv)) xs

  | .ECase x e1 e2 =>
      let default :=
        .ECase x.1
          (fun y =>
            let y' : var × SVal := (y, .SVar xs.length)
            cseExp (e1 y') (y' :: xs))
          (fun y =>
            let y' : var × SVal := (y, .SVar xs.length)
            cseExp (e2 y') (y' :: xs))
      match x.2 with
      | .SInl sv =>
          match lookup sv xs with
          | none => default
          | some x' => cseExp (e1 (x', sv)) xs
      | .SInr sv =>
          match lookup sv xs with
          | none => default
          | some x' => cseExp (e2 (x', sv)) xs
      | _ => default

partial def cseProg {var : Type} (pr : Closed.Prog (var × SVal)) (xs : List (var × SVal)) : Closed.Prog var :=
  match pr with
  | .Abs e pr' =>
      .Abs
        (fun F x =>
          let x' : var × SVal := (x, .SVar xs.length)
          let F' : var × SVal := (F, .SVar (Nat.succ xs.length))
          cseExp (e F' x') (F' :: x' :: xs))
        (fun f =>
          let f' : var × SVal := (f, .SVar xs.length)
          cseProg (pr' f') (f' :: xs))
  | .EBody e =>
      .EBody (cseExp e xs)

def CseProg (Pr : Closed.ProgClosed) : Closed.ProgClosed :=
  fun var => cseProg (Pr (var × SVal)) []

-- Placeholder theorem surface.
axiom CseProg_correct :
  ∀ (Pr : Closed.ProgClosed) (r : Closed.Result),
    Closed.EvalPr [] (Pr Closed.Val) r →
      Closed.EvalPr [] (CseProg Pr Closed.Val) r

end LeanCompiler.Untyped.CSE
