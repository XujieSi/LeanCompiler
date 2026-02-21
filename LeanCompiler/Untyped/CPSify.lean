import LeanCompiler.Untyped.Core
import LeanCompiler.Untyped.CPS

namespace LeanCompiler.Untyped.CPSify

open LeanCompiler.Untyped.Core
open LeanCompiler.Untyped.CPS

section CpsExp

variable {var : Type}

local notation:76 x " <-# " p "; " e => CPS.Exp.Bind p (fun x => e)

def cpsFunc'
    (cpsExp : Core.Exp var → (var → CPS.Exp var) → (var → CPS.Exp var) → CPS.Exp var)
    (e' : var → var → Core.Exp var) :
    var → var → CPS.Exp var :=
  fun F p =>
    x <-# CPS.Primop.EFst p;
    p' <-# CPS.Primop.ESnd p;
    k <-# CPS.Primop.EFst p';
    ke <-# CPS.Primop.ESnd p';
    cpsExp (e' F x) (fun r => .Call k r) (fun r => .Call ke r)

partial def cpsExp (e : Core.Exp var) :
    (var → CPS.Exp var) → (var → CPS.Exp var) → CPS.Exp var :=
  match e with
  | .Var x => fun k _ => k x

  | .App e1 e2 => fun k ke =>
      cpsExp e1
        (fun f =>
          cpsExp e2
            (fun x =>
              k' <-# CPS.Primop.Abs (fun _ r => k r);
              ke' <-# CPS.Primop.Abs (fun _ r => ke r);
              p' <-# CPS.Primop.Pair k' ke';
              p <-# CPS.Primop.Pair x p';
              .Call f p)
            ke)
        ke
  | .Abs e' => fun k _ => .Bind (.Abs (cpsFunc' cpsExp e')) k

  | .ELet e1 e2 => fun k ke =>
      cpsExp e1 (fun x => cpsExp (e2 x) k ke) ke

  | .Unit => fun k _ =>
      x <-# CPS.Primop.Unit;
      k x

  | .Pair e1 e2 => fun k ke =>
      cpsExp e1
        (fun x =>
          cpsExp e2
            (fun y =>
              p <-# CPS.Primop.Pair x y;
              k p)
            ke)
        ke
  | .EFst e => fun k ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.EFst x;
          k y)
        ke
  | .ESnd e => fun k ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.ESnd x;
          k y)
        ke

  | .EInl e => fun k ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.EInl x;
          k y)
        ke
  | .EInr e => fun k ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.EInr x;
          k y)
        ke
  | .ECase e e1 e2 => fun k ke =>
      cpsExp e
        (fun x => .ECase x (fun xl => cpsExp (e1 xl) k ke) (fun yr => cpsExp (e2 yr) k ke))
        ke

  | .New e => fun k ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.New x;
          k y)
        ke
  | .Read e => fun k ke =>
      cpsExp e
        (fun x =>
          y <-# CPS.Primop.Read x;
          k y)
        ke
  | .Write e1 e2 => fun k ke =>
      cpsExp e1
        (fun r =>
          cpsExp e2
            (fun x =>
              u <-# CPS.Primop.Write r x;
              k u)
            ke)
        ke

  | .EThrow e1 => fun _k ke =>
      cpsExp e1 ke ke
  | .ECatch e1 e2 => fun k ke =>
      cpsExp e1 k (fun x => cpsExp (e2 x) k ke)

  | .Const b => fun k _ =>
      x <-# CPS.Primop.Const b;
      k x

  | .Eq e1 e2 => fun k ke =>
      cpsExp e1
        (fun x =>
          cpsExp e2
            (fun y =>
              p <-# CPS.Primop.Eq x y;
              k p)
            ke)
        ke

def cpsFunc (e' : var → var → Core.Exp var) : var → var → CPS.Exp var :=
  cpsFunc' cpsExp e'

end CpsExp

def CpsExp (E : Core.ExpClosed) : CPS.ExpClosed :=
  fun var => cpsExp (E var) CPS.Exp.EHalt CPS.Exp.EUncaught

-- Initial theorem shell; semantic refinement comes next.
theorem CpsExp_correct :
  ∀ (_E : Core.ExpClosed), True
  | _ => trivial

end LeanCompiler.Untyped.CPSify
