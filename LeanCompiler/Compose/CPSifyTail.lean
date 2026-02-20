import LeanCompiler.Compose.Core
import LeanCompiler.Compose.CPS

namespace LeanCompiler.Compose.CPSifyTail

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPS

inductive Cont (var : Type) : Type where
  | CVar : var → Cont var
  | CFunc : (var → CPS.Exp var) → Cont var

def apply {var : Type} (c : Cont var) (x : var) : CPS.Exp var :=
  match c with
  | .CVar f => .Call f x
  | .CFunc f => f x

infix:79 " @! " => apply

def bind {var : Type} (c : Cont var) (b : var → CPS.Exp var) : CPS.Exp var :=
  match c with
  | .CVar f => b f
  | .CFunc f => .Bind (.Abs (fun _ x => f x)) b

section CpsExp

variable {var : Type}

local notation:76 x " <-# " p "; " e => CPS.Exp.Bind p (fun x => e)

def cpsFunc'
    (cpsExp : Core.Exp var → Cont var → Cont var → CPS.Exp var)
    (e' : var → var → Core.Exp var) :
    var → var → CPS.Exp var :=
  fun F p =>
    x <-# CPS.Primop.EFst p;
    p' <-# CPS.Primop.ESnd p;
    k <-# CPS.Primop.EFst p';
    ke <-# CPS.Primop.ESnd p';
    cpsExp (e' F x) (.CVar k) (.CVar ke)

partial def cpsExp (e : Core.Exp var) :
    Cont var → Cont var → CPS.Exp var :=
  match e with
  | .Var x => fun k _ => k @! x

  | .App e1 e2 => fun k ke =>
      cpsExp e1
        (.CFunc (fun f =>
          cpsExp e2
            (.CFunc (fun x =>
              bind k (fun k' =>
                bind ke (fun ke' =>
                  p' <-# CPS.Primop.Pair k' ke';
                  p <-# CPS.Primop.Pair x p';
                  .Call f p))))
            ke))
        ke
  | .Abs e' => fun k _ => .Bind (.Abs (cpsFunc' cpsExp e')) (apply k)

  | .ELet e1 e2 => fun k ke =>
      cpsExp e1 (.CFunc (fun x => cpsExp (e2 x) k ke)) ke

  | .Unit => fun k _ =>
      x <-# CPS.Primop.Unit;
      k @! x

  | .Pair e1 e2 => fun k ke =>
      cpsExp e1 (.CFunc (fun x =>
        cpsExp e2 (.CFunc (fun y =>
          p <-# CPS.Primop.Pair x y;
          k @! p)) ke)) ke
  | .EFst e => fun k ke =>
      cpsExp e (.CFunc (fun x =>
        y <-# CPS.Primop.EFst x;
        k @! y)) ke
  | .ESnd e => fun k ke =>
      cpsExp e (.CFunc (fun x =>
        y <-# CPS.Primop.ESnd x;
        k @! y)) ke

  | .EInl e => fun k ke =>
      cpsExp e (.CFunc (fun x =>
        y <-# CPS.Primop.EInl x;
        k @! y)) ke
  | .EInr e => fun k ke =>
      cpsExp e (.CFunc (fun x =>
        y <-# CPS.Primop.EInr x;
        k @! y)) ke
  | .ECase e e1 e2 => fun k ke =>
      cpsExp e (.CFunc (fun x => .ECase x (fun xl => cpsExp (e1 xl) k ke) (fun yr => cpsExp (e2 yr) k ke))) ke

  | .New e => fun k ke =>
      cpsExp e (.CFunc (fun x =>
        y <-# CPS.Primop.New x;
        k @! y)) ke
  | .Read e => fun k ke =>
      cpsExp e (.CFunc (fun x =>
        y <-# CPS.Primop.Read x;
        k @! y)) ke
  | .Write e1 e2 => fun k ke =>
      cpsExp e1 (.CFunc (fun r =>
        cpsExp e2 (.CFunc (fun x =>
          u <-# CPS.Primop.Write r x;
          k @! u)) ke)) ke

  | .EThrow e1 => fun _k ke =>
      cpsExp e1 (.CFunc (fun x => ke @! x)) ke
  | .ECatch e1 e2 => fun k ke =>
      cpsExp e1 k (.CFunc (fun x => cpsExp (e2 x) k ke))

def cpsFunc (e' : var → var → Core.Exp var) : var → var → CPS.Exp var :=
  cpsFunc' cpsExp e'

end CpsExp

def CpsExp (E : Core.ExpClosed) : CPS.ExpClosed :=
  fun var => cpsExp (E var) (.CFunc (fun _ => .EHalt)) (.CFunc (fun _ => .EUncaught))

end LeanCompiler.Compose.CPSifyTail
