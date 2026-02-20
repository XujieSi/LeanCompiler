import LeanCompiler.Compose.CPSify
import LeanCompiler.Compose.CPSifySpec
import LeanCompiler.Compose.Link

namespace LeanCompiler.Compose.SwapPre

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPS
open LeanCompiler.Compose.CPSifySpec
open LeanCompiler.Compose.Link

local notation:76 x " <-# " p "; " e => CPS.Exp.Bind p (fun x => e)

def Swap : Core.ExpClosed :=
  fun _ =>
    .Abs (fun _ p =>
      .Pair (.ESnd (.Var p)) (.EFst (.Var p)))

def AppPair : Core.ExpClosed :=
  fun _ =>
    .Abs (fun _ p =>
      .Pair
        (.App (.EFst (.Var p)) (.EFst (.ESnd (.Var p))))
        (.App (.EFst (.Var p)) (.ESnd (.ESnd (.Var p)))))

def SwapAppPairBody : Exp2 :=
  fun var _F p =>
    .App (Swap var) (.App (AppPair var) (.Var p))

def SwapAppPair : Core.ExpClosed :=
  fun var => .Abs (SwapAppPairBody var)

abbrev CExp2 : Type 1 := (var : Type) → var → var → CPS.Exp var

def SwapAppPair'Body : CExp2 := fun _ _F p =>
  p' <-# .EFst p;
  f <-# .EFst p';
  d <-# .ESnd p';
  p'' <-# .ESnd p;
  k <-# .EFst p'';
  ke <-# .ESnd p'';
  k1 <-# .Abs (fun _ r1 =>
    k2 <-# .Abs (fun _ r2 =>
      pr <-# .Pair r2 r1;
      .Call k pr);
    pi1 <-# .Pair k2 ke;
    d2 <-# .ESnd d;
    pi2 <-# .Pair d2 pi1;
    .Call f pi2);
  pi3 <-# .Pair k1 ke;
  d1 <-# .EFst d;
  pi4 <-# .Pair d1 pi3;
  .Call f pi4

def SwapAppPair' : CPS.PrimopClosed :=
  fun var => .Abs (SwapAppPair'Body var)

def comp : Compilation :=
  { compExp := fun G e1 k ke e2 =>
      ∃ F1 F2 x1 x2 kx kex,
        G = [(x1, x2), (F1, F2)] ∧
          e1 = SwapAppPairBody Core.Val F1 x1 ∧
          e2 = SwapAppPair'Body CPS.Val F2 (.VPair x2 (.VPair kx kex)) ∧
          k = (fun x => .Call kx x) ∧
          ke = (fun x => .Call kex x)
    compFunc := fun G f1 f2 =>
      G = [] ∧
        f1 = SwapAppPairBody Core.Val ∧
        f2 = SwapAppPair'Body CPS.Val }

abbrev self : Compilation := comp

theorem compFunc_intro :
    comp.compFunc []
      (SwapAppPairBody Core.Val)
      (SwapAppPair'Body CPS.Val) := by
  simp [comp]

theorem compExp_intro
    (F1 : Core.Val) (F2 : CPS.Val)
    (x1 : Core.Val) (x2 kx kex : CPS.Val) :
    comp.compExp [(x1, x2), (F1, F2)]
      (SwapAppPairBody Core.Val F1 x1)
      (fun x => .Call kx x)
      (fun x => .Call kex x)
      (SwapAppPair'Body CPS.Val F2 (.VPair x2 (.VPair kx kex))) := by
  refine ⟨F1, F2, x1, x2, kx, kex, ?_⟩
  simp

theorem selfOk : CompilationOk self := by
  intro G f1 f2 hCompFunc F1 F2 v1 v2 k ke
  rcases hCompFunc with ⟨hG, rfl, rfl⟩
  cases hG
  refine ⟨SwapAppPair'Body CPS.Val F2 (.VPair v2 (.VPair k ke)), ?_⟩
  constructor
  · refine ⟨F1, F2, v1, v2, k, ke, ?_⟩
    simp
  · intro s h r hEval
    simpa using hEval

theorem compExp_shape
    {G : List (Core.Val × CPS.Val)}
    {e1 : Core.Exp Core.Val}
    {k ke : CPS.Val → CPS.Exp CPS.Val}
    {e2 : CPS.Exp CPS.Val} :
    comp.compExp G e1 k ke e2 →
      ∃ F x, e1 = SwapAppPairBody Core.Val F x := by
  intro hComp
  rcases hComp with ⟨F1, _F2, x1, _x2, _kx, _kex, _hG, he1, _he2, _hk, _hke⟩
  exact ⟨F1, x1, he1⟩

theorem spec_of_nonSwapAppPairBody
    (full : Compilation)
    {s1 : Core.Closures} {h1 : Core.Heap}
    {e1 : Core.Exp Core.Val}
    {s1' : Core.Closures} {h1' : Core.Heap} {r1 : Core.Result}
    (hNoMatch : ∀ F x, e1 ≠ SwapAppPairBody Core.Val F x) :
    Spec full self s1 h1 e1 s1' h1' r1 := by
  intro G e2 k ke hComp
  exfalso
  rcases compExp_shape hComp with ⟨F, x, hx⟩
  exact hNoMatch F x hx

end LeanCompiler.Compose.SwapPre
