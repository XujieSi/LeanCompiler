import LeanCompiler.Compose.CPSifySpec

namespace LeanCompiler.Compose.Ident

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPS
open LeanCompiler.Compose.CPSifySpec

def comp : Compilation :=
  { compExp := fun G e1 k _ke e2 =>
      ∃ F1 F2 x1 x2 kx,
        G = [(x1, x2), (F1, F2)] ∧
          e1 = .Var x1 ∧
          e2 = .Call kx x2 ∧
          k = (fun x => .Call kx x)
    compFunc := fun G f1 f2 =>
      G = [] ∧
        f1 = (fun _F x => .Var x) ∧
        f2 = (fun _F p =>
          .Bind (.EFst p) (fun x =>
            .Bind (.ESnd p) (fun p' =>
              .Bind (.EFst p') (fun k =>
                .Call k x)))) }

abbrev self : Compilation := comp

theorem compExp_intro
    (F1 : Core.Val) (F2 : CPS.Val) (x1 : Core.Val) (x2 kx : CPS.Val) :
    comp.compExp [(x1, x2), (F1, F2)]
      (.Var x1)
      (fun x => .Call kx x)
      (fun _ => .EUncaught)
      (.Call kx x2) := by
  refine ⟨F1, F2, x1, x2, kx, ?_⟩
  simp

theorem compFunc_intro :
    comp.compFunc []
      (fun _F x => (.Var x : Core.Exp Core.Val))
      (fun _F p =>
        (.Bind (.EFst p) (fun x =>
          .Bind (.ESnd p) (fun p' =>
            .Bind (.EFst p') (fun k =>
              .Call k x))) : CPS.Exp CPS.Val)) := by
  simp [comp]

private theorem eval_compFunc_body_of_call
    (s : CPS.Closures) (h : CPS.Heap)
    (F2 v2 k ke : CPS.Val) (res : Result.Result) :
    CPS.Eval s h (.Call k v2) res →
      CPS.Eval s h
        ((fun _F p =>
          .Bind (.EFst p) (fun x =>
            .Bind (.ESnd p) (fun p' =>
              .Bind (.EFst p') (fun k' =>
                .Call k' x)))) F2 (.VPair v2 (.VPair k ke))) res := by
  intro hCall
  change
    CPS.Eval s h
      (.Bind (.EFst (.VPair v2 (.VPair k ke))) (fun x =>
        .Bind (.ESnd (.VPair v2 (.VPair k ke))) (fun p' =>
          .Bind (.EFst p') (fun k' =>
            .Call k' x)))) res
  refine CPS.Eval.EvalBind
    (s1 := s) (h1 := h)
    (p := .EFst (.VPair v2 (.VPair k ke)))
    (e := fun x =>
      .Bind (.ESnd (.VPair v2 (.VPair k ke))) (fun p' =>
        .Bind (.EFst p') (fun k' =>
          .Call k' x)))
    (s2 := s) (h2 := h) (v1 := v2) (v2 := res)
    (CPS.EvalP.EvalFst s h v2 (.VPair k ke)) ?_
  refine CPS.Eval.EvalBind
    (s1 := s) (h1 := h)
    (p := .ESnd (.VPair v2 (.VPair k ke)))
    (e := fun p' =>
      .Bind (.EFst p') (fun k' =>
        .Call k' v2))
    (s2 := s) (h2 := h) (v1 := .VPair k ke) (v2 := res)
    (CPS.EvalP.EvalSnd s h v2 (.VPair k ke)) ?_
  refine CPS.Eval.EvalBind
    (s1 := s) (h1 := h)
    (p := .EFst (.VPair k ke))
    (e := fun k' =>
      .Call k' v2)
    (s2 := s) (h2 := h) (v1 := k) (v2 := res)
    (CPS.EvalP.EvalFst s h k ke) ?_
  simpa using hCall

theorem selfOk : CompilationOk self := by
  intro G f1 f2 hCompFunc F1 F2 v1 v2 k ke
  rcases hCompFunc with ⟨hG, rfl, rfl⟩
  cases hG
  refine ⟨.Call k v2, ?_⟩
  constructor
  · refine ⟨F1, F2, v1, v2, k, ?_⟩
    simp
  · intro s h r hEval
    exact eval_compFunc_body_of_call s h F2 v2 k ke r hEval

theorem compExp_var
    {G : List (Core.Val × CPS.Val)}
    {e1 : Core.Exp Core.Val}
    {k ke : CPS.Val → CPS.Exp CPS.Val}
    {e2 : CPS.Exp CPS.Val} :
    comp.compExp G e1 k ke e2 →
      ∃ x, e1 = .Var x := by
  intro hComp
  rcases hComp with ⟨_F1, _F2, x, _x2, _kx, _hG, he1, _he2, _hk⟩
  exact ⟨x, he1⟩

theorem spec_of_nonVar
    (full : Compilation)
    {s1 : Core.Closures} {h1 : Core.Heap}
    {e1 : Core.Exp Core.Val}
    {s1' : Core.Closures} {h1' : Core.Heap} {r1 : Core.Result}
    (hNonVar : ∀ x, e1 ≠ .Var x) :
    Spec full self s1 h1 e1 s1' h1' r1 := by
  intro G e2 k ke hComp
  exfalso
  rcases compExp_var hComp with ⟨x, hx⟩
  exact hNonVar x hx

theorem VarCase (full : Compilation) :
    Includes self full →
      CompilationOk full →
        ∀ s h v, Spec full self s h (.Var v) s h (.Ans v) := by
  intro _hIncl _hOk s h v
  intro G e2 k ke hComp s2 h2 hEnv hHeap
  rcases hComp with ⟨F1, F2, x1, x2, kx, hG, he1, he2, hk⟩
  subst hG he2 hk
  cases he1
  refine ⟨s2, h2, .Ans' x2, ?_⟩
  constructor
  · intro r hr
    simpa using hr
  constructor
  · apply Crr.EquivAns
    exact hEnv v x2 (by simp)
  constructor
  · exact ⟨[], by simp⟩
  · exact hHeap

theorem AbsCase (full : Compilation) :
    Includes self full →
      CompilationOk full →
        ∀ s h e1,
          Spec full self s h (.Abs e1) (e1 :: s) h (.Ans (.VFunc s.length)) := by
  intro _hIncl _hOk s h e1
  exact spec_of_nonVar full
    (s1 := s) (h1 := h) (e1 := .Abs e1)
    (s1' := e1 :: s) (h1' := h) (r1 := .Ans (.VFunc s.length))
    (by intro x hx; cases hx)

theorem UnitCase (full : Compilation) :
    Includes self full →
      CompilationOk full →
        ∀ s h,
          Spec full self s h .Unit s h (.Ans .VUnit) := by
  intro _hIncl _hOk s h
  exact spec_of_nonVar full
    (s1 := s) (h1 := h) (e1 := .Unit)
    (s1' := s) (h1' := h) (r1 := .Ans .VUnit)
    (by intro x hx; cases hx)

theorem AppEx1Case (full : Compilation) :
    Includes self full →
      CompilationOk full →
        ∀ e1 e2 s1 h1 s2 h2 v,
          Core.Eval s1 h1 e1 s2 h2 (.Ex v) →
            Spec full full s1 h1 e1 s2 h2 (.Ex v) →
              Spec full self s1 h1 (.App e1 e2) s2 h2 (.Ex v) := by
  intro _hIncl _hOk e1 e2 s1 h1 s2 h2 v _hEval _hSpec
  exact spec_of_nonVar full
    (s1 := s1) (h1 := h1) (e1 := .App e1 e2)
    (s1' := s2) (h1' := h2) (r1 := .Ex v)
    (by intro x hx; cases hx)

theorem LetExCase (full : Compilation) :
    Includes self full →
      CompilationOk full →
        ∀ s1 h1 e1 s2 h2 v e2,
          Core.Eval s1 h1 e1 s2 h2 (.Ex v) →
            Spec full full s1 h1 e1 s2 h2 (.Ex v) →
              Spec full self s1 h1 (.ELet e1 e2) s2 h2 (.Ex v) := by
  intro _hIncl _hOk s1 h1 e1 s2 h2 v e2 _hEval _hSpec
  exact spec_of_nonVar full
    (s1 := s1) (h1 := h1) (e1 := .ELet e1 e2)
    (s1' := s2) (h1' := h2) (r1 := .Ex v)
    (by intro x hx; cases hx)

end LeanCompiler.Compose.Ident
