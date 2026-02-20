import LeanCompiler.Compose.Core
import LeanCompiler.Compose.CPS
import LeanCompiler.Compose.Result

namespace LeanCompiler.Compose.CPSifySpec

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPS
open LeanCompiler.Compose.Result

inductive Result' : Type where
  | Ans' : CPS.Val → Result'
  | Ex' : CPS.Val → Result'

structure Compilation : Type where
  compExp :
    List (Core.Val × CPS.Val) →
    Core.Exp Core.Val →
    (CPS.Val → CPS.Exp CPS.Val) →
    (CPS.Val → CPS.Exp CPS.Val) →
    CPS.Exp CPS.Val →
    Prop
  compFunc :
    List (Core.Val × CPS.Val) →
    (Core.Val → Core.Val → Core.Exp Core.Val) →
    (CPS.Val → CPS.Val → CPS.Exp CPS.Val) →
    Prop

def Includes (c1 c2 : Compilation) : Prop :=
  (∀ G e1 k ke e2, c1.compExp G e1 k ke e2 → c2.compExp G e1 k ke e2) ∧
    (∀ G f1 f2, c1.compFunc G f1 f2 → c2.compFunc G f1 f2)

def Join (c1 c2 : Compilation) : Compilation :=
  { compExp := fun G e1 k ke e2 => c1.compExp G e1 k ke e2 ∨ c2.compExp G e1 k ke e2
    compFunc := fun G f1 f2 => c1.compFunc G f1 f2 ∨ c2.compFunc G f1 f2 }

theorem includes_refl (c : Compilation) : Includes c c := by
  constructor
  · intro G e1 k ke e2 h
    exact h
  · intro G f1 f2 h
    exact h

theorem includes_join_left (c1 c2 : Compilation) : Includes c1 (Join c1 c2) := by
  constructor
  · intro G e1 k ke e2 h
    exact Or.inl h
  · intro G f1 f2 h
    exact Or.inl h

theorem includes_join_right (c1 c2 : Compilation) : Includes c2 (Join c1 c2) := by
  constructor
  · intro G e1 k ke e2 h
    exact Or.inr h
  · intro G f1 f2 h
    exact Or.inr h

theorem uninclude_join_left (c1 c2 c : Compilation) :
    Includes (Join c1 c2) c → Includes c1 c := by
  intro h
  constructor
  · intro G e1 k ke e2 h1
    exact h.1 G e1 k ke e2 (Or.inl h1)
  · intro G f1 f2 h1
    exact h.2 G f1 f2 (Or.inl h1)

theorem uninclude_join_right (c1 c2 c : Compilation) :
    Includes (Join c1 c2) c → Includes c2 c := by
  intro h
  constructor
  · intro G e1 k ke e2 h1
    exact h.1 G e1 k ke e2 (Or.inr h1)
  · intro G f1 f2 h1
    exact h.2 G f1 f2 (Or.inr h1)

theorem compExp_join_left (c1 c2 : Compilation) :
    ∀ G e1 k ke e2, c1.compExp G e1 k ke e2 → (Join c1 c2).compExp G e1 k ke e2 := by
  intro G e1 k ke e2 h
  exact Or.inl h

theorem compExp_join_right (c1 c2 : Compilation) :
    ∀ G e1 k ke e2, c2.compExp G e1 k ke e2 → (Join c1 c2).compExp G e1 k ke e2 := by
  intro G e1 k ke e2 h
  exact Or.inr h

theorem compFunc_include :
    ∀ c full G f1 f2, Includes c full → c.compFunc G f1 f2 → full.compFunc G f1 f2 := by
  intro c full G f1 f2 hIncl h
  exact hIncl.2 G f1 f2 h

def Prefix {α : Type} (xs ys : List α) : Prop :=
  ∃ zs, ys = xs ++ zs

inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : All2 R [] []
  | cons : R a b → All2 R xs ys → All2 R (a :: xs) (b :: ys)

abbrev HeapRel (R : Core.Val → CPS.Val → Prop) : Core.Heap → CPS.Heap → Prop :=
  All2 R

inductive Cr (R : Compilation) (s1 : Core.Closures) (s2 : CPS.Closures) :
    Core.Val → CPS.Val → Prop where
  | EquivArrow :
      ∀ l1 l2 G
        (f1 : Core.Val → Core.Val → Core.Exp Core.Val)
        (f2 : CPS.Val → CPS.Val → CPS.Exp CPS.Val),
        Core.lookup? s1 l1 = some f1 →
        CPS.lookup? s2 l2 = some f2 →
        (∀ x1 x2, (x1, x2) ∈ G → Cr R s1 s2 x1 x2) →
        R.compFunc G f1 f2 →
        Cr R s1 s2 (.VFunc l1) (.VCont l2)

  | EquivUnit : Cr R s1 s2 .VUnit .VUnit

  | EquivPair : ∀ x1 x2 y1 y2,
      Cr R s1 s2 x1 x2 →
      Cr R s1 s2 y1 y2 →
      Cr R s1 s2 (.VPair x1 y1) (.VPair x2 y2)

  | EquivInl : ∀ v1 v2,
      Cr R s1 s2 v1 v2 →
      Cr R s1 s2 (.VInl v1) (.VInl v2)
  | EquivInr : ∀ v1 v2,
      Cr R s1 s2 v1 v2 →
      Cr R s1 s2 (.VInr v1) (.VInr v2)

  | EquivRef : ∀ l,
      Cr R s1 s2 (.VRef l) (.VRef l)

inductive Crr (R : Compilation) (s1 : Core.Closures) (s2 : CPS.Closures) :
    Core.Result → Result' → Prop where
  | EquivAns : ∀ v1 v2,
      Cr R s1 s2 v1 v2 →
      Crr R s1 s2 (.Ans v1) (.Ans' v2)
  | EquivEx : ∀ v1 v2,
      Cr R s1 s2 v1 v2 →
      Crr R s1 s2 (.Ex v1) (.Ex' v2)

def answer (r : Result') (P1 P2 : CPS.Val → Prop) : Prop :=
  match r with
  | .Ans' v => P1 v
  | .Ex' v => P2 v

def CompilationOk (comp : Compilation) : Prop :=
  ∀ G f1 f2,
    comp.compFunc G f1 f2 →
    ∀ F1 F2 v1 v2 k ke, ∃ f2',
      comp.compExp ((v1, v2) :: (F1, F2) :: G)
        (f1 F1 v1)
        (fun x => .Call k x)
        (fun x => .Call ke x)
        f2' ∧
      (∀ s h r,
        CPS.Eval s h f2' r →
        CPS.Eval s h (f2 F2 (.VPair v2 (.VPair k ke))) r)

theorem compilationOk_join (c1 c2 : Compilation) :
    CompilationOk c1 → CompilationOk c2 → CompilationOk (Join c1 c2) := by
  intro h1 h2
  intro G f1 f2 hCompFunc F1 F2 v1 v2 k ke
  cases hCompFunc with
  | inl hLeft =>
      rcases h1 G f1 f2 hLeft F1 F2 v1 v2 k ke with ⟨f2', hExp, hRun⟩
      exact ⟨f2', Or.inl hExp, hRun⟩
  | inr hRight =>
      rcases h2 G f1 f2 hRight F1 F2 v1 v2 k ke with ⟨f2', hExp, hRun⟩
      exact ⟨f2', Or.inr hExp, hRun⟩

def Spec (full self : Compilation)
    (s1 : Core.Closures) (h1 : Core.Heap)
    (e1 : Core.Exp Core.Val)
    (s1' : Core.Closures) (h1' : Core.Heap) (r1 : Core.Result) : Prop :=
  ∀ G (e2 : CPS.Exp CPS.Val) k ke,
    self.compExp G e1 k ke e2 →
    ∀ s2 h2,
      (∀ v1 v2, (v1, v2) ∈ G → Cr full s1 s2 v1 v2) →
      HeapRel (Cr full s1 s2) h1 h2 →
      ∃ s2', ∃ h2', ∃ r2,
        (∀ r,
          answer r2
            (fun v2 => CPS.Eval s2' h2' (k v2) r → CPS.Eval s2 h2 e2 r)
            (fun v2 => CPS.Eval s2' h2' (ke v2) r → CPS.Eval s2 h2 e2 r)) ∧
        Crr full s1' s2' r1 r2 ∧
        Prefix s2 s2' ∧
        HeapRel (Cr full s1' s2') h1' h2'

def cpsResult (r : Core.Result) : Result.Result :=
  match r with
  | .Ans _ => .Ans
  | .Ex _ => .Ex

end LeanCompiler.Compose.CPSifySpec
