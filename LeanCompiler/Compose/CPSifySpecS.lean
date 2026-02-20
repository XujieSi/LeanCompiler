import LeanCompiler.Compose.CPSifySpec

namespace LeanCompiler.Compose.CPSifySpecS

open LeanCompiler.Compose.Core
open LeanCompiler.Compose.CPSifySpec

inductive Support1 :
    Core.Closures → Core.Heap → Core.ExpV →
    Core.Closures → Core.Heap → Core.ExpV → Prop where
  | SupApp1 : ∀ e1 e2 s1 h1,
      Support1 s1 h1 (.App e1 e2) s1 h1 e1
  | SupApp2 : ∀ e1 e2 s1 h1 s2 h2 l,
      Core.Eval s1 h1 e1 s2 h2 (.Ans (.VFunc l)) →
      Support1 s1 h1 (.App e1 e2) s2 h2 e2
  | SupApp3 : ∀ e1 e2 s1 h1 s2 h2 l (f : Core.Closure) s3 h3 v1,
      Core.Eval s1 h1 e1 s2 h2 (.Ans (.VFunc l)) →
      Core.lookup? s2 l = some f →
      Core.Eval s2 h2 e2 s3 h3 (.Ans v1) →
      Support1 s1 h1 (.App e1 e2) s3 h3 (f (.VFunc l) v1)

  | SupLet1 : ∀ s1 h1 e1 e2,
      Support1 s1 h1 (.ELet e1 e2) s1 h1 e1
  | SupLet2 : ∀ s1 h1 e1 e2 s2 h2 v,
      Core.Eval s1 h1 e1 s2 h2 (.Ans v) →
      Support1 s1 h1 (.ELet e1 e2) s2 h2 (e2 v)

  | SupPair1 : ∀ s1 h1 e1 e2,
      Support1 s1 h1 (.Pair e1 e2) s1 h1 e1
  | SupPair2 : ∀ s1 h1 e1 s2 h2 v1 e2,
      Core.Eval s1 h1 e1 s2 h2 (.Ans v1) →
      Support1 s1 h1 (.Pair e1 e2) s2 h2 e2

  | SupFst : ∀ s1 h1 e,
      Support1 s1 h1 (.EFst e) s1 h1 e
  | SupSnd : ∀ s1 h1 e,
      Support1 s1 h1 (.ESnd e) s1 h1 e

  | SupInl : ∀ s1 h1 e,
      Support1 s1 h1 (.EInl e) s1 h1 e
  | SupInr : ∀ s1 h1 e,
      Support1 s1 h1 (.EInr e) s1 h1 e

  | SupCase1 : ∀ s1 h1 e e1 e2,
      Support1 s1 h1 (.ECase e e1 e2) s1 h1 e
  | SupCaseL : ∀ s1 h1 e e1 e2 s2 h2 v,
      Core.Eval s1 h1 e s2 h2 (.Ans (.VInl v)) →
      Support1 s1 h1 (.ECase e e1 e2) s2 h2 (e1 v)
  | SupCaseR : ∀ s1 h1 e e1 e2 s2 h2 v,
      Core.Eval s1 h1 e s2 h2 (.Ans (.VInr v)) →
      Support1 s1 h1 (.ECase e e1 e2) s2 h2 (e2 v)

  | SupNew : ∀ s1 h1 e,
      Support1 s1 h1 (.New e) s1 h1 e
  | SupRead : ∀ s1 h1 e,
      Support1 s1 h1 (.Read e) s1 h1 e

  | SupWrite1 : ∀ s1 h1 e1 e2,
      Support1 s1 h1 (.Write e1 e2) s1 h1 e1
  | SupWrite2 : ∀ s1 h1 e1 s2 h2 v1 e2,
      Core.Eval s1 h1 e1 s2 h2 (.Ans v1) →
      Support1 s1 h1 (.Write e1 e2) s2 h2 e2

  | SupThrow : ∀ s1 h1 e,
      Support1 s1 h1 (.EThrow e) s1 h1 e

  | SupCatch1 : ∀ s1 h1 e1 e2,
      Support1 s1 h1 (.ECatch e1 e2) s1 h1 e1
  | SupCatch2 : ∀ s1 h1 e1 e2 s2 h2 v,
      Core.Eval s1 h1 e1 s2 h2 (.Ex v) →
      Support1 s1 h1 (.ECatch e1 e2) s2 h2 (e2 v)

inductive Support :
    Core.Closures → Core.Heap → Core.ExpV →
    Core.Closures → Core.Heap → Core.ExpV → Prop where
  | one : ∀ s1 h1 e1 s2 h2 e2,
      Support1 s1 h1 e1 s2 h2 e2 →
      Support s1 h1 e1 s2 h2 e2
  | trans : ∀ s1 h1 e1 s2 h2 e2 s3 h3 e3,
      Support1 s1 h1 e1 s2 h2 e2 →
      Support s2 h2 e2 s3 h3 e3 →
      Support s1 h1 e1 s3 h3 e3

theorem support_from_step
    {s1 s2 : Core.Closures} {h1 h2 : Core.Heap} {e1 e2 : Core.ExpV} :
    Support1 s1 h1 e1 s2 h2 e2 → Support s1 h1 e1 s2 h2 e2 :=
  Support.one _ _ _ _ _ _

def CasesProperty (self full : Compilation) : Prop :=
  Includes self full →
    CompilationOk full →
      ∀ s1 h1 e1 s1' h1' r,
        Core.Eval s1 h1 e1 s1' h1' r →
          (∀ s1'' h1'' e1',
            Support s1 h1 e1 s1'' h1'' e1' →
              ∀ s1''' h1''' r',
                Core.Eval s1'' h1'' e1' s1''' h1''' r' →
                  Spec full full s1'' h1'' e1' s1''' h1''' r') →
            Spec full self s1 h1 e1 s1' h1' r

structure CompilationWithCases : Type where
  self : Compilation
  selfOk : CompilationOk self
  cases : ∀ full, CasesProperty self full

theorem cases_join (C1 C2 : CompilationWithCases) :
    ∀ full, CasesProperty (Join C1.self C2.self) full := by
  intro full hIncl hFullOk s1 h1 e1 s1' h1' r hEval hSupport
  intro G e2 k ke hComp s2 h2 hEnv hHeap
  cases hComp with
  | inl hComp1 =>
      have hIncl1 : Includes C1.self full :=
        uninclude_join_left C1.self C2.self full hIncl
      exact C1.cases full hIncl1 hFullOk s1 h1 e1 s1' h1' r hEval hSupport
        G e2 k ke hComp1 s2 h2 hEnv hHeap
  | inr hComp2 =>
      have hIncl2 : Includes C2.self full :=
        uninclude_join_right C1.self C2.self full hIncl
      exact C2.cases full hIncl2 hFullOk s1 h1 e1 s1' h1' r hEval hSupport
        G e2 k ke hComp2 s2 h2 hEnv hHeap

def join (C1 C2 : CompilationWithCases) : CompilationWithCases :=
  { self := Join C1.self C2.self
    selfOk := compilationOk_join C1.self C2.self C1.selfOk C2.selfOk
    cases := cases_join C1 C2 }

end LeanCompiler.Compose.CPSifySpecS
