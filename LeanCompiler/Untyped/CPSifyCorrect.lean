import LeanCompiler.Untyped.Core
import LeanCompiler.Untyped.CPS
import LeanCompiler.Untyped.CPSify

namespace LeanCompiler.Untyped.CPSifyCorrect

open LeanCompiler.Untyped.Core
open LeanCompiler.Untyped.CPS
open LeanCompiler.Untyped.CPSify

/--
Simulation relation between Core and CPS values, parameterized by source/target closure stores.
This is the Lean counterpart of the `cr` relation from `CPSifyCorrect.v`.
-/
inductive Comp (sCore : Core.Closures) (sCps : CPS.Closures) : Core.Val → CPS.Val → Prop where
  | CompFunc :
      ∀ (lCore lCps : Nat)
        (G : List (Core.Val × CPS.Val))
        (fCore : Core.Closure)
        (fCpsSrc : CPS.Val → CPS.Val → Core.Exp CPS.Val),
        (∀ F1 F2 x1 x2,
          Core.ExpEquiv ((x1, x2) :: (F1, F2) :: G) (fCore F1 x1) (fCpsSrc F2 x2)) →
        (∀ vCore vCps, (vCore, vCps) ∈ G → Comp sCore sCps vCore vCps) →
        Core.lookupClosure? sCore lCore = some fCore →
        CPS.lookupClosure? sCps lCps = some (cpsFunc fCpsSrc) →
        Comp sCore sCps (.VFunc lCore) (.VCont lCps)

  | CompUnit :
      Comp sCore sCps .VUnit .VUnit

  | CompPair :
      ∀ (xCore yCore : Core.Val) (xCps yCps : CPS.Val),
        Comp sCore sCps xCore xCps →
        Comp sCore sCps yCore yCps →
        Comp sCore sCps (.VPair xCore yCore) (.VPair xCps yCps)

  | CompInl :
      ∀ (vCore : Core.Val) (vCps : CPS.Val),
        Comp sCore sCps vCore vCps →
        Comp sCore sCps (.VInl vCore) (.VInl vCps)

  | CompInr :
      ∀ (vCore : Core.Val) (vCps : CPS.Val),
        Comp sCore sCps vCore vCps →
        Comp sCore sCps (.VInr vCore) (.VInr vCps)

  | CompRef :
      ∀ (l : Nat),
        Comp sCore sCps (.VRef l) (.VRef l)

  | CompBase :
      ∀ (b : LeanCompiler.Untyped.Base.Base),
        Comp sCore sCps (.VBase b) (.VBase b)

inductive CompR (sCore : Core.Closures) (sCps : CPS.Closures) : Core.Result → CPS.Result → Prop where
  | CompAns :
      ∀ vCore vCps,
        Comp sCore sCps vCore vCps →
        CompR sCore sCps (.Ans vCore) (.Ans vCps)
  | CompEx :
      ∀ vCore vCps,
        Comp sCore sCps vCore vCps →
        CompR sCore sCps (.Ex vCore) (.Ex vCps)

/--
Coq-style weak Core→CPS value relation:
functions and references are related to any CPS value.
-/
inductive CompLoose : Core.Val → CPS.Val → Prop where
  | CompFunc : ∀ (l : Nat) (v : CPS.Val),
      CompLoose (.VFunc l) v
  | CompUnit :
      CompLoose .VUnit .VUnit
  | CompPair :
      ∀ (xCore yCore : Core.Val) (xCps yCps : CPS.Val),
        CompLoose xCore xCps →
        CompLoose yCore yCps →
        CompLoose (.VPair xCore yCore) (.VPair xCps yCps)
  | CompInl :
      ∀ (vCore : Core.Val) (vCps : CPS.Val),
        CompLoose vCore vCps →
        CompLoose (.VInl vCore) (.VInl vCps)
  | CompInr :
      ∀ (vCore : Core.Val) (vCps : CPS.Val),
        CompLoose vCore vCps →
        CompLoose (.VInr vCore) (.VInr vCps)
  | CompRef : ∀ (l : Nat) (v : CPS.Val),
      CompLoose (.VRef l) v
  | CompBase : ∀ (b : LeanCompiler.Untyped.Base.Base),
      CompLoose (.VBase b) (.VBase b)

inductive CompRLoose : Core.Result → CPS.Result → Prop where
  | CompAns :
      ∀ vCore vCps,
        CompLoose vCore vCps →
        CompRLoose (.Ans vCore) (.Ans vCps)
  | CompEx :
      ∀ vCore vCps,
        CompLoose vCore vCps →
        CompRLoose (.Ex vCore) (.Ex vCps)

inductive CompH (sCore : Core.Closures) (sCps : CPS.Closures) : Core.Heap → CPS.Heap → Prop where
  | nil :
      CompH sCore sCps [] []
  | cons :
      ∀ {vCore : Core.Val} {vCps : CPS.Val} {hCore : Core.Heap} {hCps : CPS.Heap},
        Comp sCore sCps vCore vCps →
        CompH sCore sCps hCore hCps →
        CompH sCore sCps (vCore :: hCore) (vCps :: hCps)

def CoreExtends (s s' : Core.Closures) : Prop :=
  ∀ l f, Core.lookupClosure? s l = some f → Core.lookupClosure? s' l = some f

def CpsExtends (s s' : CPS.Closures) : Prop :=
  ∀ l f, CPS.lookupClosure? s l = some f → CPS.lookupClosure? s' l = some f

theorem coreExtends_refl (s : Core.Closures) : CoreExtends s s := by
  intro l f h
  exact h

theorem cpsExtends_refl (s : CPS.Closures) : CpsExtends s s := by
  intro l f h
  exact h

theorem coreExtends_trans {s1 s2 s3 : Core.Closures} :
    CoreExtends s1 s2 → CoreExtends s2 s3 → CoreExtends s1 s3 := by
  intro h12 h23 l f hLookup
  exact h23 l f (h12 l f hLookup)

theorem cpsExtends_trans {s1 s2 s3 : CPS.Closures} :
    CpsExtends s1 s2 → CpsExtends s2 s3 → CpsExtends s1 s3 := by
  intro h12 h23 l f hLookup
  exact h23 l f (h12 l f hLookup)

theorem core_lookupClosure_some_lt
    {s : Core.Closures} {l : Nat} {f : Core.Closure} :
    Core.lookupClosure? s l = some f →
      l < s.length := by
  intro hLookup
  induction s with
  | nil =>
      simp [Core.lookupClosure?] at hLookup
  | cons g s ih =>
      simp [Core.lookupClosure?] at hLookup
      by_cases hEq : l = s.length
      · simp [hEq]
      · have hRec : Core.lookupClosure? s l = some f := by
          simpa [hEq] using hLookup
        have hLt : l < s.length := ih hRec
        exact Nat.lt_trans hLt (Nat.lt_succ_self s.length)

theorem cps_lookupClosure_some_lt
    {s : CPS.Closures} {l : Nat} {f : CPS.Closure} :
    CPS.lookupClosure? s l = some f →
      l < s.length := by
  intro hLookup
  induction s with
  | nil =>
      simp [CPS.lookupClosure?] at hLookup
  | cons g s ih =>
      simp [CPS.lookupClosure?] at hLookup
      by_cases hEq : l = s.length
      · simp [hEq]
      · have hRec : CPS.lookupClosure? s l = some f := by
          simpa [hEq] using hLookup
        have hLt : l < s.length := ih hRec
        exact Nat.lt_trans hLt (Nat.lt_succ_self s.length)

theorem coreExtends_cons
    (s : Core.Closures) (f : Core.Closure) :
    CoreExtends s (f :: s) := by
  intro l g hLookup
  have hNe : l ≠ s.length := by
    intro hEq
    exact (Nat.ne_of_lt (core_lookupClosure_some_lt hLookup)) hEq
  simpa [Core.lookupClosure?, hNe] using hLookup

theorem coreEval_extends
    {s1 : Core.Closures} {h1 : Core.Heap} {e : Core.ExpV}
    {s2 : Core.Closures} {h2 : Core.Heap} {r : Core.Result} :
    Core.Eval s1 h1 e s2 h2 r →
      CoreExtends s1 s2 := by
  intro hEval
  induction hEval <;>
    try (first | exact coreExtends_refl _ | simpa using (coreExtends_cons _ _))
  all_goals
    repeat' (first | assumption | apply coreExtends_trans)

theorem cpsExtends_cons
    (s : CPS.Closures) (f : CPS.Closure) :
    CpsExtends s (f :: s) := by
  intro l g hLookup
  have hNe : l ≠ s.length := by
    intro hEq
    exact (Nat.ne_of_lt (cps_lookupClosure_some_lt hLookup)) hEq
  simpa [CPS.lookupClosure?, hNe] using hLookup

theorem cps_lookupClosure_push_k
    (s : CPS.Closures)
    (k ke : CPS.Val → CPS.Exp CPS.Val) :
    CPS.lookupClosure?
      ((fun _ y => ke y) :: (fun _ y => k y) :: s)
      s.length = some (fun _ y => k y) := by
  simp [CPS.lookupClosure?]

theorem cps_lookupClosure_push_ke
    (s : CPS.Closures)
    (k ke : CPS.Val → CPS.Exp CPS.Val) :
    CPS.lookupClosure?
      ((fun _ y => ke y) :: (fun _ y => k y) :: s)
      (Nat.succ s.length) = some (fun _ y => ke y) := by
  simp [CPS.lookupClosure?]

theorem comp_extend
    {sCore sCore' : Core.Closures}
    {sCps sCps' : CPS.Closures}
    {vCore : Core.Val} {vCps : CPS.Val} :
    Comp sCore sCps vCore vCps →
      CoreExtends sCore sCore' →
      CpsExtends sCps sCps' →
        Comp sCore' sCps' vCore vCps := by
  intro hComp
  induction hComp generalizing sCore' sCps' with
  | CompFunc lCore lCps G fCore fCpsSrc hEq hGComp hLookupCore hLookupCps ihG =>
      intro hCoreExt hCpsExt
      refine Comp.CompFunc lCore lCps G fCore fCpsSrc hEq ?_ ?_ ?_
      · intro vCore vCps hIn
        exact ihG vCore vCps hIn hCoreExt hCpsExt
      · exact hCoreExt lCore fCore hLookupCore
      · exact hCpsExt lCps (cpsFunc fCpsSrc) hLookupCps
  | CompUnit =>
      intro _hCoreExt _hCpsExt
      exact Comp.CompUnit
  | CompPair xCore yCore xCps yCps hX hY ihX ihY =>
      intro hCoreExt hCpsExt
      exact Comp.CompPair xCore yCore xCps yCps
        (ihX hCoreExt hCpsExt) (ihY hCoreExt hCpsExt)
  | CompInl vCore vCps h ih =>
      intro hCoreExt hCpsExt
      exact Comp.CompInl vCore vCps (ih hCoreExt hCpsExt)
  | CompInr vCore vCps h ih =>
      intro hCoreExt hCpsExt
      exact Comp.CompInr vCore vCps (ih hCoreExt hCpsExt)
  | CompRef l =>
      intro _hCoreExt _hCpsExt
      exact Comp.CompRef l
  | CompBase b =>
      intro _hCoreExt _hCpsExt
      exact Comp.CompBase b

theorem compR_extend
    {sCore sCore' : Core.Closures}
    {sCps sCps' : CPS.Closures}
    {rCore : Core.Result} {rCps : CPS.Result} :
    CompR sCore sCps rCore rCps →
      CoreExtends sCore sCore' →
      CpsExtends sCps sCps' →
        CompR sCore' sCps' rCore rCps := by
  intro hComp hCoreExt hCpsExt
  cases hComp with
  | CompAns vCore vCps h =>
      exact CompR.CompAns vCore vCps (comp_extend h hCoreExt hCpsExt)
  | CompEx vCore vCps h =>
      exact CompR.CompEx vCore vCps (comp_extend h hCoreExt hCpsExt)

theorem compH_extend
    {sCore sCore' : Core.Closures}
    {sCps sCps' : CPS.Closures}
    {hCore : Core.Heap} {hCps : CPS.Heap} :
    CompH sCore sCps hCore hCps →
      CoreExtends sCore sCore' →
      CpsExtends sCps sCps' →
        CompH sCore' sCps' hCore hCps := by
  intro hComp
  induction hComp generalizing sCore' sCps' with
  | nil =>
      intro _hCoreExt _hCpsExt
      exact CompH.nil
  | @cons vCore vCps hCore hCps hHead hTail ih =>
      intro hCoreExt hCpsExt
      exact CompH.cons
        (comp_extend hHead hCoreExt hCpsExt)
        (ih hCoreExt hCpsExt)

theorem comp_of_mem_cons
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {v1 : Core.Val} {v2 : CPS.Val}
    {v1' : Core.Val} {v2' : CPS.Val}
    {G : List (Core.Val × CPS.Val)} :
    (v1, v2) ∈ ((v1', v2') :: G) →
      Comp sCore sCps v1' v2' →
      (∀ v3 v4, (v3, v4) ∈ G → Comp sCore sCps v3 v4) →
        Comp sCore sCps v1 v2 := by
  intro hIn hHead hTail
  simp at hIn
  rcases hIn with ⟨hEq1, hEq2⟩ | hInTail
  ·
    cases hEq1
    cases hEq2
    exact hHead
  · exact hTail v1 v2 hInTail

theorem comp_of_mem_cons₂
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {v1 : Core.Val} {v2 : CPS.Val}
    {F1 : Core.Val} {F2 : CPS.Val}
    {x1 : Core.Val} {x2 : CPS.Val}
    {G : List (Core.Val × CPS.Val)} :
    (v1, v2) ∈ ((F1, F2) :: (x1, x2) :: G) →
      Comp sCore sCps x1 x2 →
      Comp sCore sCps F1 F2 →
      (∀ v3 v4, (v3, v4) ∈ G → Comp sCore sCps v3 v4) →
        Comp sCore sCps v1 v2 := by
  intro hIn hX hF hTail
  simp at hIn
  rcases hIn with ⟨hEqF1, hEqF2⟩ | hRest
  ·
    cases hEqF1
    cases hEqF2
    exact hF
  ·
    rcases hRest with ⟨hEqX1, hEqX2⟩ | hInTail
    · cases hEqX1
      cases hEqX2
      exact hX
    · exact hTail v1 v2 hInTail

theorem compG_extend
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {sCore' : Core.Closures} {sCps' : CPS.Closures}
    {G : List (Core.Val × CPS.Val)}
    (hCompG : ∀ vCore vCps, (vCore, vCps) ∈ G → Comp sCore sCps vCore vCps)
    (hCoreExt : CoreExtends sCore sCore')
    (hCpsExt : CpsExtends sCps sCps') :
    ∀ vCore vCps, (vCore, vCps) ∈ G → Comp sCore' sCps' vCore vCps := by
  intro vCore vCps hIn
  exact comp_extend (hCompG vCore vCps hIn) hCoreExt hCpsExt

theorem comp_of_mem_xF_ctx
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {xCore : Core.Val} {xCps : CPS.Val}
    {lCore lCps : Nat}
    {G : List (Core.Val × CPS.Val)}
    {vCore : Core.Val} {vCps : CPS.Val} :
    (vCore, vCps) ∈ ((xCore, xCps) :: (Core.Val.VFunc lCore, CPS.Val.VCont lCps) :: G) →
      Comp sCore sCps xCore xCps →
      Comp sCore sCps (.VFunc lCore) (.VCont lCps) →
      (∀ uCore uCps, (uCore, uCps) ∈ G → Comp sCore sCps uCore uCps) →
        Comp sCore sCps vCore vCps := by
  intro hIn hX hF hTail
  exact comp_of_mem_cons hIn hX (fun uCore uCps hIn' =>
    comp_of_mem_cons hIn' hF hTail)

theorem comp_pushA_xF_ctx
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {k ke : CPS.Val → CPS.Exp CPS.Val}
    {xCore : Core.Val} {xCps : CPS.Val}
    {lCore lCps : Nat}
    {G : List (Core.Val × CPS.Val)}
    {vCore : Core.Val} {vCps : CPS.Val} :
    (vCore, vCps) ∈ ((xCore, xCps) :: (Core.Val.VFunc lCore, CPS.Val.VCont lCps) :: G) →
      Comp sCore sCps xCore xCps →
      Comp sCore sCps (.VFunc lCore) (.VCont lCps) →
      (∀ uCore uCps, (uCore, uCps) ∈ G → Comp sCore sCps uCore uCps) →
        Comp sCore ((fun _ y => ke y) :: (fun _ y => k y) :: sCps) vCore vCps := by
  intro hIn hX hF hTail
  have hBase : Comp sCore sCps vCore vCps :=
    comp_of_mem_xF_ctx hIn hX hF hTail
  exact comp_extend hBase
    (coreExtends_refl sCore)
    (cpsExtends_trans
      (cpsExtends_cons sCps (fun _ y => k y))
      (cpsExtends_cons ((fun _ y => k y) :: sCps) (fun _ y => ke y)))

theorem comp_pushA
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {ke k : CPS.Val → CPS.Exp CPS.Val}
    {vCore xCore : Core.Val} {vCps xCps : CPS.Val}
    {lCore lCps : Nat}
    {G : List (Core.Val × CPS.Val)} :
    (vCore, vCps) ∈ ((Core.Val.VFunc lCore, CPS.Val.VCont lCps) :: (xCore, xCps) :: G) →
      Comp sCore sCps xCore xCps →
      Comp sCore sCps (.VFunc lCore) (.VCont lCps) →
      (∀ uCore uCps, (uCore, uCps) ∈ G → Comp sCore sCps uCore uCps) →
        Comp sCore ((fun _ y => ke y) :: (fun _ y => k y) :: sCps) vCore vCps := by
  intro hIn hX hF hTail
  have hBase : Comp sCore sCps vCore vCps :=
    comp_of_mem_cons₂ hIn hX hF hTail
  exact comp_extend hBase
    (coreExtends_refl sCore)
    (cpsExtends_trans
      (cpsExtends_cons sCps (fun _ y => k y))
      (cpsExtends_cons ((fun _ y => k y) :: sCps) (fun _ y => ke y)))

theorem compH_length
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {hCore : Core.Heap} {hCps : CPS.Heap} :
    CompH sCore sCps hCore hCps →
      hCore.length = hCps.length := by
  intro hComp
  induction hComp with
  | nil =>
      rfl
  | @cons vCore vCps hCore hCps _ hTail ih =>
      simp [ih]

theorem compH_pushA
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {ke k : CPS.Val → CPS.Exp CPS.Val}
    {hCore : Core.Heap} {hCps : CPS.Heap} :
    CompH sCore sCps hCore hCps →
      CompH sCore ((fun _ y => ke y) :: (fun _ y => k y) :: sCps) hCore hCps := by
  intro hComp
  exact compH_extend hComp
    (coreExtends_refl sCore)
    (cpsExtends_trans
      (cpsExtends_cons sCps (fun _ y => k y))
      (cpsExtends_cons ((fun _ y => k y) :: sCps) (fun _ y => ke y)))

theorem compH_lookup
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {hCore : Core.Heap} {hCps : CPS.Heap} :
    CompH sCore sCps hCore hCps →
      ∀ {r : Nat} {vCore : Core.Val},
        Core.lookup? hCore r = some vCore →
          ∃ (vCps : CPS.Val),
            CPS.lookup? hCps r = some vCps ∧
            Comp sCore sCps vCore vCps := by
  intro hComp
  induction hComp with
  | nil =>
      intro r vCore hLookup
      simp [Core.lookup?] at hLookup
  | @cons vCore0 vCps0 hCore hCps hHead hTail ih =>
      intro r vCore hLookup
      have hLen : hCore.length = hCps.length := compH_length hTail
      by_cases hTop : r = hCore.length
      · rw [show Core.lookup? (vCore0 :: hCore) r = some vCore0 by simp [Core.lookup?, hTop]] at hLookup
        cases hLookup
        have hTop2 : r = hCps.length := by simpa [hLen] using hTop
        exact ⟨vCps0, by simp [CPS.lookup?, hTop2], hHead⟩
      · have hLookup' : Core.lookup? hCore r = some vCore := by
          simpa [Core.lookup?, hTop] using hLookup
        rcases ih hLookup' with ⟨vCps, hLookupCps, hCompVal⟩
        have hTop2 : r ≠ hCps.length := by simpa [hLen] using hTop
        exact ⟨vCps, by simpa [CPS.lookup?, hTop2] using hLookupCps, hCompVal⟩

theorem compH_updateAt
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {hCore : Core.Heap} {hCps : CPS.Heap}
    {vCore : Core.Val} {vCps : CPS.Val} :
    CompH sCore sCps hCore hCps →
      Comp sCore sCps vCore vCps →
      ∀ (r : Nat),
        CompH sCore sCps
          (Core.updateAt hCore r vCore)
          (CPS.updateAt hCps r vCps) := by
  intro hComp hCompV
  intro r
  induction hComp generalizing r with
  | nil =>
      simp [Core.updateAt, CPS.updateAt, CompH.nil]
  | @cons vCore0 vCps0 hCore hCps hHead hTail ih =>
      have hLen : hCore.length = hCps.length := compH_length hTail
      by_cases hTop : r = hCore.length
      · simpa [Core.updateAt, CPS.updateAt, hTop, hLen] using
          (CompH.cons hCompV hTail)
      · have hTop2 : r ≠ hCps.length := by simpa [hLen] using hTop
        simpa [Core.updateAt, CPS.updateAt, hTop, hTop2] using
          (CompH.cons hHead (ih r))

theorem compH_read_step
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {hCore : Core.Heap} {hCps : CPS.Heap}
    {l : Nat} {vRefCps : CPS.Val} {vCore : Core.Val} :
    CompH sCore sCps hCore hCps →
      Comp sCore sCps (.VRef l) vRefCps →
      Core.lookup? hCore l = some vCore →
        ∃ (vCps : CPS.Val),
          CPS.EvalP sCps hCps (.Read vRefCps) sCps hCps vCps ∧
          Comp sCore sCps vCore vCps := by
  intro hCompH hCompRef hLookupCore
  cases hCompRef with
  | CompRef _ =>
      rcases compH_lookup hCompH hLookupCore with ⟨vCps, hLookupCps, hCompVal⟩
      refine ⟨vCps, ?_, hCompVal⟩
      exact CPS.EvalP.EvalRead (s := sCps) (h := hCps) (r := l) (v := vCps) hLookupCps

theorem compH_write_step
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {hCore : Core.Heap} {hCps : CPS.Heap}
    {l : Nat} {vRefCps : CPS.Val} {vCore : Core.Val} {vCps : CPS.Val} :
    CompH sCore sCps hCore hCps →
      Comp sCore sCps (.VRef l) vRefCps →
      Comp sCore sCps vCore vCps →
        ∃ (hCps' : CPS.Heap),
          CPS.EvalP sCps hCps (.Write vRefCps vCps) sCps hCps' .VUnit ∧
          CompH sCore sCps (Core.updateAt hCore l vCore) hCps' := by
  intro hCompH hCompRef hCompVal
  cases hCompRef with
  | CompRef _ =>
      refine ⟨CPS.updateAt hCps l vCps, ?_, ?_⟩
      · simpa using (CPS.EvalP.EvalWrite (s := sCps) (h := hCps) (r := l) (v := vCps))
      · simpa using compH_updateAt hCompH hCompVal l

theorem evalCall_push_k
    {s : CPS.Closures} {h : CPS.Heap}
    {k ke : CPS.Val → CPS.Exp CPS.Val}
    {v : CPS.Val} {r : CPS.Result} :
    CPS.Eval ((fun _ y => ke y) :: (fun _ y => k y) :: s) h (k v) r →
      CPS.Eval
        ((fun _ y => ke y) :: (fun _ y => k y) :: s)
        h
        (.Call (.VCont s.length) v)
        r := by
  intro hEval
  exact CPS.Eval.EvalApp
    (s1 := (fun _ y => ke y) :: (fun _ y => k y) :: s)
    (h1 := h)
    (l := s.length)
    (v1 := v)
    (f := (fun _ y => k y))
    (v2 := r)
    (cps_lookupClosure_push_k s k ke)
    hEval

theorem evalCall_push_ke
    {s : CPS.Closures} {h : CPS.Heap}
    {k ke : CPS.Val → CPS.Exp CPS.Val}
    {v : CPS.Val} {r : CPS.Result} :
    CPS.Eval ((fun _ y => ke y) :: (fun _ y => k y) :: s) h (ke v) r →
      CPS.Eval
        ((fun _ y => ke y) :: (fun _ y => k y) :: s)
        h
        (.Call (.VCont (Nat.succ s.length)) v)
        r := by
  intro hEval
  exact CPS.Eval.EvalApp
    (s1 := (fun _ y => ke y) :: (fun _ y => k y) :: s)
    (h1 := h)
    (l := Nat.succ s.length)
    (v1 := v)
    (f := (fun _ y => ke y))
    (v2 := r)
    (cps_lookupClosure_push_ke s k ke)
    hEval

theorem cpsEval_app_setup_of_body
    {s : CPS.Closures} {h : CPS.Heap}
    {k ke : CPS.Val → CPS.Exp CPS.Val}
    {l : Nat} {x : CPS.Val}
    {fCpsSrc : CPS.Val → CPS.Val → Core.Exp CPS.Val}
    {r : CPS.Result} :
    CPS.lookupClosure? s l = some (cpsFunc fCpsSrc) →
    CPS.Eval
      ((fun _ y => ke y) :: (fun _ y => k y) :: s)
      h
      (cpsExp (fCpsSrc (.VCont l) x)
        (fun y => .Call (.VCont s.length) y)
        (fun y => .Call (.VCont (Nat.succ s.length)) y))
      r →
    CPS.Eval s h
      (CPS.Exp.Bind (CPS.Primop.Abs (fun _ y => k y)) (fun k' =>
        CPS.Exp.Bind (CPS.Primop.Abs (fun _ y => ke y)) (fun ke' =>
          CPS.Exp.Bind (CPS.Primop.Pair k' ke') (fun p' =>
            CPS.Exp.Bind (CPS.Primop.Pair x p') (fun p =>
              CPS.Exp.Call (.VCont l) p)))))
      r := by
  intro hLookup hEvalBody
  let sK : CPS.Closures := (fun _ y => k y) :: s
  let sKE : CPS.Closures := (fun _ y => ke y) :: sK
  let kVal : CPS.Val := .VCont s.length
  let keVal : CPS.Val := .VCont (Nat.succ s.length)
  let pCont : CPS.Val := .VPair kVal keVal
  let pArg : CPS.Val := .VPair x pCont
  have hLookupPush : CPS.lookupClosure? sKE l = some (cpsFunc fCpsSrc) := by
    have hExtPush :
        CpsExtends s sKE := by
      exact cpsExtends_trans
        (cpsExtends_cons s (fun _ y => k y))
        (cpsExtends_cons ((fun _ y => k y) :: s) (fun _ y => ke y))
    exact hExtPush l (cpsFunc fCpsSrc) hLookup
  have hEvalCallBody : CPS.Eval sKE h ((cpsFunc fCpsSrc) (.VCont l) pArg) r := by
    dsimp [cpsFunc, cpsFunc', sKE, pArg, pCont, kVal, keVal]
    apply CPS.Eval.EvalBind
    · exact CPS.EvalP.EvalFst (s := sKE) (h := h) (v1 := x) (v2 := pCont)
    · apply CPS.Eval.EvalBind
      · exact CPS.EvalP.EvalSnd (s := sKE) (h := h) (v1 := x) (v2 := pCont)
      · apply CPS.Eval.EvalBind
        · exact CPS.EvalP.EvalFst (s := sKE) (h := h) (v1 := kVal) (v2 := keVal)
        · apply CPS.Eval.EvalBind
          · exact CPS.EvalP.EvalSnd (s := sKE) (h := h) (v1 := kVal) (v2 := keVal)
          · simpa [sKE] using hEvalBody
  have hEvalCall : CPS.Eval sKE h (.Call (.VCont l) pArg) r := by
    exact CPS.Eval.EvalApp
      (s1 := sKE) (h1 := h)
      (l := l) (v1 := pArg)
      (f := cpsFunc fCpsSrc) (v2 := r)
      hLookupPush hEvalCallBody
  apply CPS.Eval.EvalBind
  · exact CPS.EvalP.EvalAbs (s := s) (h := h) (e1 := fun _ y => k y)
  · apply CPS.Eval.EvalBind
    · exact CPS.EvalP.EvalAbs (s := (fun _ y => k y) :: s) (h := h) (e1 := fun _ y => ke y)
    · apply CPS.Eval.EvalBind
      · exact CPS.EvalP.EvalPair
          (s := (fun _ y => ke y) :: (fun _ y => k y) :: s)
          (h := h)
          (v1 := .VCont s.length) (v2 := .VCont (Nat.succ s.length))
      · apply CPS.Eval.EvalBind
        · exact CPS.EvalP.EvalPair
            (s := (fun _ y => ke y) :: (fun _ y => k y) :: s)
            (h := h)
            (v1 := x)
            (v2 := .VPair (.VCont s.length) (.VCont (Nat.succ s.length)))
        · simpa using hEvalCall

theorem compRef_of_compH
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {hCore : Core.Heap} {hCps : CPS.Heap} :
    CompH sCore sCps hCore hCps →
      Comp sCore sCps (.VRef hCore.length) (.VRef hCps.length) := by
  intro hComp
  have hLen : hCore.length = hCps.length := compH_length hComp
  simpa [hLen] using (Comp.CompRef (sCore := sCore) (sCps := sCps) hCore.length)

theorem compLoose_of_comp
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {vCore : Core.Val} {vCps : CPS.Val} :
    Comp sCore sCps vCore vCps →
      CompLoose vCore vCps := by
  intro hComp
  induction hComp with
  | CompFunc lCore lCps _G _fCore _fCpsSrc _hEq _hG _hLookupCore _hLookupCps =>
      simpa using (CompLoose.CompFunc lCore (.VCont lCps))
  | CompUnit =>
      exact CompLoose.CompUnit
  | CompPair xCore yCore xCps yCps _ _ ihX ihY =>
      exact CompLoose.CompPair xCore yCore xCps yCps ihX ihY
  | CompInl vCore vCps _ ih =>
      exact CompLoose.CompInl vCore vCps ih
  | CompInr vCore vCps _ ih =>
      exact CompLoose.CompInr vCore vCps ih
  | CompRef l =>
      simpa using (CompLoose.CompRef l (.VRef l))
  | CompBase b =>
      exact CompLoose.CompBase b

theorem compRLoose_of_compR
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {rCore : Core.Result} {rCps : CPS.Result} :
    CompR sCore sCps rCore rCps →
      CompRLoose rCore rCps := by
  intro hComp
  cases hComp with
  | CompAns vCore vCps h =>
      exact CompRLoose.CompAns vCore vCps (compLoose_of_comp h)
  | CompEx vCore vCps h =>
      exact CompRLoose.CompEx vCore vCps (compLoose_of_comp h)

theorem comp_ref_eq
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {l : Nat} {vCps : CPS.Val} :
    Comp sCore sCps (.VRef l) vCps →
      vCps = .VRef l := by
  intro hComp
  cases hComp with
  | CompRef _ =>
      rfl

theorem comp_func_inv
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {lCore : Nat} {vCps : CPS.Val} :
    Comp sCore sCps (.VFunc lCore) vCps →
      ∃ (lCps : Nat)
        (G : List (Core.Val × CPS.Val))
        (fCore : Core.Closure)
        (fCpsSrc : CPS.Val → CPS.Val → Core.Exp CPS.Val),
        vCps = .VCont lCps ∧
        (∀ F1 F2 x1 x2,
          Core.ExpEquiv
            ((x1, x2) :: (F1, F2) :: G)
            (fCore F1 x1) (fCpsSrc F2 x2)) ∧
        (∀ vCore vCps, (vCore, vCps) ∈ G → Comp sCore sCps vCore vCps) ∧
        Core.lookupClosure? sCore lCore = some fCore ∧
        CPS.lookupClosure? sCps lCps = some (cpsFunc fCpsSrc) := by
  intro hComp
  cases hComp with
  | CompFunc lCore' lCps G fCore fCpsSrc hEq hGComp hLookupCore hLookupCps =>
      exact ⟨lCps, G, fCore, fCpsSrc, rfl, hEq, hGComp, hLookupCore, hLookupCps⟩

theorem comp_pair_inv
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {xCore yCore : Core.Val} {vCps : CPS.Val} :
    Comp sCore sCps (.VPair xCore yCore) vCps →
      ∃ (xCps yCps : CPS.Val),
        vCps = .VPair xCps yCps ∧
        Comp sCore sCps xCore xCps ∧
        Comp sCore sCps yCore yCps := by
  intro hComp
  cases hComp with
  | CompPair _ _ xCps yCps hX hY =>
      exact ⟨xCps, yCps, rfl, hX, hY⟩

theorem comp_inl_inv
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {xCore : Core.Val} {vCps : CPS.Val} :
    Comp sCore sCps (.VInl xCore) vCps →
      ∃ (xCps : CPS.Val),
        vCps = .VInl xCps ∧
        Comp sCore sCps xCore xCps := by
  intro hComp
  cases hComp with
  | CompInl _ xCps hX =>
      exact ⟨xCps, rfl, hX⟩

theorem comp_inr_inv
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {xCore : Core.Val} {vCps : CPS.Val} :
    Comp sCore sCps (.VInr xCore) vCps →
      ∃ (xCps : CPS.Val),
        vCps = .VInr xCps ∧
        Comp sCore sCps xCore xCps := by
  intro hComp
  cases hComp with
  | CompInr _ xCps hX =>
      exact ⟨xCps, rfl, hX⟩

theorem comp_base_inv
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {b : LeanCompiler.Untyped.Base.Base} {vCps : CPS.Val} :
    Comp sCore sCps (.VBase b) vCps →
      vCps = .VBase b := by
  intro hComp
  cases hComp with
  | CompBase _ =>
      rfl

theorem compR_ans_inv
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {vCore : Core.Val} {rCps : CPS.Result} :
    CompR sCore sCps (.Ans vCore) rCps →
      ∃ (vCps : CPS.Val), rCps = .Ans vCps ∧ Comp sCore sCps vCore vCps := by
  intro hCompR
  cases hCompR with
  | CompAns _ vCps hComp =>
      exact ⟨vCps, rfl, hComp⟩

theorem compR_ex_inv
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {vCore : Core.Val} {rCps : CPS.Result} :
    CompR sCore sCps (.Ex vCore) rCps →
      ∃ (vCps : CPS.Val), rCps = .Ex vCps ∧ Comp sCore sCps vCore vCps := by
  intro hCompR
  cases hCompR with
  | CompEx _ vCps hComp =>
      exact ⟨vCps, rfl, hComp⟩

theorem compR_ans_func_inv
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {lCore : Nat} {rCps : CPS.Result} :
    CompR sCore sCps (.Ans (.VFunc lCore)) rCps →
      ∃ (lCps : Nat)
        (G : List (Core.Val × CPS.Val))
        (fCore : Core.Closure)
        (fCpsSrc : CPS.Val → CPS.Val → Core.Exp CPS.Val),
        rCps = .Ans (.VCont lCps) ∧
        (∀ F1 F2 x1 x2,
          Core.ExpEquiv
            ((x1, x2) :: (F1, F2) :: G)
            (fCore F1 x1) (fCpsSrc F2 x2)) ∧
        (∀ vCore vCps, (vCore, vCps) ∈ G → Comp sCore sCps vCore vCps) ∧
        Core.lookupClosure? sCore lCore = some fCore ∧
        CPS.lookupClosure? sCps lCps = some (cpsFunc fCpsSrc) := by
  intro hCompR
  rcases compR_ans_inv hCompR with ⟨vCps, hEqAns, hCompFunc⟩
  rcases comp_func_inv hCompFunc with
    ⟨lCps, G, fCore, fCpsSrc, hEqV, hEqBody, hCompG, hLookupCore, hLookupCps⟩
  cases hEqAns
  cases hEqV
  exact ⟨lCps, G, fCore, fCpsSrc, rfl, hEqBody, hCompG, hLookupCore, hLookupCps⟩

theorem compR_ans_inl_inv
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {vCore : Core.Val} {rCps : CPS.Result} :
    CompR sCore sCps (.Ans (.VInl vCore)) rCps →
      ∃ (vCps : CPS.Val), rCps = .Ans (.VInl vCps) ∧ Comp sCore sCps vCore vCps := by
  intro hCompR
  rcases compR_ans_inv hCompR with ⟨vAnsCps, hEqAns, hCompInl⟩
  cases hEqAns
  rcases comp_inl_inv hCompInl with ⟨vCps, hEqInl, hCompV⟩
  cases hEqInl
  exact ⟨vCps, rfl, hCompV⟩

theorem compR_ans_inr_inv
    {sCore : Core.Closures} {sCps : CPS.Closures}
    {vCore : Core.Val} {rCps : CPS.Result} :
    CompR sCore sCps (.Ans (.VInr vCore)) rCps →
      ∃ (vCps : CPS.Val), rCps = .Ans (.VInr vCps) ∧ Comp sCore sCps vCore vCps := by
  intro hCompR
  rcases compR_ans_inv hCompR with ⟨vAnsCps, hEqAns, hCompInr⟩
  cases hEqAns
  rcases comp_inr_inv hCompInr with ⟨vCps, hEqInr, hCompV⟩
  cases hEqInr
  exact ⟨vCps, rfl, hCompV⟩

def answer (r : CPS.Result) (onAns : CPS.Val → Prop) (onEx : CPS.Val → Prop) : Prop :=
  match r with
  | .Ans v => onAns v
  | .Ex v => onEx v

theorem answer_ans {PAns : CPS.Val → Prop} {PEx : CPS.Val → Prop} {v : CPS.Val} :
    PAns v → answer (.Ans v) PAns PEx := by
  intro h
  exact h

theorem answer_ex {PAns : CPS.Val → Prop} {PEx : CPS.Val → Prop} {v : CPS.Val} :
    PEx v → answer (.Ex v) PAns PEx := by
  intro h
  exact h

theorem cpsExp_correct_app_body_of_ih
    {sCoreArg : Core.Closures} {hCoreArg : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {rCore : Core.Result}
    {lCore : Nat} {vArgCore : Core.Val}
    {fCore : Core.Closure}
    (hSub :
      ∀ (G : List (Core.Val × CPS.Val)) (eCps : Core.Exp CPS.Val),
        Core.ExpEquiv G (fCore (.VFunc lCore) vArgCore) eCps →
          ∀ (sCps : CPS.Closures) (hCps : CPS.Heap),
            (∀ vCore vCps, (vCore, vCps) ∈ G → Comp sCoreArg sCps vCore vCps) →
            CompH sCoreArg sCps hCoreArg hCps →
              ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
                ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
                  (∀ r,
                    answer rCps
                      (fun vCps =>
                        CPS.Eval sCps' hCps' (k vCps) r →
                        CPS.Eval sCps hCps (cpsExp eCps k ke) r)
                      (fun vCps =>
                        CPS.Eval sCps' hCps' (ke vCps) r →
                        CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
                  CompR sCore' sCps' rCore rCps ∧
                  CpsExtends sCps sCps' ∧
                  CompH sCore' sCps' hCore' hCps')
    {lCps : Nat}
    {G : List (Core.Val × CPS.Val)}
    {fCpsSrc : CPS.Val → CPS.Val → Core.Exp CPS.Val}
    {vArgCps : CPS.Val}
    {sCpsArg : CPS.Closures} {hCpsArg : CPS.Heap}
    (hCompArg : Comp sCoreArg sCpsArg vArgCore vArgCps)
    (hCompHArg : CompH sCoreArg sCpsArg hCoreArg hCpsArg)
    (hEqBody :
      ∀ F1 F2 x1 x2,
        Core.ExpEquiv
          ((x1, x2) :: (F1, F2) :: G)
          (fCore F1 x1) (fCpsSrc F2 x2))
    (hCompG :
      ∀ uCore uCps, (uCore, uCps) ∈ G → Comp sCoreArg sCpsArg uCore uCps)
    (hLookupCore : Core.lookupClosure? sCoreArg lCore = some fCore)
    (hLookupCps : CPS.lookupClosure? sCpsArg lCps = some (cpsFunc fCpsSrc)) :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (.Call (.VCont sCpsArg.length) w) r →
              CPS.Eval
                ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg)
                hCpsArg
                (cpsExp (fCpsSrc (.VCont lCps) vArgCps)
                  (fun y => .Call (.VCont sCpsArg.length) y)
                  (fun y => .Call (.VCont (Nat.succ sCpsArg.length)) y))
                r)
            (fun w =>
              CPS.Eval sCps' hCps' (.Call (.VCont (Nat.succ sCpsArg.length)) w) r →
              CPS.Eval
                ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg)
                hCpsArg
                (cpsExp (fCpsSrc (.VCont lCps) vArgCps)
                  (fun y => .Call (.VCont sCpsArg.length) y)
                  (fun y => .Call (.VCont (Nat.succ sCpsArg.length)) y))
                r)) ∧
        CompR sCore' sCps' rCore rCps ∧
        CpsExtends ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg) sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  have hCompFunc :
      Comp sCoreArg sCpsArg (.VFunc lCore) (.VCont lCps) := by
    exact Comp.CompFunc lCore lCps G fCore fCpsSrc hEqBody hCompG hLookupCore hLookupCps
  have hCtx :
      ∀ vCore vCps,
        (vCore, vCps) ∈
            ((vArgCore, vArgCps) :: (.VFunc lCore, .VCont lCps) :: G) →
          Comp sCoreArg ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg) vCore vCps := by
    intro vCore vCps hIn
    exact comp_pushA_xF_ctx hIn hCompArg hCompFunc hCompG
  have hCompHPush :
      CompH sCoreArg ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg) hCoreArg hCpsArg := by
    exact compH_extend hCompHArg
      (coreExtends_refl sCoreArg)
      (cpsExtends_trans
        (cpsExtends_cons sCpsArg (fun _ y => k y))
        (cpsExtends_cons ((fun _ y => k y) :: sCpsArg) (fun _ y => ke y)))
  have hEqEval :
      Core.ExpEquiv
        ((vArgCore, vArgCps) :: (.VFunc lCore, .VCont lCps) :: G)
        (fCore (.VFunc lCore) vArgCore)
        (fCpsSrc (.VCont lCps) vArgCps) := by
    simpa using hEqBody (.VFunc lCore) (.VCont lCps) vArgCore vArgCps
  exact hSub
    ((vArgCore, vArgCps) :: (.VFunc lCore, .VCont lCps) :: G)
    (fCpsSrc (.VCont lCps) vArgCps)
    hEqEval
    ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg) hCpsArg
    hCtx hCompHPush
    (fun y => .Call (.VCont sCpsArg.length) y)
    (fun y => .Call (.VCont (Nat.succ sCpsArg.length)) y)

/--
Coq-style generalized CPS simulation spec (`cpsExp_correct` in `CPSifyCorrect.v`):
the statement is continuation-parametric and threads closure/heap extensions.
-/
def CpsExpCorrectGeneralSpec : Prop :=
  ∀ (sCore : Core.Closures) (hCore : Core.Heap) (eCore : Core.ExpV)
    (sCore' : Core.Closures) (hCore' : Core.Heap) (rCore : Core.Result),
    Core.Eval sCore hCore eCore sCore' hCore' rCore →
      ∀ (G : List (Core.Val × CPS.Val)) (eCps : Core.Exp CPS.Val),
        Core.ExpEquiv G eCore eCps →
          ∀ (sCps : CPS.Closures) (hCps : CPS.Heap),
            (∀ vCore vCps, (vCore, vCps) ∈ G → Comp sCore sCps vCore vCps) →
            CompH sCore sCps hCore hCps →
              ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
                ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
                  (∀ r,
                    answer rCps
                      (fun vCps =>
                        CPS.Eval sCps' hCps' (k vCps) r →
                        CPS.Eval sCps hCps (cpsExp eCps k ke) r)
                      (fun vCps =>
                        CPS.Eval sCps' hCps' (ke vCps) r →
                        CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
                  CompR sCore' sCps' rCore rCps ∧
                  CpsExtends sCps sCps' ∧
                  CompH sCore' sCps' hCore' hCps'

theorem cpsExp_correct_case_var
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {vCore : Core.Val} {vCps : CPS.Val}
    (hCompV : Comp sCore sCps vCore vCps)
    (hCompH : CompH sCore sCps hCore hCps) :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Var vCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Var vCps) k ke) r)) ∧
        CompR sCore sCps' (.Ans vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  refine ⟨sCps, hCps, .Ans vCps, ?_, ?_, ?_, ?_⟩
  · intro r
    intro hEval
    simpa [answer, cpsExp] using hEval
  · exact CompR.CompAns vCore vCps hCompV
  · exact cpsExtends_refl sCps
  · exact hCompH

theorem cpsExp_correct_case_unit
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    (hCompH : CompH sCore sCps hCore hCps) :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Unit) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Unit) k ke) r)) ∧
        CompR sCore sCps' (.Ans .VUnit) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  refine ⟨sCps, hCps, .Ans .VUnit, ?_, ?_, ?_, ?_⟩
  · intro r
    refine answer_ans ?_
    intro hK
    simpa [cpsExp] using
      (CPS.Eval.EvalBind
        (s1 := sCps) (h1 := hCps)
        (p := .Unit) (e := fun x => k x)
        (s2 := sCps) (h2 := hCps)
        (v1 := .VUnit) (v2 := r)
        (CPS.EvalP.EvalUnit (s := sCps) (h := hCps))
        (by simpa using hK))
  · exact CompR.CompAns .VUnit .VUnit Comp.CompUnit
  · exact cpsExtends_refl sCps
  · exact hCompH

theorem cpsExp_correct_case_abs
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {G : List (Core.Val × CPS.Val)}
    {fCore : Core.Closure}
    {fCps : CPS.Val → CPS.Val → Core.Exp CPS.Val}
    (hEqBody :
      ∀ F1 F2 x1 x2,
        Core.ExpEquiv
          ((x1, x2) :: (F1, F2) :: G)
          (fCore F1 x1) (fCps F2 x2))
    (hCompG :
      ∀ vCore vCps, (vCore, vCps) ∈ G → Comp sCore sCps vCore vCps)
    (hCompH : CompH sCore sCps hCore hCps) :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Abs fCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Abs fCps) k ke) r)) ∧
        CompR (fCore :: sCore) sCps' (.Ans (.VFunc sCore.length)) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH (fCore :: sCore) sCps' hCore hCps' := by
  intro k ke
  let fCpsClosure : CPS.Closure := cpsFunc fCps
  let sCps' : CPS.Closures := fCpsClosure :: sCps
  refine ⟨sCps', hCps, .Ans (.VCont sCps.length), ?_, ?_, ?_, ?_⟩
  · intro r
    refine answer_ans ?_
    intro hK
    simpa [cpsExp, sCps', fCpsClosure] using
      (CPS.Eval.EvalBind
        (s1 := sCps) (h1 := hCps)
        (p := .Abs (cpsFunc fCps)) (e := fun x => k x)
        (s2 := sCps') (h2 := hCps)
        (v1 := .VCont sCps.length) (v2 := r)
        (CPS.EvalP.EvalAbs (s := sCps) (h := hCps) (e1 := cpsFunc fCps))
        (by simpa [sCps'] using hK))
  ·
    refine CompR.CompAns (.VFunc sCore.length) (.VCont sCps.length) ?_
    refine Comp.CompFunc sCore.length sCps.length G fCore fCps ?_ ?_ ?_ ?_
    · intro F1 F2 x1 x2
      simpa using hEqBody F1 F2 x1 x2
    · intro vCore vCps hIn
      exact comp_extend (hCompG vCore vCps hIn)
        (coreExtends_cons sCore fCore)
        (cpsExtends_cons sCps (cpsFunc fCps))
    · simp [Core.lookupClosure?]
    · simp [sCps', fCpsClosure, CPS.lookupClosure?]
  · exact cpsExtends_cons sCps (cpsFunc fCps)
  · exact compH_extend hCompH
      (coreExtends_cons sCore fCore)
      (cpsExtends_cons sCps (cpsFunc fCps))

theorem cpsExp_correct_case_const
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    (b : LeanCompiler.Untyped.Base.Base)
    (hCompH : CompH sCore sCps hCore hCps) :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Const b) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Const b) k ke) r)) ∧
        CompR sCore sCps' (.Ans (.VBase b)) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  refine ⟨sCps, hCps, .Ans (.VBase b), ?_, ?_, ?_, ?_⟩
  · intro r
    refine answer_ans ?_
    intro hK
    simpa [cpsExp] using
      (CPS.Eval.EvalBind
        (s1 := sCps) (h1 := hCps)
        (p := .Const b) (e := fun x => k x)
        (s2 := sCps) (h2 := hCps)
        (v1 := .VBase b) (v2 := r)
        (CPS.EvalP.EvalConst (s := sCps) (h := hCps) (b := b))
        (by simpa using hK))
  · exact CompR.CompAns (.VBase b) (.VBase b) (Comp.CompBase b)
  · exact cpsExtends_refl sCps
  · exact hCompH

theorem cpsExp_correct_case_app_ex1
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eFun eArg : Core.Exp CPS.Val}
    {vCoreEx : Core.Val}
    (hFun :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eFun k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eFun k ke) r)) ∧
          CompR sCore sCps' (.Ex vCoreEx) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.App eFun eArg) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.App eFun eArg) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCoreEx) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kFun : CPS.Val → CPS.Exp CPS.Val :=
    fun f =>
      cpsExp eArg
        (fun x =>
          CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => k r)) (fun k' =>
            CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => ke r)) (fun ke' =>
              CPS.Exp.Bind (CPS.Primop.Pair k' ke') (fun p' =>
                CPS.Exp.Bind (CPS.Primop.Pair x p') (fun p =>
                  CPS.Exp.Call f p)))))
        ke
  rcases hFun kFun ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with
    ⟨vCps, hEqSub, hCompEx⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp eFun kFun ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp, kFun] using hRunSub
  · exact CompR.CompEx vCoreEx vCps hCompEx

theorem cpsExp_correct_case_app_ex2
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eFun eArg : Core.Exp CPS.Val}
    {vFunCore vArgCore : Core.Val}
    (hFun :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsFun : CPS.Closures) (hCpsFun : CPS.Heap) (rFun : CPS.Result),
          (∀ r,
            answer rFun
              (fun w =>
                CPS.Eval sCpsFun hCpsFun (k w) r →
                CPS.Eval sCps hCps (cpsExp eFun k ke) r)
              (fun w =>
                CPS.Eval sCpsFun hCpsFun (ke w) r →
                CPS.Eval sCps hCps (cpsExp eFun k ke) r)) ∧
          CompR sCoreMid sCpsFun (.Ans vFunCore) rFun ∧
          CpsExtends sCps sCpsFun ∧
          CompH sCoreMid sCpsFun hCoreMid hCpsFun)
    (hArg :
      ∀ (sCpsFun : CPS.Closures) (hCpsFun : CPS.Heap),
        CompH sCoreMid sCpsFun hCoreMid hCpsFun →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCpsFun hCpsFun (cpsExp eArg k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCpsFun hCpsFun (cpsExp eArg k ke) r)) ∧
            CompR sCore' sCps' (.Ex vArgCore) rCps ∧
            CpsExtends sCpsFun sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.App eFun eArg) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.App eFun eArg) k ke) r)) ∧
        CompR sCore' sCps' (.Ex vArgCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kFun : CPS.Val → CPS.Exp CPS.Val :=
    fun f =>
      cpsExp eArg
        (fun x =>
          CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => k r)) (fun k' =>
            CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => ke r)) (fun ke' =>
              CPS.Exp.Bind (CPS.Primop.Pair k' ke') (fun p' =>
                CPS.Exp.Bind (CPS.Primop.Pair x p') (fun p =>
                  CPS.Exp.Call f p)))))
        ke
  rcases hFun kFun ke with
    ⟨sCpsFun, hCpsFun, rFun, hAnswerFun, hCompRFun, hExtFun, hCompHFun⟩
  rcases compR_ans_inv hCompRFun with
    ⟨fCps, hEqFun, _hCompFun⟩
  cases hEqFun
  let kArg : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => k r)) (fun k' =>
        CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => ke r)) (fun ke' =>
          CPS.Exp.Bind (CPS.Primop.Pair k' ke') (fun p' =>
            CPS.Exp.Bind (CPS.Primop.Pair x p') (fun p =>
              CPS.Exp.Call fCps p))))
  rcases hArg sCpsFun hCpsFun hCompHFun kArg ke with
    ⟨sCps', hCps', rArg, hAnswerArg, hCompRArg, hExtArg, hCompHArg⟩
  rcases compR_ex_inv hCompRArg with
    ⟨vArgCps, hEqArg, hCompArg⟩
  cases hEqArg
  refine ⟨sCps', hCps', .Ex vArgCps, ?_, ?_, cpsExtends_trans hExtFun hExtArg, hCompHArg⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunArg : CPS.Eval sCpsFun hCpsFun (cpsExp eArg kArg ke) r := by
      exact hAnswerArg r hKe
    have hRunFunCont : CPS.Eval sCpsFun hCpsFun (kFun fCps) r := by
      simpa [kFun, kArg] using hRunArg
    have hRunFun : CPS.Eval sCps hCps (cpsExp eFun kFun ke) r := by
      exact hAnswerFun r hRunFunCont
    simpa [cpsExp, kFun] using hRunFun
  · exact CompR.CompEx vArgCore vArgCps hCompArg

theorem cpsExp_correct_case_app_ex2_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eFun eArg : Core.Exp CPS.Val}
    {vFunCore vArgCore : Core.Val}
    (hFun :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsFun : CPS.Closures) (hCpsFun : CPS.Heap) (rFun : CPS.Result),
          (∀ r,
            answer rFun
              (fun w =>
                CPS.Eval sCpsFun hCpsFun (k w) r →
                CPS.Eval sCps hCps (cpsExp eFun k ke) r)
              (fun w =>
                CPS.Eval sCpsFun hCpsFun (ke w) r →
                CPS.Eval sCps hCps (cpsExp eFun k ke) r)) ∧
          CompR sCoreMid sCpsFun (.Ans vFunCore) rFun ∧
          CpsExtends sCps sCpsFun ∧
          CompH sCoreMid sCpsFun hCoreMid hCpsFun)
    (hArg :
      ∀ (sCpsFun : CPS.Closures) (hCpsFun : CPS.Heap),
        CompH sCoreMid sCpsFun hCoreMid hCpsFun →
        CpsExtends sCps sCpsFun →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCpsFun hCpsFun (cpsExp eArg k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCpsFun hCpsFun (cpsExp eArg k ke) r)) ∧
            CompR sCore' sCps' (.Ex vArgCore) rCps ∧
            CpsExtends sCpsFun sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.App eFun eArg) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.App eFun eArg) k ke) r)) ∧
        CompR sCore' sCps' (.Ex vArgCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kFun : CPS.Val → CPS.Exp CPS.Val :=
    fun f =>
      cpsExp eArg
        (fun x =>
          CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => k r)) (fun k' =>
            CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => ke r)) (fun ke' =>
              CPS.Exp.Bind (CPS.Primop.Pair k' ke') (fun p' =>
                CPS.Exp.Bind (CPS.Primop.Pair x p') (fun p =>
                  CPS.Exp.Call f p)))))
        ke
  rcases hFun kFun ke with
    ⟨sCpsFun, hCpsFun, rFun, hAnswerFun, hCompRFun, hExtFun, hCompHFun⟩
  rcases compR_ans_inv hCompRFun with
    ⟨fCps, hEqFun, _hCompFun⟩
  cases hEqFun
  let kArg : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => k r)) (fun k' =>
        CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => ke r)) (fun ke' =>
          CPS.Exp.Bind (CPS.Primop.Pair k' ke') (fun p' =>
            CPS.Exp.Bind (CPS.Primop.Pair x p') (fun p =>
              CPS.Exp.Call fCps p))))
  rcases hArg sCpsFun hCpsFun hCompHFun hExtFun kArg ke with
    ⟨sCps', hCps', rArg, hAnswerArg, hCompRArg, hExtArg, hCompHArg⟩
  rcases compR_ex_inv hCompRArg with
    ⟨vArgCps, hEqArg, hCompArg⟩
  cases hEqArg
  refine ⟨sCps', hCps', .Ex vArgCps, ?_, ?_, cpsExtends_trans hExtFun hExtArg, hCompHArg⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunArg : CPS.Eval sCpsFun hCpsFun (cpsExp eArg kArg ke) r := by
      exact hAnswerArg r hKe
    have hRunFunCont : CPS.Eval sCpsFun hCpsFun (kFun fCps) r := by
      simpa [kFun, kArg] using hRunArg
    have hRunFun : CPS.Eval sCps hCps (cpsExp eFun kFun ke) r := by
      exact hAnswerFun r hRunFunCont
    simpa [cpsExp, kFun] using hRunFun
  · exact CompR.CompEx vArgCore vArgCps hCompArg

theorem cpsExp_correct_case_app_ans
    {sCoreFun : Core.Closures} {hCoreFun : Core.Heap}
    {sCoreArg : Core.Closures} {hCoreArg : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eFun eArg : Core.Exp CPS.Val}
    {lCore : Nat} {vArgCore : Core.Val} {rCore : Core.Result}
    (hFun :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsFun : CPS.Closures) (hCpsFun : CPS.Heap) (rFun : CPS.Result),
          (∀ r,
            answer rFun
              (fun w =>
                CPS.Eval sCpsFun hCpsFun (k w) r →
                CPS.Eval sCps hCps (cpsExp eFun k ke) r)
              (fun w =>
                CPS.Eval sCpsFun hCpsFun (ke w) r →
                CPS.Eval sCps hCps (cpsExp eFun k ke) r)) ∧
          CompR sCoreFun sCpsFun (.Ans (.VFunc lCore)) rFun ∧
          CpsExtends sCps sCpsFun ∧
          CompH sCoreFun sCpsFun hCoreFun hCpsFun)
    (hArg :
      ∀ (sCpsFun : CPS.Closures) (hCpsFun : CPS.Heap),
        CompH sCoreFun sCpsFun hCoreFun hCpsFun →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCpsArg : CPS.Closures) (hCpsArg : CPS.Heap) (rArg : CPS.Result),
            (∀ r,
              answer rArg
                (fun w =>
                  CPS.Eval sCpsArg hCpsArg (k w) r →
                  CPS.Eval sCpsFun hCpsFun (cpsExp eArg k ke) r)
                (fun w =>
                  CPS.Eval sCpsArg hCpsArg (ke w) r →
                  CPS.Eval sCpsFun hCpsFun (cpsExp eArg k ke) r)) ∧
            CompR sCoreArg sCpsArg (.Ans vArgCore) rArg ∧
            CpsExtends sCpsFun sCpsArg ∧
            CompH sCoreArg sCpsArg hCoreArg hCpsArg)
    (hCoreExt : CoreExtends sCoreFun sCoreArg)
    (hBody :
      ∀ (lCps : Nat)
        (G : List (Core.Val × CPS.Val))
        (fCore : Core.Closure)
        (fCpsSrc : CPS.Val → CPS.Val → Core.Exp CPS.Val)
        (vArgCps : CPS.Val)
        (sCpsArg : CPS.Closures) (hCpsArg : CPS.Heap),
        Comp sCoreArg sCpsArg vArgCore vArgCps →
        CompH sCoreArg sCpsArg hCoreArg hCpsArg →
        (∀ F1 F2 x1 x2,
          Core.ExpEquiv
            ((x1, x2) :: (F1, F2) :: G)
            (fCore F1 x1) (fCpsSrc F2 x2)) →
        (∀ uCore uCps, (uCore, uCps) ∈ G → Comp sCoreArg sCpsArg uCore uCps) →
        Core.lookupClosure? sCoreArg lCore = some fCore →
        CPS.lookupClosure? sCpsArg lCps = some (cpsFunc fCpsSrc) →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (.Call (.VCont sCpsArg.length) w) r →
                  CPS.Eval
                    ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg)
                    hCpsArg
                    (cpsExp (fCpsSrc (.VCont lCps) vArgCps)
                      (fun y => .Call (.VCont sCpsArg.length) y)
                      (fun y => .Call (.VCont (Nat.succ sCpsArg.length)) y))
                    r)
                (fun w =>
                  CPS.Eval sCps' hCps' (.Call (.VCont (Nat.succ sCpsArg.length)) w) r →
                  CPS.Eval
                    ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg)
                    hCpsArg
                    (cpsExp (fCpsSrc (.VCont lCps) vArgCps)
                      (fun y => .Call (.VCont sCpsArg.length) y)
                      (fun y => .Call (.VCont (Nat.succ sCpsArg.length)) y))
                    r)) ∧
            CompR sCore' sCps' rCore rCps ∧
            CpsExtends ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg) sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.App eFun eArg) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.App eFun eArg) k ke) r)) ∧
        CompR sCore' sCps' rCore rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kFun : CPS.Val → CPS.Exp CPS.Val :=
    fun f =>
      cpsExp eArg
        (fun x =>
          CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => k r)) (fun k' =>
            CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => ke r)) (fun ke' =>
              CPS.Exp.Bind (CPS.Primop.Pair k' ke') (fun p' =>
                CPS.Exp.Bind (CPS.Primop.Pair x p') (fun p =>
                  CPS.Exp.Call f p)))))
        ke
  rcases hFun kFun ke with
    ⟨sCpsFun, hCpsFun, rFun, hAnswerFun, hCompRFun, hExtFun, hCompHFun⟩
  rcases compR_ans_func_inv hCompRFun with
    ⟨lCps, G, fCore, fCpsSrc, hEqFun, hEqBody, hCompGFun, hLookupCoreFun, hLookupCpsFun⟩
  cases hEqFun
  let kArg : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => k r)) (fun k' =>
        CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => ke r)) (fun ke' =>
          CPS.Exp.Bind (CPS.Primop.Pair k' ke') (fun p' =>
            CPS.Exp.Bind (CPS.Primop.Pair x p') (fun p =>
              CPS.Exp.Call (.VCont lCps) p))))
  rcases hArg sCpsFun hCpsFun hCompHFun kArg ke with
    ⟨sCpsArg, hCpsArg, rArg, hAnswerArg, hCompRArg, hExtArg, hCompHArg⟩
  rcases compR_ans_inv hCompRArg with
    ⟨vArgCps, hEqArg, hCompArg⟩
  cases hEqArg
  have hCompGArg :
      ∀ uCore uCps, (uCore, uCps) ∈ G → Comp sCoreArg sCpsArg uCore uCps := by
    intro uCore uCps hIn
    exact comp_extend (hCompGFun uCore uCps hIn) hCoreExt hExtArg
  have hLookupCoreArg : Core.lookupClosure? sCoreArg lCore = some fCore := by
    exact hCoreExt lCore fCore hLookupCoreFun
  have hLookupCpsArg : CPS.lookupClosure? sCpsArg lCps = some (cpsFunc fCpsSrc) := by
    exact hExtArg lCps (cpsFunc fCpsSrc) hLookupCpsFun
  rcases hBody lCps G fCore fCpsSrc vArgCps sCpsArg hCpsArg
      hCompArg hCompHArg hEqBody hCompGArg hLookupCoreArg hLookupCpsArg k ke with
    ⟨sCpsBody, hCpsBody, rBody, hAnswerBody, hCompRBody, hExtBody, hCompHBody⟩
  have hExtPush :
      CpsExtends sCpsArg ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg) := by
    exact cpsExtends_trans
      (cpsExtends_cons sCpsArg (fun _ y => k y))
      (cpsExtends_cons ((fun _ y => k y) :: sCpsArg) (fun _ y => ke y))
  cases rBody with
  | Ans vAns =>
      refine ⟨sCpsBody, hCpsBody, .Ans vAns, ?_, hCompRBody, ?_, hCompHBody⟩
      · intro r
        refine answer_ans ?_
        intro hK
        have hLookupKBody :
            CPS.lookupClosure? sCpsBody sCpsArg.length = some (fun _ y => k y) := by
          exact hExtBody sCpsArg.length (fun _ y => k y) (cps_lookupClosure_push_k sCpsArg k ke)
        have hCallK : CPS.Eval sCpsBody hCpsBody (.Call (.VCont sCpsArg.length) vAns) r := by
          exact CPS.Eval.EvalApp
            (s1 := sCpsBody) (h1 := hCpsBody)
            (l := sCpsArg.length) (v1 := vAns)
            (f := (fun _ y => k y)) (v2 := r)
            hLookupKBody hK
        have hRunBody : CPS.Eval
            ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg)
            hCpsArg
            (cpsExp (fCpsSrc (.VCont lCps) vArgCps)
              (fun y => .Call (.VCont sCpsArg.length) y)
              (fun y => .Call (.VCont (Nat.succ sCpsArg.length)) y))
            r := by
          exact hAnswerBody r hCallK
        have hRunArgCont : CPS.Eval sCpsArg hCpsArg (kArg vArgCps) r := by
          simpa [kArg] using cpsEval_app_setup_of_body
            (s := sCpsArg) (h := hCpsArg)
            (k := k) (ke := ke)
            (l := lCps) (x := vArgCps)
            (fCpsSrc := fCpsSrc)
            (r := r)
            hLookupCpsArg hRunBody
        have hRunArg : CPS.Eval sCpsFun hCpsFun (cpsExp eArg kArg ke) r := by
          exact hAnswerArg r hRunArgCont
        have hRunFunCont : CPS.Eval sCpsFun hCpsFun (kFun (.VCont lCps)) r := by
          simpa [kFun, kArg] using hRunArg
        have hRunFun : CPS.Eval sCps hCps (cpsExp eFun kFun ke) r := by
          exact hAnswerFun r hRunFunCont
        simpa [cpsExp, kFun] using hRunFun
      · exact cpsExtends_trans hExtFun
          (cpsExtends_trans hExtArg
            (cpsExtends_trans hExtPush hExtBody))
  | Ex vEx =>
      refine ⟨sCpsBody, hCpsBody, .Ex vEx, ?_, hCompRBody, ?_, hCompHBody⟩
      · intro r
        refine answer_ex ?_
        intro hKe
        have hLookupKeBody :
            CPS.lookupClosure? sCpsBody (Nat.succ sCpsArg.length) = some (fun _ y => ke y) := by
          exact hExtBody (Nat.succ sCpsArg.length) (fun _ y => ke y) (cps_lookupClosure_push_ke sCpsArg k ke)
        have hCallKe : CPS.Eval sCpsBody hCpsBody (.Call (.VCont (Nat.succ sCpsArg.length)) vEx) r := by
          exact CPS.Eval.EvalApp
            (s1 := sCpsBody) (h1 := hCpsBody)
            (l := Nat.succ sCpsArg.length) (v1 := vEx)
            (f := (fun _ y => ke y)) (v2 := r)
            hLookupKeBody hKe
        have hRunBody : CPS.Eval
            ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg)
            hCpsArg
            (cpsExp (fCpsSrc (.VCont lCps) vArgCps)
              (fun y => .Call (.VCont sCpsArg.length) y)
              (fun y => .Call (.VCont (Nat.succ sCpsArg.length)) y))
            r := by
          exact hAnswerBody r hCallKe
        have hRunArgCont : CPS.Eval sCpsArg hCpsArg (kArg vArgCps) r := by
          simpa [kArg] using cpsEval_app_setup_of_body
            (s := sCpsArg) (h := hCpsArg)
            (k := k) (ke := ke)
            (l := lCps) (x := vArgCps)
            (fCpsSrc := fCpsSrc)
            (r := r)
            hLookupCpsArg hRunBody
        have hRunArg : CPS.Eval sCpsFun hCpsFun (cpsExp eArg kArg ke) r := by
          exact hAnswerArg r hRunArgCont
        have hRunFunCont : CPS.Eval sCpsFun hCpsFun (kFun (.VCont lCps)) r := by
          simpa [kFun, kArg] using hRunArg
        have hRunFun : CPS.Eval sCps hCps (cpsExp eFun kFun ke) r := by
          exact hAnswerFun r hRunFunCont
        simpa [cpsExp, kFun] using hRunFun
      · exact cpsExtends_trans hExtFun
          (cpsExtends_trans hExtArg
            (cpsExtends_trans hExtPush hExtBody))

theorem cpsExp_correct_case_app_ans_ext
    {sCoreFun : Core.Closures} {hCoreFun : Core.Heap}
    {sCoreArg : Core.Closures} {hCoreArg : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eFun eArg : Core.Exp CPS.Val}
    {lCore : Nat} {vArgCore : Core.Val} {rCore : Core.Result}
    (hFun :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsFun : CPS.Closures) (hCpsFun : CPS.Heap) (rFun : CPS.Result),
          (∀ r,
            answer rFun
              (fun w =>
                CPS.Eval sCpsFun hCpsFun (k w) r →
                CPS.Eval sCps hCps (cpsExp eFun k ke) r)
              (fun w =>
                CPS.Eval sCpsFun hCpsFun (ke w) r →
                CPS.Eval sCps hCps (cpsExp eFun k ke) r)) ∧
          CompR sCoreFun sCpsFun (.Ans (.VFunc lCore)) rFun ∧
          CpsExtends sCps sCpsFun ∧
          CompH sCoreFun sCpsFun hCoreFun hCpsFun)
    (hArg :
      ∀ (sCpsFun : CPS.Closures) (hCpsFun : CPS.Heap),
        CompH sCoreFun sCpsFun hCoreFun hCpsFun →
        CpsExtends sCps sCpsFun →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCpsArg : CPS.Closures) (hCpsArg : CPS.Heap) (rArg : CPS.Result),
            (∀ r,
              answer rArg
                (fun w =>
                  CPS.Eval sCpsArg hCpsArg (k w) r →
                  CPS.Eval sCpsFun hCpsFun (cpsExp eArg k ke) r)
                (fun w =>
                  CPS.Eval sCpsArg hCpsArg (ke w) r →
                  CPS.Eval sCpsFun hCpsFun (cpsExp eArg k ke) r)) ∧
            CompR sCoreArg sCpsArg (.Ans vArgCore) rArg ∧
            CpsExtends sCpsFun sCpsArg ∧
            CompH sCoreArg sCpsArg hCoreArg hCpsArg)
    (hCoreExt : CoreExtends sCoreFun sCoreArg)
    (hBody :
      ∀ (lCps : Nat)
        (G : List (Core.Val × CPS.Val))
        (fCore : Core.Closure)
        (fCpsSrc : CPS.Val → CPS.Val → Core.Exp CPS.Val)
        (vArgCps : CPS.Val)
        (sCpsArg : CPS.Closures) (hCpsArg : CPS.Heap),
        Comp sCoreArg sCpsArg vArgCore vArgCps →
        CompH sCoreArg sCpsArg hCoreArg hCpsArg →
        (∀ F1 F2 x1 x2,
          Core.ExpEquiv
            ((x1, x2) :: (F1, F2) :: G)
            (fCore F1 x1) (fCpsSrc F2 x2)) →
        (∀ uCore uCps, (uCore, uCps) ∈ G → Comp sCoreArg sCpsArg uCore uCps) →
        Core.lookupClosure? sCoreArg lCore = some fCore →
        CPS.lookupClosure? sCpsArg lCps = some (cpsFunc fCpsSrc) →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (.Call (.VCont sCpsArg.length) w) r →
                  CPS.Eval
                    ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg)
                    hCpsArg
                    (cpsExp (fCpsSrc (.VCont lCps) vArgCps)
                      (fun y => .Call (.VCont sCpsArg.length) y)
                      (fun y => .Call (.VCont (Nat.succ sCpsArg.length)) y))
                    r)
                (fun w =>
                  CPS.Eval sCps' hCps' (.Call (.VCont (Nat.succ sCpsArg.length)) w) r →
                  CPS.Eval
                    ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg)
                    hCpsArg
                    (cpsExp (fCpsSrc (.VCont lCps) vArgCps)
                      (fun y => .Call (.VCont sCpsArg.length) y)
                      (fun y => .Call (.VCont (Nat.succ sCpsArg.length)) y))
                    r)) ∧
            CompR sCore' sCps' rCore rCps ∧
            CpsExtends ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg) sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.App eFun eArg) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.App eFun eArg) k ke) r)) ∧
        CompR sCore' sCps' rCore rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kFun : CPS.Val → CPS.Exp CPS.Val :=
    fun f =>
      cpsExp eArg
        (fun x =>
          CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => k r)) (fun k' =>
            CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => ke r)) (fun ke' =>
              CPS.Exp.Bind (CPS.Primop.Pair k' ke') (fun p' =>
                CPS.Exp.Bind (CPS.Primop.Pair x p') (fun p =>
                  CPS.Exp.Call f p)))))
        ke
  rcases hFun kFun ke with
    ⟨sCpsFun, hCpsFun, rFun, hAnswerFun, hCompRFun, hExtFun, hCompHFun⟩
  rcases compR_ans_func_inv hCompRFun with
    ⟨lCps, G, fCore, fCpsSrc, hEqFun, hEqBody, hCompGFun, hLookupCoreFun, hLookupCpsFun⟩
  cases hEqFun
  let kArg : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => k r)) (fun k' =>
        CPS.Exp.Bind (CPS.Primop.Abs (fun _ r => ke r)) (fun ke' =>
          CPS.Exp.Bind (CPS.Primop.Pair k' ke') (fun p' =>
            CPS.Exp.Bind (CPS.Primop.Pair x p') (fun p =>
              CPS.Exp.Call (.VCont lCps) p))))
  rcases hArg sCpsFun hCpsFun hCompHFun hExtFun kArg ke with
    ⟨sCpsArg, hCpsArg, rArg, hAnswerArg, hCompRArg, hExtArg, hCompHArg⟩
  rcases compR_ans_inv hCompRArg with
    ⟨vArgCps, hEqArg, hCompArg⟩
  cases hEqArg
  have hCompGArg :
      ∀ uCore uCps, (uCore, uCps) ∈ G → Comp sCoreArg sCpsArg uCore uCps := by
    intro uCore uCps hIn
    exact comp_extend (hCompGFun uCore uCps hIn) hCoreExt hExtArg
  have hLookupCoreArg : Core.lookupClosure? sCoreArg lCore = some fCore := by
    exact hCoreExt lCore fCore hLookupCoreFun
  have hLookupCpsArg : CPS.lookupClosure? sCpsArg lCps = some (cpsFunc fCpsSrc) := by
    exact hExtArg lCps (cpsFunc fCpsSrc) hLookupCpsFun
  rcases hBody lCps G fCore fCpsSrc vArgCps sCpsArg hCpsArg
      hCompArg hCompHArg hEqBody hCompGArg hLookupCoreArg hLookupCpsArg k ke with
    ⟨sCpsBody, hCpsBody, rBody, hAnswerBody, hCompRBody, hExtBody, hCompHBody⟩
  have hExtPush :
      CpsExtends sCpsArg ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg) := by
    exact cpsExtends_trans
      (cpsExtends_cons sCpsArg (fun _ y => k y))
      (cpsExtends_cons ((fun _ y => k y) :: sCpsArg) (fun _ y => ke y))
  cases rBody with
  | Ans vAns =>
      refine ⟨sCpsBody, hCpsBody, .Ans vAns, ?_, hCompRBody, ?_, hCompHBody⟩
      · intro r
        refine answer_ans ?_
        intro hK
        have hLookupKBody :
            CPS.lookupClosure? sCpsBody sCpsArg.length = some (fun _ y => k y) := by
          exact hExtBody sCpsArg.length (fun _ y => k y) (cps_lookupClosure_push_k sCpsArg k ke)
        have hCallK : CPS.Eval sCpsBody hCpsBody (.Call (.VCont sCpsArg.length) vAns) r := by
          exact CPS.Eval.EvalApp
            (s1 := sCpsBody) (h1 := hCpsBody)
            (l := sCpsArg.length) (v1 := vAns)
            (f := (fun _ y => k y)) (v2 := r)
            hLookupKBody hK
        have hRunBody : CPS.Eval
            ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg)
            hCpsArg
            (cpsExp (fCpsSrc (.VCont lCps) vArgCps)
              (fun y => .Call (.VCont sCpsArg.length) y)
              (fun y => .Call (.VCont (Nat.succ sCpsArg.length)) y))
            r := by
          exact hAnswerBody r hCallK
        have hRunArgCont : CPS.Eval sCpsArg hCpsArg (kArg vArgCps) r := by
          simpa [kArg] using cpsEval_app_setup_of_body
            (s := sCpsArg) (h := hCpsArg)
            (k := k) (ke := ke)
            (l := lCps) (x := vArgCps)
            (fCpsSrc := fCpsSrc)
            (r := r)
            hLookupCpsArg hRunBody
        have hRunArg : CPS.Eval sCpsFun hCpsFun (cpsExp eArg kArg ke) r := by
          exact hAnswerArg r hRunArgCont
        have hRunFunCont : CPS.Eval sCpsFun hCpsFun (kFun (.VCont lCps)) r := by
          simpa [kFun, kArg] using hRunArg
        have hRunFun : CPS.Eval sCps hCps (cpsExp eFun kFun ke) r := by
          exact hAnswerFun r hRunFunCont
        simpa [cpsExp, kFun] using hRunFun
      · exact cpsExtends_trans hExtFun
          (cpsExtends_trans hExtArg
            (cpsExtends_trans hExtPush hExtBody))
  | Ex vEx =>
      refine ⟨sCpsBody, hCpsBody, .Ex vEx, ?_, hCompRBody, ?_, hCompHBody⟩
      · intro r
        refine answer_ex ?_
        intro hKe
        have hLookupKeBody :
            CPS.lookupClosure? sCpsBody (Nat.succ sCpsArg.length) = some (fun _ y => ke y) := by
          exact hExtBody (Nat.succ sCpsArg.length) (fun _ y => ke y) (cps_lookupClosure_push_ke sCpsArg k ke)
        have hCallKe : CPS.Eval sCpsBody hCpsBody (.Call (.VCont (Nat.succ sCpsArg.length)) vEx) r := by
          exact CPS.Eval.EvalApp
            (s1 := sCpsBody) (h1 := hCpsBody)
            (l := Nat.succ sCpsArg.length) (v1 := vEx)
            (f := (fun _ y => ke y)) (v2 := r)
            hLookupKeBody hKe
        have hRunBody : CPS.Eval
            ((fun _ y => ke y) :: (fun _ y => k y) :: sCpsArg)
            hCpsArg
            (cpsExp (fCpsSrc (.VCont lCps) vArgCps)
              (fun y => .Call (.VCont sCpsArg.length) y)
              (fun y => .Call (.VCont (Nat.succ sCpsArg.length)) y))
            r := by
          exact hAnswerBody r hCallKe
        have hRunArgCont : CPS.Eval sCpsArg hCpsArg (kArg vArgCps) r := by
          simpa [kArg] using cpsEval_app_setup_of_body
            (s := sCpsArg) (h := hCpsArg)
            (k := k) (ke := ke)
            (l := lCps) (x := vArgCps)
            (fCpsSrc := fCpsSrc)
            (r := r)
            hLookupCpsArg hRunBody
        have hRunArg : CPS.Eval sCpsFun hCpsFun (cpsExp eArg kArg ke) r := by
          exact hAnswerArg r hRunArgCont
        have hRunFunCont : CPS.Eval sCpsFun hCpsFun (kFun (.VCont lCps)) r := by
          simpa [kFun, kArg] using hRunArg
        have hRunFun : CPS.Eval sCps hCps (cpsExp eFun kFun ke) r := by
          exact hAnswerFun r hRunFunCont
        simpa [cpsExp, kFun] using hRunFun
      · exact cpsExtends_trans hExtFun
          (cpsExtends_trans hExtArg
            (cpsExtends_trans hExtPush hExtBody))

theorem cpsExp_correct_case_let_seq_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 : Core.Exp CPS.Val} {e2 : CPS.Val → Core.Exp CPS.Val}
    {vBindCore : Core.Val} {rCore : Core.Result}
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans vBindCore) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (vBindCps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 vBindCore vBindCps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        CpsExtends sCps sCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp (e2 vBindCps) k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp (e2 vBindCps) k ke) r)) ∧
            CompR sCore' sCps' rCore rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ELet e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ELet e1 e2) k ke) r)) ∧
        CompR sCore' sCps' rCore rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kLet : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp (e2 x) k ke
  rcases h1 kLet ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨vBindCps, hEq1, hCompBind⟩
  cases hEq1
  rcases h2 vBindCps sCps1 hCps1 hCompBind hCompH1 hExt1 k ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  cases r2 with
  | Ans vAns =>
      refine ⟨sCps', hCps', .Ans vAns, ?_, hCompR2, cpsExtends_trans hExt1 hExt2, hCompH2⟩
      intro r
      refine answer_ans ?_
      intro hK
      have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp (e2 vBindCps) k ke) r := by
        exact hAnswer2 r hK
      have hRun1Cont : CPS.Eval sCps1 hCps1 (kLet vBindCps) r := by
        simpa [kLet] using hRun2
      have hRun1 : CPS.Eval sCps hCps (cpsExp e1 kLet ke) r := by
        exact hAnswer1 r hRun1Cont
      simpa [cpsExp, kLet] using hRun1
  | Ex vEx =>
      refine ⟨sCps', hCps', .Ex vEx, ?_, hCompR2, cpsExtends_trans hExt1 hExt2, hCompH2⟩
      intro r
      refine answer_ex ?_
      intro hKe
      have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp (e2 vBindCps) k ke) r := by
        exact hAnswer2 r hKe
      have hRun1Cont : CPS.Eval sCps1 hCps1 (kLet vBindCps) r := by
        simpa [kLet] using hRun2
      have hRun1 : CPS.Eval sCps hCps (cpsExp e1 kLet ke) r := by
        exact hAnswer1 r hRun1Cont
      simpa [cpsExp, kLet] using hRun1

theorem cpsExp_correct_case_let_ex1
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 : Core.Exp CPS.Val} {e2 : CPS.Val → Core.Exp CPS.Val}
    {vCoreEx : Core.Val}
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCore sCps' (.Ex vCoreEx) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ELet e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ELet e1 e2) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCoreEx) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kLet : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp (e2 x) k ke
  rcases h1 kLet ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with
    ⟨vCps, hEqSub, hCompEx⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp e1 kLet ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp, kLet] using hRunSub
  · exact CompR.CompEx vCoreEx vCps hCompEx

theorem cpsExp_correct_case_let_seq
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 : Core.Exp CPS.Val} {e2 : CPS.Val → Core.Exp CPS.Val}
    {vBindCore : Core.Val} {rCore : Core.Result}
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans vBindCore) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (vBindCps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 vBindCore vBindCps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp (e2 vBindCps) k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp (e2 vBindCps) k ke) r)) ∧
            CompR sCore' sCps' rCore rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ELet e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ELet e1 e2) k ke) r)) ∧
        CompR sCore' sCps' rCore rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kLet : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp (e2 x) k ke
  rcases h1 kLet ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨vBindCps, hEq1, hCompBind⟩
  cases hEq1
  rcases h2 vBindCps sCps1 hCps1 hCompBind hCompH1 k ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  cases r2 with
  | Ans vAns =>
      refine ⟨sCps', hCps', .Ans vAns, ?_, hCompR2, cpsExtends_trans hExt1 hExt2, hCompH2⟩
      intro r
      refine answer_ans ?_
      intro hK
      have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp (e2 vBindCps) k ke) r := by
        exact hAnswer2 r hK
      have hRun1Cont : CPS.Eval sCps1 hCps1 (kLet vBindCps) r := by
        simpa [kLet] using hRun2
      have hRun1 : CPS.Eval sCps hCps (cpsExp e1 kLet ke) r := by
        exact hAnswer1 r hRun1Cont
      simpa [cpsExp, kLet] using hRun1
  | Ex vEx =>
      refine ⟨sCps', hCps', .Ex vEx, ?_, hCompR2, cpsExtends_trans hExt1 hExt2, hCompH2⟩
      intro r
      refine answer_ex ?_
      intro hKe
      have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp (e2 vBindCps) k ke) r := by
        exact hAnswer2 r hKe
      have hRun1Cont : CPS.Eval sCps1 hCps1 (kLet vBindCps) r := by
        simpa [kLet] using hRun2
      have hRun1 : CPS.Eval sCps hCps (cpsExp e1 kLet ke) r := by
        exact hAnswer1 r hRun1Cont
      simpa [cpsExp, kLet] using hRun1

theorem cpsExp_correct_case_pair_ans
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    {v1Core v2Core : Core.Val}
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans v1Core) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (v1Cps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 v1Core v1Cps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)) ∧
            CompR sCore' sCps' (.Ans v2Core) rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps')
    (hCoreExt : CoreExtends sCoreMid sCore') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Pair e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Pair e1 e2) k ke) r)) ∧
        CompR sCore' sCps' (.Ans (.VPair v1Core v2Core)) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kPairR : CPS.Val → CPS.Val → CPS.Exp CPS.Val :=
    fun x y =>
      CPS.Exp.Bind (.Pair x y) (fun p => k p)
  let k1 : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp e2 (fun y => kPairR x y) ke
  rcases h1 k1 ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨v1Cps, hEq1, hComp1⟩
  cases hEq1
  rcases h2 v1Cps sCps1 hCps1 hComp1 hCompH1 (fun y => kPairR v1Cps y) ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  rcases compR_ans_inv hCompR2 with
    ⟨v2Cps, hEq2, hComp2⟩
  cases hEq2
  refine ⟨sCps', hCps', .Ans (.VPair v1Cps v2Cps), ?_, ?_, cpsExtends_trans hExt1 hExt2, hCompH2⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hPairCont : CPS.Eval sCps' hCps' ((fun y => kPairR v1Cps y) v2Cps) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps') (h1 := hCps')
        (p := .Pair v1Cps v2Cps) (e := fun p => k p)
        (s2 := sCps') (h2 := hCps')
        (v1 := .VPair v1Cps v2Cps) (v2 := r)
        (CPS.EvalP.EvalPair (s := sCps') (h := hCps') (v1 := v1Cps) (v2 := v2Cps))
        hK
    have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp e2 (fun y => kPairR v1Cps y) ke) r := by
      exact hAnswer2 r hPairCont
    have hRun1Cont : CPS.Eval sCps1 hCps1 (k1 v1Cps) r := by
      simpa [k1, kPairR] using hRun2
    have hRun1 : CPS.Eval sCps hCps (cpsExp e1 k1 ke) r := by
      exact hAnswer1 r hRun1Cont
    simpa [cpsExp, k1] using hRun1
  ·
    have hComp1' : Comp sCore' sCps' v1Core v1Cps := by
      exact comp_extend hComp1 hCoreExt hExt2
    exact CompR.CompAns (.VPair v1Core v2Core) (.VPair v1Cps v2Cps)
      (Comp.CompPair v1Core v2Core v1Cps v2Cps hComp1' hComp2)

theorem cpsExp_correct_case_pair_ans_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    {v1Core v2Core : Core.Val}
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans v1Core) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (v1Cps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 v1Core v1Cps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        CpsExtends sCps sCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)) ∧
            CompR sCore' sCps' (.Ans v2Core) rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps')
    (hCoreExt : CoreExtends sCoreMid sCore') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Pair e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Pair e1 e2) k ke) r)) ∧
        CompR sCore' sCps' (.Ans (.VPair v1Core v2Core)) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kPairR : CPS.Val → CPS.Val → CPS.Exp CPS.Val :=
    fun x y =>
      CPS.Exp.Bind (.Pair x y) (fun p => k p)
  let k1 : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp e2 (fun y => kPairR x y) ke
  rcases h1 k1 ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨v1Cps, hEq1, hComp1⟩
  cases hEq1
  rcases h2 v1Cps sCps1 hCps1 hComp1 hCompH1 hExt1 (fun y => kPairR v1Cps y) ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  rcases compR_ans_inv hCompR2 with
    ⟨v2Cps, hEq2, hComp2⟩
  cases hEq2
  refine ⟨sCps', hCps', .Ans (.VPair v1Cps v2Cps), ?_, ?_, cpsExtends_trans hExt1 hExt2, hCompH2⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hPairCont : CPS.Eval sCps' hCps' ((fun y => kPairR v1Cps y) v2Cps) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps') (h1 := hCps')
        (p := .Pair v1Cps v2Cps) (e := fun p => k p)
        (s2 := sCps') (h2 := hCps')
        (v1 := .VPair v1Cps v2Cps) (v2 := r)
        (CPS.EvalP.EvalPair (s := sCps') (h := hCps') (v1 := v1Cps) (v2 := v2Cps))
        hK
    have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp e2 (fun y => kPairR v1Cps y) ke) r := by
      exact hAnswer2 r hPairCont
    have hRun1Cont : CPS.Eval sCps1 hCps1 (k1 v1Cps) r := by
      simpa [k1, kPairR] using hRun2
    have hRun1 : CPS.Eval sCps hCps (cpsExp e1 k1 ke) r := by
      exact hAnswer1 r hRun1Cont
    simpa [cpsExp, k1] using hRun1
  ·
    have hComp1' : Comp sCore' sCps' v1Core v1Cps := by
      exact comp_extend hComp1 hCoreExt hExt2
    exact CompR.CompAns (.VPair v1Core v2Core) (.VPair v1Cps v2Cps)
      (Comp.CompPair v1Core v2Core v1Cps v2Cps hComp1' hComp2)

theorem cpsExp_correct_case_pair_ex1
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    {vCoreEx : Core.Val}
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCore sCps' (.Ex vCoreEx) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Pair e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Pair e1 e2) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCoreEx) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kPairL : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      cpsExp e2
        (fun y =>
          CPS.Exp.Bind (.Pair x y) (fun p => k p))
        ke
  rcases h1 kPairL ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with
    ⟨vCps, hEqSub, hCompEx⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp e1 kPairL ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp, kPairL] using hRunSub
  · exact CompR.CompEx vCoreEx vCps hCompEx

theorem cpsExp_correct_case_pair_ex2
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    {v1Core vCoreEx : Core.Val}
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans v1Core) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (v1Cps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 v1Core v1Cps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)) ∧
            CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Pair e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Pair e1 e2) k ke) r)) ∧
        CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kPairR : CPS.Val → CPS.Val → CPS.Exp CPS.Val :=
    fun x y =>
      CPS.Exp.Bind (.Pair x y) (fun p => k p)
  let k1 : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp e2 (fun y => kPairR x y) ke
  rcases h1 k1 ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨v1Cps, hEq1, hComp1⟩
  cases hEq1
  rcases h2 v1Cps sCps1 hCps1 hComp1 hCompH1 (fun y => kPairR v1Cps y) ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  rcases compR_ex_inv hCompR2 with
    ⟨vExCps, hEq2, hCompEx⟩
  cases hEq2
  refine ⟨sCps', hCps', .Ex vExCps, ?_, ?_, cpsExtends_trans hExt1 hExt2, hCompH2⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp e2 (fun y => kPairR v1Cps y) ke) r := by
      exact hAnswer2 r hKe
    have hRun1Cont : CPS.Eval sCps1 hCps1 (k1 v1Cps) r := by
      simpa [k1, kPairR] using hRun2
    have hRun1 : CPS.Eval sCps hCps (cpsExp e1 k1 ke) r := by
      exact hAnswer1 r hRun1Cont
    simpa [cpsExp, k1] using hRun1
  · exact CompR.CompEx vCoreEx vExCps hCompEx

theorem cpsExp_correct_case_pair_ex2_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    {v1Core vCoreEx : Core.Val}
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans v1Core) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (v1Cps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 v1Core v1Cps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        CpsExtends sCps sCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)) ∧
            CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Pair e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Pair e1 e2) k ke) r)) ∧
        CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kPairR : CPS.Val → CPS.Val → CPS.Exp CPS.Val :=
    fun x y =>
      CPS.Exp.Bind (.Pair x y) (fun p => k p)
  let k1 : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp e2 (fun y => kPairR x y) ke
  rcases h1 k1 ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨v1Cps, hEq1, hComp1⟩
  cases hEq1
  rcases h2 v1Cps sCps1 hCps1 hComp1 hCompH1 hExt1 (fun y => kPairR v1Cps y) ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  rcases compR_ex_inv hCompR2 with
    ⟨vExCps, hEq2, hCompEx⟩
  cases hEq2
  refine ⟨sCps', hCps', .Ex vExCps, ?_, ?_, cpsExtends_trans hExt1 hExt2, hCompH2⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp e2 (fun y => kPairR v1Cps y) ke) r := by
      exact hAnswer2 r hKe
    have hRun1Cont : CPS.Eval sCps1 hCps1 (k1 v1Cps) r := by
      simpa [k1, kPairR] using hRun2
    have hRun1 : CPS.Eval sCps hCps (cpsExp e1 k1 ke) r := by
      exact hAnswer1 r hRun1Cont
    simpa [cpsExp, k1] using hRun1
  · exact CompR.CompEx vCoreEx vExCps hCompEx

theorem cpsExp_correct_case_read
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {l : Nat} {vCore : Core.Val}
    (hLookupCore : Core.lookup? hCore l = some vCore)
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ans (.VRef l)) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Read eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Read eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ans vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kRead : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.Read x) (fun y => k y)
  rcases hSub kRead ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ans_inv hCompRSub with
    ⟨vRefCps, hEqSub, hCompRef⟩
  cases hEqSub
  rcases compH_read_step hCompHSub hCompRef hLookupCore with
    ⟨vReadCps, hEvalRead, hCompRead⟩
  refine ⟨sCps', hCps', .Ans vReadCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hReadBind : CPS.Eval sCps' hCps' (kRead vRefCps) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps') (h1 := hCps')
        (p := .Read vRefCps) (e := fun y => k y)
        (s2 := sCps') (h2 := hCps')
        (v1 := vReadCps) (v2 := r)
        hEvalRead
        hK
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kRead ke) r := by
      exact hAnswerSub r hReadBind
    simpa [cpsExp, kRead] using hRunSub
  · exact CompR.CompAns vCore vReadCps hCompRead

theorem cpsExp_correct_case_read_ex
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ex vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Read eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Read eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kRead : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.Read x) (fun y => k y)
  rcases hSub kRead ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with
    ⟨vCps, hEqSub, hCompEx⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kRead ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp, kRead] using hRunSub
  · exact CompR.CompEx vCore vCps hCompEx

theorem cpsExp_correct_case_write_after_val
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eVal : Core.Exp CPS.Val}
    {l : Nat} {vRefCps : CPS.Val} {vCore : Core.Val}
    (hCompRef : Comp sCore sCps (.VRef l) vRefCps)
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eVal k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eVal k ke) r)) ∧
          CompR sCore sCps' (.Ans vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Write (.Var vRefCps) eVal) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Write (.Var vRefCps) eVal) k ke) r)) ∧
        CompR sCore sCps' (.Ans .VUnit) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' (Core.updateAt hCore l vCore) hCps' := by
  intro k ke
  let kWrite : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.Write vRefCps x) (fun u => k u)
  rcases hSub kWrite ke with
    ⟨sCps1, hCps1, rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ans_inv hCompRSub with
    ⟨vCps, hEqSub, hCompVal⟩
  cases hEqSub
  have hCompRef' : Comp sCore sCps1 (.VRef l) vRefCps := by
    exact comp_extend hCompRef (coreExtends_refl sCore) hExt
  rcases compH_write_step hCompHSub hCompRef' hCompVal with
    ⟨hCps2, hEvalWrite, hCompH2⟩
  refine ⟨sCps1, hCps2, .Ans .VUnit, ?_, ?_, hExt, ?_⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hRunWriteCont : CPS.Eval sCps1 hCps1 (kWrite vCps) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps1) (h1 := hCps1)
        (p := .Write vRefCps vCps) (e := fun u => k u)
        (s2 := sCps1) (h2 := hCps2)
        (v1 := .VUnit) (v2 := r)
        hEvalWrite
        hK
    have hRunSub : CPS.Eval sCps hCps (cpsExp eVal kWrite ke) r := by
      exact hAnswerSub r hRunWriteCont
    simpa [cpsExp, kWrite] using hRunSub
  · exact CompR.CompAns .VUnit .VUnit Comp.CompUnit
  · exact hCompH2

theorem cpsExp_correct_case_write_ans_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eRef eVal : Core.Exp CPS.Val}
    {lCore : Nat} {vCore : Core.Val}
    (hRef :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsRef : CPS.Closures) (hCpsRef : CPS.Heap) (rRef : CPS.Result),
          (∀ r,
            answer rRef
              (fun w =>
                CPS.Eval sCpsRef hCpsRef (k w) r →
                CPS.Eval sCps hCps (cpsExp eRef k ke) r)
              (fun w =>
                CPS.Eval sCpsRef hCpsRef (ke w) r →
                CPS.Eval sCps hCps (cpsExp eRef k ke) r)) ∧
          CompR sCoreMid sCpsRef (.Ans (.VRef lCore)) rRef ∧
          CpsExtends sCps sCpsRef ∧
          CompH sCoreMid sCpsRef hCoreMid hCpsRef)
    (hVal :
      ∀ (vRefCps : CPS.Val) (sCpsRef : CPS.Closures) (hCpsRef : CPS.Heap),
        Comp sCoreMid sCpsRef (.VRef lCore) vRefCps →
        CompH sCoreMid sCpsRef hCoreMid hCpsRef →
        CpsExtends sCps sCpsRef →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCpsRef hCpsRef (cpsExp eVal k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCpsRef hCpsRef (cpsExp eVal k ke) r)) ∧
            CompR sCore' sCps' (.Ans vCore) rCps ∧
            CpsExtends sCpsRef sCps' ∧
            CompH sCore' sCps' hCore' hCps')
    (hCoreExt : CoreExtends sCoreMid sCore') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Write eRef eVal) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Write eRef eVal) k ke) r)) ∧
        CompR sCore' sCps' (.Ans .VUnit) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' (Core.updateAt hCore' lCore vCore) hCps' := by
  intro k ke
  let kRef : CPS.Val → CPS.Exp CPS.Val :=
    fun r =>
      cpsExp eVal
        (fun x =>
          CPS.Exp.Bind (.Write r x) (fun u => k u))
        ke
  rcases hRef kRef ke with
    ⟨sCpsRef, hCpsRef, rRef, hAnswerRef, hCompRRef, hExtRef, hCompHRef⟩
  rcases compR_ans_inv hCompRRef with
    ⟨vRefCps, hEqRef, hCompRef⟩
  cases hEqRef
  have hValAfterRef :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCpsRef hCpsRef (cpsExp eVal k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCpsRef hCpsRef (cpsExp eVal k ke) r)) ∧
          CompR sCore' sCps' (.Ans vCore) rCps ∧
          CpsExtends sCpsRef sCps' ∧
          CompH sCore' sCps' hCore' hCps' := by
    intro kVal keVal
    exact hVal vRefCps sCpsRef hCpsRef hCompRef hCompHRef hExtRef kVal keVal
  have hCompRef' : Comp sCore' sCpsRef (.VRef lCore) vRefCps := by
    exact comp_extend hCompRef hCoreExt (cpsExtends_refl sCpsRef)
  rcases cpsExp_correct_case_write_after_val
      (sCore := sCore') (hCore := hCore')
      (sCps := sCpsRef) (hCps := hCpsRef)
      (eVal := eVal)
      (l := lCore) (vRefCps := vRefCps) (vCore := vCore)
      hCompRef' hValAfterRef k ke with
    ⟨sCps', hCps', rWrite, hAnswerWrite, hCompRWrite, hExtWrite, hCompHWrite⟩
  cases rWrite with
  | Ans vAns =>
      refine ⟨sCps', hCps', .Ans vAns, ?_, hCompRWrite, cpsExtends_trans hExtRef hExtWrite, hCompHWrite⟩
      intro r
      refine answer_ans ?_
      intro hK
      have hRunWriteVar : CPS.Eval sCpsRef hCpsRef (cpsExp (.Write (.Var vRefCps) eVal) k ke) r := by
        exact hAnswerWrite r hK
      have hRunRefCont : CPS.Eval sCpsRef hCpsRef (kRef vRefCps) r := by
        simpa [kRef, cpsExp] using hRunWriteVar
      have hRunRef : CPS.Eval sCps hCps (cpsExp eRef kRef ke) r := by
        exact hAnswerRef r hRunRefCont
      simpa [cpsExp, kRef] using hRunRef
  | Ex vEx =>
      refine ⟨sCps', hCps', .Ex vEx, ?_, hCompRWrite, cpsExtends_trans hExtRef hExtWrite, hCompHWrite⟩
      intro r
      refine answer_ex ?_
      intro hKe
      have hRunWriteVar : CPS.Eval sCpsRef hCpsRef (cpsExp (.Write (.Var vRefCps) eVal) k ke) r := by
        exact hAnswerWrite r hKe
      have hRunRefCont : CPS.Eval sCpsRef hCpsRef (kRef vRefCps) r := by
        simpa [kRef, cpsExp] using hRunWriteVar
      have hRunRef : CPS.Eval sCps hCps (cpsExp eRef kRef ke) r := by
        exact hAnswerRef r hRunRefCont
      simpa [cpsExp, kRef] using hRunRef

theorem cpsExp_correct_case_write_ex1
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eRef eVal : Core.Exp CPS.Val}
    {vCoreEx : Core.Val}
    (hRef :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eRef k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eRef k ke) r)) ∧
          CompR sCore sCps' (.Ex vCoreEx) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Write eRef eVal) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Write eRef eVal) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCoreEx) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kRef : CPS.Val → CPS.Exp CPS.Val :=
    fun r =>
      cpsExp eVal
        (fun x =>
          CPS.Exp.Bind (.Write r x) (fun u => k u))
        ke
  rcases hRef kRef ke with
    ⟨sCps', hCps', rRef, hAnswerRef, hCompRRef, hExt, hCompHRef⟩
  rcases compR_ex_inv hCompRRef with
    ⟨vExCps, hEqRef, hCompEx⟩
  cases hEqRef
  refine ⟨sCps', hCps', .Ex vExCps, ?_, ?_, hExt, hCompHRef⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunRef : CPS.Eval sCps hCps (cpsExp eRef kRef ke) r := by
      exact hAnswerRef r hKe
    simpa [cpsExp, kRef] using hRunRef
  · exact CompR.CompEx vCoreEx vExCps hCompEx

theorem cpsExp_correct_case_write_ex2
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eRef eVal : Core.Exp CPS.Val}
    {lCore : Nat} {vCoreEx : Core.Val}
    (hRef :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsRef : CPS.Closures) (hCpsRef : CPS.Heap) (rRef : CPS.Result),
          (∀ r,
            answer rRef
              (fun w =>
                CPS.Eval sCpsRef hCpsRef (k w) r →
                CPS.Eval sCps hCps (cpsExp eRef k ke) r)
              (fun w =>
                CPS.Eval sCpsRef hCpsRef (ke w) r →
                CPS.Eval sCps hCps (cpsExp eRef k ke) r)) ∧
          CompR sCoreMid sCpsRef (.Ans (.VRef lCore)) rRef ∧
          CpsExtends sCps sCpsRef ∧
          CompH sCoreMid sCpsRef hCoreMid hCpsRef)
    (hVal :
      ∀ (vRefCps : CPS.Val) (sCpsRef : CPS.Closures) (hCpsRef : CPS.Heap),
        Comp sCoreMid sCpsRef (.VRef lCore) vRefCps →
        CompH sCoreMid sCpsRef hCoreMid hCpsRef →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCpsRef hCpsRef (cpsExp eVal k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCpsRef hCpsRef (cpsExp eVal k ke) r)) ∧
            CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
            CpsExtends sCpsRef sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Write eRef eVal) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Write eRef eVal) k ke) r)) ∧
        CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kRef : CPS.Val → CPS.Exp CPS.Val :=
    fun r =>
      cpsExp eVal
        (fun x =>
          CPS.Exp.Bind (.Write r x) (fun u => k u))
        ke
  rcases hRef kRef ke with
    ⟨sCpsRef, hCpsRef, rRef, hAnswerRef, hCompRRef, hExtRef, hCompHRef⟩
  rcases compR_ans_inv hCompRRef with
    ⟨vRefCps, hEqRef, hCompRef⟩
  cases hEqRef
  let kVal : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.Write vRefCps x) (fun u => k u)
  rcases hVal vRefCps sCpsRef hCpsRef hCompRef hCompHRef kVal ke with
    ⟨sCps', hCps', rVal, hAnswerVal, hCompRVal, hExtVal, hCompHVal⟩
  rcases compR_ex_inv hCompRVal with
    ⟨vExCps, hEqVal, hCompEx⟩
  cases hEqVal
  refine ⟨sCps', hCps', .Ex vExCps, ?_, ?_, cpsExtends_trans hExtRef hExtVal, hCompHVal⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunVal : CPS.Eval sCpsRef hCpsRef (cpsExp eVal kVal ke) r := by
      exact hAnswerVal r hKe
    have hRunRefCont : CPS.Eval sCpsRef hCpsRef (kRef vRefCps) r := by
      simpa [kRef, kVal] using hRunVal
    have hRunRef : CPS.Eval sCps hCps (cpsExp eRef kRef ke) r := by
      exact hAnswerRef r hRunRefCont
    simpa [cpsExp, kRef] using hRunRef
  · exact CompR.CompEx vCoreEx vExCps hCompEx

theorem cpsExp_correct_case_write_ex2_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eRef eVal : Core.Exp CPS.Val}
    {lCore : Nat} {vCoreEx : Core.Val}
    (hRef :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsRef : CPS.Closures) (hCpsRef : CPS.Heap) (rRef : CPS.Result),
          (∀ r,
            answer rRef
              (fun w =>
                CPS.Eval sCpsRef hCpsRef (k w) r →
                CPS.Eval sCps hCps (cpsExp eRef k ke) r)
              (fun w =>
                CPS.Eval sCpsRef hCpsRef (ke w) r →
                CPS.Eval sCps hCps (cpsExp eRef k ke) r)) ∧
          CompR sCoreMid sCpsRef (.Ans (.VRef lCore)) rRef ∧
          CpsExtends sCps sCpsRef ∧
          CompH sCoreMid sCpsRef hCoreMid hCpsRef)
    (hVal :
      ∀ (vRefCps : CPS.Val) (sCpsRef : CPS.Closures) (hCpsRef : CPS.Heap),
        Comp sCoreMid sCpsRef (.VRef lCore) vRefCps →
        CompH sCoreMid sCpsRef hCoreMid hCpsRef →
        CpsExtends sCps sCpsRef →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCpsRef hCpsRef (cpsExp eVal k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCpsRef hCpsRef (cpsExp eVal k ke) r)) ∧
            CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
            CpsExtends sCpsRef sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Write eRef eVal) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Write eRef eVal) k ke) r)) ∧
        CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kRef : CPS.Val → CPS.Exp CPS.Val :=
    fun r =>
      cpsExp eVal
        (fun x =>
          CPS.Exp.Bind (.Write r x) (fun u => k u))
        ke
  rcases hRef kRef ke with
    ⟨sCpsRef, hCpsRef, rRef, hAnswerRef, hCompRRef, hExtRef, hCompHRef⟩
  rcases compR_ans_inv hCompRRef with
    ⟨vRefCps, hEqRef, hCompRef⟩
  cases hEqRef
  let kVal : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.Write vRefCps x) (fun u => k u)
  rcases hVal vRefCps sCpsRef hCpsRef hCompRef hCompHRef hExtRef kVal ke with
    ⟨sCps', hCps', rVal, hAnswerVal, hCompRVal, hExtVal, hCompHVal⟩
  rcases compR_ex_inv hCompRVal with
    ⟨vExCps, hEqVal, hCompEx⟩
  cases hEqVal
  refine ⟨sCps', hCps', .Ex vExCps, ?_, ?_, cpsExtends_trans hExtRef hExtVal, hCompHVal⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunVal : CPS.Eval sCpsRef hCpsRef (cpsExp eVal kVal ke) r := by
      exact hAnswerVal r hKe
    have hRunRefCont : CPS.Eval sCpsRef hCpsRef (kRef vRefCps) r := by
      simpa [kRef, kVal] using hRunVal
    have hRunRef : CPS.Eval sCps hCps (cpsExp eRef kRef ke) r := by
      exact hAnswerRef r hRunRefCont
    simpa [cpsExp, kRef] using hRunRef
  · exact CompR.CompEx vCoreEx vExCps hCompEx

theorem cpsExp_correct_case_eq_ex1
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    {vCoreEx : Core.Val}
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCore sCps' (.Ex vCoreEx) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCoreEx) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kEqL : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      cpsExp e2
        (fun y =>
          CPS.Exp.Bind (.Eq x y) (fun p => k p))
        ke
  rcases h1 kEqL ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with
    ⟨vCps, hEqSub, hCompEx⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp e1 kEqL ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp, kEqL] using hRunSub
  · exact CompR.CompEx vCoreEx vCps hCompEx

theorem cpsExp_correct_case_eq_ex2
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    {v1Core vCoreEx : Core.Val}
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans v1Core) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (v1Cps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 v1Core v1Cps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)) ∧
            CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)) ∧
        CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kEqR : CPS.Val → CPS.Val → CPS.Exp CPS.Val :=
    fun x y =>
      CPS.Exp.Bind (.Eq x y) (fun p => k p)
  let k1 : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp e2 (fun y => kEqR x y) ke
  rcases h1 k1 ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨v1Cps, hEq1, hComp1⟩
  cases hEq1
  rcases h2 v1Cps sCps1 hCps1 hComp1 hCompH1 (fun y => kEqR v1Cps y) ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  rcases compR_ex_inv hCompR2 with
    ⟨vExCps, hEq2, hCompEx⟩
  cases hEq2
  refine ⟨sCps', hCps', .Ex vExCps, ?_, ?_, cpsExtends_trans hExt1 hExt2, hCompH2⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp e2 (fun y => kEqR v1Cps y) ke) r := by
      exact hAnswer2 r hKe
    have hRun1Cont : CPS.Eval sCps1 hCps1 (k1 v1Cps) r := by
      simpa [k1, kEqR] using hRun2
    have hRun1 : CPS.Eval sCps hCps (cpsExp e1 k1 ke) r := by
      exact hAnswer1 r hRun1Cont
    simpa [cpsExp, k1] using hRun1
  · exact CompR.CompEx vCoreEx vExCps hCompEx

theorem cpsExp_correct_case_eq_ex2_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    {v1Core vCoreEx : Core.Val}
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans v1Core) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (v1Cps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 v1Core v1Cps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        CpsExtends sCps sCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)) ∧
            CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)) ∧
        CompR sCore' sCps' (.Ex vCoreEx) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kEqR : CPS.Val → CPS.Val → CPS.Exp CPS.Val :=
    fun x y =>
      CPS.Exp.Bind (.Eq x y) (fun p => k p)
  let k1 : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp e2 (fun y => kEqR x y) ke
  rcases h1 k1 ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨v1Cps, hEq1, hComp1⟩
  cases hEq1
  rcases h2 v1Cps sCps1 hCps1 hComp1 hCompH1 hExt1 (fun y => kEqR v1Cps y) ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  rcases compR_ex_inv hCompR2 with
    ⟨vExCps, hEq2, hCompEx⟩
  cases hEq2
  refine ⟨sCps', hCps', .Ex vExCps, ?_, ?_, cpsExtends_trans hExt1 hExt2, hCompH2⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp e2 (fun y => kEqR v1Cps y) ke) r := by
      exact hAnswer2 r hKe
    have hRun1Cont : CPS.Eval sCps1 hCps1 (k1 v1Cps) r := by
      simpa [k1, kEqR] using hRun2
    have hRun1 : CPS.Eval sCps hCps (cpsExp e1 k1 ke) r := by
      exact hAnswer1 r hRun1Cont
    simpa [cpsExp, k1] using hRun1
  · exact CompR.CompEx vCoreEx vExCps hCompEx

theorem cpsExp_correct_case_eq_t
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    (b : LeanCompiler.Untyped.Base.Base)
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans (.VBase b)) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (v1Cps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 (.VBase b) v1Cps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)) ∧
            CompR sCore' sCps' (.Ans (.VBase b)) rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)) ∧
        CompR sCore' sCps' (.Ans (.VInr .VUnit)) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kEqR : CPS.Val → CPS.Val → CPS.Exp CPS.Val :=
    fun x y =>
      CPS.Exp.Bind (.Eq x y) (fun p => k p)
  let k1 : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp e2 (fun y => kEqR x y) ke
  rcases h1 k1 ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨v1Cps, hEq1, hComp1⟩
  cases hEq1
  have hEqV1 : v1Cps = .VBase b := comp_base_inv hComp1
  cases hEqV1
  rcases h2 (.VBase b) sCps1 hCps1 hComp1 hCompH1 (fun y => kEqR (.VBase b) y) ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  rcases compR_ans_inv hCompR2 with
    ⟨v2Cps, hEq2, hComp2⟩
  cases hEq2
  have hEqV2 : v2Cps = .VBase b := comp_base_inv hComp2
  cases hEqV2
  refine ⟨sCps', hCps', .Ans (.VInr .VUnit), ?_, ?_, cpsExtends_trans hExt1 hExt2, hCompH2⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hEqCont : CPS.Eval sCps' hCps' ((fun y => kEqR (.VBase b) y) (.VBase b)) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps') (h1 := hCps')
        (p := .Eq (.VBase b) (.VBase b)) (e := fun p => k p)
        (s2 := sCps') (h2 := hCps')
        (v1 := .VInr .VUnit) (v2 := r)
        (CPS.EvalP.EvalEqT (s := sCps') (h := hCps') (b := b))
        hK
    have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp e2 (fun y => kEqR (.VBase b) y) ke) r := by
      exact hAnswer2 r hEqCont
    have hRun1Cont : CPS.Eval sCps1 hCps1 (k1 (.VBase b)) r := by
      simpa [k1, kEqR] using hRun2
    have hRun1 : CPS.Eval sCps hCps (cpsExp e1 k1 ke) r := by
      exact hAnswer1 r hRun1Cont
    simpa [cpsExp, k1] using hRun1
  · exact CompR.CompAns (.VInr .VUnit) (.VInr .VUnit)
      (Comp.CompInr .VUnit .VUnit Comp.CompUnit)

theorem cpsExp_correct_case_eq_t_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    (b : LeanCompiler.Untyped.Base.Base)
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans (.VBase b)) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (v1Cps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 (.VBase b) v1Cps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        CpsExtends sCps sCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)) ∧
            CompR sCore' sCps' (.Ans (.VBase b)) rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)) ∧
        CompR sCore' sCps' (.Ans (.VInr .VUnit)) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kEqR : CPS.Val → CPS.Val → CPS.Exp CPS.Val :=
    fun x y =>
      CPS.Exp.Bind (.Eq x y) (fun p => k p)
  let k1 : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp e2 (fun y => kEqR x y) ke
  rcases h1 k1 ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨v1Cps, hEq1, hComp1⟩
  cases hEq1
  have hEqV1 : v1Cps = .VBase b := comp_base_inv hComp1
  cases hEqV1
  rcases h2 (.VBase b) sCps1 hCps1 hComp1 hCompH1 hExt1 (fun y => kEqR (.VBase b) y) ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  rcases compR_ans_inv hCompR2 with
    ⟨v2Cps, hEq2, hComp2⟩
  cases hEq2
  have hEqV2 : v2Cps = .VBase b := comp_base_inv hComp2
  cases hEqV2
  refine ⟨sCps', hCps', .Ans (.VInr .VUnit), ?_, ?_, cpsExtends_trans hExt1 hExt2, hCompH2⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hEqCont : CPS.Eval sCps' hCps' ((fun y => kEqR (.VBase b) y) (.VBase b)) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps') (h1 := hCps')
        (p := .Eq (.VBase b) (.VBase b)) (e := fun p => k p)
        (s2 := sCps') (h2 := hCps')
        (v1 := .VInr .VUnit) (v2 := r)
        (CPS.EvalP.EvalEqT (s := sCps') (h := hCps') (b := b))
        hK
    have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp e2 (fun y => kEqR (.VBase b) y) ke) r := by
      exact hAnswer2 r hEqCont
    have hRun1Cont : CPS.Eval sCps1 hCps1 (k1 (.VBase b)) r := by
      simpa [k1, kEqR] using hRun2
    have hRun1 : CPS.Eval sCps hCps (cpsExp e1 k1 ke) r := by
      exact hAnswer1 r hRun1Cont
    simpa [cpsExp, k1] using hRun1
  · exact CompR.CompAns (.VInr .VUnit) (.VInr .VUnit)
      (Comp.CompInr .VUnit .VUnit Comp.CompUnit)

theorem cpsExp_correct_case_eq_f
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    (b1 b2 : LeanCompiler.Untyped.Base.Base)
    (hNe : b1 ≠ b2)
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans (.VBase b1)) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (v1Cps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 (.VBase b1) v1Cps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)) ∧
            CompR sCore' sCps' (.Ans (.VBase b2)) rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)) ∧
        CompR sCore' sCps' (.Ans (.VInl .VUnit)) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kEqR : CPS.Val → CPS.Val → CPS.Exp CPS.Val :=
    fun x y =>
      CPS.Exp.Bind (.Eq x y) (fun p => k p)
  let k1 : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp e2 (fun y => kEqR x y) ke
  rcases h1 k1 ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨v1Cps, hEq1, hComp1⟩
  cases hEq1
  have hEqV1 : v1Cps = .VBase b1 := comp_base_inv hComp1
  cases hEqV1
  rcases h2 (.VBase b1) sCps1 hCps1 hComp1 hCompH1 (fun y => kEqR (.VBase b1) y) ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  rcases compR_ans_inv hCompR2 with
    ⟨v2Cps, hEq2, hComp2⟩
  cases hEq2
  have hEqV2 : v2Cps = .VBase b2 := comp_base_inv hComp2
  cases hEqV2
  refine ⟨sCps', hCps', .Ans (.VInl .VUnit), ?_, ?_, cpsExtends_trans hExt1 hExt2, hCompH2⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hEqCont : CPS.Eval sCps' hCps' ((fun y => kEqR (.VBase b1) y) (.VBase b2)) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps') (h1 := hCps')
        (p := .Eq (.VBase b1) (.VBase b2)) (e := fun p => k p)
        (s2 := sCps') (h2 := hCps')
        (v1 := .VInl .VUnit) (v2 := r)
        (CPS.EvalP.EvalEqF (s := sCps') (h := hCps') (b1 := b1) (b2 := b2) hNe)
        hK
    have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp e2 (fun y => kEqR (.VBase b1) y) ke) r := by
      exact hAnswer2 r hEqCont
    have hRun1Cont : CPS.Eval sCps1 hCps1 (k1 (.VBase b1)) r := by
      simpa [k1, kEqR] using hRun2
    have hRun1 : CPS.Eval sCps hCps (cpsExp e1 k1 ke) r := by
      exact hAnswer1 r hRun1Cont
    simpa [cpsExp, k1] using hRun1
  · exact CompR.CompAns (.VInl .VUnit) (.VInl .VUnit)
      (Comp.CompInl .VUnit .VUnit Comp.CompUnit)

theorem cpsExp_correct_case_eq_f_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {e1 e2 : Core.Exp CPS.Val}
    (b1 b2 : LeanCompiler.Untyped.Base.Base)
    (hNe : b1 ≠ b2)
    (h1 :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps1 : CPS.Closures) (hCps1 : CPS.Heap) (r1 : CPS.Result),
          (∀ r,
            answer r1
              (fun w =>
                CPS.Eval sCps1 hCps1 (k w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)
              (fun w =>
                CPS.Eval sCps1 hCps1 (ke w) r →
                CPS.Eval sCps hCps (cpsExp e1 k ke) r)) ∧
          CompR sCoreMid sCps1 (.Ans (.VBase b1)) r1 ∧
          CpsExtends sCps sCps1 ∧
          CompH sCoreMid sCps1 hCoreMid hCps1)
    (h2 :
      ∀ (v1Cps : CPS.Val) (sCps1 : CPS.Closures) (hCps1 : CPS.Heap),
        Comp sCoreMid sCps1 (.VBase b1) v1Cps →
        CompH sCoreMid sCps1 hCoreMid hCps1 →
        CpsExtends sCps sCps1 →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCps1 hCps1 (cpsExp e2 k ke) r)) ∧
            CompR sCore' sCps' (.Ans (.VBase b2)) rCps ∧
            CpsExtends sCps1 sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.Eq e1 e2) k ke) r)) ∧
        CompR sCore' sCps' (.Ans (.VInl .VUnit)) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kEqR : CPS.Val → CPS.Val → CPS.Exp CPS.Val :=
    fun x y =>
      CPS.Exp.Bind (.Eq x y) (fun p => k p)
  let k1 : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp e2 (fun y => kEqR x y) ke
  rcases h1 k1 ke with
    ⟨sCps1, hCps1, r1, hAnswer1, hCompR1, hExt1, hCompH1⟩
  rcases compR_ans_inv hCompR1 with
    ⟨v1Cps, hEq1, hComp1⟩
  cases hEq1
  have hEqV1 : v1Cps = .VBase b1 := comp_base_inv hComp1
  cases hEqV1
  rcases h2 (.VBase b1) sCps1 hCps1 hComp1 hCompH1 hExt1 (fun y => kEqR (.VBase b1) y) ke with
    ⟨sCps', hCps', r2, hAnswer2, hCompR2, hExt2, hCompH2⟩
  rcases compR_ans_inv hCompR2 with
    ⟨v2Cps, hEq2, hComp2⟩
  cases hEq2
  have hEqV2 : v2Cps = .VBase b2 := comp_base_inv hComp2
  cases hEqV2
  refine ⟨sCps', hCps', .Ans (.VInl .VUnit), ?_, ?_, cpsExtends_trans hExt1 hExt2, hCompH2⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hEqCont : CPS.Eval sCps' hCps' ((fun y => kEqR (.VBase b1) y) (.VBase b2)) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps') (h1 := hCps')
        (p := .Eq (.VBase b1) (.VBase b2)) (e := fun p => k p)
        (s2 := sCps') (h2 := hCps')
        (v1 := .VInl .VUnit) (v2 := r)
        (CPS.EvalP.EvalEqF (s := sCps') (h := hCps') (b1 := b1) (b2 := b2) hNe)
        hK
    have hRun2 : CPS.Eval sCps1 hCps1 (cpsExp e2 (fun y => kEqR (.VBase b1) y) ke) r := by
      exact hAnswer2 r hEqCont
    have hRun1Cont : CPS.Eval sCps1 hCps1 (k1 (.VBase b1)) r := by
      simpa [k1, kEqR] using hRun2
    have hRun1 : CPS.Eval sCps hCps (cpsExp e1 k1 ke) r := by
      exact hAnswer1 r hRun1Cont
    simpa [cpsExp, k1] using hRun1
  · exact CompR.CompAns (.VInl .VUnit) (.VInl .VUnit)
      (Comp.CompInl .VUnit .VUnit Comp.CompUnit)

theorem cpsExp_correct_case_new
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ans vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.New eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.New eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ans (.VRef hCore.length)) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' (vCore :: hCore) hCps' := by
  intro k ke
  let kNew : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.New x) (fun y => k y)
  rcases hSub kNew ke with
    ⟨sCps1, hCps1, rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ans_inv hCompRSub with
    ⟨vCps, hEqSub, hCompVal⟩
  cases hEqSub
  let hCps2 : CPS.Heap := vCps :: hCps1
  have hEvalNew : CPS.EvalP sCps1 hCps1 (.New vCps) sCps1 hCps2 (.VRef hCps1.length) := by
    simpa [hCps2] using (CPS.EvalP.EvalNew (s := sCps1) (h := hCps1) (v := vCps))
  have hCompRef : Comp sCore sCps1 (.VRef hCore.length) (.VRef hCps1.length) :=
    compRef_of_compH hCompHSub
  have hCompH2 : CompH sCore sCps1 (vCore :: hCore) hCps2 :=
    CompH.cons hCompVal hCompHSub
  refine ⟨sCps1, hCps2, .Ans (.VRef hCps1.length), ?_, ?_, hExt, hCompH2⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hRunNewCont : CPS.Eval sCps1 hCps1 (kNew vCps) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps1) (h1 := hCps1)
        (p := .New vCps) (e := fun y => k y)
        (s2 := sCps1) (h2 := hCps2)
        (v1 := .VRef hCps1.length) (v2 := r)
        hEvalNew
        hK
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kNew ke) r := by
      exact hAnswerSub r hRunNewCont
    simpa [cpsExp, kNew] using hRunSub
  · exact CompR.CompAns (.VRef hCore.length) (.VRef hCps1.length) hCompRef

theorem cpsExp_correct_case_new_ex
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ex vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.New eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.New eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kNew : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.New x) (fun y => k y)
  rcases hSub kNew ke with
    ⟨sCps1, hCps1, rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with
    ⟨vCps, hEqSub, hCompEx⟩
  cases hEqSub
  refine ⟨sCps1, hCps1, .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kNew ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp, kNew] using hRunSub
  · exact CompR.CompEx vCore vCps hCompEx

theorem cpsExp_correct_case_throw_ans
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ans vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.EThrow eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.EThrow eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  rcases hSub ke ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ans_inv hCompRSub with ⟨vCps, hEqSub, hCompV⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps ke ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp] using hRunSub
  · exact CompR.CompEx vCore vCps hCompV

theorem cpsExp_correct_case_throw_ex
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ex vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.EThrow eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.EThrow eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  rcases hSub ke ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with ⟨vCps, hEqSub, hCompV⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps ke ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp] using hRunSub
  · exact CompR.CompEx vCore vCps hCompV

theorem cpsExp_correct_case_catch_ans
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eTry : Core.Exp CPS.Val}
    {eHandler : CPS.Val → Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hTry :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eTry k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eTry k ke) r)) ∧
          CompR sCore sCps' (.Ans vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ECatch eTry eHandler) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ECatch eTry eHandler) k ke) r)) ∧
        CompR sCore sCps' (.Ans vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let keCatch : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp (eHandler x) k ke
  rcases hTry k keCatch with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ans_inv hCompRSub with ⟨vCps, hEqSub, hCompV⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ans vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hRunSub : CPS.Eval sCps hCps (cpsExp eTry k keCatch) r := by
      exact hAnswerSub r hK
    simpa [cpsExp, keCatch] using hRunSub
  · exact CompR.CompAns vCore vCps hCompV

theorem cpsExp_correct_case_catch_ex
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eTry : Core.Exp CPS.Val}
    {eHandler : CPS.Val → Core.Exp CPS.Val}
    {vTryCore : Core.Val} {rCore : Core.Result}
    (hTry :
      ∀ (k keCatch : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsTry : CPS.Closures) (hCpsTry : CPS.Heap) (rTry : CPS.Result),
          (∀ r,
            answer rTry
              (fun w =>
                CPS.Eval sCpsTry hCpsTry (k w) r →
                CPS.Eval sCps hCps (cpsExp eTry k keCatch) r)
              (fun w =>
                CPS.Eval sCpsTry hCpsTry (keCatch w) r →
                CPS.Eval sCps hCps (cpsExp eTry k keCatch) r)) ∧
          CompR sCoreMid sCpsTry (.Ex vTryCore) rTry ∧
          CpsExtends sCps sCpsTry ∧
          CompH sCoreMid sCpsTry hCoreMid hCpsTry)
    (hHandler :
      ∀ (vTryCps : CPS.Val) (sCpsTry : CPS.Closures) (hCpsTry : CPS.Heap),
        Comp sCoreMid sCpsTry vTryCore vTryCps →
        CompH sCoreMid sCpsTry hCoreMid hCpsTry →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCpsTry hCpsTry (cpsExp (eHandler vTryCps) k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCpsTry hCpsTry (cpsExp (eHandler vTryCps) k ke) r)) ∧
            CompR sCore' sCps' rCore rCps ∧
            CpsExtends sCpsTry sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ECatch eTry eHandler) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ECatch eTry eHandler) k ke) r)) ∧
        CompR sCore' sCps' rCore rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let keCatch : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp (eHandler x) k ke
  rcases hTry k keCatch with
    ⟨sCpsTry, hCpsTry, rTry, hAnswerTry, hCompRTry, hExtTry, hCompHTry⟩
  rcases compR_ex_inv hCompRTry with
    ⟨vTryCps, hEqTry, hCompTry⟩
  cases hEqTry
  rcases hHandler vTryCps sCpsTry hCpsTry hCompTry hCompHTry k ke with
    ⟨sCps', hCps', rCps, hAnswerHandler, hCompR, hExtHandler, hCompH'⟩
  cases rCps with
  | Ans vAns =>
      refine ⟨sCps', hCps', .Ans vAns, ?_, hCompR, cpsExtends_trans hExtTry hExtHandler, hCompH'⟩
      intro r
      refine answer_ans ?_
      intro hK
      have hRunHandler : CPS.Eval sCpsTry hCpsTry (cpsExp (eHandler vTryCps) k ke) r := by
        exact hAnswerHandler r hK
      have hRunTry : CPS.Eval sCps hCps (cpsExp eTry k keCatch) r := by
        exact hAnswerTry r (by simpa [keCatch] using hRunHandler)
      simpa [cpsExp, keCatch] using hRunTry
  | Ex vEx =>
      refine ⟨sCps', hCps', .Ex vEx, ?_, hCompR, cpsExtends_trans hExtTry hExtHandler, hCompH'⟩
      intro r
      refine answer_ex ?_
      intro hKe
      have hRunHandler : CPS.Eval sCpsTry hCpsTry (cpsExp (eHandler vTryCps) k ke) r := by
        exact hAnswerHandler r hKe
      have hRunTry : CPS.Eval sCps hCps (cpsExp eTry k keCatch) r := by
        exact hAnswerTry r (by simpa [keCatch] using hRunHandler)
      simpa [cpsExp, keCatch] using hRunTry

theorem cpsExp_correct_case_catch_ex_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eTry : Core.Exp CPS.Val}
    {eHandler : CPS.Val → Core.Exp CPS.Val}
    {vTryCore : Core.Val} {rCore : Core.Result}
    (hTry :
      ∀ (k keCatch : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsTry : CPS.Closures) (hCpsTry : CPS.Heap) (rTry : CPS.Result),
          (∀ r,
            answer rTry
              (fun w =>
                CPS.Eval sCpsTry hCpsTry (k w) r →
                CPS.Eval sCps hCps (cpsExp eTry k keCatch) r)
              (fun w =>
                CPS.Eval sCpsTry hCpsTry (keCatch w) r →
                CPS.Eval sCps hCps (cpsExp eTry k keCatch) r)) ∧
          CompR sCoreMid sCpsTry (.Ex vTryCore) rTry ∧
          CpsExtends sCps sCpsTry ∧
          CompH sCoreMid sCpsTry hCoreMid hCpsTry)
    (hHandler :
      ∀ (vTryCps : CPS.Val) (sCpsTry : CPS.Closures) (hCpsTry : CPS.Heap),
        Comp sCoreMid sCpsTry vTryCore vTryCps →
        CompH sCoreMid sCpsTry hCoreMid hCpsTry →
        CpsExtends sCps sCpsTry →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCpsTry hCpsTry (cpsExp (eHandler vTryCps) k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCpsTry hCpsTry (cpsExp (eHandler vTryCps) k ke) r)) ∧
            CompR sCore' sCps' rCore rCps ∧
            CpsExtends sCpsTry sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ECatch eTry eHandler) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ECatch eTry eHandler) k ke) r)) ∧
        CompR sCore' sCps' rCore rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let keCatch : CPS.Val → CPS.Exp CPS.Val :=
    fun x => cpsExp (eHandler x) k ke
  rcases hTry k keCatch with
    ⟨sCpsTry, hCpsTry, rTry, hAnswerTry, hCompRTry, hExtTry, hCompHTry⟩
  rcases compR_ex_inv hCompRTry with
    ⟨vTryCps, hEqTry, hCompTry⟩
  cases hEqTry
  rcases hHandler vTryCps sCpsTry hCpsTry hCompTry hCompHTry hExtTry k ke with
    ⟨sCps', hCps', rCps, hAnswerHandler, hCompR, hExtHandler, hCompH'⟩
  cases rCps with
  | Ans vAns =>
      refine ⟨sCps', hCps', .Ans vAns, ?_, hCompR, cpsExtends_trans hExtTry hExtHandler, hCompH'⟩
      intro r
      refine answer_ans ?_
      intro hK
      have hRunHandler : CPS.Eval sCpsTry hCpsTry (cpsExp (eHandler vTryCps) k ke) r := by
        exact hAnswerHandler r hK
      have hRunTry : CPS.Eval sCps hCps (cpsExp eTry k keCatch) r := by
        exact hAnswerTry r (by simpa [keCatch] using hRunHandler)
      simpa [cpsExp, keCatch] using hRunTry
  | Ex vEx =>
      refine ⟨sCps', hCps', .Ex vEx, ?_, hCompR, cpsExtends_trans hExtTry hExtHandler, hCompH'⟩
      intro r
      refine answer_ex ?_
      intro hKe
      have hRunHandler : CPS.Eval sCpsTry hCpsTry (cpsExp (eHandler vTryCps) k ke) r := by
        exact hAnswerHandler r hKe
      have hRunTry : CPS.Eval sCps hCps (cpsExp eTry k keCatch) r := by
        exact hAnswerTry r (by simpa [keCatch] using hRunHandler)
      simpa [cpsExp, keCatch] using hRunTry

theorem cpsExp_correct_case_fst
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {v1Core v2Core : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ans (.VPair v1Core v2Core)) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.EFst eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.EFst eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ans v1Core) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kFst : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.EFst x) (fun y => k y)
  rcases hSub kFst ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ans_inv hCompRSub with
    ⟨vPairCps, hEqSub, hCompPair⟩
  cases hEqSub
  rcases comp_pair_inv hCompPair with
    ⟨v1Cps, v2Cps, hEqPair, hComp1, _hComp2⟩
  cases hEqPair
  refine ⟨sCps', hCps', .Ans v1Cps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hRunFstCont : CPS.Eval sCps' hCps' (kFst (.VPair v1Cps v2Cps)) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps') (h1 := hCps')
        (p := .EFst (.VPair v1Cps v2Cps)) (e := fun y => k y)
        (s2 := sCps') (h2 := hCps')
        (v1 := v1Cps) (v2 := r)
        (CPS.EvalP.EvalFst (s := sCps') (h := hCps') (v1 := v1Cps) (v2 := v2Cps))
        hK
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kFst ke) r := by
      exact hAnswerSub r hRunFstCont
    simpa [cpsExp, kFst] using hRunSub
  · exact CompR.CompAns v1Core v1Cps hComp1

theorem cpsExp_correct_case_fst_ex
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ex vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.EFst eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.EFst eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kFst : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.EFst x) (fun y => k y)
  rcases hSub kFst ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with
    ⟨vCps, hEqSub, hCompEx⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kFst ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp, kFst] using hRunSub
  · exact CompR.CompEx vCore vCps hCompEx

theorem cpsExp_correct_case_snd
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {v1Core v2Core : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ans (.VPair v1Core v2Core)) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ESnd eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ESnd eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ans v2Core) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kSnd : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.ESnd x) (fun y => k y)
  rcases hSub kSnd ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ans_inv hCompRSub with
    ⟨vPairCps, hEqSub, hCompPair⟩
  cases hEqSub
  rcases comp_pair_inv hCompPair with
    ⟨v1Cps, v2Cps, hEqPair, _hComp1, hComp2⟩
  cases hEqPair
  refine ⟨sCps', hCps', .Ans v2Cps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hRunSndCont : CPS.Eval sCps' hCps' (kSnd (.VPair v1Cps v2Cps)) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps') (h1 := hCps')
        (p := .ESnd (.VPair v1Cps v2Cps)) (e := fun y => k y)
        (s2 := sCps') (h2 := hCps')
        (v1 := v2Cps) (v2 := r)
        (CPS.EvalP.EvalSnd (s := sCps') (h := hCps') (v1 := v1Cps) (v2 := v2Cps))
        hK
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kSnd ke) r := by
      exact hAnswerSub r hRunSndCont
    simpa [cpsExp, kSnd] using hRunSub
  · exact CompR.CompAns v2Core v2Cps hComp2

theorem cpsExp_correct_case_snd_ex
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ex vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ESnd eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ESnd eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kSnd : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.ESnd x) (fun y => k y)
  rcases hSub kSnd ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with
    ⟨vCps, hEqSub, hCompEx⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kSnd ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp, kSnd] using hRunSub
  · exact CompR.CompEx vCore vCps hCompEx

theorem cpsExp_correct_case_inl
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ans vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.EInl eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.EInl eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ans (.VInl vCore)) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kInl : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.EInl x) (fun y => k y)
  rcases hSub kInl ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ans_inv hCompRSub with
    ⟨vCps, hEqSub, hCompV⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ans (.VInl vCps), ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hRunInlCont : CPS.Eval sCps' hCps' (kInl vCps) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps') (h1 := hCps')
        (p := .EInl vCps) (e := fun y => k y)
        (s2 := sCps') (h2 := hCps')
        (v1 := .VInl vCps) (v2 := r)
        (CPS.EvalP.EvalInl (s := sCps') (h := hCps') (v := vCps))
        hK
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kInl ke) r := by
      exact hAnswerSub r hRunInlCont
    simpa [cpsExp, kInl] using hRunSub
  · exact CompR.CompAns (.VInl vCore) (.VInl vCps) (Comp.CompInl vCore vCps hCompV)

theorem cpsExp_correct_case_inl_ex
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ex vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.EInl eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.EInl eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kInl : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.EInl x) (fun y => k y)
  rcases hSub kInl ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with
    ⟨vCps, hEqSub, hCompEx⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kInl ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp, kInl] using hRunSub
  · exact CompR.CompEx vCore vCps hCompEx

theorem cpsExp_correct_case_inr
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ans vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.EInr eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.EInr eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ans (.VInr vCore)) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kInr : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.EInr x) (fun y => k y)
  rcases hSub kInr ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ans_inv hCompRSub with
    ⟨vCps, hEqSub, hCompV⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ans (.VInr vCps), ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ans ?_
    intro hK
    have hRunInrCont : CPS.Eval sCps' hCps' (kInr vCps) r := by
      exact CPS.Eval.EvalBind
        (s1 := sCps') (h1 := hCps')
        (p := .EInr vCps) (e := fun y => k y)
        (s2 := sCps') (h2 := hCps')
        (v1 := .VInr vCps) (v2 := r)
        (CPS.EvalP.EvalInr (s := sCps') (h := hCps') (v := vCps))
        hK
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kInr ke) r := by
      exact hAnswerSub r hRunInrCont
    simpa [cpsExp, kInr] using hRunSub
  · exact CompR.CompAns (.VInr vCore) (.VInr vCps) (Comp.CompInr vCore vCps hCompV)

theorem cpsExp_correct_case_inr_ex
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ex vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.EInr eCps) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.EInr eCps) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kInr : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      CPS.Exp.Bind (.EInr x) (fun y => k y)
  rcases hSub kInr ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with
    ⟨vCps, hEqSub, hCompEx⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kInr ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp, kInr] using hRunSub
  · exact CompR.CompEx vCore vCps hCompEx

theorem cpsExp_correct_case_case_ex
    {sCore : Core.Closures} {hCore : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {eLeft eRight : CPS.Val → Core.Exp CPS.Val}
    {vCore : Core.Val}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
          (∀ r,
            answer rCps
              (fun w =>
                CPS.Eval sCps' hCps' (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCps' hCps' (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCore sCps' (.Ex vCore) rCps ∧
          CpsExtends sCps sCps' ∧
          CompH sCore sCps' hCore hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ECase eCps eLeft eRight) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ECase eCps eLeft eRight) k ke) r)) ∧
        CompR sCore sCps' (.Ex vCore) rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore sCps' hCore hCps' := by
  intro k ke
  let kCase : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      .ECase x
        (fun xl => cpsExp (eLeft xl) k ke)
        (fun yr => cpsExp (eRight yr) k ke)
  rcases hSub kCase ke with
    ⟨sCps', hCps', rSub, hAnswerSub, hCompRSub, hExt, hCompHSub⟩
  rcases compR_ex_inv hCompRSub with
    ⟨vCps, hEqSub, hCompV⟩
  cases hEqSub
  refine ⟨sCps', hCps', .Ex vCps, ?_, ?_, hExt, hCompHSub⟩
  · intro r
    refine answer_ex ?_
    intro hKe
    have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kCase ke) r := by
      exact hAnswerSub r hKe
    simpa [cpsExp, kCase] using hRunSub
  · exact CompR.CompEx vCore vCps hCompV

theorem cpsExp_correct_case_case_l
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {eLeft eRight : CPS.Val → Core.Exp CPS.Val}
    {vCore : Core.Val} {rCore : Core.Result}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsMid : CPS.Closures) (hCpsMid : CPS.Heap) (rMid : CPS.Result),
          (∀ r,
            answer rMid
              (fun w =>
                CPS.Eval sCpsMid hCpsMid (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCpsMid hCpsMid (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCoreMid sCpsMid (.Ans (.VInl vCore)) rMid ∧
          CpsExtends sCps sCpsMid ∧
          CompH sCoreMid sCpsMid hCoreMid hCpsMid)
    (hLeft :
      ∀ (vCps : CPS.Val) (sCpsMid : CPS.Closures) (hCpsMid : CPS.Heap),
        Comp sCoreMid sCpsMid vCore vCps →
        CompH sCoreMid sCpsMid hCoreMid hCpsMid →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCpsMid hCpsMid (cpsExp (eLeft vCps) k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCpsMid hCpsMid (cpsExp (eLeft vCps) k ke) r)) ∧
            CompR sCore' sCps' rCore rCps ∧
            CpsExtends sCpsMid sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ECase eCps eLeft eRight) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ECase eCps eLeft eRight) k ke) r)) ∧
        CompR sCore' sCps' rCore rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kCase : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      .ECase x
        (fun xl => cpsExp (eLeft xl) k ke)
        (fun yr => cpsExp (eRight yr) k ke)
  rcases hSub kCase ke with
    ⟨sCpsMid, hCpsMid, rMid, hAnswerMid, hCompRMid, hExtMid, hCompHMid⟩
  rcases compR_ans_inl_inv hCompRMid with
    ⟨vCps, hEqMid, hCompV⟩
  cases hEqMid
  rcases hLeft vCps sCpsMid hCpsMid hCompV hCompHMid k ke with
    ⟨sCps', hCps', rCps, hAnswerLeft, hCompR, hExtLeft, hCompH'⟩
  cases rCps with
  | Ans vAns =>
      refine ⟨sCps', hCps', .Ans vAns, ?_, hCompR, cpsExtends_trans hExtMid hExtLeft, hCompH'⟩
      intro r
      refine answer_ans ?_
      intro hK
      have hRunLeft : CPS.Eval sCpsMid hCpsMid (cpsExp (eLeft vCps) k ke) r := by
        exact hAnswerLeft r hK
      have hRunCase : CPS.Eval sCpsMid hCpsMid (kCase (.VInl vCps)) r := by
        exact CPS.Eval.EvalCaseL
          (s1 := sCpsMid) (h1 := hCpsMid)
          (v := vCps)
          (e1 := fun xl => cpsExp (eLeft xl) k ke)
          (e2 := fun yr => cpsExp (eRight yr) k ke)
          (r := r)
          hRunLeft
      have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kCase ke) r := by
        exact hAnswerMid r hRunCase
      simpa [cpsExp, kCase] using hRunSub
  | Ex vEx =>
      refine ⟨sCps', hCps', .Ex vEx, ?_, hCompR, cpsExtends_trans hExtMid hExtLeft, hCompH'⟩
      intro r
      refine answer_ex ?_
      intro hKe
      have hRunLeft : CPS.Eval sCpsMid hCpsMid (cpsExp (eLeft vCps) k ke) r := by
        exact hAnswerLeft r hKe
      have hRunCase : CPS.Eval sCpsMid hCpsMid (kCase (.VInl vCps)) r := by
        exact CPS.Eval.EvalCaseL
          (s1 := sCpsMid) (h1 := hCpsMid)
          (v := vCps)
          (e1 := fun xl => cpsExp (eLeft xl) k ke)
          (e2 := fun yr => cpsExp (eRight yr) k ke)
          (r := r)
          hRunLeft
      have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kCase ke) r := by
        exact hAnswerMid r hRunCase
      simpa [cpsExp, kCase] using hRunSub

theorem cpsExp_correct_case_case_l_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {eLeft eRight : CPS.Val → Core.Exp CPS.Val}
    {vCore : Core.Val} {rCore : Core.Result}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsMid : CPS.Closures) (hCpsMid : CPS.Heap) (rMid : CPS.Result),
          (∀ r,
            answer rMid
              (fun w =>
                CPS.Eval sCpsMid hCpsMid (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCpsMid hCpsMid (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCoreMid sCpsMid (.Ans (.VInl vCore)) rMid ∧
          CpsExtends sCps sCpsMid ∧
          CompH sCoreMid sCpsMid hCoreMid hCpsMid)
    (hLeft :
      ∀ (vCps : CPS.Val) (sCpsMid : CPS.Closures) (hCpsMid : CPS.Heap),
        Comp sCoreMid sCpsMid vCore vCps →
        CompH sCoreMid sCpsMid hCoreMid hCpsMid →
        CpsExtends sCps sCpsMid →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCpsMid hCpsMid (cpsExp (eLeft vCps) k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCpsMid hCpsMid (cpsExp (eLeft vCps) k ke) r)) ∧
            CompR sCore' sCps' rCore rCps ∧
            CpsExtends sCpsMid sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ECase eCps eLeft eRight) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ECase eCps eLeft eRight) k ke) r)) ∧
        CompR sCore' sCps' rCore rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kCase : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      .ECase x
        (fun xl => cpsExp (eLeft xl) k ke)
        (fun yr => cpsExp (eRight yr) k ke)
  rcases hSub kCase ke with
    ⟨sCpsMid, hCpsMid, rMid, hAnswerMid, hCompRMid, hExtMid, hCompHMid⟩
  rcases compR_ans_inl_inv hCompRMid with
    ⟨vCps, hEqMid, hCompV⟩
  cases hEqMid
  rcases hLeft vCps sCpsMid hCpsMid hCompV hCompHMid hExtMid k ke with
    ⟨sCps', hCps', rCps, hAnswerLeft, hCompR, hExtLeft, hCompH'⟩
  cases rCps with
  | Ans vAns =>
      refine ⟨sCps', hCps', .Ans vAns, ?_, hCompR, cpsExtends_trans hExtMid hExtLeft, hCompH'⟩
      intro r
      refine answer_ans ?_
      intro hK
      have hRunLeft : CPS.Eval sCpsMid hCpsMid (cpsExp (eLeft vCps) k ke) r := by
        exact hAnswerLeft r hK
      have hRunCase : CPS.Eval sCpsMid hCpsMid (kCase (.VInl vCps)) r := by
        exact CPS.Eval.EvalCaseL
          (s1 := sCpsMid) (h1 := hCpsMid)
          (v := vCps)
          (e1 := fun xl => cpsExp (eLeft xl) k ke)
          (e2 := fun yr => cpsExp (eRight yr) k ke)
          (r := r)
          hRunLeft
      have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kCase ke) r := by
        exact hAnswerMid r hRunCase
      simpa [cpsExp, kCase] using hRunSub
  | Ex vEx =>
      refine ⟨sCps', hCps', .Ex vEx, ?_, hCompR, cpsExtends_trans hExtMid hExtLeft, hCompH'⟩
      intro r
      refine answer_ex ?_
      intro hKe
      have hRunLeft : CPS.Eval sCpsMid hCpsMid (cpsExp (eLeft vCps) k ke) r := by
        exact hAnswerLeft r hKe
      have hRunCase : CPS.Eval sCpsMid hCpsMid (kCase (.VInl vCps)) r := by
        exact CPS.Eval.EvalCaseL
          (s1 := sCpsMid) (h1 := hCpsMid)
          (v := vCps)
          (e1 := fun xl => cpsExp (eLeft xl) k ke)
          (e2 := fun yr => cpsExp (eRight yr) k ke)
          (r := r)
          hRunLeft
      have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kCase ke) r := by
        exact hAnswerMid r hRunCase
      simpa [cpsExp, kCase] using hRunSub

theorem cpsExp_correct_case_case_r
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {eLeft eRight : CPS.Val → Core.Exp CPS.Val}
    {vCore : Core.Val} {rCore : Core.Result}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsMid : CPS.Closures) (hCpsMid : CPS.Heap) (rMid : CPS.Result),
          (∀ r,
            answer rMid
              (fun w =>
                CPS.Eval sCpsMid hCpsMid (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCpsMid hCpsMid (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCoreMid sCpsMid (.Ans (.VInr vCore)) rMid ∧
          CpsExtends sCps sCpsMid ∧
          CompH sCoreMid sCpsMid hCoreMid hCpsMid)
    (hRight :
      ∀ (vCps : CPS.Val) (sCpsMid : CPS.Closures) (hCpsMid : CPS.Heap),
        Comp sCoreMid sCpsMid vCore vCps →
        CompH sCoreMid sCpsMid hCoreMid hCpsMid →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCpsMid hCpsMid (cpsExp (eRight vCps) k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCpsMid hCpsMid (cpsExp (eRight vCps) k ke) r)) ∧
            CompR sCore' sCps' rCore rCps ∧
            CpsExtends sCpsMid sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ECase eCps eLeft eRight) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ECase eCps eLeft eRight) k ke) r)) ∧
        CompR sCore' sCps' rCore rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kCase : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      .ECase x
        (fun xl => cpsExp (eLeft xl) k ke)
        (fun yr => cpsExp (eRight yr) k ke)
  rcases hSub kCase ke with
    ⟨sCpsMid, hCpsMid, rMid, hAnswerMid, hCompRMid, hExtMid, hCompHMid⟩
  rcases compR_ans_inr_inv hCompRMid with
    ⟨vCps, hEqMid, hCompV⟩
  cases hEqMid
  rcases hRight vCps sCpsMid hCpsMid hCompV hCompHMid k ke with
    ⟨sCps', hCps', rCps, hAnswerRight, hCompR, hExtRight, hCompH'⟩
  cases rCps with
  | Ans vAns =>
      refine ⟨sCps', hCps', .Ans vAns, ?_, hCompR, cpsExtends_trans hExtMid hExtRight, hCompH'⟩
      intro r
      refine answer_ans ?_
      intro hK
      have hRunRight : CPS.Eval sCpsMid hCpsMid (cpsExp (eRight vCps) k ke) r := by
        exact hAnswerRight r hK
      have hRunCase : CPS.Eval sCpsMid hCpsMid (kCase (.VInr vCps)) r := by
        exact CPS.Eval.EvalCaseR
          (s1 := sCpsMid) (h1 := hCpsMid)
          (v := vCps)
          (e1 := fun xl => cpsExp (eLeft xl) k ke)
          (e2 := fun yr => cpsExp (eRight yr) k ke)
          (r := r)
          hRunRight
      have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kCase ke) r := by
        exact hAnswerMid r hRunCase
      simpa [cpsExp, kCase] using hRunSub
  | Ex vEx =>
      refine ⟨sCps', hCps', .Ex vEx, ?_, hCompR, cpsExtends_trans hExtMid hExtRight, hCompH'⟩
      intro r
      refine answer_ex ?_
      intro hKe
      have hRunRight : CPS.Eval sCpsMid hCpsMid (cpsExp (eRight vCps) k ke) r := by
        exact hAnswerRight r hKe
      have hRunCase : CPS.Eval sCpsMid hCpsMid (kCase (.VInr vCps)) r := by
        exact CPS.Eval.EvalCaseR
          (s1 := sCpsMid) (h1 := hCpsMid)
          (v := vCps)
          (e1 := fun xl => cpsExp (eLeft xl) k ke)
          (e2 := fun yr => cpsExp (eRight yr) k ke)
          (r := r)
          hRunRight
      have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kCase ke) r := by
        exact hAnswerMid r hRunCase
      simpa [cpsExp, kCase] using hRunSub

theorem cpsExp_correct_case_case_r_ext
    {sCoreMid : Core.Closures} {hCoreMid : Core.Heap}
    {sCore' : Core.Closures} {hCore' : Core.Heap}
    {sCps : CPS.Closures} {hCps : CPS.Heap}
    {eCps : Core.Exp CPS.Val}
    {eLeft eRight : CPS.Val → Core.Exp CPS.Val}
    {vCore : Core.Val} {rCore : Core.Result}
    (hSub :
      ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
        ∃ (sCpsMid : CPS.Closures) (hCpsMid : CPS.Heap) (rMid : CPS.Result),
          (∀ r,
            answer rMid
              (fun w =>
                CPS.Eval sCpsMid hCpsMid (k w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)
              (fun w =>
                CPS.Eval sCpsMid hCpsMid (ke w) r →
                CPS.Eval sCps hCps (cpsExp eCps k ke) r)) ∧
          CompR sCoreMid sCpsMid (.Ans (.VInr vCore)) rMid ∧
          CpsExtends sCps sCpsMid ∧
          CompH sCoreMid sCpsMid hCoreMid hCpsMid)
    (hRight :
      ∀ (vCps : CPS.Val) (sCpsMid : CPS.Closures) (hCpsMid : CPS.Heap),
        Comp sCoreMid sCpsMid vCore vCps →
        CompH sCoreMid sCpsMid hCoreMid hCpsMid →
        CpsExtends sCps sCpsMid →
        ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
          ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
            (∀ r,
              answer rCps
                (fun w =>
                  CPS.Eval sCps' hCps' (k w) r →
                  CPS.Eval sCpsMid hCpsMid (cpsExp (eRight vCps) k ke) r)
                (fun w =>
                  CPS.Eval sCps' hCps' (ke w) r →
                  CPS.Eval sCpsMid hCpsMid (cpsExp (eRight vCps) k ke) r)) ∧
            CompR sCore' sCps' rCore rCps ∧
            CpsExtends sCpsMid sCps' ∧
            CompH sCore' sCps' hCore' hCps') :
    ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
      ∃ (sCps' : CPS.Closures) (hCps' : CPS.Heap) (rCps : CPS.Result),
        (∀ r,
          answer rCps
            (fun w =>
              CPS.Eval sCps' hCps' (k w) r →
              CPS.Eval sCps hCps (cpsExp (.ECase eCps eLeft eRight) k ke) r)
            (fun w =>
              CPS.Eval sCps' hCps' (ke w) r →
              CPS.Eval sCps hCps (cpsExp (.ECase eCps eLeft eRight) k ke) r)) ∧
        CompR sCore' sCps' rCore rCps ∧
        CpsExtends sCps sCps' ∧
        CompH sCore' sCps' hCore' hCps' := by
  intro k ke
  let kCase : CPS.Val → CPS.Exp CPS.Val :=
    fun x =>
      .ECase x
        (fun xl => cpsExp (eLeft xl) k ke)
        (fun yr => cpsExp (eRight yr) k ke)
  rcases hSub kCase ke with
    ⟨sCpsMid, hCpsMid, rMid, hAnswerMid, hCompRMid, hExtMid, hCompHMid⟩
  rcases compR_ans_inr_inv hCompRMid with
    ⟨vCps, hEqMid, hCompV⟩
  cases hEqMid
  rcases hRight vCps sCpsMid hCpsMid hCompV hCompHMid hExtMid k ke with
    ⟨sCps', hCps', rCps, hAnswerRight, hCompR, hExtRight, hCompH'⟩
  cases rCps with
  | Ans vAns =>
      refine ⟨sCps', hCps', .Ans vAns, ?_, hCompR, cpsExtends_trans hExtMid hExtRight, hCompH'⟩
      intro r
      refine answer_ans ?_
      intro hK
      have hRunRight : CPS.Eval sCpsMid hCpsMid (cpsExp (eRight vCps) k ke) r := by
        exact hAnswerRight r hK
      have hRunCase : CPS.Eval sCpsMid hCpsMid (kCase (.VInr vCps)) r := by
        exact CPS.Eval.EvalCaseR
          (s1 := sCpsMid) (h1 := hCpsMid)
          (v := vCps)
          (e1 := fun xl => cpsExp (eLeft xl) k ke)
          (e2 := fun yr => cpsExp (eRight yr) k ke)
          (r := r)
          hRunRight
      have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kCase ke) r := by
        exact hAnswerMid r hRunCase
      simpa [cpsExp, kCase] using hRunSub
  | Ex vEx =>
      refine ⟨sCps', hCps', .Ex vEx, ?_, hCompR, cpsExtends_trans hExtMid hExtRight, hCompH'⟩
      intro r
      refine answer_ex ?_
      intro hKe
      have hRunRight : CPS.Eval sCpsMid hCpsMid (cpsExp (eRight vCps) k ke) r := by
        exact hAnswerRight r hKe
      have hRunCase : CPS.Eval sCpsMid hCpsMid (kCase (.VInr vCps)) r := by
        exact CPS.Eval.EvalCaseR
          (s1 := sCpsMid) (h1 := hCpsMid)
          (v := vCps)
          (e1 := fun xl => cpsExp (eLeft xl) k ke)
          (e2 := fun yr => cpsExp (eRight yr) k ke)
          (r := r)
          hRunRight
      have hRunSub : CPS.Eval sCps hCps (cpsExp eCps kCase ke) r := by
        exact hAnswerMid r hRunCase
      simpa [cpsExp, kCase] using hRunSub

theorem cpsExp_correct_general : CpsExpCorrectGeneralSpec := by
  intro sCore hCore eCore sCore' hCore' rCore hEval
  intro G eCps hEq sCps hCps hRel hCompH
  induction hEval generalizing G eCps sCps hCps with
  | EvalVar s h v =>
      intro k ke
      cases hEq with
      | EqVar hIn =>
          exact cpsExp_correct_case_var (hRel _ _ hIn) hCompH k ke
  | EvalApp eFun eArg s1 h1 s2 h2 l f s3 h3 vArg s4 h4 r hEvalFun hLookupCoreFun hEvalArg hEvalBody ihFun ihArg ihBody =>
      intro k ke
      cases hEq with
      | EqApp hEqFun hEqArg =>
          exact cpsExp_correct_case_app_ans_ext
            (hFun := by
              intro k ke
              exact ihFun G _ hEqFun sCps hCps hRel hCompH k ke)
            (hArg := by
              intro sCpsFun hCpsFun hCompHFun hExtFun k ke
              have hCoreExtFun : CoreExtends s1 s2 := coreEval_extends hEvalFun
              have hRelFun :
                  ∀ vCore vCps, (vCore, vCps) ∈ G → Comp s2 sCpsFun vCore vCps := by
                intro vCore vCps hIn
                exact comp_extend (hRel vCore vCps hIn) hCoreExtFun hExtFun
              exact ihArg G _ hEqArg sCpsFun hCpsFun hRelFun hCompHFun k ke)
            (hCoreExt := coreEval_extends hEvalArg)
            (hBody := by
              intro lCps G fCore fCpsSrc vArgCps sCpsArg hCpsArg
                hCompArg hCompHArg hEqBody hCompG hLookupCore hLookupCps k ke
              have hCoreExtArg : CoreExtends s2 s3 := coreEval_extends hEvalArg
              have hLookupBody : Core.lookupClosure? s3 l = some f := by
                exact hCoreExtArg l f hLookupCoreFun
              have hCoreEq : fCore = f := by
                rw [hLookupBody] at hLookupCore
                cases hLookupCore
                rfl
              have hSub :
                  ∀ (G' : List (Core.Val × CPS.Val)) (eCps' : Core.Exp CPS.Val),
                    Core.ExpEquiv G' (fCore (.VFunc l) vArg) eCps' →
                      ∀ (sCps' : CPS.Closures) (hCps' : CPS.Heap),
                        (∀ vCore vCps, (vCore, vCps) ∈ G' → Comp s3 sCps' vCore vCps) →
                        CompH s3 sCps' h3 hCps' →
                          ∀ (k ke : CPS.Val → CPS.Exp CPS.Val),
                            ∃ (sCps'' : CPS.Closures) (hCps'' : CPS.Heap) (rCps : CPS.Result),
                              (∀ r,
                                answer rCps
                                  (fun vCps =>
                                    CPS.Eval sCps'' hCps'' (k vCps) r →
                                    CPS.Eval sCps' hCps' (cpsExp eCps' k ke) r)
                                  (fun vCps =>
                                    CPS.Eval sCps'' hCps'' (ke vCps) r →
                                    CPS.Eval sCps' hCps' (cpsExp eCps' k ke) r)) ∧
                              CompR s4 sCps'' r rCps ∧
                              CpsExtends sCps' sCps'' ∧
                              CompH s4 sCps'' h4 hCps'' := by
                intro G' eCps' hEq sCps' hCps' hRel' hCompH' k ke
                cases hCoreEq
                exact ihBody G' eCps' hEq sCps' hCps' hRel' hCompH' k ke
              exact cpsExp_correct_app_body_of_ih
                (sCoreArg := s3) (hCoreArg := h3)
                (sCore' := s4) (hCore' := h4) (rCore := r)
                (lCore := l) (vArgCore := vArg) (fCore := fCore)
                (hSub := hSub)
                (lCps := lCps) (G := G) (fCpsSrc := fCpsSrc)
                (vArgCps := vArgCps) (sCpsArg := sCpsArg) (hCpsArg := hCpsArg)
                hCompArg hCompHArg hEqBody hCompG hLookupCore hLookupCps
                k ke)
            k ke
  | EvalAppEx1 eFun eArg s1 h1 s2 h2 v hEvalFunEx ihFun =>
      intro k ke
      cases hEq with
      | EqApp hEqFun _hEqArg =>
          exact cpsExp_correct_case_app_ex1
            (hFun := by
              intro k ke
              exact ihFun G _ hEqFun sCps hCps hRel hCompH k ke)
            k ke
  | EvalAppEx2 eFun eArg s1 h1 s2 h2 l s3 h3 v hEvalFun hEvalArgEx ihFun ihArg =>
      intro k ke
      cases hEq with
      | EqApp hEqFun hEqArg =>
          exact cpsExp_correct_case_app_ex2_ext
            (hFun := by
              intro k ke
              exact ihFun G _ hEqFun sCps hCps hRel hCompH k ke)
            (hArg := by
              intro sCpsFun hCpsFun hCompHFun hExtFun k ke
              have hCoreExtFun : CoreExtends s1 s2 := coreEval_extends hEvalFun
              have hRelFun :
                  ∀ vCore vCps, (vCore, vCps) ∈ G → Comp s2 sCpsFun vCore vCps := by
                intro vCore vCps hIn
                exact comp_extend (hRel vCore vCps hIn) hCoreExtFun hExtFun
              exact ihArg G _ hEqArg sCpsFun hCpsFun hRelFun hCompHFun k ke)
            k ke
  | EvalAbs s h fCore =>
      intro k ke
      cases hEq with
      | EqAbs hEqBody =>
          exact cpsExp_correct_case_abs
            (G := G)
            (fCore := fCore)
            (fCps := _)
            hEqBody hRel hCompH
            k ke
  | EvalLet s1 h1 e1 s2 h2 v s3 h3 e2 r hEval1 hEval2 ih1 ih2 =>
      intro k ke
      cases hEq with
      | EqLet hEq1 hEq2 =>
          exact cpsExp_correct_case_let_seq_ext
            (h1 := by
              intro k ke
              exact ih1 G _ hEq1 sCps hCps hRel hCompH k ke)
            (h2 := by
              intro vBindCps sCps1 hCps1 hCompBind hCompH1 hExt1 k ke
              have hCoreExt1 : CoreExtends s1 s2 := coreEval_extends hEval1
              have hRel1 :
                  ∀ vCore vCps, (vCore, vCps) ∈ ((v, vBindCps) :: G) → Comp s2 sCps1 vCore vCps := by
                intro vCore vCps hIn
                simp at hIn
                rcases hIn with hEqHead | hInG
                · rcases hEqHead with ⟨rfl, rfl⟩
                  exact hCompBind
                · exact comp_extend (hRel vCore vCps hInG) hCoreExt1 hExt1
              exact ih2 ((v, vBindCps) :: G) _ (hEq2 v vBindCps) sCps1 hCps1 hRel1 hCompH1 k ke)
            k ke
  | EvalLetEx s1 h1 e1 s2 h2 v e2 hEval1 ih1 =>
      intro k ke
      cases hEq with
      | EqLet hEq1 _hEq2 =>
          exact cpsExp_correct_case_let_ex1
            (h1 := by
              intro k ke
              exact ih1 G _ hEq1 sCps hCps hRel hCompH k ke)
            k ke
  | EvalPair s1 h1 e1 s2 h2 v1 e2 s3 h3 v2 hEval1 hEval2 ih1 ih2 =>
      intro k ke
      cases hEq with
      | EqPair hEq1 hEq2 =>
          exact cpsExp_correct_case_pair_ans_ext
            (h1 := by
              intro k ke
              exact ih1 G _ hEq1 sCps hCps hRel hCompH k ke)
            (h2 := by
              intro v1Cps sCps1 hCps1 hComp1 hCompH1 hExt1 k ke
              have hCoreExt1 : CoreExtends s1 s2 := coreEval_extends hEval1
              have hRel1 :
                  ∀ vCore vCps, (vCore, vCps) ∈ G → Comp s2 sCps1 vCore vCps := by
                intro vCore vCps hIn
                exact comp_extend (hRel vCore vCps hIn) hCoreExt1 hExt1
              exact ih2 G _ hEq2 sCps1 hCps1 hRel1 hCompH1 k ke)
            (hCoreExt := coreEval_extends hEval2)
            k ke
  | EvalPairEx1 s1 h1 e1 s2 h2 v e2 hEval1 ih1 =>
      intro k ke
      cases hEq with
      | EqPair hEq1 _hEq2 =>
          exact cpsExp_correct_case_pair_ex1
            (h1 := by
              intro k ke
              exact ih1 G _ hEq1 sCps hCps hRel hCompH k ke)
            k ke
  | EvalPairEx2 s1 h1 e1 s2 h2 v1 e2 s3 h3 v2 hEval1 hEval2 ih1 ih2 =>
      intro k ke
      cases hEq with
      | EqPair hEq1 hEq2 =>
          exact cpsExp_correct_case_pair_ex2_ext
            (h1 := by
              intro k ke
              exact ih1 G _ hEq1 sCps hCps hRel hCompH k ke)
            (h2 := by
              intro v1Cps sCps1 hCps1 hComp1 hCompH1 hExt1 k ke
              have hCoreExt1 : CoreExtends s1 s2 := coreEval_extends hEval1
              have hRel1 :
                  ∀ vCore vCps, (vCore, vCps) ∈ G → Comp s2 sCps1 vCore vCps := by
                intro vCore vCps hIn
                exact comp_extend (hRel vCore vCps hIn) hCoreExt1 hExt1
              exact ih2 G _ hEq2 sCps1 hCps1 hRel1 hCompH1 k ke)
            k ke
  | EvalUnit s h =>
      intro k ke
      cases hEq with
      | EqUnit =>
          exact cpsExp_correct_case_unit hCompH k ke
  | EvalFst s1 h1 e s2 h2 v1 v2 hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqFst hEqSub =>
          exact cpsExp_correct_case_fst
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalFstEx s1 h1 e s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqFst hEqSub =>
          exact cpsExp_correct_case_fst_ex
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalSnd s1 h1 e s2 h2 v1 v2 hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqSnd hEqSub =>
          exact cpsExp_correct_case_snd
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalSndEx s1 h1 e s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqSnd hEqSub =>
          exact cpsExp_correct_case_snd_ex
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalInl s1 h1 e s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqInl hEqSub =>
          exact cpsExp_correct_case_inl
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalInlEx s1 h1 e s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqInl hEqSub =>
          exact cpsExp_correct_case_inl_ex
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalInr s1 h1 e s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqInr hEqSub =>
          exact cpsExp_correct_case_inr
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalInrEx s1 h1 e s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqInr hEqSub =>
          exact cpsExp_correct_case_inr_ex
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalCaseL s1 h1 e e1 e2 s2 h2 v s3 h3 r hEvalSub hEvalLeft ihSub ihLeft =>
      intro k ke
      cases hEq with
      | EqCase hEqSub hEqLeft _hEqRight =>
          exact cpsExp_correct_case_case_l_ext
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            (hLeft := by
              intro vCps sCpsMid hCpsMid hCompV hCompHMid hExtMid k ke
              have hCoreExtSub : CoreExtends s1 s2 := coreEval_extends hEvalSub
              have hRelMid :
                  ∀ vCore vCps', (vCore, vCps') ∈ ((v, vCps) :: G) → Comp s2 sCpsMid vCore vCps' := by
                intro vCore vCps' hIn
                simp at hIn
                rcases hIn with hEqHead | hInG
                · rcases hEqHead with ⟨rfl, rfl⟩
                  exact hCompV
                · exact comp_extend (hRel vCore vCps' hInG) hCoreExtSub hExtMid
              exact ihLeft ((v, vCps) :: G) _ (hEqLeft v vCps) sCpsMid hCpsMid hRelMid hCompHMid k ke)
            k ke
  | EvalCaseR s1 h1 e e1 e2 s2 h2 v s3 h3 r hEvalSub hEvalRight ihSub ihRight =>
      intro k ke
      cases hEq with
      | EqCase hEqSub _hEqLeft hEqRight =>
          exact cpsExp_correct_case_case_r_ext
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            (hRight := by
              intro vCps sCpsMid hCpsMid hCompV hCompHMid hExtMid k ke
              have hCoreExtSub : CoreExtends s1 s2 := coreEval_extends hEvalSub
              have hRelMid :
                  ∀ vCore vCps', (vCore, vCps') ∈ ((v, vCps) :: G) → Comp s2 sCpsMid vCore vCps' := by
                intro vCore vCps' hIn
                simp at hIn
                rcases hIn with hEqHead | hInG
                · rcases hEqHead with ⟨rfl, rfl⟩
                  exact hCompV
                · exact comp_extend (hRel vCore vCps' hInG) hCoreExtSub hExtMid
              exact ihRight ((v, vCps) :: G) _ (hEqRight v vCps) sCpsMid hCpsMid hRelMid hCompHMid k ke)
            k ke
  | EvalCaseEx s1 h1 e e1 e2 s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqCase hEqSub _hEqLeft _hEqRight =>
          exact cpsExp_correct_case_case_ex
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalNew s1 h1 e s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqNew hEqSub =>
          exact cpsExp_correct_case_new
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalNewEx s1 h1 e s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqNew hEqSub =>
          exact cpsExp_correct_case_new_ex
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalRead s1 h1 e s2 h2 r v hEvalSub hLookup ihSub =>
      intro k ke
      cases hEq with
      | EqRead hEqSub =>
          exact cpsExp_correct_case_read
            (hLookupCore := hLookup)
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalReadEx s1 h1 e s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqRead hEqSub =>
          exact cpsExp_correct_case_read_ex
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalWrite s1 h1 eRef s2 h2 eVal l s3 h3 v hEvalRef hEvalVal ihRef ihVal =>
      intro k ke
      cases hEq with
      | EqWrite hEqRef hEqVal =>
          exact cpsExp_correct_case_write_ans_ext
            (hRef := by
              intro k ke
              exact ihRef G _ hEqRef sCps hCps hRel hCompH k ke)
            (hVal := by
              intro vRefCps sCpsRef hCpsRef hCompRef hCompHRef hExtRef k ke
              have hCoreExtRef : CoreExtends s1 s2 := coreEval_extends hEvalRef
              have hRelRef :
                  ∀ vCore vCps, (vCore, vCps) ∈ G → Comp s2 sCpsRef vCore vCps := by
                intro vCore vCps hIn
                exact comp_extend (hRel vCore vCps hIn) hCoreExtRef hExtRef
              exact ihVal G _ hEqVal sCpsRef hCpsRef hRelRef hCompHRef k ke)
            (hCoreExt := coreEval_extends hEvalVal)
            k ke
  | EvalWriteEx1 s1 h1 eRef s2 h2 eVal v hEvalRef ihRef =>
      intro k ke
      cases hEq with
      | EqWrite hEqRef _hEqVal =>
          exact cpsExp_correct_case_write_ex1
            (hRef := by
              intro k ke
              exact ihRef G _ hEqRef sCps hCps hRel hCompH k ke)
            k ke
  | EvalWriteEx2 s1 h1 eRef s2 h2 eVal l s3 h3 v hEvalRef hEvalVal ihRef ihVal =>
      intro k ke
      cases hEq with
      | EqWrite hEqRef hEqVal =>
          exact cpsExp_correct_case_write_ex2_ext
            (hRef := by
              intro k ke
              exact ihRef G _ hEqRef sCps hCps hRel hCompH k ke)
            (hVal := by
              intro vRefCps sCpsRef hCpsRef hCompRef hCompHRef hExtRef k ke
              have hCoreExtRef : CoreExtends s1 s2 := coreEval_extends hEvalRef
              have hRelRef :
                  ∀ vCore vCps, (vCore, vCps) ∈ G → Comp s2 sCpsRef vCore vCps := by
                intro vCore vCps hIn
                exact comp_extend (hRel vCore vCps hIn) hCoreExtRef hExtRef
              exact ihVal G _ hEqVal sCpsRef hCpsRef hRelRef hCompHRef k ke)
            k ke
  | EvalThrow s1 h1 e s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqThrow hEqSub =>
          exact cpsExp_correct_case_throw_ans
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalThrowEx s1 h1 e s2 h2 v hEvalSub ihSub =>
      intro k ke
      cases hEq with
      | EqThrow hEqSub =>
          exact cpsExp_correct_case_throw_ex
            (hSub := by
              intro k ke
              exact ihSub G _ hEqSub sCps hCps hRel hCompH k ke)
            k ke
  | EvalCatch s1 h1 eTry s2 h2 v eHandler hEvalTry ihTry =>
      intro k ke
      cases hEq with
      | EqCatch hEqTry _hEqHandler =>
          exact cpsExp_correct_case_catch_ans
            (hTry := by
              intro k keCatch
              exact ihTry G _ hEqTry sCps hCps hRel hCompH k keCatch)
            k ke
  | EvalCatchEx s1 h1 eTry s2 h2 v eHandler s3 h3 r hEvalTry hEvalHandler ihTry ihHandler =>
      intro k ke
      cases hEq with
      | EqCatch hEqTry hEqHandler =>
          exact cpsExp_correct_case_catch_ex_ext
            (hTry := by
              intro k keCatch
              exact ihTry G _ hEqTry sCps hCps hRel hCompH k keCatch)
            (hHandler := by
              intro vTryCps sCpsTry hCpsTry hCompTry hCompHTry hExtTry k ke
              have hCoreExtTry : CoreExtends s1 s2 := coreEval_extends hEvalTry
              have hRelTry :
                  ∀ vCore vCps, (vCore, vCps) ∈ ((v, vTryCps) :: G) → Comp s2 sCpsTry vCore vCps := by
                intro vCore vCps hIn
                simp at hIn
                rcases hIn with hEqHead | hInG
                · rcases hEqHead with ⟨rfl, rfl⟩
                  exact hCompTry
                · exact comp_extend (hRel vCore vCps hInG) hCoreExtTry hExtTry
              exact ihHandler ((v, vTryCps) :: G) _ (hEqHandler v vTryCps)
                sCpsTry hCpsTry hRelTry hCompHTry k ke)
            k ke
  | EvalConst s h b =>
      intro k ke
      cases hEq with
      | EqConst =>
          exact cpsExp_correct_case_const b hCompH k ke
  | EvalEqT s1 h1 e1 s2 h2 e2 b s3 h3 hEval1 hEval2 ih1 ih2 =>
      intro k ke
      cases hEq with
      | EqEq hEq1 hEq2 =>
          exact cpsExp_correct_case_eq_t_ext
            (b := b)
            (h1 := by
              intro k ke
              exact ih1 G _ hEq1 sCps hCps hRel hCompH k ke)
            (h2 := by
              intro v1Cps sCps1 hCps1 hComp1 hCompH1 hExt1 k ke
              have hCoreExt1 : CoreExtends s1 s2 := coreEval_extends hEval1
              have hRel1 :
                  ∀ vCore vCps, (vCore, vCps) ∈ G → Comp s2 sCps1 vCore vCps := by
                intro vCore vCps hIn
                exact comp_extend (hRel vCore vCps hIn) hCoreExt1 hExt1
              exact ih2 G _ hEq2 sCps1 hCps1 hRel1 hCompH1 k ke)
            k ke
  | EvalEqF s1 h1 e1 s2 h2 e2 b1 s3 h3 b2 hEval1 hEval2 hNe ih1 ih2 =>
      intro k ke
      cases hEq with
      | EqEq hEq1 hEq2 =>
          exact cpsExp_correct_case_eq_f_ext
            (b1 := b1) (b2 := b2) (hNe := hNe)
            (h1 := by
              intro k ke
              exact ih1 G _ hEq1 sCps hCps hRel hCompH k ke)
            (h2 := by
              intro v1Cps sCps1 hCps1 hComp1 hCompH1 hExt1 k ke
              have hCoreExt1 : CoreExtends s1 s2 := coreEval_extends hEval1
              have hRel1 :
                  ∀ vCore vCps, (vCore, vCps) ∈ G → Comp s2 sCps1 vCore vCps := by
                intro vCore vCps hIn
                exact comp_extend (hRel vCore vCps hIn) hCoreExt1 hExt1
              exact ih2 G _ hEq2 sCps1 hCps1 hRel1 hCompH1 k ke)
            k ke
  | EvalEqEx1 s1 h1 e1 s2 h2 e2 v hEval1 ih1 =>
      intro k ke
      cases hEq with
      | EqEq hEq1 _hEq2 =>
          exact cpsExp_correct_case_eq_ex1
            (h1 := by
              intro k ke
              exact ih1 G _ hEq1 sCps hCps hRel hCompH k ke)
            k ke
  | EvalEqEx2 s1 h1 e1 s2 h2 e2 b s3 h3 v hEval1 hEval2 ih1 ih2 =>
      intro k ke
      cases hEq with
      | EqEq hEq1 hEq2 =>
          exact cpsExp_correct_case_eq_ex2_ext
            (h1 := by
              intro k ke
              exact ih1 G _ hEq1 sCps hCps hRel hCompH k ke)
            (h2 := by
              intro v1Cps sCps1 hCps1 hComp1 hCompH1 hExt1 k ke
              have hCoreExt1 : CoreExtends s1 s2 := coreEval_extends hEval1
              have hRel1 :
                  ∀ vCore vCps, (vCore, vCps) ∈ G → Comp s2 sCps1 vCore vCps := by
                intro vCore vCps hIn
                exact comp_extend (hRel vCore vCps hIn) hCoreExt1 hExt1
              exact ih2 G _ hEq2 sCps1 hCps1 hRel1 hCompH1 k ke)
            k ke

theorem cpsExpCorrectWf_of_general
    (hGeneral : CpsExpCorrectGeneralSpec) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
      Core.ExpWf e →
        ∃ (rCps : CPS.Result),
          CPS.Eval [] [] (CpsExp e CPS.Val) rCps ∧
          CompRLoose rCore rCps := by
  intro e sCore hCore rCore hEval hWf
  have hEq : Core.ExpEquiv ([] : List (Core.Val × CPS.Val)) (e Core.Val) (e CPS.Val) :=
    hWf Core.Val CPS.Val
  have hEmptyRel : ∀ vCore vCps,
      (vCore, vCps) ∈ ([] : List (Core.Val × CPS.Val)) →
      Comp [] [] vCore vCps := by
    intro _ _ hIn
    cases hIn
  rcases hGeneral
      [] [] (e Core.Val) sCore hCore rCore hEval
      ([] : List (Core.Val × CPS.Val)) (e CPS.Val) hEq
      [] [] hEmptyRel CompH.nil
      CPS.Exp.EHalt CPS.Exp.EUncaught with
    ⟨sCps', hCps', rCps, hAnswer, hCompR, _hExt, _hCompH⟩
  have hEvalCps : CPS.Eval [] [] (CpsExp e CPS.Val) rCps := by
    cases rCps with
    | Ans vCps =>
        have hRunHalt : CPS.Eval sCps' hCps' (CPS.Exp.EHalt vCps) (.Ans vCps) :=
          CPS.Eval.EvalHalt sCps' hCps' vCps
        exact hAnswer (.Ans vCps) hRunHalt
    | Ex vCps =>
        have hRunEx : CPS.Eval sCps' hCps' (CPS.Exp.EUncaught vCps) (.Ex vCps) :=
          CPS.Eval.EvalUncaught sCps' hCps' vCps
        exact hAnswer (.Ex vCps) hRunEx
  exact ⟨rCps, hEvalCps, compRLoose_of_compR hCompR⟩

theorem cpsExpCorrectNilLoose_of_general_of_parametricity
    [Core.ExpParametricity]
    (hGeneral : CpsExpCorrectGeneralSpec) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (rCps : CPS.Result),
          CPS.Eval [] [] (CpsExp e CPS.Val) rCps ∧
          CompRLoose rCore rCps := by
  intro e sCore hCore rCore hEval
  exact cpsExpCorrectWf_of_general hGeneral
    e sCore hCore rCore hEval
    (Core.expEquivClosed e)

theorem cpsExpCorrect_of_general_of_parametricity
    [Core.ExpParametricity]
    (hGeneral : CpsExpCorrectGeneralSpec) :
    ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
      Core.Eval [] [] (e Core.Val) sCore hCore rCore →
        ∃ (sCps : CPS.Closures) (hCps : CPS.Heap) (rCps : CPS.Result),
          CompR sCore sCps rCore rCps ∧
          CompH sCore sCps hCore hCps ∧
          CPS.Eval [] [] (CpsExp e CPS.Val) rCps := by
  intro e sCore hCore rCore hEval
  have hEq : Core.ExpEquiv ([] : List (Core.Val × CPS.Val)) (e Core.Val) (e CPS.Val) :=
    Core.expEquivClosed e Core.Val CPS.Val
  have hEmptyRel : ∀ vCore vCps,
      (vCore, vCps) ∈ ([] : List (Core.Val × CPS.Val)) →
      Comp [] [] vCore vCps := by
    intro _ _ hIn
    cases hIn
  rcases hGeneral
      [] [] (e Core.Val) sCore hCore rCore hEval
      ([] : List (Core.Val × CPS.Val)) (e CPS.Val) hEq
      [] [] hEmptyRel CompH.nil
      CPS.Exp.EHalt CPS.Exp.EUncaught with
    ⟨sCps', hCps', rCps, hAnswer, hCompR, _hExt, hCompH⟩
  have hEvalCps : CPS.Eval [] [] (CpsExp e CPS.Val) rCps := by
    cases rCps with
    | Ans vCps =>
        have hRunHalt : CPS.Eval sCps' hCps' (CPS.Exp.EHalt vCps) (.Ans vCps) :=
          CPS.Eval.EvalHalt sCps' hCps' vCps
        exact hAnswer (.Ans vCps) hRunHalt
    | Ex vCps =>
        have hRunEx : CPS.Eval sCps' hCps' (CPS.Exp.EUncaught vCps) (.Ex vCps) :=
          CPS.Eval.EvalUncaught sCps' hCps' vCps
        exact hAnswer (.Ex vCps) hRunEx
  exact ⟨sCps', hCps', rCps, hCompR, hCompH, hEvalCps⟩

/--
High-level target statement for the Core→CPS simulation theorem (ported shape).
This keeps the proof obligation explicit while we incrementally port the full proof.
-/
def CpsExpCorrectSpec : Prop :=
  ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
    Core.Eval [] [] (e Core.Val) sCore hCore rCore →
      ∃ (sCps : CPS.Closures) (hCps : CPS.Heap) (rCps : CPS.Result),
        CompR sCore sCps rCore rCps ∧
        CompH sCore sCps hCore hCps ∧
        CPS.Eval sCps hCps (CpsExp e CPS.Val) rCps

/--
Legacy strict simulation theorem shape (state/heap-carrying), kept for wrappers.
-/
theorem cpsExp_correct : CpsExpCorrectSpec := by
  sorry

/--
Result relation for the `nil/nil` CPSification theorem.
Unlike `Comp`, this relation is label-preserving on functions/refs so it can be
connected to downstream result maps.
-/
inductive CompW : Core.Val → CPS.Val → Prop where
  | CompFunc : ∀ (l : Nat),
      CompW (.VFunc l) (.VCont l)
  | CompUnit :
      CompW .VUnit .VUnit
  | CompPair : ∀ v1 v2 w1 w2,
      CompW v1 w1 →
      CompW v2 w2 →
      CompW (.VPair v1 v2) (.VPair w1 w2)
  | CompInl : ∀ v w,
      CompW v w →
      CompW (.VInl v) (.VInl w)
  | CompInr : ∀ v w,
      CompW v w →
      CompW (.VInr v) (.VInr w)
  | CompRef : ∀ (l : Nat),
      CompW (.VRef l) (.VRef l)
  | CompBase : ∀ (b : LeanCompiler.Untyped.Base.Base),
      CompW (.VBase b) (.VBase b)

inductive CompRW : Core.Result → CPS.Result → Prop where
  | CompAns : ∀ v w,
      CompW v w →
      CompRW (.Ans v) (.Ans w)
  | CompEx : ∀ v w,
      CompW v w →
      CompRW (.Ex v) (.Ex w)

theorem compLoose_of_compW :
    ∀ {vCore : Core.Val} {vCps : CPS.Val},
      CompW vCore vCps →
      CompLoose vCore vCps := by
  intro vCore vCps hComp
  induction hComp with
  | CompFunc l =>
      simpa using (CompLoose.CompFunc l (.VCont l))
  | CompUnit =>
      exact CompLoose.CompUnit
  | CompPair _ _ _ _ _ _ ih1 ih2 =>
      exact CompLoose.CompPair _ _ _ _ ih1 ih2
  | CompInl _ _ _ ih =>
      exact CompLoose.CompInl _ _ ih
  | CompInr _ _ _ ih =>
      exact CompLoose.CompInr _ _ ih
  | CompRef l =>
      simpa using (CompLoose.CompRef l (.VRef l))
  | CompBase b =>
      exact CompLoose.CompBase b

theorem compRLoose_of_compRW :
    ∀ {rCore : Core.Result} {rCps : CPS.Result},
      CompRW rCore rCps →
      CompRLoose rCore rCps := by
  intro rCore rCps hComp
  cases hComp with
  | CompAns vCore vCps h =>
      exact CompRLoose.CompAns vCore vCps (compLoose_of_compW h)
  | CompEx vCore vCps h =>
      exact CompRLoose.CompEx vCore vCps (compLoose_of_compW h)

/--
Legacy strict `nil/nil` CPSification correctness shape:
result relation preserves function/ref labels exactly.
-/
def CpsExpCorrectNilStrictSpec : Prop :=
  ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
    Core.Eval [] [] (e Core.Val) sCore hCore rCore →
      ∃ (rCps : CPS.Result),
        CPS.Eval [] [] (CpsExp e CPS.Val) rCps ∧
        CompRW rCore rCps

/--
Coq-aligned `nil/nil` CPSification correctness shape:
the result relation is weak on function/ref labels.
-/
def CpsExpCorrectNilLooseSpec : Prop :=
  ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
    Core.Eval [] [] (e Core.Val) sCore hCore rCore →
      ∃ (rCps : CPS.Result),
        CPS.Eval [] [] (CpsExp e CPS.Val) rCps ∧
        CompRLoose rCore rCps

/--
Primary CPSify nil correctness spec alias (Coq-aligned).
-/
abbrev CpsExpCorrectNilSpec : Prop := CpsExpCorrectNilLooseSpec

theorem cpsExpCorrectNilLoose_of_strict
    (hCps : CpsExpCorrectNilStrictSpec) :
    CpsExpCorrectNilLooseSpec := by
  intro e sCore hCore rCore hEval
  rcases hCps e sCore hCore rCore hEval with ⟨rCps, hEvalCps, hCompRW⟩
  exact ⟨rCps, hEvalCps, compRLoose_of_compRW hCompRW⟩

/--
Legacy placeholder for the strict `CompRW`-based theorem.
-/
theorem CpsExp_correct_nil_strict : CpsExpCorrectNilStrictSpec := by
  sorry

/--
Porting placeholder for the Coq theorem `CpsExp_correct`.
This keeps a concrete theorem name in the API while the full proof is pending.
-/
theorem CpsExp_correct_nil : CpsExpCorrectNilSpec := by
  exact cpsExpCorrectNilLoose_of_strict CpsExp_correct_nil_strict

theorem CpsExp_correct_nil_loose : CpsExpCorrectNilLooseSpec := by
  exact cpsExpCorrectNilLoose_of_strict CpsExp_correct_nil_strict

/--
Coq-aligned top-level theorem shape from `CPSifyCorrect.v`:
`Core.ExpWf` is explicit and the post-condition uses the weak result relation.
-/
def CpsExpCorrectWfSpec : Prop :=
  ∀ (e : Core.ExpClosed) (sCore : Core.Closures) (hCore : Core.Heap) (rCore : Core.Result),
    Core.Eval [] [] (e Core.Val) sCore hCore rCore →
    Core.ExpWf e →
      ∃ (rCps : CPS.Result),
        CPS.Eval [] [] (CpsExp e CPS.Val) rCps ∧
        CompRLoose rCore rCps

theorem CpsExp_correct_of_general
    (hGeneral : CpsExpCorrectGeneralSpec) :
    CpsExpCorrectWfSpec := by
  exact cpsExpCorrectWf_of_general hGeneral

theorem CpsExp_correct_nil_of_general_of_parametricity
    [Core.ExpParametricity]
    (hGeneral : CpsExpCorrectGeneralSpec) :
    CpsExpCorrectNilSpec := by
  exact cpsExpCorrectNilLoose_of_general_of_parametricity hGeneral

theorem CpsExp_correct : CpsExpCorrectWfSpec := by
  exact cpsExpCorrectWf_of_general cpsExp_correct_general

end LeanCompiler.Untyped.CPSifyCorrect
