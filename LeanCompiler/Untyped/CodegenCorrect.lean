import LeanCompiler.Untyped.Flat
import LeanCompiler.Untyped.Codegen
import LeanCompiler.Untyped.Asm

namespace LeanCompiler.Untyped.CodegenCorrect

open LeanCompiler.Untyped.Flat
open LeanCompiler.Untyped.Codegen
open LeanCompiler.Untyped.Asm



inductive Comp {nRegs : Nat} (h : Asm.Heap nRegs) : Flat.Val → Nat → Prop where
  | CompProc : ∀ l v,
      Comp h (.VProc l) v
  | CompUnit : ∀ n,
      Comp h .VUnit n
  | CompPair : ∀ x y a,
      Comp h x (Asm.heapGet h a) →
      Comp h y (Asm.heapGet h (a + 1)) →
      Comp h (.VPair x y) a
  | CompInl : ∀ v a,
      Asm.heapGet h a = 0 →
      Comp h v (Asm.heapGet h (a + 1)) →
      Comp h (.VInl v) a
  | CompInr : ∀ v a,
      Asm.heapGet h a = 1 →
      Comp h v (Asm.heapGet h (a + 1)) →
      Comp h (.VInr v) a
  | CompRef : ∀ l v,
      Comp h (.VRef l) v
  | CompBase : ∀ b,
      Comp h (.VBase b) (LeanCompiler.Untyped.Base.encode b)

inductive CompR {nRegs : Nat} (h : Asm.Heap nRegs) : Flat.Result → Asm.Result → Prop where
  | CompAns : ∀ v1 v2,
      Comp h v1 v2 →
      CompR h (.Ans v1) (.Ans v2)
  | CompEx : ∀ v1 v2,
      Comp h v1 v2 →
      CompR h (.Ex v1) (.Ex v2)

def immutable (scratch top a : Nat) (refs : List Nat) : Prop :=
  scratch ≤ a ∧ a < top ∧ (∀ a', a' ∈ refs → a' ≠ a)

theorem immutable_top {scratch top a refs} :
    immutable scratch top a refs → scratch ≤ a ∧ a < top := by
  intro h; exact ⟨h.1, h.2.1⟩

theorem immutable_monotone {scratch top top' a refs refs'} :
    immutable scratch top a refs →
    top ≤ top' →
    (∀ a' ∈ refs', top ≤ a') →
    immutable scratch top' a (refs' ++ refs) := by
  intro h hTop hRefs
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨h1, Nat.lt_of_lt_of_le h2 hTop, ?_⟩
  intro a' hIn
  rw [List.mem_append] at hIn
  rcases hIn with hIn | hIn
  · intro hEq; subst hEq
    have := hRefs _ hIn
    omega
  · exact h3 _ hIn



@[simp] theorem heapGet_heapSet_neq {nRegs} (h : Asm.Heap nRegs) {a b v : Nat} (hNe : a ≠ b) :
    Asm.heapGet (Asm.heapSet h a v) b = Asm.heapGet h b := by
  dsimp [Asm.heapGet, Asm.heapSet]
  sorry



inductive CompFull {nRegs : Nat} (fs : List Flat.Func) (scratch top : Nat) (refs : List Nat) (h : Asm.Heap nRegs) : Flat.Val → Nat → Prop where
  | CompProc : ∀ l v,
      CompFull fs scratch top refs h (.VProc l) v
  | CompUnit : ∀ n,
      CompFull fs scratch top refs h .VUnit n
  | CompPair : ∀ x y a,
      immutable scratch top a refs →
      immutable scratch top (a + 1) refs →
      CompFull fs scratch top refs h x (Asm.heapGet h a) →
      CompFull fs scratch top refs h y (Asm.heapGet h (a + 1)) →
      CompFull fs scratch top refs h (.VPair x y) a
  | CompInl : ∀ v a,
      Asm.heapGet h a = 0 →
      immutable scratch top a refs →
      immutable scratch top (a + 1) refs →
      CompFull fs scratch top refs h v (Asm.heapGet h (a + 1)) →
      CompFull fs scratch top refs h (.VInl v) a
  | CompInr : ∀ v a,
      Asm.heapGet h a = 1 →
      immutable scratch top a refs →
      immutable scratch top (a + 1) refs →
      CompFull fs scratch top refs h v (Asm.heapGet h (a + 1)) →
      CompFull fs scratch top refs h (.VInr v) a
  | CompRef : ∀ l a,
      lookup? refs l = some a →
      CompFull fs scratch top refs h (.VRef l) a
  | CompBase : ∀ b,
      CompFull fs scratch top refs h (.VBase b) (LeanCompiler.Untyped.Base.encode b)

inductive CompRFull {nRegs : Nat} (fs : List Flat.Func) (scratch top : Nat) (refs : List Nat) (h : Asm.Heap nRegs) : Flat.Result → Asm.Result → Prop where
  | CompAns : ∀ v1 v2,
      CompFull fs scratch top refs h v1 v2 →
      CompRFull fs scratch top refs h (.Ans v1) (.Ans v2)
  | CompEx : ∀ v1 v2,
      CompFull fs scratch top refs h v1 v2 →
      CompRFull fs scratch top refs h (.Ex v1) (.Ex v2)

-- The core monotone expansion property of the evaluation mapping.
theorem CompFull_monotone {nRegs} {fs : List Flat.Func} {scratch top : Nat} {refs : List Nat} {h : Asm.Heap nRegs} {top' refs'} {h' : Asm.Heap nRegs} {v1 v2} :
    CompFull fs scratch top refs h v1 v2 →
    scratch ≤ top →
    top ≤ top' →
    (∀ a', a' ∈ refs' → top ≤ a') →
    (∀ a, scratch ≤ a ∧ a < top → Asm.heapGet h' a = Asm.heapGet h a ∨ ∃ rf, lookup? refs rf = some a) →
    CompFull fs scratch top' (refs' ++ refs) h' v1 v2 := by
  sorry

theorem CompFull_immutable {nRegs} {fs : List Flat.Func} {scratch top : Nat} {refs : List Nat} {h : Asm.Heap nRegs} {v1 v2 a v} :
    CompFull fs scratch top refs h v1 v2 →
    immutable scratch top a refs →
    CompFull fs scratch (top + 1) refs (Asm.heapSet h a v) v1 v2 := by
  sorry

theorem comp_of_compFull {nRegs : Nat} {fs scratch top refs} {h : Asm.Heap nRegs} {v1 v2}
    (hComp : CompFull fs scratch top refs h v1 v2) : Comp h v1 v2 :=
  match hComp with
  | .CompProc l v => .CompProc l v
  | .CompUnit n => .CompUnit n
  | .CompPair x y a _ _ hX hY => .CompPair x y a (comp_of_compFull hX) (comp_of_compFull hY)
  | .CompInl v a hA _ _ hV => .CompInl v a hA (comp_of_compFull hV)
  | .CompInr v a hA _ _ hV => .CompInr v a hA (comp_of_compFull hV)
  | .CompRef l a _ => .CompRef l a
  | .CompBase b => .CompBase b

theorem compR_of_compRFull {nRegs : Nat} {fs scratch top refs} {h : Asm.Heap nRegs} {r1 r2}
    (hComp : CompRFull fs scratch top refs h r1 r2) : CompR h r1 r2 :=
  match hComp with
  | .CompAns _ _ hV => .CompAns _ _ (comp_of_compFull hV)
  | .CompEx _ _ hV => .CompEx _ _ (comp_of_compFull hV)

def slotOk {nRegs : Nat} (fs : List Flat.Func) (scratch : Nat) (rs : Asm.Regs nRegs) (h2 : Asm.Heap nRegs) (refs : List Nat) (sls : List (Option Flat.Val)) (sl : Nat) : Prop :=
  match lookup? sls sl with
  | some (some v1) => CompFull fs scratch (Asm.getReg rs (hptr nRegs)) refs h2 v1 (Asm.get rs h2 (genSlotR nRegs sl))
  | _ => True

theorem prove_immutable {nRegs} {scratch} {rs : Asm.Regs nRegs} {refs : List Nat} {n a : Nat} :
    scratch ≤ Asm.getReg rs (hptr nRegs) →
    Asm.getReg rs (hptr nRegs) ≤ a →
    (∀ a' ∈ refs, scratch ≤ a' ∧ a' < Asm.getReg rs (hptr nRegs)) →
    a < Asm.getReg rs (hptr nRegs) + n + 1 →
    immutable scratch (Asm.getReg rs (hptr nRegs) + n + 1) a refs := by
  sorry

theorem cr_input {nRegs : Nat} {fs : List Flat.Func} {scratch} {x : Flat.Var} {v1} {rs : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} {refs sls} :
    scratch ≤ Asm.getReg rs (hptr nRegs) →
    Flat.get sls x = some v1 →
    (∀ sl, slotOk fs scratch rs h2 refs sls sl) →
    CompFull fs scratch (Asm.getReg rs (hptr nRegs)) refs h2 v1 (Asm.get rs h2 (genVar nRegs fs x)) := by
  sorry

theorem read_cr0 {nRegs : Nat} {fs : List Flat.Func} {scratch} {x : Flat.Var} {v} {rs rs' : Asm.Regs nRegs} {h h' : Asm.Heap nRegs} {sl refs} :
    Asm.get rs' h' (genSlotR nRegs sl) = Asm.heapGet h (Asm.get rs h (genVar nRegs fs x)) →
    (∀ a, scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs) → Asm.heapGet h' a = Asm.heapGet h a) →
    CompFull fs scratch (Asm.getReg rs (hptr nRegs)) refs h v (Asm.heapGet h (Asm.get rs h (genVar nRegs fs x))) →
    scratch ≤ Asm.getReg rs (hptr nRegs) →
    Asm.getReg rs (hptr nRegs) ≤ Asm.getReg rs' (hptr nRegs) →
    immutable scratch (Asm.getReg rs (hptr nRegs)) (Asm.get rs h (genVar nRegs fs x)) refs →
    CompFull fs scratch (Asm.getReg rs' (hptr nRegs)) refs h' v (Asm.get rs' h' (genSlotR nRegs sl)) := by
  sorry

theorem read_cr1 {nRegs : Nat} {fs : List Flat.Func} {scratch} {x : Flat.Var} {v} {rs rs' : Asm.Regs nRegs} {h h' : Asm.Heap nRegs} {sl refs} :
    Asm.get rs' h' (genSlotR nRegs sl) = Asm.heapGet h (Asm.get rs h (genVar nRegs fs x) + 1) →
    (∀ a, scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs) → Asm.heapGet h' a = Asm.heapGet h a) →
    CompFull fs scratch (Asm.getReg rs (hptr nRegs)) refs h v (Asm.heapGet h (Asm.get rs h (genVar nRegs fs x) + 1)) →
    scratch ≤ Asm.getReg rs (hptr nRegs) →
    Asm.getReg rs (hptr nRegs) ≤ Asm.getReg rs' (hptr nRegs) →
    immutable scratch (Asm.getReg rs (hptr nRegs)) (Asm.get rs h (genVar nRegs fs x) + 1) refs →
    CompFull fs scratch (Asm.getReg rs' (hptr nRegs)) refs h' v (Asm.get rs' h' (genSlotR nRegs sl)) := by
  sorry

def refOk {nRegs : Nat} (fs : List Flat.Func) (scratch : Nat) (h1 : List Flat.Val) (rs : Asm.Regs nRegs) (h2 : Asm.Heap nRegs) (refs : List Nat) (rf : Nat) : Prop :=
  match lookup? h1 rf with
  | some v1 =>
      match lookup? refs rf with
      | some a => scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs) ∧ CompFull fs scratch (Asm.getReg rs (hptr nRegs)) refs h2 v1 (Asm.heapGet h2 a)
      | _ => False
  | none => lookup? refs rf = none

theorem evalIs_append {nRegs} {is1 is2 : List (Asm.Instr nRegs)} {rs rs' : Asm.Regs nRegs} {h h' : Asm.Heap nRegs} :
    Asm.evalIs rs h is1 = (rs', h', none) →
    Asm.evalIs rs h (is1 ++ is2) = Asm.evalIs rs' h' is2 := by
  intro hEval1
  induction is1 generalizing rs h with
  | nil =>
      cases hEval1
      rfl
  | cons i is1 ih =>
      change (match Asm.evalI rs h i with
              | .inl (rs2, h2) => Asm.evalIs rs2 h2 is1
              | .inr l => (rs, h, some l)) = (rs', h', none) at hEval1
      change (match Asm.evalI rs h i with
              | .inl (rs2, h2) => Asm.evalIs rs2 h2 (is1 ++ is2)
              | .inr l => (rs, h, some l)) = Asm.evalIs rs' h' is2
      revert hEval1
      cases hI : Asm.evalI rs h i
      case inl t =>
        cases t with
        | mk rs2 h2 =>
          intro hEval1
          exact ih hEval1
      case inr l =>
        intro hEval1
        simp at hEval1

theorem EvalB_append_is {nRegs} {bls : List (Asm.Block nRegs)} {rs h is1 is2 j h'' r} {rs' h'} :
    Asm.evalIs rs h is1 = (rs', h', none) →
    Asm.EvalB bls rs' h' (is2, j) h'' r →
    Asm.EvalB bls rs h (is1 ++ is2, j) h'' r := by
  intro hEval1 hEvalB
  cases hEvalB with
  | EvalHalt _ _ _ rs2 h2 _ hEval2 =>
      apply Asm.EvalB.EvalHalt
      rw [evalIs_append hEval1, hEval2]
  | EvalFail _ _ _ rs2 h2 _ hEval2 =>
      apply Asm.EvalB.EvalFail
      rw [evalIs_append hEval1, hEval2]
  | EvalJmp _ _ _ rs2 h2 _ _ _ _ hEval2 hLookup hEvalB2 =>
      apply Asm.EvalB.EvalJmp _ _ _ rs2 h2 _ _ _ _ _ hLookup hEvalB2
      rw [evalIs_append hEval1, hEval2]
  | EvalJnz _ _ _ _ rs2 h2 _ _ _ _ hEval2 hLookup hEvalB2 =>
      apply Asm.EvalB.EvalJnz _ _ _ _ rs2 h2 _ _ _ _ _ hLookup hEvalB2
      rw [evalIs_append hEval1, hEval2]

abbrev refsDisjoint (refs : List Nat) : Prop := refs.Nodup

theorem genPrimop_correct {nRegs} {fs : List Flat.Func} {scratch : Nat} {sls : List (Option Flat.Val)} {h1 : List Flat.Val} {p : Flat.Primop} {h1' : List Flat.Val} {v1 : Flat.Val} :
    Flat.EvalP sls h1 p h1' v1 →
    ∀ {h2 : Asm.Heap nRegs} {rs : Asm.Regs nRegs} {refs : List Nat} {sl : Nat},
      sl < scratch →
      (∀ sl, slotOk fs scratch rs h2 refs sls sl) →
      (∀ a, a ∈ refs → scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs)) →
      h1.length = refs.length →
      refsDisjoint refs →
      (∀ rf, refOk fs scratch h1 rs h2 refs rf) →
      scratch ≤ Asm.getReg rs (hptr nRegs) →
      sls.length ≤ scratch →
      ∃ refs' rs' h2',
        Asm.evalIs rs h2 (genPrimop nRegs fs (genSlotL nRegs sl) p) = (rs', h2', none) ∧
        Asm.getReg rs (hptr nRegs) ≤ Asm.getReg rs' (hptr nRegs) ∧
        (∀ a, a ∈ refs' → scratch ≤ a ∧ a < Asm.getReg rs' (hptr nRegs)) ∧
        h1'.length = (refs' ++ refs).length ∧
        refsDisjoint (refs' ++ refs) ∧
        (∀ rf, refOk fs scratch h1' rs' h2' (refs' ++ refs) rf) ∧
        CompFull fs scratch (Asm.getReg rs' (hptr nRegs)) (refs' ++ refs) h2' v1 (Asm.get rs' h2' (genSlotR nRegs sl)) ∧
        (∀ sl', sl' ≠ sl → slotOk fs scratch rs' h2' (refs' ++ refs) sls sl') := by
  sorry

theorem evalIs_append_jnz {nRegs} {is1 is2 : List (Asm.Instr nRegs)} {rs rs' : Asm.Regs nRegs} {h h' : Asm.Heap nRegs} {l} :
    Asm.evalIs rs h is1 = (rs', h', some l) →
    Asm.evalIs rs h (is1 ++ is2) = (rs', h', some l) := by
  intro hEval1
  induction is1 generalizing rs h with
  | nil =>
      cases hEval1
  | cons i is1 ih =>
      change (match Asm.evalI rs h i with
              | .inl (rs2, h2) => Asm.evalIs rs2 h2 is1
              | .inr l => (rs, h, some l)) = (rs', h', some l) at hEval1
      change (match Asm.evalI rs h i with
              | .inl (rs2, h2) => Asm.evalIs rs2 h2 (is1 ++ is2)
              | .inr l => (rs, h, some l)) = (rs', h', some l)
      revert hEval1
      cases hI : Asm.evalI rs h i
      case inl t =>
        cases t with
        | mk rs2 h2 =>
          intro hEval1
          exact ih hEval1
      case inr j =>
        intro hEval1
        exact hEval1

theorem EvalB_append_is_jnz {nRegs} {bls : List (Asm.Block nRegs)} {rs h is1 is2 j h'' r} {rs' h' l b} :
    Asm.evalIs rs h is1 = (rs', h', some l) →
    bls[l]? = some b →
    Asm.EvalB bls rs' h' b h'' r →
    Asm.EvalB bls rs h (is1 ++ is2, j) h'' r := by
  intro hEval1 hLookup hEvalB2
  apply Asm.EvalB.EvalJnz _ _ _ _ rs' h' l b h'' r
  · exact evalIs_append_jnz hEval1
  · exact hLookup
  · exact hEvalB2

theorem genCaseL_correct {nRegs} {fs : List Flat.Func} {scratch : Nat} {sls : List (Option Flat.Val)} {h : List Flat.Val} {x : Flat.Var} {v : Flat.Val} {sl1 : Nat} :
    Flat.get sls x = some (.VInl v) →
    ∀ {h2 : Asm.Heap nRegs} {rs : Asm.Regs nRegs} {refs : List Nat} {l out1Len},
      sl1 < scratch →
      (∀ sl, slotOk fs scratch rs h2 refs sls sl) →
      (∀ a, a ∈ refs → scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs)) →
      refsDisjoint refs →
      scratch ≤ Asm.getReg rs (hptr nRegs) →
      (∀ rf, refOk fs scratch h rs h2 refs rf) →
      ∃ rs' h2',
        Asm.evalIs rs h2 [
          .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x),
          .Jnz (.RMemReg (tmp nRegs) 0) (out1Len + l),
          .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
        ] = (rs', h2', none) ∧
        Asm.getReg rs (hptr nRegs) ≤ Asm.getReg rs' (hptr nRegs) ∧
        (∀ sl', slotOk fs scratch rs' h2' refs (Flat.updateAt sls sl1 (some v)) sl') ∧
        (∀ a, a ∈ refs → scratch ≤ a ∧ a < Asm.getReg rs' (hptr nRegs)) ∧
        (∀ rf, refOk fs scratch h rs' h2' refs rf) := by
  sorry

theorem genCaseR_jmp_correct {nRegs} {fs : List Flat.Func} {scratch : Nat} {sls : List (Option Flat.Val)} {h : List Flat.Val} {x : Flat.Var} {v : Flat.Val} :
    Flat.get sls x = some (.VInr v) →
    ∀ {h2 : Asm.Heap nRegs} {rs : Asm.Regs nRegs} {refs : List Nat} {l out1Len},
      (∀ sl, slotOk fs scratch rs h2 refs sls sl) →
      (∀ a, a ∈ refs → scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs)) →
      refsDisjoint refs →
      scratch ≤ Asm.getReg rs (hptr nRegs) →
      (∀ rf, refOk fs scratch h rs h2 refs rf) →
      ∃ rs' h2',
        Asm.evalIs rs h2 [
          .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x),
          .Jnz (.RMemReg (tmp nRegs) 0) (out1Len + l)
        ] = (rs', h2', some (out1Len + l)) ∧
        Asm.getReg rs (hptr nRegs) ≤ Asm.getReg rs' (hptr nRegs) ∧
        (∀ sl, slotOk fs scratch rs' h2' refs sls sl) ∧
        (∀ a, a ∈ refs → scratch ≤ a ∧ a < Asm.getReg rs' (hptr nRegs)) ∧
        (∀ rf, refOk fs scratch h rs' h2' refs rf) := by
  sorry

theorem genCaseR_target_correct {nRegs} {fs : List Flat.Func} {scratch : Nat} {sls : List (Option Flat.Val)} {h : List Flat.Val} {x : Flat.Var} {v : Flat.Val} {sl2 : Nat} :
    Flat.get sls x = some (.VInr v) →
    ∀ {h2 : Asm.Heap nRegs} {rs : Asm.Regs nRegs} {refs : List Nat},
      sl2 < scratch →
      (∀ sl, slotOk fs scratch rs h2 refs sls sl) →
      (∀ rf, refOk fs scratch h rs h2 refs rf) →
      ∃ rs' h2',
        Asm.evalIs rs h2 [
          .Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)
        ] = (rs', h2', none) ∧
        Asm.getReg rs (hptr nRegs) ≤ Asm.getReg rs' (hptr nRegs) ∧
        (∀ sl', slotOk fs scratch rs' h2' refs (Flat.updateAt sls sl2 (some v)) sl') ∧
        (∀ a, a ∈ refs → scratch ≤ a ∧ a < Asm.getReg rs' (hptr nRegs)) ∧
        (∀ rf, refOk fs scratch h rs' h2' refs rf) := by
  sorry

theorem genExp_correct {nRegs fs} {scratch : Nat} :
    ∀ {h1 sls e r1},
      Flat.Eval fs h1 sls e r1 →
    ∀ {h2 rs refs l bls},
      (∀ sl, slotOk fs scratch rs h2 refs sls sl) →
      (∀ a ∈ refs, scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs)) →
      h1.length = refs.length →
      refsDisjoint refs →
      (∀ rf, refOk fs scratch h1 rs h2 refs rf) →
      scratch ≤ Asm.getReg rs (hptr nRegs) →
      sls.length ≤ scratch →
      1 < scratch →
    (∀ l' bl, lookup? (genExp nRegs fs l e).2 l' = some bl → lookup? bls (l' + l) = some bl) →
      ∃ h2' r2, Asm.EvalB bls rs h2 (genExp nRegs fs l e).1 h2' r2 ∧ CompR h2' r1 r2 := by
  intro h1 sls e r1 hEval h2 rs refs l bls hSlotOk hRefsBound hLen hDisj hRefOk hScratchLe hSlsLe hScratchGt hBlsLoc
  induction hEval generalizing h2 rs refs l bls with
  | EvalHalt h sls x v hGet =>
      refine ⟨h2, .Ans (Asm.get rs h2 (genVar nRegs fs x)), ?_, ?_⟩
      · apply Asm.EvalB.EvalHalt
        rfl
      · apply CompR.CompAns
        apply comp_of_compFull
        exact cr_input hScratchLe hGet hSlotOk
  | EvalCall h sls f fn fc x xv r hGetProc hGetArg hLookupFc hEvalBody ih =>
      sorry
  | EvalAssign sls hFlat1 p hFlat2 v sl e r hEvalP hSlLt hEvalE ihE =>
      have hPrimop := genPrimop_correct hEvalP (Nat.lt_of_lt_of_le hSlLt hSlsLe) hSlotOk hRefsBound hLen hDisj hRefOk hScratchLe hSlsLe
      rcases hPrimop with ⟨refs', rs', hAsm2', hEvalIsPrimop, hScratchLe', hRefsBound', hLen', hDisj', hRefOk', hCompFull, hSlotOk'⟩
      
      have hSlotOkNew : ∀ sl', slotOk fs scratch rs' hAsm2' (refs' ++ refs) (Flat.updateAt sls sl (some v)) sl' := by
        sorry
      have hSlsLeNew : (Flat.updateAt sls sl (some v)).length ≤ scratch := by
        rw [Flat.updateAt_length]
        exact hSlsLe
      have hRefsBoundNew : ∀ a, a ∈ refs' ++ refs → scratch ≤ a ∧ a < Asm.getReg rs' (hptr nRegs) := by
        sorry
      
      have hIH := ihE hSlotOkNew hRefsBoundNew hLen' hDisj' hRefOk' (Nat.le_trans hScratchLe hScratchLe') hSlsLeNew hBlsLoc
      rcases hIH with ⟨hAsm3', r2, hEvalBOut, hCompROut⟩
      refine ⟨hAsm3', r2, ?_, hCompROut⟩
      dsimp [genExp]
      apply EvalB_append_is hEvalIsPrimop
      exact hEvalBOut
  | EvalCaseL sls x v h sl1 e1 r sl2 e2 hGetInl hSl1Lt hEvalE1 ihE1 =>
      let out1Len := (genExp nRegs fs l e1).2.length
      have hCase := genCaseL_correct hGetInl (h := h) (h2 := h2) (rs := rs) (l := l) (out1Len := out1Len)
        (Nat.lt_of_lt_of_le hSl1Lt hSlsLe) hSlotOk hRefsBound hDisj hScratchLe hRefOk
      rcases hCase with ⟨rs', h2', hEvalIs, hScratchGt', hSlotOk', hRefsBound', hRefOk'⟩
      
      have hLen' : h.length = refs.length := hLen
      have hSlsLeNew : (Flat.updateAt sls sl1 (some v)).length ≤ scratch := by
        rw [Flat.updateAt_length]; exact hSlsLe
      have hRefsBoundNew : ∀ a, a ∈ refs → scratch ≤ a ∧ a < Asm.getReg rs' (hptr nRegs) := hRefsBound'
      
      have hBlsLoc1 : ∀ l' bl, lookup? (genExp nRegs fs l e1).2 l' = some bl → lookup? bls (l' + l) = some bl := sorry
      have hIH := ihE1 hSlotOk' hRefsBoundNew hLen' hDisj hRefOk' (Nat.le_trans hScratchLe hScratchGt') hSlsLeNew hBlsLoc1
      rcases hIH with ⟨hAsm3', r2, hEvalBOut, hCompROut⟩
      refine ⟨hAsm3', r2, ?_, hCompROut⟩
      
      change Asm.EvalB bls rs h2 ([
          .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x),
          .Jnz (.RMemReg (tmp nRegs) 0) (out1Len + l),
          .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
        ] ++ (genExp nRegs fs l e1).1.1, (genExp nRegs fs l e1).1.2) hAsm3' r2
      apply EvalB_append_is hEvalIs
      exact hEvalBOut
  | EvalCaseR sls x v h sl1 e1 r sl2 e2 hGetInr hSl2Lt hEvalE2 ihE2 =>
      let out1Len := (genExp nRegs fs l e1).2.length
      have hCase1 := genCaseR_jmp_correct hGetInr (h := h) (h2 := h2) (rs := rs) (l := l) (out1Len := out1Len)
        hSlotOk hRefsBound hDisj hScratchLe hRefOk
      rcases hCase1 with ⟨rs', h2', hEvalIs1, hScratchGt', hSlotOk', hRefsBound', hRefOk'⟩
      
      have hCase2 := genCaseR_target_correct hGetInr (h := h) (h2 := h2') (rs := rs')
        (Nat.lt_of_lt_of_le hSl2Lt hSlsLe) hSlotOk' hRefOk'
      rcases hCase2 with ⟨rs'', h2'', hEvalIs2, hScratchGt'', hSlotOk'', hRefsBound'', hRefOk''⟩
      
      have hLen' : h.length = refs.length := hLen
      have hSlsLeNew : (Flat.updateAt sls sl2 (some v)).length ≤ scratch := by
        rw [Flat.updateAt_length]; exact hSlsLe
      have hRefsBoundNew : ∀ a, a ∈ refs → scratch ≤ a ∧ a < Asm.getReg rs'' (hptr nRegs) := hRefsBound''
      
      -- For CaseR, lookup for target jump evaluates out2 blocks!
      -- We must provide a proof of `lookup?` for `bls` that matches `out1Len + l`.
      let out2 := genExp nRegs fs (out1Len + l + 1) e2
      have hLookupOut2 : bls[out1Len + l]? = some (([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)] ++ out2.1.1, out2.1.2) : Asm.Block nRegs) := sorry
      
      have hBlsLoc2 : ∀ l' bl, lookup? out2.2 l' = some bl → lookup? bls (l' + (out1Len + l + 1)) = some bl := sorry
      
      have hIH := ihE2 hSlotOk'' hRefsBoundNew hLen' hDisj hRefOk'' (Nat.le_trans (Nat.le_trans hScratchLe hScratchGt') hScratchGt'') hSlsLeNew hBlsLoc2
      rcases hIH with ⟨hAsm3', r2, hEvalBOut, hCompROut⟩
      refine ⟨hAsm3', r2, ?_, hCompROut⟩
      
      change Asm.EvalB bls rs h2 ([
          .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x),
          .Jnz (.RMemReg (tmp nRegs) 0) (out1Len + l)
        ] ++ ([.Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)] ++ (genExp nRegs fs l e1).1.1), (genExp nRegs fs l e1).1.2) hAsm3' r2
      apply EvalB_append_is_jnz hEvalIs1 hLookupOut2
      apply EvalB_append_is hEvalIs2
      exact hEvalBOut
  | EvalUncaught h sls x v hGet =>
      refine ⟨h2, .Ex (Asm.get rs h2 (genVar nRegs fs x)), ?_, ?_⟩
      · apply Asm.EvalB.EvalFail
        rfl
      · apply CompR.CompEx
        apply comp_of_compFull
        exact cr_input hScratchLe hGet hSlotOk

theorem hFillerNone (n : Nat) (sl : Nat) (v : Option Flat.Val) : lookup? (Flat.filler n) sl = some v → v = none := by
  revert sl
  induction n with
  | zero => 
    intro sl h
    unfold Flat.filler at h
    unfold lookup? at h
    cases h
  | succ n ih =>
    intro sl h
    cases sl with
    | zero =>
      unfold Flat.filler at h
      unfold lookup? at h
      injection h with h'
      exact h'.symm
    | succ sl =>
      unfold Flat.filler at h
      unfold lookup? at h
      exact ih sl h

theorem lookup_append_right {α} (A B : List α) (i : Nat) :
  lookup? (A ++ B) (A.length + i) = lookup? B i := by
  induction A with
  | nil =>
    unfold lookup?
    rw [List.nil_append, List.length_nil, Nat.zero_add]
  | cons a A ih =>
    unfold lookup?
    change ((a :: A) ++ B)[Nat.succ A.length + i]? = B[i]?
    rw [List.cons_append, Nat.succ_add]
    change (A ++ B)[A.length + i]? = B[i]?
    unfold lookup? at ih
    exact ih



theorem hFillerLen (n : Nat) : (Flat.filler n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Flat.filler
    rw [List.length_cons, ih]

theorem max_fold_le : ∀ (L : List Flat.Func) (a : Nat), a ≤ L.foldl (fun n f => Nat.max n f.nslots) a := by
  intro L
  induction L with
  | nil =>
    intro a
    exact Nat.le_refl a
  | cons f fs ih =>
    intro a
    have h1 := ih (Nat.max a f.nslots)
    have h2 := Nat.le_max_left a f.nslots
    exact Nat.le_trans h2 h1

theorem genProg_correct {nRegs : Nat} :
    ∀ (pr : Flat.Prog) (r1 : Flat.Result),
      Flat.evalPr pr r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.EvalPr (genProg nRegs pr) h2 r2 ∧ CompR h2 r1 r2 := by
  intro pr r1 hEval
  let l := (pr.funcs.foldl (fun bls f =>
    let out := genExp nRegs pr.funcs (Nat.succ bls.length) f.body
    bls ++ [([.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs)),
              .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))] ++ out.1.1, out.1.2)] ++ out.2) []).length
  let nSlots := pr.funcs.foldl (fun n f => Nat.max n f.nslots) (Nat.succ (Nat.succ pr.nslots))
  let rs1 := Asm.setReg (Asm.zeroRegs nRegs) (hptr nRegs) nSlots
  let h0 : Asm.Heap nRegs := #[]
  
  have hGenExp : ∃ h2' r2, Asm.EvalB (genProg nRegs pr).1 rs1 h0 (genExp nRegs pr.funcs l pr.body).1 h2' r2 ∧ CompR h2' r1 r2 := by
    apply @genExp_correct nRegs pr.funcs nSlots [] (Flat.filler pr.nslots) pr.body r1 hEval h0 rs1 [] l (genProg nRegs pr).1
    · intro sl
      unfold slotOk
      generalize hLookup : lookup? (Flat.filler pr.nslots) sl = o
      cases o with
      | none => exact trivial
      | some val =>
          cases val with
          | none => exact trivial
          | some v1 =>
              have := hFillerNone pr.nslots sl (some v1) hLookup
              contradiction
    · intro a hIn
      contradiction
    · rfl
    · exact List.Pairwise.nil
    · intro rf
      unfold refOk
      rfl
    · dsimp [rs1, Asm.setReg, hptr, Asm.getReg, Asm.zeroRegs]
      simp
      split
      · exact Nat.le_refl nSlots
      · omega
    · have hFold := max_fold_le pr.funcs (Nat.succ (Nat.succ pr.nslots))
      have hLe1 : pr.nslots ≤ Nat.succ (Nat.succ pr.nslots) := Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
      have hLe2 := Nat.le_trans hLe1 hFold
      rw [hFillerLen]
      exact hLe2
    · have hFold := max_fold_le pr.funcs (Nat.succ (Nat.succ pr.nslots))
      omega
    · intro l' bl hBl
      dsimp [genProg]
      change lookup? (genExp nRegs pr.funcs l pr.body).2 l' = some bl at hBl
      
      let bls_eval := pr.funcs.foldl (fun bls f => bls ++ [([.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs)), .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))] ++ (genExp nRegs pr.funcs (Nat.succ bls.length) f.body).1.1, (genExp nRegs pr.funcs (Nat.succ bls.length) f.body).1.2)] ++ (genExp nRegs pr.funcs (Nat.succ bls.length) f.body).2) []
      have hLenEq : l = bls_eval.length := rfl
      have hRw : l' + l = bls_eval.length + l' := by
        rw [hLenEq, Nat.add_comm]
      rw [hRw]
      
      change (bls_eval ++ (genExp nRegs pr.funcs bls_eval.length pr.body).2)[bls_eval.length + l']? = some bl
      have hApp := lookup_append_right bls_eval (genExp nRegs pr.funcs bls_eval.length pr.body).2 l'
      dsimp [lookup?] at hApp
      rw [hApp]
      dsimp [lookup?] at hBl
      exact hBl
    
  rcases hGenExp with ⟨h2', r2, hEvalB, hCompR⟩
  refine ⟨h2', r2, ?_, hCompR⟩
  
  unfold Asm.EvalPr
  dsimp [genProg]
  -- We need to prove `Asm.EvalB (genProg nRegs pr).1 (Asm.zeroRegs nRegs) #[] ([Assgn hptr nSlots] ++ out.1.1, out.1.2) h2' r2`
  -- We have `Asm.EvalB (genProg nRegs pr).1 rs1 #[] (out.1.1, out.1.2) h2' r2`
  have hEvalIs : Asm.evalIs (Asm.zeroRegs nRegs) #[] [.Assgn (.LReg (hptr nRegs)) (.RImm nSlots)] = (rs1, h0, none) := rfl
  change Asm.EvalB (genProg nRegs pr).1 (Asm.zeroRegs nRegs) #[] ([.Assgn (.LReg (hptr nRegs)) (.RImm nSlots)] ++ (genExp nRegs pr.funcs l pr.body).1.1, (genExp nRegs pr.funcs l pr.body).1.2) h2' r2
  exact EvalB_append_is hEvalIs hEvalB
