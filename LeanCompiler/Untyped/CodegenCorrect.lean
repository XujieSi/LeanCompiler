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

theorem getRVal_genSlotR {nRegs sl} {rs : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} : 
    Asm.get rs h2 (genSlotR nRegs sl) = match genSlotAux nRegs sl with
      | some f => Asm.getReg rs ⟨3 + f, by omega⟩
      | none   => Asm.heapGet h2 (sl - nRegs) := by
  unfold genSlotR
  unfold genSlot'
  split <;> rename_i heq
  · unfold regOfSlot
    dsimp [Asm.get]
    rw [heq]
  · dsimp [Asm.get]
    rw [heq]

theorem evalI_assgn {nRegs lv rv} {rs : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} :
    Asm.evalI rs h2 (Asm.Instr.Assgn lv rv) = .inl (Asm.set rs h2 lv (Asm.get rs h2 rv)) := by
  rfl

theorem evalI_inc {nRegs r n} {rs : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} :
    Asm.evalI rs h2 (Asm.Instr.Inc r n) = .inl (Asm.setReg rs r (Asm.getReg rs r + n), h2) := by
  rfl

theorem evalIs_cons_inl {nRegs i is} {rs rs' : Asm.Regs nRegs} {h2 h2' : Asm.Heap nRegs} :
    Asm.evalI rs h2 i = .inl (rs', h2') →
    Asm.evalIs rs h2 (i :: is) = Asm.evalIs rs' h2' is := by
  intro hEval
  show (match Asm.evalI rs h2 i with
        | .inl (rs2, h22) => Asm.evalIs rs2 h22 is
        | .inr l => (rs, h2, some l)) = Asm.evalIs rs' h2' is
  rw [hEval]

theorem evalIs_nil {nRegs} {rs : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} :
    Asm.evalIs rs h2 [] = (rs, h2, none) := by
  rfl

theorem refsDisjoint_cons {a : Nat} {refs : List Nat} :
    (∀ b ∈ refs, b < a) →
    refsDisjoint refs →
    refsDisjoint (a :: refs) := by
  intro hBound hDisj
  unfold refsDisjoint at *
  apply List.Pairwise.cons
  · intro b hb hEq
    subst hEq
    exact Nat.lt_irrefl a (hBound a hb)
  · exact hDisj

theorem list_getD_set_eq {α} (l : List α) (i : Nat) (v d : α) :
    i < l.length → (l.set i v).getD i d = v := by
  intro h
  induction l generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases i
    · simp [List.set, List.getD]
    · simp [List.set, List.getD]
      apply ih
      simp [List.length] at h
      omega

theorem list_getD_set_neq {α} (l : List α) (i j : Nat) (v d : α) :
    i < l.length → i ≠ j → (l.set i v).getD j d = l.getD j d := by
  intro h1 h2
  induction l generalizing i j with
  | nil => contradiction
  | cons x xs ih =>
    cases i
    · cases j
      · contradiction
      · simp [List.set, List.getD]
    · cases j
      · simp [List.set, List.getD]
      · simp [List.set, List.getD]
        apply ih
        · simp [List.length] at h1; omega
        · omega

theorem array_getD_eq_list_getD_getD {α} (a : Array α) (i : Nat) (d : α) :
    a.getD i d = a.toList.getD i d := by
  cases a with | mk l =>
    unfold Array.getD List.getD
    induction l generalizing i with
    | nil =>
      simp
    | cons x xs ih =>
      cases i
      · simp
      · simp
        apply ih

theorem getReg_setReg_eq {nRegs} (rs : Asm.Regs nRegs) (r : Asm.Reg nRegs) (v : Nat) (hSize : 3 + nRegs ≤ rs.size) :
    Asm.getReg (Asm.setReg rs r v) r = v := by
  dsimp [Asm.getReg, Asm.setReg, Array.set!]
  rw [array_getD_eq_list_getD_getD]
  have h1 : (Array.setIfInBounds rs r.1 v).toList = rs.toList.set r.1 v := Array.toList_setIfInBounds
  rw [h1]
  apply list_getD_set_eq
  have ht : rs.toList.length = rs.size := rfl
  rw [ht]
  omega

theorem getReg_setReg_neq {nRegs} (rs : Asm.Regs nRegs) (r1 r2 : Asm.Reg nRegs) (v : Nat) (hNe : r1.1 ≠ r2.1) (hSize : 3 + nRegs ≤ rs.size) :
    Asm.getReg (Asm.setReg rs r1 v) r2 = Asm.getReg rs r2 := by
  dsimp [Asm.getReg, Asm.setReg, Array.set!]
  rw [array_getD_eq_list_getD_getD]
  rw [array_getD_eq_list_getD_getD]
  have h1 : (Array.setIfInBounds rs r1.1 v).toList = rs.toList.set r1.1 v := Array.toList_setIfInBounds
  rw [h1]
  apply list_getD_set_neq
  · have ht : rs.toList.length = rs.size := rfl
    rw [ht]
    omega
  · exact hNe

theorem size_setReg {nRegs} (rs : Asm.Regs nRegs) (r : Asm.Reg nRegs) (v : Nat) :
    (Asm.setReg rs r v).size = rs.size := Array.size_setIfInBounds

theorem size_set_rs {nRegs} (rs : Asm.Regs nRegs) (h : Asm.Heap nRegs) (l : Asm.Lval nRegs) (v : Nat) :
    (Asm.set rs h l v).1.size = rs.size := by
  unfold Asm.set
  split
  · exact size_setReg rs _ v
  · rfl
  · rfl

theorem getReg_set_hptr {nRegs sl v h2} {rs : Asm.Regs nRegs} (hSize : 3 + nRegs ≤ rs.size) :
    Asm.getReg (Asm.set rs h2 (genSlotL nRegs sl) v).1 (hptr nRegs) = Asm.getReg rs (hptr nRegs) := by
  unfold Asm.set
  generalize hLval : genSlotL nRegs sl = L
  cases L with
  | LReg f =>
    change Asm.getReg (Asm.setReg rs f v) (hptr nRegs) = Asm.getReg rs (hptr nRegs)
    apply getReg_setReg_neq
    · unfold genSlotL at hLval
      split at hLval
      · next f' h =>
        injection hLval with hf
        subst hf
        dsimp [regOfSlot, hptr]
        omega
      · contradiction
    · exact hSize
  | LMemReg _ _ => rfl
  | LMemImm _ => rfl

theorem get_heapSet_ge {nRegs fs x v a} {rs : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} :
    (∀ sl, x = Var.Slot sl → sl - nRegs < a) →
    Asm.get rs (Asm.heapSet h2 a v) (genVar nRegs fs x) = Asm.get rs h2 (genVar nRegs fs x) := by
  intro hSl
  unfold genVar
  split
  · rfl
  · rename_i sl
    unfold genSlotR genSlot'
    split
    · rfl
    · dsimp only [Asm.get]
      have hLt : sl - nRegs < a := hSl sl rfl
      have hNe : a ≠ sl - nRegs := by omega
      rw [heapGet_heapSet_neq _ hNe]

theorem lookup?_some_lt {α} {l : List α} {i v} : Flat.lookup? l i = some v → i < l.length := by
  induction l generalizing i with
  | nil => intro h; contradiction
  | cons a as ih =>
    intro h
    cases i
    · simp [List.length]
    · simp [Flat.lookup?] at h
      have h2 := ih h
      simp [List.length]
      omega

theorem evalIs_pair {nRegs sl fs x1 x2} {rs : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} (hSize : 3 + nRegs ≤ rs.size) :
    (∀ sl2, x1 = Var.Slot sl2 → sl2 - nRegs < Asm.getReg rs (hptr nRegs)) →
    (∀ sl2, x2 = Var.Slot sl2 → sl2 - nRegs < Asm.getReg rs (hptr nRegs)) →
    Asm.evalIs rs h2 [
      Asm.Instr.Assgn (Asm.Lval.LMemReg (hptr nRegs) 0) (genVar nRegs fs x1),
      Asm.Instr.Assgn (Asm.Lval.LMemReg (hptr nRegs) 1) (genVar nRegs fs x2),
      Asm.Instr.Assgn (genSlotL nRegs sl) (Asm.Rval.RReg (hptr nRegs)),
      Asm.Instr.Inc (hptr nRegs) 2
    ] =
    let hp := Asm.getReg rs (hptr nRegs)
    let v1_asm := Asm.get rs h2 (genVar nRegs fs x1)
    let v2_asm := Asm.get rs h2 (genVar nRegs fs x2)
    let h2_1 := Asm.heapSet h2 (hp + 0) v1_asm
    let h2_2 := Asm.heapSet h2_1 (hp + 1) v2_asm
    let s_1 : Asm.Regs nRegs × Asm.Heap nRegs := Asm.set rs h2_2 (genSlotL nRegs sl) hp
    let rs_1 : Asm.Regs nRegs := s_1.fst
    let h2_3 : Asm.Heap nRegs := s_1.snd
    let rs_2 := Asm.setReg rs_1 (hptr nRegs) (hp + 2)
    (rs_2, h2_3, none) := by
  intro hLt1 hLt2
  rw [evalIs_cons_inl evalI_assgn]
  rw [evalIs_cons_inl evalI_assgn]
  -- Now simplify Asm.get over the heapSet using our lemma
  have h1 : Asm.get rs (Asm.heapSet h2 (Asm.getReg rs (hptr nRegs) + 0) (Asm.get rs h2 (genVar nRegs fs x1))) (genVar nRegs fs x2) = Asm.get rs h2 (genVar nRegs fs x2) := by
    apply get_heapSet_ge
    intro sl2 hEq
    have h := hLt2 sl2 hEq
    omega
  rw [h1]
  rw [evalIs_cons_inl evalI_assgn]
  rw [evalIs_cons_inl evalI_inc]
  rw [evalIs_nil]
  -- Cleanly evaluate Asm.set on the known constructors LMemReg and Asm.get on RReg
  dsimp only [Asm.set, Asm.get]
  have h_hp : Asm.getReg (Asm.set rs (Asm.heapSet (Asm.heapSet h2 (Asm.getReg rs (hptr nRegs) + 0) (Asm.get rs h2 (genVar nRegs fs x1))) (Asm.getReg rs (hptr nRegs) + 1) (Asm.get rs h2 (genVar nRegs fs x2))) (genSlotL nRegs sl) (Asm.getReg rs (hptr nRegs))).1 (hptr nRegs) = Asm.getReg rs (hptr nRegs) := getReg_set_hptr (rs := rs) hSize
  dsimp only [Asm.set, Asm.get] at h_hp
  rw [h_hp]

theorem evalIs_inl {nRegs sl fs x1} {rs : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} (hSize : 3 + nRegs ≤ rs.size) :
    (∀ sl2, x1 = Var.Slot sl2 → sl2 - nRegs < Asm.getReg rs (hptr nRegs)) →
    Asm.evalIs rs h2 [
      Asm.Instr.Assgn (Asm.Lval.LMemReg (hptr nRegs) 0) (Asm.Rval.RImm 0),
      Asm.Instr.Assgn (Asm.Lval.LMemReg (hptr nRegs) 1) (genVar nRegs fs x1),
      Asm.Instr.Assgn (genSlotL nRegs sl) (Asm.Rval.RReg (hptr nRegs)),
      Asm.Instr.Inc (hptr nRegs) 2
    ] =
    let hp := Asm.getReg rs (hptr nRegs)
    let v1_asm := Asm.get rs h2 (genVar nRegs fs x1)
    let h2_1 := Asm.heapSet h2 (hp + 0) 0
    let h2_2 := Asm.heapSet h2_1 (hp + 1) v1_asm
    let s_1 : Asm.Regs nRegs × Asm.Heap nRegs := Asm.set rs h2_2 (genSlotL nRegs sl) hp
    let rs_1 : Asm.Regs nRegs := s_1.fst
    let h2_3 : Asm.Heap nRegs := s_1.snd
    let rs_2 := Asm.setReg rs_1 (hptr nRegs) (hp + 2)
    (rs_2, h2_3, none) := by
  intro hLt1
  have hEq : ∀ sl2, x1 = Var.Slot sl2 → sl2 - nRegs < Asm.getReg rs (hptr nRegs) + 0 := by
    intro sl2 hx1
    have hLt := hLt1 sl2 hx1
    omega
  rw [evalIs_cons_inl evalI_assgn]
  dsimp only [Asm.set]
  rw [evalIs_cons_inl evalI_assgn]
  dsimp only [Asm.set]
  simp only [get_heapSet_ge hEq]
  rw [evalIs_cons_inl evalI_assgn]
  rw [evalIs_cons_inl evalI_inc]
  rw [evalIs_nil]
  dsimp only [Asm.set, Asm.get]
  have h_hp := @getReg_set_hptr nRegs sl (Asm.getReg rs (hptr nRegs)) (Asm.heapSet (Asm.heapSet h2 (Asm.getReg rs (hptr nRegs) + 0) 0) (Asm.getReg rs (hptr nRegs) + 1) (Asm.get rs h2 (genVar nRegs fs x1))) rs hSize
  dsimp only [Asm.set, Asm.get, genVar] at h_hp ⊢
  rw [h_hp]

theorem evalIs_inr {nRegs sl fs x1} {rs : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} (hSize : 3 + nRegs ≤ rs.size) :
    (∀ sl2, x1 = Var.Slot sl2 → sl2 - nRegs < Asm.getReg rs (hptr nRegs)) →
    Asm.evalIs rs h2 [
      Asm.Instr.Assgn (Asm.Lval.LMemReg (hptr nRegs) 0) (Asm.Rval.RImm 1),
      Asm.Instr.Assgn (Asm.Lval.LMemReg (hptr nRegs) 1) (genVar nRegs fs x1),
      Asm.Instr.Assgn (genSlotL nRegs sl) (Asm.Rval.RReg (hptr nRegs)),
      Asm.Instr.Inc (hptr nRegs) 2
    ] =
    let hp := Asm.getReg rs (hptr nRegs)
    let v1_asm := Asm.get rs h2 (genVar nRegs fs x1)
    let h2_1 := Asm.heapSet h2 (hp + 0) 1
    let h2_2 := Asm.heapSet h2_1 (hp + 1) v1_asm
    let s_1 : Asm.Regs nRegs × Asm.Heap nRegs := Asm.set rs h2_2 (genSlotL nRegs sl) hp
    let rs_1 : Asm.Regs nRegs := s_1.fst
    let h2_3 : Asm.Heap nRegs := s_1.snd
    let rs_2 := Asm.setReg rs_1 (hptr nRegs) (hp + 2)
    (rs_2, h2_3, none) := by
  intro hLt1
  have hEq : ∀ sl2, x1 = Var.Slot sl2 → sl2 - nRegs < Asm.getReg rs (hptr nRegs) + 0 := by
    intro sl2 hx1
    have hLt := hLt1 sl2 hx1
    omega
  rw [evalIs_cons_inl evalI_assgn]
  dsimp only [Asm.set]
  rw [evalIs_cons_inl evalI_assgn]
  dsimp only [Asm.set]
  simp only [get_heapSet_ge hEq]
  rw [evalIs_cons_inl evalI_assgn]
  rw [evalIs_cons_inl evalI_inc]
  rw [evalIs_nil]
  dsimp only [Asm.set, Asm.get]
  have h_hp := @getReg_set_hptr nRegs sl (Asm.getReg rs (hptr nRegs)) (Asm.heapSet (Asm.heapSet h2 (Asm.getReg rs (hptr nRegs) + 0) 1) (Asm.getReg rs (hptr nRegs) + 1) (Asm.get rs h2 (genVar nRegs fs x1))) rs hSize
  dsimp only [Asm.set, Asm.get, genVar] at h_hp ⊢
  rw [h_hp]

theorem genPrimop_correct {nRegs} {fs : List Func} {scratch : Nat} {sls : List (Option Val)} {h1 : List Val} {p : Primop} {h1' : List Val} {v1 : Val} :
    EvalP sls h1 p h1' v1 →
    ∀ {h2 : Asm.Heap nRegs} {rs : Asm.Regs nRegs} {refs : List Nat} {sl : Nat},
      3 + nRegs ≤ rs.size →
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
  intro hEval
  induction hEval with
  | EvalUnit =>
    intro h2 rs refs sl hSize hSl hSlotOk hRefsBound hLenEq hDisj hRefOk hScratchLe hSlsLe
    refine ⟨[], rs, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · exact Nat.le_refl _
    · intro a hIn; contradiction
    · dsimp; exact hLenEq
    · dsimp; exact hDisj
    · intro rf
      dsimp
      exact hRefOk rf
    · dsimp
      exact CompFull.CompUnit (Asm.get rs h2 (genSlotR nRegs sl))
    · intro sl' hNe
      dsimp
      exact hSlotOk sl'
  | EvalPair x1 x2 v1 v2 hGet1 hGet2 =>
    intro h2 rs refs sl hSize hSl hSlotOk hRefsBound hLenEq hDisj hRefOk hScratchLe hSlsLe
    have hHp1 : Asm.getReg rs (hptr nRegs) + 0 = Asm.getReg rs (hptr nRegs) := by omega
    let hp := Asm.getReg rs (hptr nRegs)
    let v1_asm := Asm.get rs h2 (genVar nRegs fs x1)
    let v2_asm := Asm.get rs h2 (genVar nRegs fs x2)
    let h2_1 := Asm.heapSet h2 hp v1_asm
    let h2_2 := Asm.heapSet h2_1 (hp + 1) v2_asm
    let s_1 : Asm.Regs nRegs × Asm.Heap nRegs := Asm.set rs h2_2 (genSlotL nRegs sl) hp
    let rs_1 : Asm.Regs nRegs := s_1.fst
    let h2_3 : Asm.Heap nRegs := s_1.snd
    let rs_2 := Asm.setReg rs_1 (hptr nRegs) (hp + 2)
    have hSize_1 : 3 + nRegs ≤ rs_1.size := by
      change 3 + nRegs ≤ s_1.1.size
      rw [show s_1.1.size = rs.size from size_set_rs rs h2_2 _ hp]
      exact hSize
    have hSize_2 : 3 + nRegs ≤ rs_2.size := by
      change 3 + nRegs ≤ (Asm.setReg rs_1 (hptr nRegs) (hp + 2)).size
      rw [show (Asm.setReg rs_1 (hptr nRegs) (hp + 2)).size = rs_1.size from size_setReg rs_1 _ _]
      exact hSize_1
    refine ⟨[], rs_2, h2_3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [genPrimop]
      have h_hp : Asm.getReg s_1.1 (hptr nRegs) = Asm.getReg rs (hptr nRegs) := @getReg_set_hptr nRegs sl hp h2_2 rs hSize
      rw [evalIs_pair hSize]
      · rfl
      · intro sl2 hx1
        subst hx1
        dsimp [Flat.get] at hGet1
        cases h : sls[sl2]?
        · simp [h] at hGet1
        · have hLt : sl2 < sls.length := lookup?_some_lt h
          omega
      · intro sl2 hx2
        subst hx2
        dsimp [Flat.get] at hGet2
        cases h : sls[sl2]?
        · simp [h] at hGet2
        · have hLt : sl2 < sls.length := lookup?_some_lt h
          omega
    · -- 2: getReg rs (hptr nRegs) ≤ getReg rs_2 (hptr nRegs)
      show Asm.getReg rs (hptr nRegs) ≤ Asm.getReg (Asm.setReg rs_1 (hptr nRegs) (hp + 2)) (hptr nRegs)
      rw [getReg_setReg_eq _ _ _ hSize_1]
      omega
    · -- 3: ∀ (a : Nat), a ∈ []
      intro a ha
      contradiction
    · -- 4: h1.length = ([] ++ refs).length
      simp [hLenEq]
    · -- 5: refsDisjoint
      exact hDisj
    · -- 6: refOk
      intro rf
      have hOld := hRefOk rf
      unfold refOk at hOld ⊢
      dsimp [lookup?, List.append] at hOld ⊢
      revert hOld
      cases hGet1 : h1[rf]? with
      | none =>
        intro hOld
        exact hOld
      | some v =>
        intro hOld
        revert hOld
        cases hGetRefs : refs[rf]? with
        | none =>
          intro hOld
          exact hOld
        | some a =>
          intro hOld
          rcases hOld with ⟨hScratchA, hLtHp, hComp⟩
          refine ⟨hScratchA, ?_, ?_⟩
          · show a < Asm.getReg (Asm.setReg rs_1 (hptr nRegs) (hp + 2)) (hptr nRegs)
            rw [getReg_setReg_eq _ _ _ hSize_1]
            dsimp [Asm.getReg, hptr, hp] at *
            omega
          · -- apply CompFull_monotone
            sorry

    · -- 7: CompFull
      sorry
    · -- 8: slotOk
      sorry
  | EvalInl x v hGet =>
    intro h2 rs refs sl hSize hSl hSlotOk hRefsBound hLenEq hDisj hRefOk hScratchLe hSlsLe
    have hHp1 : Asm.getReg rs (hptr nRegs) + 0 = Asm.getReg rs (hptr nRegs) := by omega
    let hp := Asm.getReg rs (hptr nRegs)
    let v1_asm := Asm.get rs h2 (genVar nRegs fs x)
    let h2_1 := Asm.heapSet h2 hp 0
    let h2_2 := Asm.heapSet h2_1 (hp + 1) v1_asm
    let s_1 : Asm.Regs nRegs × Asm.Heap nRegs := Asm.set rs h2_2 (genSlotL nRegs sl) hp
    let rs_1 : Asm.Regs nRegs := s_1.fst
    let h2_3 : Asm.Heap nRegs := s_1.snd
    let rs_2 := Asm.setReg rs_1 (hptr nRegs) (hp + 2)
    have hSize_1 : 3 + nRegs ≤ rs_1.size := by
      change 3 + nRegs ≤ s_1.1.size
      rw [show s_1.1.size = rs.size from size_set_rs rs h2_2 _ hp]
      exact hSize
    have hSize_2 : 3 + nRegs ≤ rs_2.size := by
      change 3 + nRegs ≤ (Asm.setReg rs_1 (hptr nRegs) (hp + 2)).size
      rw [show (Asm.setReg rs_1 (hptr nRegs) (hp + 2)).size = rs_1.size from size_setReg rs_1 _ _]
      exact hSize_1
    refine ⟨[], rs_2, h2_3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [genPrimop]
      have h_hp : Asm.getReg s_1.1 (hptr nRegs) = Asm.getReg rs (hptr nRegs) := @getReg_set_hptr nRegs sl hp h2_2 rs hSize
      rw [evalIs_inl hSize]
      · rfl
      · intro sl2 hx1
        subst hx1
        dsimp [Flat.get] at hGet
        cases h : sls[sl2]?
        · simp [h] at hGet
        · have hLt : sl2 < sls.length := lookup?_some_lt h
          omega
    · show Asm.getReg rs (hptr nRegs) ≤ Asm.getReg (Asm.setReg rs_1 (hptr nRegs) (hp + 2)) (hptr nRegs)
      rw [getReg_setReg_eq _ _ _ hSize_1]
      omega
    · intro a ha
      contradiction
    · simp [hLenEq]
    · exact hDisj
    · intro rf
      have hOld := hRefOk rf
      unfold refOk at hOld ⊢
      dsimp [lookup?, List.append] at hOld ⊢
      revert hOld
      cases hGet1 : h1[rf]? with
      | none =>
        intro hOld
        exact hOld
      | some v_rf =>
        intro hOld
        revert hOld
        cases hGetRefs : refs[rf]? with
        | none =>
          intro hOld
          exact hOld
        | some a =>
          intro hOld
          rcases hOld with ⟨hScratchA, hLtHp, hComp⟩
          refine ⟨hScratchA, ?_, ?_⟩
          · show a < Asm.getReg (Asm.setReg rs_1 (hptr nRegs) (hp + 2)) (hptr nRegs)
            rw [getReg_setReg_eq _ _ _ hSize_1]
            dsimp [Asm.getReg, hptr, hp] at *
            omega
          · sorry
    · sorry
    · sorry

  | EvalInr x v hGet =>
    intro h2 rs refs sl hSize hSl hSlotOk hRefsBound hLenEq hDisj hRefOk hScratchLe hSlsLe
    have hHp1 : Asm.getReg rs (hptr nRegs) + 0 = Asm.getReg rs (hptr nRegs) := by omega
    let hp := Asm.getReg rs (hptr nRegs)
    let v1_asm := Asm.get rs h2 (genVar nRegs fs x)
    let h2_1 := Asm.heapSet h2 hp 1
    let h2_2 := Asm.heapSet h2_1 (hp + 1) v1_asm
    let s_1 : Asm.Regs nRegs × Asm.Heap nRegs := Asm.set rs h2_2 (genSlotL nRegs sl) hp
    let rs_1 : Asm.Regs nRegs := s_1.fst
    let h2_3 : Asm.Heap nRegs := s_1.snd
    let rs_2 := Asm.setReg rs_1 (hptr nRegs) (hp + 2)
    have hSize_1 : 3 + nRegs ≤ rs_1.size := by
      change 3 + nRegs ≤ s_1.1.size
      rw [show s_1.1.size = rs.size from size_set_rs rs h2_2 _ hp]
      exact hSize
    have hSize_2 : 3 + nRegs ≤ rs_2.size := by
      change 3 + nRegs ≤ (Asm.setReg rs_1 (hptr nRegs) (hp + 2)).size
      rw [show (Asm.setReg rs_1 (hptr nRegs) (hp + 2)).size = rs_1.size from size_setReg rs_1 _ _]
      exact hSize_1
    refine ⟨[], rs_2, h2_3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [genPrimop]
      have h_hp : Asm.getReg s_1.1 (hptr nRegs) = Asm.getReg rs (hptr nRegs) := @getReg_set_hptr nRegs sl hp h2_2 rs hSize
      rw [evalIs_inr hSize]
      · rfl
      · intro sl2 hx1
        subst hx1
        dsimp [Flat.get] at hGet
        cases h : sls[sl2]?
        · simp [h] at hGet
        · have hLt : sl2 < sls.length := lookup?_some_lt h
          omega
    · show Asm.getReg rs (hptr nRegs) ≤ Asm.getReg (Asm.setReg rs_1 (hptr nRegs) (hp + 2)) (hptr nRegs)
      rw [getReg_setReg_eq _ _ _ hSize_1]
      omega
    · intro a ha
      contradiction
    · simp [hLenEq]
    · exact hDisj
    · intro rf
      have hOld := hRefOk rf
      unfold refOk at hOld ⊢
      dsimp [lookup?, List.append] at hOld ⊢
      revert hOld
      cases hGet1 : h1[rf]? with
      | none =>
        intro hOld
        exact hOld
      | some v_rf =>
        intro hOld
        revert hOld
        cases hGetRefs : refs[rf]? with
        | none =>
          intro hOld
          exact hOld
        | some a =>
          intro hOld
          rcases hOld with ⟨hScratchA, hLtHp, hComp⟩
          refine ⟨hScratchA, ?_, ?_⟩
          · show a < Asm.getReg (Asm.setReg rs_1 (hptr nRegs) (hp + 2)) (hptr nRegs)
            rw [getReg_setReg_eq _ _ _ hSize_1]
            dsimp [Asm.getReg, hptr, hp] at *
            omega
          · sorry
    · sorry
    · sorry

  | _ => sorry

theorem evalI_size_eq {nRegs} {rs : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} {i r} :
    Asm.evalI rs h2 i = r →
    (match r with | .inl (rs2, _) => rs2.size | .inr _ => rs.size) = rs.size := by
  intro h
  cases i
  case Assgn lv rv =>
    dsimp only [Asm.evalI] at h
    subst h
    exact size_set_rs rs h2 lv (Asm.get rs h2 rv)
  case Jnz r1 l =>
    dsimp only [Asm.evalI] at h
    split at h <;> (subst h; rfl)
  case Eq r1 rv1 rv2 =>
    dsimp only [Asm.evalI] at h
    subst h
    exact size_setReg rs r1 (if Asm.get rs h2 rv1 = Asm.get rs h2 rv2 then 1 else 0)
  case Inc r1 n =>
    dsimp only [Asm.evalI] at h
    subst h
    exact size_setReg rs r1 (Asm.getReg rs r1 + n)

theorem evalIs_size_eq {nRegs} {rs rs' : Asm.Regs nRegs} {h2 h2' : Asm.Heap nRegs} {is r} :
    Asm.evalIs rs h2 is = (rs', h2', r) →
    rs'.size = rs.size := by
  intro hEval
  induction is generalizing rs h2 with
  | nil =>
      cases hEval
      rfl
  | cons i is ih =>
      unfold Asm.evalIs at hEval
      have hI := evalI_size_eq (r := Asm.evalI rs h2 i) rfl
      revert hEval hI
      cases hI_eval : Asm.evalI rs h2 i
      case inl t =>
        cases t with | mk rs2 h22 =>
        intro hEval hI
        have hSize2 := ih hEval
        exact hSize2.trans hI
      case inr l =>
        intro hEval hI
        cases hEval
        exact hI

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
      3 + nRegs ≤ rs.size →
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
      3 + nRegs ≤ rs.size →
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
      3 + nRegs ≤ rs.size →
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

theorem getReg_set_hptr_self {nRegs} {rs : Asm.Regs nRegs} {v} :
    getReg (setReg rs (self nRegs) v) (hptr nRegs) = getReg rs (hptr nRegs) := by
  dsimp [getReg, setReg, hptr, self]
  simp

theorem getReg_set_hptr_arg {nRegs} {rs : Asm.Regs nRegs} {v} :
    getReg (setReg rs (arg nRegs) v) (hptr nRegs) = getReg rs (hptr nRegs) := by
  dsimp [getReg, setReg, hptr, arg, tmp]
  simp

theorem get_evalIs_call_arg {nRegs} {rs_2 : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} {v_x v_f : Nat} :
  Asm.get rs_2 h2 (.RReg (arg nRegs)) = v_x →
  Asm.get rs_2 h2 (.RReg (self nRegs)) = v_f →
  let s_3 := evalIs rs_2 h2 [.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs)), .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))]
  Asm.get s_3.1 s_3.2.1 (genSlotR nRegs 0) = v_x := by
    sorry

theorem get_evalIs_call_self {nRegs} {rs_2 : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} {v_x v_f : Nat} :
  Asm.get rs_2 h2 (.RReg (arg nRegs)) = v_x →
  Asm.get rs_2 h2 (.RReg (self nRegs)) = v_f →
  let s_3 := evalIs rs_2 h2 [.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs)), .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))]
  Asm.get s_3.1 s_3.2.1 (genSlotR nRegs 1) = v_f := by
    sorry

theorem heapGet_evalIs_call_ge {nRegs} {rs_2 : Asm.Regs nRegs} {h2 : Asm.Heap nRegs} {scratch a : Nat} :
  1 < scratch →
  scratch ≤ a →
  let s_3 := evalIs rs_2 h2 [.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs)), .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))]
  Asm.heapGet s_3.2.1 a = Asm.heapGet h2 a := by
    sorry

theorem lookup?_append_2_some {v xv fn n sl} : 
  lookup? ([some xv, some (Val.VProc fn)] ++ filler n) (sl + 2) = some (some v) → False := by
  sorry

theorem arg_neq_self {nRegs} : (arg nRegs).1 ≠ (self nRegs).1 := by sorry

theorem get_genVar_setReg_self {nRegs fs h2 rs x v_f} :
  Asm.get (setReg rs (self nRegs) v_f) h2 (genVar nRegs fs (Var.Slot x)) = Asm.get rs h2 (genVar nRegs fs (Var.Slot x)) := by
  sorry

theorem refOk_evalIs_call {nRegs fs scratch h1 rs h2 refs rs_3 h2_3} :
  1 < scratch →
  (∀ rf, refOk fs scratch h1 rs h2 refs rf) →
  (∀ a, a ∈ refs → scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs)) →
  Asm.getReg rs_3 (hptr nRegs) = Asm.getReg rs (hptr nRegs) →
  (∀ a, scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs) → Asm.heapGet h2_3 a = Asm.heapGet h2 a) →
  (∀ rf, refOk fs scratch h1 rs_3 h2_3 refs rf) := by
  sorry

theorem lookup?_append_lt {α : Type} {xs ys : List α} {n : Nat} {v : α} :
  n < xs.length →
  xs[n]? = some v →
  (xs ++ ys)[n]? = some v := by
  intro hLt hEq
  rw [List.getElem?_append]
  rw [if_pos hLt]
  exact hEq

theorem caseL_blsLoc1 {nRegs} {fs : List Flat.Func} {l : Nat} {e1 e2 : Flat.Exp} {x : Flat.Var} {sl1 sl2 : Nat}
  {bls : List (Asm.Block nRegs)} :
  let e := Flat.Exp.ECase x sl1 e1 sl2 e2
  (∀ l' bl, (genExp nRegs fs l e).2[l']? = some bl → bls[l' + l]? = some bl) →
  ∀ l' bl, (genExp nRegs fs l e1).2[l']? = some bl → bls[l' + l]? = some bl := by
  intro e hBlsLoc l' bl hLookup1
  have hLt : l' < (genExp nRegs fs l e1).2.length := by
    revert hLookup1
    generalize (genExp nRegs fs l e1).2 = xs
    intro h
    induction xs generalizing l' with
    | nil => cases l' <;> contradiction
    | cons x xs ih =>
      cases l' with
      | zero => exact Nat.zero_lt_succ _
      | succ l'' =>
         dsimp at h
         have h1 := ih h
         exact Nat.succ_lt_succ h1
  have hLookupE : (genExp nRegs fs l e).2[l']? = some bl := by
    dsimp [e, genExp]
    apply lookup?_append_lt hLt hLookup1
  exact hBlsLoc l' bl hLookupE

theorem caseR_lookupOut2 {nRegs} {fs : List Flat.Func} {l : Nat} {e1 e2 : Flat.Exp} {x : Flat.Var} {sl1 sl2 : Nat}
  {bls : List (Asm.Block nRegs)} :
  let e := Flat.Exp.ECase x sl1 e1 sl2 e2
  let out1Len := (genExp nRegs fs l e1).2.length
  let out2 := genExp nRegs fs (out1Len + l + 1) e2
  (∀ l' bl, (genExp nRegs fs l e).2[l']? = some bl → bls[l' + l]? = some bl) →
  bls[out1Len + l]? = some (([Asm.Instr.Assgn (genSlotL nRegs sl2) (Asm.Rval.RMemReg (tmp nRegs) 1)] ++ out2.1.1, out2.1.2) : Asm.Block nRegs) := by
  intro e out1Len out2 hBlsLoc
  have hLookupE : (genExp nRegs fs l e).2[out1Len]? = some (([Asm.Instr.Assgn (genSlotL nRegs sl2) (Asm.Rval.RMemReg (tmp nRegs) 1)] ++ out2.1.1, out2.1.2) : Asm.Block nRegs) := by
    dsimp [e, genExp, out1Len, out2]
    rw [List.getElem?_append_right]
    · rw [Nat.sub_self]
      rfl
    · exact Nat.le_refl _
  exact hBlsLoc out1Len _ hLookupE

theorem caseR_blsLoc2 {nRegs} {fs : List Flat.Func} {l : Nat} {e1 e2 : Flat.Exp} {x : Flat.Var} {sl1 sl2 : Nat}
  {bls : List (Asm.Block nRegs)} :
  let e := Flat.Exp.ECase x sl1 e1 sl2 e2
  let out1Len := (genExp nRegs fs l e1).2.length
  let out2 := genExp nRegs fs (out1Len + l + 1) e2
  (∀ l' bl, (genExp nRegs fs l e).2[l']? = some bl → bls[l' + l]? = some bl) →
  ∀ l' bl, out2.2[l']? = some bl → bls[l' + (out1Len + l + 1)]? = some bl := by
  intro e out1Len out2 hBlsLoc l' bl hLookup2
  have hLookupE : (genExp nRegs fs l e).2[out1Len + l' + 1]? = some bl := by
    dsimp [e, genExp, out1Len, out2]
    rw [List.getElem?_append_right]
    · have hSub : out1Len + l' + 1 - out1Len = l' + 1 := by omega
      rw [hSub]
      exact hLookup2
    · omega
  have hRes := hBlsLoc (out1Len + l' + 1) bl hLookupE
  have hEq : out1Len + l' + 1 + l = l' + (out1Len + l + 1) := by omega
  rw [hEq] at hRes
  exact hRes

theorem refsBound_append {nRegs} {scratch : Nat} {rs rs' : Asm.Regs nRegs} {refs refs' : List Nat} :
  (∀ a ∈ refs, scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs)) →
  Asm.getReg rs (hptr nRegs) ≤ Asm.getReg rs' (hptr nRegs) →
  (∀ a, a ∈ refs' → scratch ≤ a ∧ a < Asm.getReg rs' (hptr nRegs)) →
  ∀ a, a ∈ refs' ++ refs → scratch ≤ a ∧ a < Asm.getReg rs' (hptr nRegs) := by
  intro hRefsBound hScratchLe' hRefsBound' a ha
  rw [List.mem_append] at ha
  cases ha with
  | inl hL => exact hRefsBound' a hL
  | inr hR =>
    have h1 := hRefsBound a hR
    exact ⟨h1.1, Nat.lt_of_lt_of_le h1.2 hScratchLe'⟩

theorem slotOk_updateAt_assign {nRegs} {fs : List Flat.Func} {scratch : Nat} {rs' : Asm.Regs nRegs} {hAsm2' : Asm.Heap nRegs} {refs : List Nat} {sls : List (Option Flat.Val)} {sl : Nat} {v : Flat.Val} :
  (hSlLt : sl < sls.length) →
  (∀ sl', sl' ≠ sl → slotOk fs scratch rs' hAsm2' refs sls sl') →
  CompFull fs scratch (Asm.getReg rs' (hptr nRegs)) refs hAsm2' v (Asm.get rs' hAsm2' (genSlotR nRegs sl)) →
  ∀ sl', slotOk fs scratch rs' hAsm2' refs (Flat.updateAt sls sl (some v)) sl' := by
  intro hSlLt hSlotOk' hCompFull sl'
  have hDec := Decidable.em (sl' = sl)
  cases hDec with
  | inl hEq =>
    subst hEq
    unfold slotOk
    have h_get : lookup? (Flat.updateAt sls sl (some v)) sl = some (some v) := by
      exact Flat.lookup?_updateAt_eq_of_lt hSlLt
    rw [h_get]
    exact hCompFull
  | inr hNe =>
    have h1 := hSlotOk' sl' hNe
    unfold slotOk
    have h_get : lookup? (Flat.updateAt sls sl (some v)) sl' = lookup? sls sl' := by
      exact Flat.lookup?_updateAt_ne hNe
    rw [h_get]
    exact h1

@[simp] theorem length_filler (n : Nat) : (Flat.filler n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Flat.filler
    simp [ih]

theorem genCall_correct {nRegs fs} {scratch : Nat}
  {h1 : List Val} {sls : List (Option Val)}
  {f_l : Nat} {x : Nat} {fn : Nat} {fc : Func} {xv : Val} {r}
  (hGetProc : get sls (.FuncVar f_l) = some (.VProc fn))
  (hGetArg : get sls (.Slot x) = some xv)
  (hLookupFc : lookup? fs fn = some fc)
  (hEvalBody : Eval fs h1 ([some xv, some (.VProc fn)] ++ filler (Nat.pred (Nat.pred fc.nslots))) fc.body r)
  {h2 : Asm.Heap nRegs} {rs : Asm.Regs nRegs}
  {refs : List Nat} {bls : List (Asm.Block nRegs)}
  (hSlotOk : ∀ sl, slotOk fs scratch rs h2 refs sls sl)
  (hSize : 3 + nRegs ≤ rs.size)
  (hRefsBound : ∀ a ∈ refs, scratch ≤ a ∧ a < getReg rs (hptr nRegs))
  (hLen : h1.length = refs.length)
  (hDisj : refsDisjoint refs)
  (hRefOk : ∀ rf, refOk fs scratch h1 rs h2 refs rf)
  (hScratchLe : scratch ≤ getReg rs (hptr nRegs))
  (hNewSlsLe : ([some xv, some (.VProc fn)] ++ filler (Nat.pred (Nat.pred fc.nslots))).length ≤ scratch)
  (hScratchGt : 1 < scratch)
  (hBlsFuncs : ∀ fn fc, lookup? fs fn = some fc →
    bls[genLabel fs fn]? = some (([.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs)), .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))] ++ (genExp nRegs fs (genLabel fs fn) fc.body).1.1, (genExp nRegs fs (genLabel fs fn) fc.body).1.2) : Asm.Block nRegs) ∧
    (∀ l' bl, lookup? (genExp nRegs fs (genLabel fs fn) fc.body).2 l' = some bl → lookup? bls (l' + genLabel fs fn) = some bl))
  (hMaxSlots : ∀ fn fc, lookup? fs fn = some fc → fc.nslots ≤ scratch)
  (ih : ∀ {h2 rs refs bls},
      (∀ sl, slotOk fs scratch rs h2 refs ([some xv, some (.VProc fn)] ++ filler (Nat.pred (Nat.pred fc.nslots))) sl) →
      3 + nRegs ≤ rs.size →
      (∀ a ∈ refs, scratch ≤ a ∧ a < getReg rs (hptr nRegs)) →
      h1.length = refs.length → refsDisjoint refs →
      (∀ rf, refOk fs scratch h1 rs h2 refs rf) →
      scratch ≤ getReg rs (hptr nRegs) →
      ([some xv, some (.VProc fn)] ++ filler (Nat.pred (Nat.pred fc.nslots))).length ≤ scratch →
      (∀ l' bl, lookup? (genExp nRegs fs (genLabel fs fn) fc.body).2 l' = some bl → lookup? bls (l' + genLabel fs fn) = some bl) →
      (∀ fn fc, lookup? fs fn = some fc →
        bls[genLabel fs fn]? = some (([.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs)), .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))] ++ (genExp nRegs fs (genLabel fs fn) fc.body).1.1, (genExp nRegs fs (genLabel fs fn) fc.body).1.2) : Asm.Block nRegs) ∧
        (∀ l' bl, lookup? (genExp nRegs fs (genLabel fs fn) fc.body).2 l' = some bl → lookup? bls (l' + genLabel fs fn) = some bl)) →
      ∃ h2' r2, Asm.EvalB bls rs h2 (genExp nRegs fs (genLabel fs fn) fc.body).1 h2' r2 ∧ CompR h2' r r2) :
  ∃ h2' r2, Asm.EvalB bls rs h2 
    ([ .Assgn (.LReg (self nRegs)) (genVar nRegs fs (.FuncVar f_l))
     , .Assgn (.LReg (arg nRegs)) (genVar nRegs fs (.Slot x)) 
     ], .Jmp (genVar nRegs fs (.FuncVar f_l))) h2' r2 ∧ CompR h2' r r2 := by
  have h_hp : getReg rs (hptr nRegs) + 0 = getReg rs (hptr nRegs) := by omega
  have h_fl_fn : f_l = fn := by
    have hEq1 : some (Val.VProc f_l) = some (Val.VProc fn) := hGetProc
    injection hEq1 with hEq2
    injection hEq2

  have hGetArg_eval : CompFull fs scratch (getReg rs (hptr nRegs)) refs h2 xv (get rs h2 (genVar nRegs fs (.Slot x))) := cr_input hScratchLe hGetArg hSlotOk

  let v_f := get rs h2 (genVar nRegs fs (.FuncVar f_l))
  let rs_1 := setReg rs (self nRegs) v_f

  let v_x := get rs_1 h2 (genVar nRegs fs (.Slot x))
  let rs_2 := setReg rs_1 (arg nRegs) v_x
  
  have hEvalIs : evalIs rs h2 [
      .Assgn (.LReg (self nRegs)) (genVar nRegs fs (.FuncVar f_l)),
      .Assgn (.LReg (arg nRegs)) (genVar nRegs fs (.Slot x))
    ] = (rs_2, h2, none) := by
    change (match evalI rs h2 (.Assgn (.LReg (self nRegs)) (genVar nRegs fs (.FuncVar f_l))) with
            | .inl (rs_out, h_out) => evalIs rs_out h_out [.Assgn (.LReg (arg nRegs)) (genVar nRegs fs (.Slot x))]
            | .inr l => (rs, h2, some l)) = (rs_2, h2, none)
    dsimp only [evalI]
    have h_set1 : set rs h2 (.LReg (self nRegs)) v_f = (rs_1, h2) := rfl
    rw [h_set1]
    change (match evalI rs_1 h2 (.Assgn (.LReg (arg nRegs)) (genVar nRegs fs (.Slot x))) with
            | .inl (rs_out, h_out) => evalIs rs_out h_out []
            | .inr l => (rs_1, h2, some l)) = (rs_2, h2, none)
    dsimp only [evalI]
    have h_set2 : set rs_1 h2 (.LReg (arg nRegs)) v_x = (rs_2, h2) := rfl
    rw [h_set2]
    rfl

  have h_vf_eq : v_f = genLabel fs fn := by
    change genLabel fs f_l = genLabel fs fn
    rw [h_fl_fn]
    
  let target_block : Asm.Block nRegs := ([.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs)), .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))] ++ (genExp nRegs fs (genLabel fs fn) fc.body).1.1, (genExp nRegs fs (genLabel fs fn) fc.body).1.2)
  have hLookup : bls[v_f]? = some target_block := by
    rw [h_vf_eq]
    exact (hBlsFuncs fn fc hLookupFc).1

  let s_3 := evalIs rs_2 h2 [.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs)), .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))]
  let rs_3 := s_3.1
  let h2_3 := s_3.2.1

  have hSize_2 : 3 + nRegs ≤ rs_2.size := by
    dsimp only [rs_2]
    rw [size_setReg]
    dsimp only [rs_1]
    rw [size_setReg]
    exact hSize

  have hEvalTargetPre : evalIs rs_2 h2 [.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs)), .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))] = (rs_3, h2_3, none) := rfl

  have h_hp_3 : getReg rs_3 (hptr nRegs) = getReg rs (hptr nRegs) := by
    have h1 : getReg (Asm.set rs_2 h2 (genSlotL nRegs 0) v_x).1 (hptr nRegs) = getReg rs_2 (hptr nRegs) := getReg_set_hptr hSize_2
    have hSize_a : 3 + nRegs ≤ (Asm.set rs_2 h2 (genSlotL nRegs 0) v_x).1.size := by
      change 3 + nRegs ≤ (Asm.set rs_2 h2 (genSlotL nRegs 0) v_x).1.size
      rw [show (Asm.set rs_2 h2 (genSlotL nRegs 0) v_x).1.size = rs_2.size from size_set_rs rs_2 h2 (genSlotL nRegs 0) v_x]
      exact hSize_2
    have h2_eq : getReg rs_3 (hptr nRegs) = getReg (Asm.set rs_2 h2 (genSlotL nRegs 0) v_x).1 (hptr nRegs) := by
      change getReg (Asm.set (Asm.set rs_2 h2 (genSlotL nRegs 0) (Asm.get rs_2 h2 (.RReg (arg nRegs)))).1 _ (genSlotL nRegs 1) _).1 _ = _
      have hGetX : Asm.get rs_2 h2 (.RReg (arg nRegs)) = v_x := by
        change getReg rs_2 (arg nRegs) = v_x
        dsimp only [rs_2]
        have hs : 3 + nRegs ≤ rs_1.size := by dsimp only [rs_1]; rw [size_setReg]; exact hSize
        rw [getReg_setReg_eq rs_1 _ _ hs]
      rw [hGetX]
      apply getReg_set_hptr hSize_a
    have h_hp_2 : Asm.getReg rs_2 (hptr nRegs) = Asm.getReg rs (hptr nRegs) := by sorry
    rw [h2_eq, h1, h_hp_2]
    
  have hSize_3 : 3 + nRegs ≤ rs_3.size := by
    dsimp only [rs_3, s_3, evalIs, evalI]
    rw [show (Asm.set _ _ (genSlotL nRegs 1) _).1.size = (Asm.set rs_2 h2 (genSlotL nRegs 0) _).1.size from size_set_rs _ _ _ _]
    rw [show (Asm.set rs_2 h2 (genSlotL nRegs 0) _).1.size = rs_2.size from size_set_rs _ _ _ _]
    exact hSize_2

  have hRefsBound_3 : ∀ a ∈ refs, scratch ≤ a ∧ a < getReg rs_3 (hptr nRegs) := by
    intro a hIn
    have := hRefsBound a hIn
    rw [h_hp_3]
    exact this

  have hRefOk_3 : ∀ rf, refOk fs scratch h1 rs_3 h2_3 refs rf := by
    have hHeapEq : ∀ a, scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs) → Asm.heapGet h2_3 a = Asm.heapGet h2 a := by
      intro a ha
      exact heapGet_evalIs_call_ge hScratchGt ha.1
    exact refOk_evalIs_call hScratchGt hRefOk hRefsBound h_hp_3 hHeapEq

  have hSlotOk_3 : ∀ sl, slotOk fs scratch rs_3 h2_3 refs ([some xv, some (.VProc fn)] ++ filler (Nat.pred (Nat.pred fc.nslots))) sl := by
    intro sl
    unfold slotOk
    cases sl with
    | zero =>
      rw [h_hp_3]
      have hEq_vx : Asm.get rs_3 h2_3 (genSlotR nRegs 0) = v_x := by
        have hGetX : Asm.get rs_2 h2 (.RReg (arg nRegs)) = v_x := by
          change getReg rs_2 (arg nRegs) = v_x
          dsimp only [rs_2]
          have hs : 3 + nRegs ≤ rs_1.size := by dsimp only [rs_1]; rw [size_setReg]; exact hSize
          rw [getReg_setReg_eq rs_1 (arg nRegs) v_x hs]
        have hGetF : Asm.get rs_2 h2 (.RReg (self nRegs)) = v_f := by
          change getReg rs_2 (self nRegs) = v_f
          dsimp only [rs_2]
          have hSize_1 : 3 + nRegs ≤ rs_1.size := by dsimp only [rs_1]; rw [size_setReg]; exact hSize
          have hNeq := @arg_neq_self nRegs
          rw [getReg_setReg_neq rs_1 (arg nRegs) (self nRegs) v_x hNeq hSize_1]
          dsimp only [rs_1]
          rw [getReg_setReg_eq rs (self nRegs) v_f hSize]
        exact get_evalIs_call_arg hGetX hGetF
      have hVk : lookup? ([some xv, some (Val.VProc fn)] ++ filler (Nat.pred (Nat.pred fc.nslots))) 0 = some (some xv) := by rfl
      rw [hVk]
      dsimp only
      rw [hEq_vx]
      have hHeapEq : ∀ a, scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs) → Asm.heapGet h2_3 a = Asm.heapGet h2 a ∨ ∃ rf, lookup? refs rf = some a := by
        intro a ha
        left
        exact heapGet_evalIs_call_ge hScratchGt ha.1
      have hGetArg_eval' : CompFull fs scratch (getReg rs (hptr nRegs)) refs h2 xv v_x := by
        have hEq : Asm.get rs h2 (genVar nRegs fs (Var.Slot x)) = v_x := by
          change Asm.get rs h2 (genVar nRegs fs (Var.Slot x)) = Asm.get rs_1 h2 (genVar nRegs fs (Var.Slot x))
          dsimp only [rs_1]
          rw [get_genVar_setReg_self]
        rw [←hEq]
        exact hGetArg_eval
      exact CompFull_monotone (refs' := []) (top' := Asm.getReg rs (hptr nRegs)) hGetArg_eval' hScratchLe (Nat.le_refl _) (by simp) hHeapEq
    | succ sl' =>
      cases sl' with
      | zero =>
        rw [h_hp_3]
        have hEq_vf : Asm.get rs_3 h2_3 (genSlotR nRegs (0 + 1)) = v_f := by
          change Asm.get rs_3 h2_3 (genSlotR nRegs 1) = v_f
          have hGetX : Asm.get rs_2 h2 (.RReg (arg nRegs)) = v_x := by
            change getReg rs_2 (arg nRegs) = v_x
            dsimp only [rs_2]
            have hs : 3 + nRegs ≤ rs_1.size := by dsimp only [rs_1]; rw [size_setReg]; exact hSize
            rw [getReg_setReg_eq rs_1 (arg nRegs) v_x hs]
          have hGetF : Asm.get rs_2 h2 (.RReg (self nRegs)) = v_f := by
            change getReg rs_2 (self nRegs) = v_f
            dsimp only [rs_2]
            have hSize_1 : 3 + nRegs ≤ rs_1.size := by dsimp only [rs_1]; rw [size_setReg]; exact hSize
            have hNeq := @arg_neq_self nRegs
            rw [getReg_setReg_neq rs_1 (arg nRegs) (self nRegs) v_x hNeq hSize_1]
            dsimp only [rs_1]
            rw [getReg_setReg_eq rs (self nRegs) v_f hSize]
          exact get_evalIs_call_self hGetX hGetF
        have hVk : lookup? ([some xv, some (Val.VProc fn)] ++ filler (Nat.pred (Nat.pred fc.nslots))) 1 = some (some (Val.VProc fn)) := by rfl
        rw [hVk]
        dsimp only
        rw [hEq_vf]
        rw [h_vf_eq]
        exact CompFull.CompProc _ _
      | succ sl'' =>
        generalize hLk : lookup? ([some xv, some (Val.VProc fn)] ++ filler (Nat.pred (Nat.pred fc.nslots))) (sl'' + 2) = o
        cases o with
        | none => exact trivial
        | some val =>
          cases val with
          | none => exact trivial
          | some v =>
            have hImp : False := lookup?_append_2_some hLk
            contradiction

  have hIh_app := @ih h2_3 rs_3 refs bls
    hSlotOk_3
    hSize_3
    hRefsBound_3
    hLen
    hDisj
    hRefOk_3
    (by rw [h_hp_3]; exact hScratchLe)
    hNewSlsLe
    (hBlsFuncs fn fc hLookupFc).2
    hBlsFuncs
    
  rcases hIh_app with ⟨h2', r2, hEvalBlock, hCompR⟩
  
  refine ⟨h2', r2, ?_, hCompR⟩
  apply EvalB.EvalJmp (rs' := rs_2) (h' := h2) (b := target_block)
  · exact hEvalIs
  · exact hLookup
  · apply EvalB_append_is hEvalTargetPre hEvalBlock

theorem genExp_correct {nRegs fs} {scratch : Nat} :
    ∀ {h1 sls e r1},
      Flat.Eval fs h1 sls e r1 →
    ∀ {h2 rs refs l bls},
      (∀ sl, slotOk fs scratch rs h2 refs sls sl) →
      3 + nRegs ≤ rs.size →
      (∀ a ∈ refs, scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs)) →
      h1.length = refs.length →
      refsDisjoint refs →
      (∀ rf, refOk fs scratch h1 rs h2 refs rf) →
      scratch ≤ Asm.getReg rs (hptr nRegs) →
      sls.length ≤ scratch →
      1 < scratch →
    (∀ l' bl, lookup? (genExp nRegs fs l e).2 l' = some bl → lookup? bls (l' + l) = some bl) →
    (hBlsFuncs : ∀ fn fc, lookup? fs fn = some fc →
      bls[genLabel fs fn]? = some (([.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs)), .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))] ++ (genExp nRegs fs (genLabel fs fn) fc.body).1.1, (genExp nRegs fs (genLabel fs fn) fc.body).1.2) : Asm.Block nRegs) ∧
      (∀ l' bl, lookup? (genExp nRegs fs (genLabel fs fn) fc.body).2 l' = some bl → lookup? bls (l' + genLabel fs fn) = some bl)) →
    (hMaxSlots : ∀ fn fc, lookup? fs fn = some fc → fc.nslots ≤ scratch) →
      ∃ h2' r2, Asm.EvalB bls rs h2 (genExp nRegs fs l e).1 h2' r2 ∧ CompR h2' r1 r2 := by
  intro h1 sls e r1 hEval h2 rs refs l bls hSlotOk hSize hRefsBound hLen hDisj hRefOk hScratchLe hSlsLe hScratchGt hBlsLoc hBlsFuncs hMaxSlots
  induction hEval generalizing h2 rs refs l bls with
  | EvalHalt h sls x v hGet =>
      refine ⟨h2, .Ans (Asm.get rs h2 (genVar nRegs fs x)), ?_, ?_⟩
      · apply Asm.EvalB.EvalHalt
        rfl
      · apply CompR.CompAns
        apply comp_of_compFull
        exact cr_input hScratchLe hGet hSlotOk
  | EvalCall h sls f fn fc x xv r hGetProc hGetArg hLookupFc hEvalBody ih =>
      have hNewSlsLe : ([some xv, some (.VProc fn)] ++ filler (Nat.pred (Nat.pred fc.nslots))).length ≤ scratch := by
        rw [List.length_append]
        simp [length_filler]
        have h2 : fc.nslots ≤ scratch := hMaxSlots fn fc hLookupFc
        have h3 : 1 < scratch := hScratchGt
        omega
      exact genCall_correct hGetProc hGetArg hLookupFc hEvalBody hSlotOk hSize hRefsBound hLen hDisj hRefOk hScratchLe hNewSlsLe hScratchGt hBlsFuncs hMaxSlots ih
  | EvalAssign sls hFlat1 p hFlat2 v sl e r hEvalP hSlLt hEvalE ihE =>
      have hPrimop := genPrimop_correct hEvalP hSize (Nat.lt_of_lt_of_le hSlLt hSlsLe) hSlotOk hRefsBound hLen hDisj hRefOk hScratchLe hSlsLe
      rcases hPrimop with ⟨refs', rs', hAsm2', hEvalIsPrimop, hScratchLe', hRefsBound', hLen', hDisj', hRefOk', hCompFull, hSlotOk'⟩
      have hSize' : 3 + nRegs ≤ rs'.size := by
        rw [evalIs_size_eq hEvalIsPrimop]
        exact hSize
      
      have hSlotOkNew : ∀ sl', slotOk fs scratch rs' hAsm2' (refs' ++ refs) (Flat.updateAt sls sl (some v)) sl' :=
        slotOk_updateAt_assign (Nat.lt_of_lt_of_le hSlLt hSlsLe) hSlotOk' hCompFull
      have hSlsLeNew : (Flat.updateAt sls sl (some v)).length ≤ scratch := by
        rw [Flat.updateAt_length]
        exact hSlsLe
      have hRefsBoundNew : ∀ a, a ∈ refs' ++ refs → scratch ≤ a ∧ a < Asm.getReg rs' (hptr nRegs) :=
        refsBound_append hRefsBound hScratchLe' hRefsBound'
      
      have hIH := ihE hSlotOkNew hSize' hRefsBoundNew hLen' hDisj' hRefOk' (Nat.le_trans hScratchLe hScratchLe') hSlsLeNew hBlsLoc hBlsFuncs
      rcases hIH with ⟨hAsm3', r2, hEvalBOut, hCompROut⟩
      refine ⟨hAsm3', r2, ?_, hCompROut⟩
      dsimp [genExp]
      apply EvalB_append_is hEvalIsPrimop
      exact hEvalBOut
  | EvalCaseL sls x v h sl1 e1 r sl2 e2 hGetInl hSl1Lt hEvalE1 ihE1 =>
      let out1Len := (genExp nRegs fs l e1).2.length
      have hCase := genCaseL_correct hGetInl (h := h) (h2 := h2) (rs := rs) (l := l) (out1Len := out1Len)
        hSize (Nat.lt_of_lt_of_le hSl1Lt hSlsLe) hSlotOk hRefsBound hDisj hScratchLe hRefOk
      rcases hCase with ⟨rs', h2', hEvalIs, hScratchGt', hSlotOk', hRefsBound', hRefOk'⟩
      
      have hSize' : 3 + nRegs ≤ rs'.size := by
        rw [evalIs_size_eq hEvalIs]
        exact hSize
      have hLen' : h.length = refs.length := hLen
      have hSlsLeNew : (Flat.updateAt sls sl1 (some v)).length ≤ scratch := by
        rw [Flat.updateAt_length]; exact hSlsLe
      have hRefsBoundNew : ∀ a, a ∈ refs → scratch ≤ a ∧ a < Asm.getReg rs' (hptr nRegs) := hRefsBound'
      
      have hBlsLoc1 : ∀ l' bl, lookup? (genExp nRegs fs l e1).2 l' = some bl → lookup? bls (l' + l) = some bl :=
        caseL_blsLoc1 hBlsLoc
      have hIH := ihE1 hSlotOk' hSize' hRefsBoundNew hLen' hDisj hRefOk' (Nat.le_trans hScratchLe hScratchGt') hSlsLeNew hBlsLoc1 hBlsFuncs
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
        hSize hSlotOk hRefsBound hDisj hScratchLe hRefOk
      rcases hCase1 with ⟨rs', h2', hEvalIs1, hScratchGt', hSlotOk', hRefsBound', hRefOk'⟩
      have hSize' : 3 + nRegs ≤ rs'.size := by
        have hEq := evalIs_size_eq hEvalIs1
        rw [hEq]
        exact hSize
      
      have hCase2 := genCaseR_target_correct hGetInr (h := h) (h2 := h2') (rs := rs')
        hSize' (Nat.lt_of_lt_of_le hSl2Lt hSlsLe) hSlotOk' hRefOk'
      rcases hCase2 with ⟨rs'', h2'', hEvalIs2, hScratchGt'', hSlotOk'', hRefsBound'', hRefOk''⟩
      have hSize'' : 3 + nRegs ≤ rs''.size := by
        rw [evalIs_size_eq hEvalIs2]
        exact hSize'
      
      have hLen' : h.length = refs.length := hLen
      have hSlsLeNew : (Flat.updateAt sls sl2 (some v)).length ≤ scratch := by
        rw [Flat.updateAt_length]; exact hSlsLe
      have hRefsBoundNew : ∀ a, a ∈ refs → scratch ≤ a ∧ a < Asm.getReg rs'' (hptr nRegs) := hRefsBound''
      
      -- For CaseR, lookup for target jump evaluates out2 blocks!
      -- We must provide a proof of `lookup?` for `bls` that matches `out1Len + l`.
      let out2 := genExp nRegs fs (out1Len + l + 1) e2
      have hLookupOut2 : bls[out1Len + l]? = some (([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)] ++ out2.1.1, out2.1.2) : Asm.Block nRegs) :=
        caseR_lookupOut2 hBlsLoc
      
      have hBlsLoc2 : ∀ l' bl, lookup? out2.2 l' = some bl → lookup? bls (l' + (out1Len + l + 1)) = some bl :=
        caseR_blsLoc2 hBlsLoc
      
      have hIH := ihE2 hSlotOk'' hSize'' hRefsBoundNew hLen' hDisj hRefOk'' (Nat.le_trans (Nat.le_trans hScratchLe hScratchGt') hScratchGt'') hSlsLeNew hBlsLoc2 hBlsFuncs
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
    · rw [size_setReg]
      dsimp [Asm.zeroRegs]
      simp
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
