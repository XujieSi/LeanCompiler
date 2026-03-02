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

def refOk {nRegs : Nat} (fs : List Flat.Func) (scratch : Nat) (h1 : List Flat.Val) (rs : Asm.Regs nRegs) (h2 : Asm.Heap nRegs) (refs : List Nat) (rf : Nat) : Prop :=
  match lookup? h1 rf with
  | some v1 =>
      match lookup? refs rf with
      | some a => scratch ≤ a ∧ a < Asm.getReg rs (hptr nRegs) ∧ CompFull fs scratch (Asm.getReg rs (hptr nRegs)) refs h2 v1 (Asm.heapGet h2 a)
      | _ => False
  | none => lookup? refs rf = none

abbrev refsDisjoint (refs : List Nat) : Prop := refs.Nodup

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
  sorry

theorem genProg_correct {nRegs : Nat} :
    ∀ (pr : Flat.Prog) (r1 : Flat.Result),
      Flat.evalPr pr r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.EvalPr (genProg nRegs pr) h2 r2 ∧ CompR h2 r1 r2 := by
  sorry

end LeanCompiler.Untyped.CodegenCorrect
