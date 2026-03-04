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

@[simp] def refAddr (scratch l : Nat) : Nat :=
  4 * scratch + 4 * l

inductive CComp {nRegs : Nat}
    (fs : List Flat.Func) (scratch top : Nat) (hf : List Flat.Val) (ha : Asm.Heap nRegs) :
    Flat.Val → Nat → Prop where
  | CompProc : ∀ l,
      CComp fs scratch top hf ha (.VProc l) (genLabel fs l)
  | CompUnit : ∀ n,
      CComp fs scratch top hf ha .VUnit n
  | CompPair : ∀ x y a,
      heapBase scratch ≤ a →
      a + 1 < top →
      a % 4 = 1 →
      CComp fs scratch top hf ha x (Asm.heapGet ha a) →
      CComp fs scratch top hf ha y (Asm.heapGet ha (a + 1)) →
      CComp fs scratch top hf ha (.VPair x y) a
  | CompInl : ∀ v a,
      heapBase scratch ≤ a →
      a + 1 < top →
      a % 4 = 1 →
      Asm.heapGet ha a = 0 →
      CComp fs scratch top hf ha v (Asm.heapGet ha (a + 1)) →
      CComp fs scratch top hf ha (.VInl v) a
  | CompInr : ∀ v a,
      heapBase scratch ≤ a →
      a + 1 < top →
      a % 4 = 1 →
      Asm.heapGet ha a = 1 →
      CComp fs scratch top hf ha v (Asm.heapGet ha (a + 1)) →
      CComp fs scratch top hf ha (.VInr v) a
  | CompRef : ∀ l,
      CComp fs scratch top hf ha (.VRef l) (refAddr scratch l)
  | CompBase : ∀ b,
      CComp fs scratch top hf ha (.VBase b) (LeanCompiler.Untyped.Base.encode b)

def SlotsOk {nRegs : Nat}
    (fs : List Flat.Func) (scratch top : Nat) (hf : List Flat.Val) (sls : List (Option Flat.Val))
    (rs : Asm.Regs nRegs) (ha : Asm.Heap nRegs) : Prop :=
  ∀ sl v,
    Flat.get sls (.Slot sl) = some v →
      CComp fs scratch top hf ha v (Asm.get rs ha (genSlotR nRegs sl))

def HeapOk {nRegs : Nat}
    (fs : List Flat.Func) (scratch top : Nat) (hf : List Flat.Val) (ha : Asm.Heap nRegs) : Prop :=
  ∀ l v,
    Flat.lookup? hf l = some v →
      CComp fs scratch top hf ha v (Asm.heapGet ha (refAddr scratch l))

def StateOk {nRegs : Nat}
    (fs : List Flat.Func) (scratch top : Nat) (hf : List Flat.Val) (sls : List (Option Flat.Val))
    (rs : Asm.Regs nRegs) (ha : Asm.Heap nRegs) : Prop :=
  rs.size = 4 + nRegs ∧
  Asm.getReg rs (hptr nRegs) = top ∧
  Asm.getReg rs (rptr nRegs) = refAddr scratch hf.length ∧
  heapBase scratch ≤ top ∧
  top % 4 = 1 ∧
  SlotsOk fs scratch top hf sls rs ha ∧
  HeapOk fs scratch top hf ha

theorem refAddr_mod (scratch l : Nat) :
    refAddr scratch l % 4 = 0 := by
  simp [refAddr, Nat.add_mod]

theorem heapBase_mod (scratch : Nat) :
    heapBase scratch % 4 = 1 := by
  simp [heapBase, refBase, Nat.add_mod]

theorem slotAddr_lt_refBase {nRegs scratch sl : Nat} (hLt : sl < scratch) :
    sl - nRegs < refBase scratch := by
  simp [refBase]
  omega

theorem slotAddr_lt_heapBase {nRegs scratch sl : Nat} (hLt : sl < scratch) :
    sl - nRegs < heapBase scratch := by
  simp [heapBase, refBase]
  omega

theorem slotAddr_ne_refAddr {nRegs scratch sl l : Nat} (hLt : sl < scratch) :
    sl - nRegs ≠ refAddr scratch l := by
  have hBase : sl - nRegs < refBase scratch :=
    slotAddr_lt_refBase (nRegs := nRegs) (scratch := scratch) hLt
  simp [refAddr, refBase] at *
  omega

theorem slotAddr_ne_heapAddr {nRegs scratch sl a : Nat}
    (hLt : sl < scratch) (hHeap : heapBase scratch ≤ a) :
    sl - nRegs ≠ a := by
  have hBase : sl - nRegs < heapBase scratch :=
    slotAddr_lt_heapBase (nRegs := nRegs) (scratch := scratch) hLt
  omega

theorem refAddr_lt_nextRef {scratch : Nat} {hf : List Flat.Val} {l : Nat} {v : Flat.Val}
    (hLookup : Flat.lookup? hf l = some v) :
    refAddr scratch l < refAddr scratch hf.length := by
  have hLt : l < hf.length :=
    LeanCompiler.Untyped.TailList.lookup?_some_lt hLookup
  simp [refAddr]
  omega

theorem genSlotAux_some_val :
    ∀ {m sl} {f : Fin m},
      genSlotAux m sl = some f →
      f.1 = sl := by
  intro m sl f h
  induction m generalizing sl with
  | zero =>
      simp [genSlotAux] at h
  | succ m ih =>
      cases sl with
      | zero =>
          simp [genSlotAux] at h
          cases h
          rfl
      | succ sl =>
          cases hrec : genSlotAux m sl with
          | none =>
              simp [genSlotAux, hrec] at h
          | some g =>
              simp [genSlotAux, hrec] at h
              cases h
              have hg : g.1 = sl := ih hrec
              simp [hg]

theorem genSlotAux_none_ge :
    ∀ {m sl},
      genSlotAux m sl = none →
      m ≤ sl := by
  intro m sl h
  induction m generalizing sl with
  | zero =>
      simp
  | succ m ih =>
      cases sl with
      | zero =>
          simp [genSlotAux] at h
      | succ sl =>
          cases hrec : genSlotAux m sl with
          | none =>
              simp [genSlotAux, hrec] at h
              have hm : m ≤ sl := ih hrec
              omega
          | some g =>
              simp [genSlotAux, hrec] at h

theorem genSlot'_some_val {nRegs sl : Nat} {f : Fin nRegs} :
    genSlot' nRegs sl = some f →
    f.1 = sl :=
  genSlotAux_some_val

theorem genSlot'_none_ge {nRegs sl : Nat} :
    genSlot' nRegs sl = none →
    nRegs ≤ sl :=
  genSlotAux_none_ge

theorem regOfSlot_ne_hptr {nRegs : Nat} (f : Fin nRegs) :
    regOfSlot nRegs f ≠ hptr nRegs := by
  intro hEq
  have : (4 + f.1 : Nat) = 0 := by
    simpa [regOfSlot, hptr] using congrArg Fin.val hEq
  omega

theorem regOfSlot_ne_rptr {nRegs : Nat} (f : Fin nRegs) :
    regOfSlot nRegs f ≠ rptr nRegs := by
  intro hEq
  have : (4 + f.1 : Nat) = 1 := by
    simpa [regOfSlot, rptr] using congrArg Fin.val hEq
  omega

theorem stateOk_regsSize {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    rs.size = 4 + nRegs :=
  hState.1

theorem stateOk_hptr {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    Asm.getReg rs (hptr nRegs) = top :=
  hState.2.1

theorem stateOk_rptr {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    Asm.getReg rs (rptr nRegs) = refAddr scratch hf.length :=
  hState.2.2.1

theorem stateOk_heapBase_le_top {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    heapBase scratch ≤ top :=
  hState.2.2.2.1

theorem stateOk_top_mod {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    top % 4 = 1 :=
  hState.2.2.2.2.1

theorem stateOk_slotsOk {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    SlotsOk fs scratch top hf sls rs ha :=
  hState.2.2.2.2.2.1

theorem stateOk_heapOk {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    HeapOk fs scratch top hf ha :=
  hState.2.2.2.2.2.2

theorem ccomp_of_genVar {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {x : Flat.Var} {v : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hGet : Flat.get sls x = some v) :
    CComp fs scratch top hf ha v (Asm.get rs ha (genVar nRegs fs x)) := by
  cases x with
  | Slot sl =>
      exact stateOk_slotsOk hState sl v hGet
  | FuncVar l =>
      simp [Flat.get, genVar] at hGet ⊢
      cases hGet
      exact CComp.CompProc l

theorem ccomp_of_heapLookup {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {l : Nat} {v : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hLookup : Flat.lookup? hf l = some v) :
    CComp fs scratch top hf ha v (Asm.heapGet ha (refAddr scratch l)) :=
  stateOk_heapOk hState l v hLookup

theorem evalIs_genProg_init {nRegs : Nat} (scratch : Nat) :
    Asm.evalIs (Asm.zeroRegs nRegs) (#[] : Asm.Heap nRegs)
      [ Asm.Instr.Assgn (.LReg (hptr nRegs)) (.RImm (heapBase scratch))
      , Asm.Instr.Assgn (.LReg (rptr nRegs)) (.RImm (refBase scratch))
      ] =
        ( Asm.setReg
            (Asm.setReg (Asm.zeroRegs nRegs) (hptr nRegs) (heapBase scratch))
            (rptr nRegs) (refBase scratch)
        , (#[] : Asm.Heap nRegs)
        , none) := by
  simp [Asm.evalIs]

theorem stateOk_after_genProg_init {nRegs : Nat} {fs : List Flat.Func}
    (scratch nSlots : Nat) :
    StateOk fs scratch (heapBase scratch) [] (Flat.filler nSlots)
      (Asm.setReg
        (Asm.setReg (Asm.zeroRegs nRegs) (hptr nRegs) (heapBase scratch))
        (rptr nRegs) (refBase scratch))
      (#[] : Asm.Heap nRegs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · have hNe : hptr nRegs ≠ rptr nRegs := by
      intro hEq
      have : (0 : Nat) = 1 := by
        simpa [hptr, rptr] using congrArg Fin.val hEq
      omega
    rw [Asm.getReg_setReg_ne
      (rs := Asm.setReg (Asm.zeroRegs nRegs) (hptr nRegs) (heapBase scratch))
      (r := rptr nRegs) (s := hptr nRegs) (v := refBase scratch) hNe]
    exact Asm.getReg_setReg_eq
      (rs := Asm.zeroRegs nRegs)
      (r := hptr nRegs) (v := heapBase scratch) (by
        simpa [hptr] using (show 0 < 4 + nRegs by omega))
  · exact Asm.getReg_setReg_eq
      (rs := Asm.setReg (Asm.zeroRegs nRegs) (hptr nRegs) (heapBase scratch))
      (r := rptr nRegs) (v := refBase scratch) (by
        simpa [rptr] using (show 1 < 4 + nRegs by omega))
  · exact Nat.le_refl _
  · exact heapBase_mod scratch
  · intro sl v hGet
    have hNone : Flat.get (Flat.filler nSlots) (.Slot sl) = none :=
      Flat.get_filler_slot nSlots sl
    rw [hNone] at hGet
    cases hGet
  · intro l v hLookup
    simp at hLookup

theorem ccomp_heapSet_below_heapBase {nRegs : Nat} :
    ∀ {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
      {v : Flat.Val} {w a new : Nat},
      a < heapBase scratch →
      CComp fs scratch top hf ha v w →
      CComp fs scratch top hf (Asm.heapSet ha a new) v w := by
  intro fs scratch top hf ha v w a new hLow hComp
  induction hComp generalizing a new with
  | CompProc l =>
      exact CComp.CompProc l
  | CompUnit n =>
      exact CComp.CompUnit n
  | CompPair x y p hBase hTop hMod hx hy ihx ihy =>
      have hp : p ≠ a := by omega
      have hp1 : p + 1 ≠ a := by omega
      have hx' : CComp fs scratch top hf (Asm.heapSet ha a new) x
          (Asm.heapGet (Asm.heapSet ha a new) p) := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p) (v := new) hp]
        exact ihx (a := a) (new := new) hLow
      have hy' : CComp fs scratch top hf (Asm.heapSet ha a new) y
          (Asm.heapGet (Asm.heapSet ha a new) (p + 1)) := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p + 1) (v := new) hp1]
        exact ihy (a := a) (new := new) hLow
      exact CComp.CompPair x y p hBase hTop hMod
        hx' hy'
  | CompInl v p hBase hTop hMod hTag hv ih =>
      have hp : p ≠ a := by omega
      have hTag' : Asm.heapGet (Asm.heapSet ha a new) p = 0 := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p) (v := new) hp]
        exact hTag
      have hv' : CComp fs scratch top hf (Asm.heapSet ha a new) v
          (Asm.heapGet (Asm.heapSet ha a new) (p + 1)) := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p + 1) (v := new) (by omega)]
        exact ih (a := a) (new := new) hLow
      exact CComp.CompInl v p hBase hTop hMod
        hTag' hv'
  | CompInr v p hBase hTop hMod hTag hv ih =>
      have hp : p ≠ a := by omega
      have hTag' : Asm.heapGet (Asm.heapSet ha a new) p = 1 := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p) (v := new) hp]
        exact hTag
      have hv' : CComp fs scratch top hf (Asm.heapSet ha a new) v
          (Asm.heapGet (Asm.heapSet ha a new) (p + 1)) := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p + 1) (v := new) (by omega)]
        exact ih (a := a) (new := new) hLow
      exact CComp.CompInr v p hBase hTop hMod
        hTag' hv'
  | CompRef l =>
      exact CComp.CompRef l
  | CompBase b =>
      exact CComp.CompBase b

theorem comp_of_ccomp {nRegs : Nat} :
    ∀ {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
      {v : Flat.Val} {w : Nat},
      CComp fs scratch top hf ha v w →
        Comp ha v w := by
  intro fs scratch top hf ha v w hComp
  induction hComp with
  | CompProc l =>
      exact Comp.CompProc l (genLabel fs l)
  | CompUnit n =>
      exact Comp.CompUnit n
  | CompPair x y a _ _ _ hx hy ihx ihy =>
      exact Comp.CompPair x y a ihx ihy
  | CompInl v a _ _ _ hTag hv ih =>
      exact Comp.CompInl v a hTag ih
  | CompInr v a _ _ _ hTag hv ih =>
      exact Comp.CompInr v a hTag ih
  | CompRef l =>
      exact Comp.CompRef l (refAddr scratch l)
  | CompBase b =>
      exact Comp.CompBase b

theorem genProg_correct {nRegs : Nat} :
    ∀ (pr : Flat.Prog) (r1 : Flat.Result),
      Flat.evalPr pr r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.evalPr (genProg nRegs pr) = (h2, r2) ∧ CompR h2 r1 r2 := by
  sorry

end LeanCompiler.Untyped.CodegenCorrect
