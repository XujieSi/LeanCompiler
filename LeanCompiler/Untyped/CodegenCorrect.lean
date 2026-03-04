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

structure StateOk {nRegs : Nat}
    (fs : List Flat.Func) (scratch top : Nat) (hf : List Flat.Val) (sls : List (Option Flat.Val))
    (rs : Asm.Regs nRegs) (ha : Asm.Heap nRegs) : Prop where
  regsSize : rs.size = 4 + nRegs
  hptrEq : Asm.getReg rs (hptr nRegs) = top
  rptrEq : Asm.getReg rs (rptr nRegs) = refAddr scratch hf.length
  slotsLen : sls.length ≤ scratch
  heapBaseLeTop : heapBase scratch ≤ top
  topMod : top % 4 = 1
  slotsInv : SlotsOk fs scratch top hf sls rs ha
  heapInv : HeapOk fs scratch top hf ha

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

theorem regOfSlot_ne_tmp {nRegs : Nat} (f : Fin nRegs) :
    regOfSlot nRegs f ≠ tmp nRegs := by
  intro hEq
  have : (4 + f.1 : Nat) = 2 := by
    simpa [regOfSlot, tmp] using congrArg Fin.val hEq
  omega

theorem regOfSlot_ne_self {nRegs : Nat} (f : Fin nRegs) :
    regOfSlot nRegs f ≠ self nRegs := by
  intro hEq
  have : (4 + f.1 : Nat) = 3 := by
    simpa [regOfSlot, self] using congrArg Fin.val hEq
  omega

theorem stateOk_regsSize {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    rs.size = 4 + nRegs :=
  hState.regsSize

theorem stateOk_hptr {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    Asm.getReg rs (hptr nRegs) = top :=
  hState.hptrEq

theorem stateOk_rptr {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    Asm.getReg rs (rptr nRegs) = refAddr scratch hf.length :=
  hState.rptrEq

theorem stateOk_slotsLen {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    sls.length ≤ scratch :=
  hState.slotsLen

theorem stateOk_heapBase_le_top {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    heapBase scratch ≤ top :=
  hState.heapBaseLeTop

theorem stateOk_top_mod {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    top % 4 = 1 :=
  hState.topMod

theorem stateOk_slotsOk {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    SlotsOk fs scratch top hf sls rs ha :=
  hState.slotsInv

theorem stateOk_heapOk {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha) :
    HeapOk fs scratch top hf ha :=
  hState.heapInv

theorem get_slot_after_set_same {nRegs : Nat}
    (rs : Asm.Regs nRegs) (ha : Asm.Heap nRegs) (sl : Nat) (w : Nat)
    (hSize : rs.size = 4 + nRegs) :
    Asm.get
      (Asm.set rs ha (genSlotL nRegs sl) w).1
      (Asm.set rs ha (genSlotL nRegs sl) w).2
      (genSlotR nRegs sl) = w := by
  cases hsl : genSlot' nRegs sl with
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      simp [genSlotL, genSlotR, genSlot', hsl', Asm.set, Asm.get, Asm.heapSet,
        Asm.heapGet, Asm.lt_size_ensureHeapSize]
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      have hlt : (regOfSlot nRegs f).1 < rs.size := by
        simp [regOfSlot, hSize]
      have hGet : Asm.getReg (Asm.setReg rs (regOfSlot nRegs f) w) (regOfSlot nRegs f) = w :=
        Asm.getReg_setReg_eq rs (regOfSlot nRegs f) w hlt
      simpa [genSlotL, genSlotR, genSlot', hsl', Asm.set, Asm.get] using hGet

theorem get_slot_after_set_other {nRegs : Nat}
    (rs : Asm.Regs nRegs) (ha : Asm.Heap nRegs) (sl s : Nat) (w : Nat)
    (hNe : s ≠ sl) :
    Asm.get
      (Asm.set rs ha (genSlotL nRegs sl) w).1
      (Asm.set rs ha (genSlotL nRegs sl) w).2
      (genSlotR nRegs s) =
    Asm.get rs ha (genSlotR nRegs s) := by
  cases hsl : genSlot' nRegs sl with
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      cases hs : genSlot' nRegs s with
      | none =>
          have hs' : genSlotAux nRegs s = none := by
            simpa [genSlot'] using hs
          have hslGe : nRegs ≤ sl := genSlot'_none_ge hsl
          have hsGe : nRegs ≤ s := genSlot'_none_ge hs
          have hAddr : s - nRegs ≠ sl - nRegs := by
            omega
          simpa [genSlotL, genSlotR, genSlot', hsl', hs', Asm.set, Asm.get] using
            (Asm.heapGet_heapSet_ne (h := ha) (a := sl - nRegs) (b := s - nRegs) (v := w) hAddr)
      | some fs =>
          have hs' : genSlotAux nRegs s = some fs := by
            simpa [genSlot'] using hs
          simp [genSlotL, genSlotR, genSlot', hsl', hs', Asm.set, Asm.get]
  | some fsl =>
      have hsl' : genSlotAux nRegs sl = some fsl := by
        simpa [genSlot'] using hsl
      cases hs : genSlot' nRegs s with
      | none =>
          have hs' : genSlotAux nRegs s = none := by
            simpa [genSlot'] using hs
          simp [genSlotL, genSlotR, genSlot', hsl', hs', Asm.set, Asm.get]
      | some fs =>
          have hs' : genSlotAux nRegs s = some fs := by
            simpa [genSlot'] using hs
          have hRegNe : regOfSlot nRegs fs ≠ regOfSlot nRegs fsl := by
            intro hEq
            have hEqVal : (regOfSlot nRegs fs).1 = (regOfSlot nRegs fsl).1 :=
              congrArg Fin.val hEq
            have hsVal : fs.1 = s := genSlot'_some_val hs
            have hslVal : fsl.1 = sl := genSlot'_some_val hsl
            simp [regOfSlot] at hEqVal
            omega
          have hGet :
              Asm.getReg (Asm.setReg rs (regOfSlot nRegs fsl) w) (regOfSlot nRegs fs) =
                Asm.getReg rs (regOfSlot nRegs fs) :=
            Asm.getReg_setReg_ne rs (regOfSlot nRegs fsl) (regOfSlot nRegs fs) w
              (by simpa [eq_comm] using hRegNe)
          simpa [genSlotL, genSlotR, genSlot', hsl', hs', Asm.set, Asm.get] using hGet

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

theorem ccomp_after_setSlot {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {sl new : Nat} {v : Flat.Val} {w : Nat}
    (hSlot : sl < scratch)
    (hComp : CComp fs scratch top hf ha v w) :
    CComp fs scratch top hf (Asm.set rs ha (genSlotL nRegs sl) new).2 v w := by
  cases hsl : genSlot' nRegs sl with
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      simpa [genSlotL, genSlot', hsl', Asm.set] using hComp
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      have hLow : sl - nRegs < heapBase scratch :=
        slotAddr_lt_heapBase (nRegs := nRegs) (scratch := scratch) (sl := sl) hSlot
      simpa [genSlotL, genSlot', hsl', Asm.set] using
        (ccomp_heapSet_below_heapBase (a := sl - nRegs) (new := new) hLow hComp)

theorem slotsOk_after_setSlot {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {sl : Nat} {v : Flat.Val} {w : Nat}
    (hSlots : SlotsOk fs scratch top hf sls rs ha)
    (hSize : rs.size = 4 + nRegs)
    (hLt : sl < sls.length)
    (hSlot : sl < scratch)
    (hComp : CComp fs scratch top hf ha v w) :
    SlotsOk fs scratch top hf (Flat.updateAt sls sl (some v))
      (Asm.set rs ha (genSlotL nRegs sl) w).1
      (Asm.set rs ha (genSlotL nRegs sl) w).2 := by
  intro s v' hGet
  by_cases hEq : s = sl
  · subst s
    have hComp' :
        CComp fs scratch top hf (Asm.set rs ha (genSlotL nRegs sl) w).2 v w :=
      ccomp_after_setSlot (rs := rs) (sl := sl) (new := w) hSlot hComp
    have hGetSlot : Flat.get (Flat.updateAt sls sl (some v)) (.Slot sl) = some v :=
      Flat.get_updateAt_slot_eq_of_lt hLt
    rw [hGetSlot] at hGet
    cases hGet
    rw [get_slot_after_set_same (rs := rs) (ha := ha) (sl := sl) (w := w) hSize]
    exact hComp'
  · have hGetOld :
        Flat.get (Flat.updateAt sls sl (some v)) (.Slot s) = Flat.get sls (.Slot s) :=
      Flat.get_updateAt_slot_ne (slots := sls) (n := s) (m := sl) (v := some v) hEq
    have hOld : Flat.get sls (.Slot s) = some v' := by
      rw [← hGetOld]
      exact hGet
    have hCompOld : CComp fs scratch top hf ha v' (Asm.get rs ha (genSlotR nRegs s)) :=
      hSlots s v' hOld
    have hCompOld' :
        CComp fs scratch top hf (Asm.set rs ha (genSlotL nRegs sl) w).2 v'
          (Asm.get rs ha (genSlotR nRegs s)) :=
      ccomp_after_setSlot (rs := rs) (sl := sl) (new := w) hSlot hCompOld
    rw [get_slot_after_set_other (rs := rs) (ha := ha) (sl := sl) (s := s) (w := w) hEq]
    exact hCompOld'

theorem heapOk_after_setSlot {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {sl new : Nat}
    (hHeap : HeapOk fs scratch top hf ha)
    (hSlot : sl < scratch) :
    HeapOk fs scratch top hf (Asm.set rs ha (genSlotL nRegs sl) new).2 := by
  intro l v hLookup
  cases hsl : genSlot' nRegs sl with
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      simpa [genSlotL, genSlot', hsl', Asm.set] using hHeap l v hLookup
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      have hAddrNe : sl - nRegs ≠ refAddr scratch l :=
        slotAddr_ne_refAddr (nRegs := nRegs) (scratch := scratch) (sl := sl) (l := l) hSlot
      rw [show (Asm.set rs ha (genSlotL nRegs sl) new).2 = Asm.heapSet ha (sl - nRegs) new by
        simp [genSlotL, genSlot', hsl', Asm.set]]
      rw [Asm.heapGet_heapSet_ne (h := ha) (a := sl - nRegs) (b := refAddr scratch l) (v := new)
        (by simpa [eq_comm] using hAddrNe)]
      simpa [genSlotL, genSlot', hsl', Asm.set] using
        (ccomp_after_setSlot (rs := rs) (sl := sl) (new := new) hSlot (hHeap l v hLookup))

theorem stateOk_after_setSlot {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {sl : Nat} {v : Flat.Val} {w : Nat}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hLt : sl < sls.length)
    (hComp : CComp fs scratch top hf ha v w) :
    StateOk fs scratch top hf (Flat.updateAt sls sl (some v))
      (Asm.set rs ha (genSlotL nRegs sl) w).1
      (Asm.set rs ha (genSlotL nRegs sl) w).2 := by
  have hSlot : sl < scratch := Nat.lt_of_lt_of_le hLt (stateOk_slotsLen hState)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hsl : genSlot' nRegs sl with
    | some f =>
        have hsl' : genSlotAux nRegs sl = some f := by
          simpa [genSlot'] using hsl
        rw [show (Asm.set rs ha (genSlotL nRegs sl) w).1 = Asm.setReg rs (regOfSlot nRegs f) w by
          simp [genSlotL, genSlot', hsl', Asm.set]]
        rw [Asm.setReg_size]
        exact stateOk_regsSize hState
    | none =>
        have hsl' : genSlotAux nRegs sl = none := by
          simpa [genSlot'] using hsl
        simpa [genSlotL, genSlot', hsl', Asm.set] using stateOk_regsSize hState
  · cases hsl : genSlot' nRegs sl with
    | some f =>
        have hsl' : genSlotAux nRegs sl = some f := by
          simpa [genSlot'] using hsl
        rw [show (Asm.set rs ha (genSlotL nRegs sl) w).1 = Asm.setReg rs (regOfSlot nRegs f) w by
          simp [genSlotL, genSlot', hsl', Asm.set]]
        rw [Asm.getReg_setReg_ne (rs := rs) (r := regOfSlot nRegs f) (s := hptr nRegs) (v := w)
          (by simpa [eq_comm] using regOfSlot_ne_hptr f)]
        exact stateOk_hptr hState
    | none =>
        have hsl' : genSlotAux nRegs sl = none := by
          simpa [genSlot'] using hsl
        simpa [genSlotL, genSlot', hsl', Asm.set] using stateOk_hptr hState
  · cases hsl : genSlot' nRegs sl with
    | some f =>
        have hsl' : genSlotAux nRegs sl = some f := by
          simpa [genSlot'] using hsl
        rw [show (Asm.set rs ha (genSlotL nRegs sl) w).1 = Asm.setReg rs (regOfSlot nRegs f) w by
          simp [genSlotL, genSlot', hsl', Asm.set]]
        rw [Asm.getReg_setReg_ne (rs := rs) (r := regOfSlot nRegs f) (s := rptr nRegs) (v := w)
          (by simpa [eq_comm] using regOfSlot_ne_rptr f)]
        exact stateOk_rptr hState
    | none =>
        have hsl' : genSlotAux nRegs sl = none := by
          simpa [genSlot'] using hsl
        simpa [genSlotL, genSlot', hsl', Asm.set] using stateOk_rptr hState
  · simpa [Flat.updateAt_length] using stateOk_slotsLen hState
  · exact stateOk_heapBase_le_top hState
  · exact stateOk_top_mod hState
  · exact slotsOk_after_setSlot
      (hSlots := stateOk_slotsOk hState)
      (hSize := stateOk_regsSize hState)
      (hLt := hLt) (hSlot := hSlot) hComp
  · exact heapOk_after_setSlot
      (hHeap := stateOk_heapOk hState)
      (hSlot := hSlot)

theorem heapGet_after_setSlot_refAddr {nRegs : Nat}
    {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {scratch sl new l : Nat}
    (hSlot : sl < scratch) :
    Asm.heapGet (Asm.set rs ha (genSlotL nRegs sl) new).2 (refAddr scratch l) =
      Asm.heapGet ha (refAddr scratch l) := by
  cases hsl : genSlot' nRegs sl with
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      simp [genSlotL, genSlot', hsl', Asm.set]
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      have hAddrNe : sl - nRegs ≠ refAddr scratch l :=
        slotAddr_ne_refAddr (nRegs := nRegs) (scratch := scratch) (sl := sl) (l := l) hSlot
      rw [show (Asm.set rs ha (genSlotL nRegs sl) new).2 = Asm.heapSet ha (sl - nRegs) new by
        simp [genSlotL, genSlot', hsl', Asm.set]]
      simpa using
        (Asm.heapGet_heapSet_ne
          (h := ha) (a := sl - nRegs) (b := refAddr scratch l) (v := new) hAddrNe.symm)

theorem regsSize_after_setSlot {nRegs : Nat}
    {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs} {sl w : Nat} :
    (Asm.set rs ha (genSlotL nRegs sl) w).1.size = rs.size := by
  cases hsl : genSlot' nRegs sl with
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      rw [show (Asm.set rs ha (genSlotL nRegs sl) w).1 = Asm.setReg rs (regOfSlot nRegs f) w by
        simp [genSlotL, genSlot', hsl', Asm.set]]
      rw [Asm.setReg_size]
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      simp [genSlotL, genSlot', hsl', Asm.set]

theorem hptr_after_setSlot {nRegs : Nat}
    {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs} {sl w : Nat} :
    Asm.getReg (Asm.set rs ha (genSlotL nRegs sl) w).1 (hptr nRegs) =
      Asm.getReg rs (hptr nRegs) := by
  cases hsl : genSlot' nRegs sl with
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      rw [show (Asm.set rs ha (genSlotL nRegs sl) w).1 = Asm.setReg rs (regOfSlot nRegs f) w by
        simp [genSlotL, genSlot', hsl', Asm.set]]
      rw [Asm.getReg_setReg_ne (rs := rs) (r := regOfSlot nRegs f) (s := hptr nRegs) (v := w)
        (by simpa [eq_comm] using regOfSlot_ne_hptr f)]
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      simp [genSlotL, genSlot', hsl', Asm.set]

theorem rptr_after_setSlot {nRegs : Nat}
    {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs} {sl w : Nat} :
    Asm.getReg (Asm.set rs ha (genSlotL nRegs sl) w).1 (rptr nRegs) =
      Asm.getReg rs (rptr nRegs) := by
  cases hsl : genSlot' nRegs sl with
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      rw [show (Asm.set rs ha (genSlotL nRegs sl) w).1 = Asm.setReg rs (regOfSlot nRegs f) w by
        simp [genSlotL, genSlot', hsl', Asm.set]]
      rw [Asm.getReg_setReg_ne (rs := rs) (r := regOfSlot nRegs f) (s := rptr nRegs) (v := w)
        (by simpa [eq_comm] using regOfSlot_ne_rptr f)]
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      simp [genSlotL, genSlot', hsl', Asm.set]

theorem tmp_after_setSlot {nRegs : Nat}
    {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs} {sl w : Nat} :
    Asm.getReg (Asm.set rs ha (genSlotL nRegs sl) w).1 (tmp nRegs) =
      Asm.getReg rs (tmp nRegs) := by
  cases hsl : genSlot' nRegs sl with
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      rw [show (Asm.set rs ha (genSlotL nRegs sl) w).1 = Asm.setReg rs (regOfSlot nRegs f) w by
        simp [genSlotL, genSlot', hsl', Asm.set]]
      rw [Asm.getReg_setReg_ne (rs := rs) (r := regOfSlot nRegs f) (s := tmp nRegs) (v := w)
        (by simpa [eq_comm] using regOfSlot_ne_tmp f)]
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      simp [genSlotL, genSlot', hsl', Asm.set]

theorem self_after_setSlot {nRegs : Nat}
    {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs} {sl w : Nat} :
    Asm.getReg (Asm.set rs ha (genSlotL nRegs sl) w).1 (self nRegs) =
      Asm.getReg rs (self nRegs) := by
  cases hsl : genSlot' nRegs sl with
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      rw [show (Asm.set rs ha (genSlotL nRegs sl) w).1 = Asm.setReg rs (regOfSlot nRegs f) w by
        simp [genSlotL, genSlot', hsl', Asm.set]]
      rw [Asm.getReg_setReg_ne (rs := rs) (r := regOfSlot nRegs f) (s := self nRegs) (v := w)
        (by simpa [eq_comm] using regOfSlot_ne_self f)]
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      simp [genSlotL, genSlot', hsl', Asm.set]

theorem slotsOk_after_logical_setSlot {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {sl : Nat} {v : Flat.Val}
    (hSlots : SlotsOk fs scratch top hf sls rs ha)
    (hLt : sl < sls.length)
    (hComp : CComp fs scratch top hf ha v (Asm.get rs ha (genSlotR nRegs sl))) :
    SlotsOk fs scratch top hf (Flat.updateAt sls sl (some v)) rs ha := by
  intro s v' hGet
  by_cases hEq : s = sl
  · subst s
    have hGetSlot : Flat.get (Flat.updateAt sls sl (some v)) (.Slot sl) = some v :=
      Flat.get_updateAt_slot_eq_of_lt hLt
    rw [hGetSlot] at hGet
    cases hGet
    exact hComp
  · have hGetOld :
        Flat.get (Flat.updateAt sls sl (some v)) (.Slot s) = Flat.get sls (.Slot s) :=
      Flat.get_updateAt_slot_ne (slots := sls) (n := s) (m := sl) (v := some v) hEq
    have hOld : Flat.get sls (.Slot s) = some v' := by
      rw [← hGetOld]
      exact hGet
    exact hSlots s v' hOld

theorem stateOk_after_logical_setSlot {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {sl : Nat} {v : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hLt : sl < sls.length)
    (hComp : CComp fs scratch top hf ha v (Asm.get rs ha (genSlotR nRegs sl))) :
    StateOk fs scratch top hf (Flat.updateAt sls sl (some v)) rs ha := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stateOk_regsSize hState
  · exact stateOk_hptr hState
  · exact stateOk_rptr hState
  · simpa using stateOk_slotsLen hState
  · exact stateOk_heapBase_le_top hState
  · exact stateOk_top_mod hState
  · exact slotsOk_after_logical_setSlot
      (hSlots := stateOk_slotsOk hState)
      (hLt := hLt) hComp
  · exact stateOk_heapOk hState

theorem slotsOk_after_setTmp {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hSlots : SlotsOk fs scratch top hf sls rs ha)
    (w : Nat) :
    SlotsOk fs scratch top hf sls (Asm.setReg rs (tmp nRegs) w) ha := by
  intro sl v hGet
  cases hsl : genSlot' nRegs sl with
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      simpa [genSlotR, genSlot', hsl', Asm.get] using hSlots sl v hGet
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      have hNe : regOfSlot nRegs f ≠ tmp nRegs := regOfSlot_ne_tmp f
      rw [show Asm.get (Asm.setReg rs (tmp nRegs) w) ha (genSlotR nRegs sl) =
          Asm.getReg (Asm.setReg rs (tmp nRegs) w) (regOfSlot nRegs f) by
            simp [genSlotR, genSlot', hsl', Asm.get]]
      rw [Asm.getReg_setReg_ne (rs := rs) (r := tmp nRegs) (s := regOfSlot nRegs f) (v := w)
        (by simpa [eq_comm] using hNe)]
      simpa [genSlotR, genSlot', hsl', Asm.get] using hSlots sl v hGet

theorem stateOk_after_setTmp {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha)
    (w : Nat) :
    StateOk fs scratch top hf sls (Asm.setReg rs (tmp nRegs) w) ha := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Asm.setReg_size]
    exact stateOk_regsSize hState
  · rw [Asm.getReg_setReg_ne (rs := rs) (r := tmp nRegs) (s := hptr nRegs) (v := w) (by
      intro hEq
      have : (2 : Nat) = 0 := by
        simpa [tmp, hptr] using congrArg Fin.val hEq
      omega)]
    exact stateOk_hptr hState
  · rw [Asm.getReg_setReg_ne (rs := rs) (r := tmp nRegs) (s := rptr nRegs) (v := w) (by
      intro hEq
      have : (2 : Nat) = 1 := by
        simpa [tmp, rptr] using congrArg Fin.val hEq
      omega)]
    exact stateOk_rptr hState
  · exact stateOk_slotsLen hState
  · exact stateOk_heapBase_le_top hState
  · exact stateOk_top_mod hState
  · exact slotsOk_after_setTmp (hSlots := stateOk_slotsOk hState) w
  · exact stateOk_heapOk hState

theorem get_genVar_after_setTmp {nRegs : Nat}
    {fs : List Flat.Func} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {x : Flat.Var} {w : Nat} :
    Asm.get (Asm.setReg rs (tmp nRegs) w) ha (genVar nRegs fs x) =
      Asm.get rs ha (genVar nRegs fs x) := by
  cases x with
  | FuncVar l =>
      simp [genVar, Asm.get]
  | Slot sl =>
      cases hsl : genSlot' nRegs sl with
      | none =>
          have hsl' : genSlotAux nRegs sl = none := by
            simpa [genSlot'] using hsl
          simp [genVar, genSlotR, genSlot', hsl', Asm.get]
      | some f =>
          have hsl' : genSlotAux nRegs sl = some f := by
            simpa [genSlot'] using hsl
          have hNe : regOfSlot nRegs f ≠ tmp nRegs := by
            exact regOfSlot_ne_tmp (nRegs := nRegs) f
          rw [show Asm.get (Asm.setReg rs (tmp nRegs) w) ha (genVar nRegs fs (.Slot sl)) =
              Asm.getReg (Asm.setReg rs (tmp nRegs) w) (regOfSlot nRegs f) by
                simp [genVar, genSlotR, genSlot', hsl', Asm.get]]
          rw [Asm.getReg_setReg_ne (rs := rs) (r := tmp nRegs) (s := regOfSlot nRegs f) (v := w)
            (by simpa [eq_comm] using hNe)]
          simp [genVar, genSlotR, genSlot', hsl', Asm.get]

theorem slotsOk_after_setSelf {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hSlots : SlotsOk fs scratch top hf sls rs ha)
    (w : Nat) :
    SlotsOk fs scratch top hf sls (Asm.setReg rs (self nRegs) w) ha := by
  intro sl v hGet
  cases hsl : genSlot' nRegs sl with
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      simpa [genSlotR, genSlot', hsl', Asm.get] using hSlots sl v hGet
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      have hNe : regOfSlot nRegs f ≠ self nRegs := by
        intro hEq
        have : (4 + f.1 : Nat) = 3 := by
          simpa [regOfSlot, self] using congrArg Fin.val hEq
        omega
      rw [show Asm.get (Asm.setReg rs (self nRegs) w) ha (genSlotR nRegs sl) =
          Asm.getReg (Asm.setReg rs (self nRegs) w) (regOfSlot nRegs f) by
            simp [genSlotR, genSlot', hsl', Asm.get]]
      rw [Asm.getReg_setReg_ne (rs := rs) (r := self nRegs) (s := regOfSlot nRegs f) (v := w)
        (by simpa [eq_comm] using hNe)]
      simpa [genSlotR, genSlot', hsl', Asm.get] using hSlots sl v hGet

theorem stateOk_after_setSelf {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha)
    (w : Nat) :
    StateOk fs scratch top hf sls (Asm.setReg rs (self nRegs) w) ha := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Asm.setReg_size]
    exact stateOk_regsSize hState
  · rw [Asm.getReg_setReg_ne (rs := rs) (r := self nRegs) (s := hptr nRegs) (v := w) (by
      intro hEq
      have : (3 : Nat) = 0 := by
        simpa [self, hptr] using congrArg Fin.val hEq
      omega)]
    exact stateOk_hptr hState
  · rw [Asm.getReg_setReg_ne (rs := rs) (r := self nRegs) (s := rptr nRegs) (v := w) (by
      intro hEq
      have : (3 : Nat) = 1 := by
        simpa [self, rptr] using congrArg Fin.val hEq
      omega)]
    exact stateOk_rptr hState
  · exact stateOk_slotsLen hState
  · exact stateOk_heapBase_le_top hState
  · exact stateOk_top_mod hState
  · exact slotsOk_after_setSelf (hSlots := stateOk_slotsOk hState) w
  · exact stateOk_heapOk hState

theorem get_genVar_after_setSelf {nRegs : Nat}
    {fs : List Flat.Func} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {x : Flat.Var} {w : Nat} :
    Asm.get (Asm.setReg rs (self nRegs) w) ha (genVar nRegs fs x) =
      Asm.get rs ha (genVar nRegs fs x) := by
  cases x with
  | FuncVar l =>
      simp [genVar, Asm.get]
  | Slot sl =>
      cases hsl : genSlot' nRegs sl with
      | none =>
          have hsl' : genSlotAux nRegs sl = none := by
            simpa [genSlot'] using hsl
          simp [genVar, genSlotR, genSlot', hsl', Asm.get]
      | some f =>
          have hsl' : genSlotAux nRegs sl = some f := by
            simpa [genSlot'] using hsl
          have hNe : regOfSlot nRegs f ≠ self nRegs := by
            intro hEq
            have : (4 + f.1 : Nat) = 3 := by
              simpa [regOfSlot, self] using congrArg Fin.val hEq
            omega
          rw [show Asm.get (Asm.setReg rs (self nRegs) w) ha (genVar nRegs fs (.Slot sl)) =
              Asm.getReg (Asm.setReg rs (self nRegs) w) (regOfSlot nRegs f) by
                simp [genVar, genSlotR, genSlot', hsl', Asm.get]]
          rw [Asm.getReg_setReg_ne (rs := rs) (r := self nRegs) (s := regOfSlot nRegs f) (v := w)
            (by simpa [eq_comm] using hNe)]
          simp [genVar, genSlotR, genSlot', hsl', Asm.get]

theorem ccomp_increase_top {nRegs : Nat} :
    ∀ {fs : List Flat.Func} {scratch top top' : Nat} {hf : List Flat.Val}
      {ha : Asm.Heap nRegs} {v : Flat.Val} {w : Nat},
      top ≤ top' →
      CComp fs scratch top hf ha v w →
      CComp fs scratch top' hf ha v w := by
  intro fs scratch top top' hf ha v w hLe hComp
  induction hComp with
  | CompProc l =>
      exact CComp.CompProc l
  | CompUnit n =>
      exact CComp.CompUnit n
  | CompPair x y a hBase hTop hMod hx hy ihx ihy =>
      exact CComp.CompPair x y a hBase (Nat.lt_of_lt_of_le hTop hLe) hMod ihx ihy
  | CompInl v a hBase hTop hMod hTag hv ih =>
      exact CComp.CompInl v a hBase (Nat.lt_of_lt_of_le hTop hLe) hMod hTag ih
  | CompInr v a hBase hTop hMod hTag hv ih =>
      exact CComp.CompInr v a hBase (Nat.lt_of_lt_of_le hTop hLe) hMod hTag ih
  | CompRef l =>
      exact CComp.CompRef l
  | CompBase b =>
      exact CComp.CompBase b

theorem slotsOk_increase_top {nRegs : Nat}
    {fs : List Flat.Func} {scratch top top' : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hSlots : SlotsOk fs scratch top hf sls rs ha)
    (hLe : top ≤ top') :
    SlotsOk fs scratch top' hf sls rs ha := by
  intro sl v hGet
  exact ccomp_increase_top hLe (hSlots sl v hGet)

theorem heapOk_increase_top {nRegs : Nat}
    {fs : List Flat.Func} {scratch top top' : Nat} {hf : List Flat.Val}
    {ha : Asm.Heap nRegs}
    (hHeap : HeapOk fs scratch top hf ha)
    (hLe : top ≤ top') :
    HeapOk fs scratch top' hf ha := by
  intro l v hLookup
  exact ccomp_increase_top hLe (hHeap l v hLookup)

theorem ccomp_heapSet_ge_top {nRegs : Nat} :
    ∀ {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
      {v : Flat.Val} {w a new : Nat},
      top ≤ a →
      CComp fs scratch top hf ha v w →
      CComp fs scratch top hf (Asm.heapSet ha a new) v w := by
  intro fs scratch top hf ha v w a new hGe hComp
  induction hComp generalizing a new with
  | CompProc l =>
      exact CComp.CompProc l
  | CompUnit n =>
      exact CComp.CompUnit n
  | CompPair x y p hBase hTop hMod hx hy ihx ihy =>
      have hp : p ≠ a := by omega
      have hp1 : p + 1 ≠ a := by omega
      have hx' :
          CComp fs scratch top hf (Asm.heapSet ha a new) x
            (Asm.heapGet (Asm.heapSet ha a new) p) := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p) (v := new) hp]
        exact ihx (a := a) (new := new) hGe
      have hy' :
          CComp fs scratch top hf (Asm.heapSet ha a new) y
            (Asm.heapGet (Asm.heapSet ha a new) (p + 1)) := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p + 1) (v := new) hp1]
        exact ihy (a := a) (new := new) hGe
      exact CComp.CompPair x y p hBase hTop hMod hx' hy'
  | CompInl v p hBase hTop hMod hTag hv ih =>
      have hp : p ≠ a := by omega
      have hp1 : p + 1 ≠ a := by omega
      have hTag' : Asm.heapGet (Asm.heapSet ha a new) p = 0 := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p) (v := new) hp]
        exact hTag
      have hv' :
          CComp fs scratch top hf (Asm.heapSet ha a new) v
            (Asm.heapGet (Asm.heapSet ha a new) (p + 1)) := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p + 1) (v := new) hp1]
        exact ih (a := a) (new := new) hGe
      exact CComp.CompInl v p hBase hTop hMod hTag' hv'
  | CompInr v p hBase hTop hMod hTag hv ih =>
      have hp : p ≠ a := by omega
      have hp1 : p + 1 ≠ a := by omega
      have hTag' : Asm.heapGet (Asm.heapSet ha a new) p = 1 := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p) (v := new) hp]
        exact hTag
      have hv' :
          CComp fs scratch top hf (Asm.heapSet ha a new) v
            (Asm.heapGet (Asm.heapSet ha a new) (p + 1)) := by
        rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := p + 1) (v := new) hp1]
        exact ih (a := a) (new := new) hGe
      exact CComp.CompInr v p hBase hTop hMod hTag' hv'
  | CompRef l =>
      exact CComp.CompRef l
  | CompBase b =>
      exact CComp.CompBase b

theorem get_slot_after_heapSet_above_heapBase {nRegs : Nat}
    {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs} {scratch sl a : Nat} {new : Nat}
    (hSlot : sl < scratch)
    (hHeap : heapBase scratch ≤ a) :
    Asm.get rs (Asm.heapSet ha a new) (genSlotR nRegs sl) =
      Asm.get rs ha (genSlotR nRegs sl) := by
  cases hsl : genSlot' nRegs sl with
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      simp [genSlotR, genSlot', hsl', Asm.get]
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      have hAddrNe : sl - nRegs ≠ a :=
        slotAddr_ne_heapAddr (nRegs := nRegs) (scratch := scratch) (sl := sl) (a := a) hSlot hHeap
      simpa [genSlotR, genSlot', hsl', Asm.get] using
        (Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := sl - nRegs) (v := new) hAddrNe)

theorem get_genVar_after_heapSet_above_heapBase {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {x : Flat.Var} {v : Flat.Val} {a new : Nat}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hGet : Flat.get sls x = some v)
    (hHeap : heapBase scratch ≤ a) :
    Asm.get rs (Asm.heapSet ha a new) (genVar nRegs fs x) =
      Asm.get rs ha (genVar nRegs fs x) := by
  cases x with
  | FuncVar l =>
      simp [genVar, Asm.get]
  | Slot sl =>
      have hLookup : Flat.lookup? sls sl = some (some v) := by
        cases hslot : Flat.lookup? sls sl with
        | none =>
            simp [Flat.get, hslot] at hGet
        | some ov =>
            cases ov with
            | none =>
                simp [Flat.get, hslot] at hGet
            | some v0 =>
                simp [Flat.get, hslot] at hGet
                cases hGet
                rfl
      have hLtSlots : sl < sls.length :=
        LeanCompiler.Untyped.TailList.lookup?_some_lt hLookup
      have hLtScratch : sl < scratch :=
        Nat.lt_of_lt_of_le hLtSlots (stateOk_slotsLen hState)
      simpa [genVar] using
        (get_slot_after_heapSet_above_heapBase
          (rs := rs) (ha := ha) (scratch := scratch) (sl := sl) (a := a) (new := new)
          hLtScratch hHeap)

theorem stateOk_after_heapSet_nonref {nRegs : Nat}
    {fs : List Flat.Func} {scratch top a : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs} {new : Nat}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hGe : top ≤ a)
    (hNonRef : a % 4 ≠ 0) :
    StateOk fs scratch top hf sls rs (Asm.heapSet ha a new) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stateOk_regsSize hState
  · exact stateOk_hptr hState
  · exact stateOk_rptr hState
  · exact stateOk_slotsLen hState
  · exact stateOk_heapBase_le_top hState
  · exact stateOk_top_mod hState
  · intro sl v hGet
    have hLookup : Flat.lookup? sls sl = some (some v) := by
      cases hslot : Flat.lookup? sls sl with
      | none =>
          simp [Flat.get, hslot] at hGet
      | some ov =>
          cases ov with
          | none =>
              simp [Flat.get, hslot] at hGet
          | some v0 =>
              simp [Flat.get, hslot] at hGet
              cases hGet
              rfl
    have hLtSlots : sl < sls.length :=
      LeanCompiler.Untyped.TailList.lookup?_some_lt hLookup
    have hLtScratch : sl < scratch :=
      Nat.lt_of_lt_of_le hLtSlots (stateOk_slotsLen hState)
    have hCompOld : CComp fs scratch top hf ha v (Asm.get rs ha (genSlotR nRegs sl)) :=
      stateOk_slotsOk hState sl v hGet
    have hCompNew :
        CComp fs scratch top hf (Asm.heapSet ha a new) v (Asm.get rs ha (genSlotR nRegs sl)) :=
      ccomp_heapSet_ge_top (a := a) (new := new) hGe hCompOld
    rw [get_slot_after_heapSet_above_heapBase
      (rs := rs) (ha := ha) (scratch := scratch) (sl := sl) (a := a) (new := new) hLtScratch
      (Nat.le_trans (stateOk_heapBase_le_top hState) hGe)]
    exact hCompNew
  · intro l v hLookup
    have hCompOld :
        CComp fs scratch top hf ha v (Asm.heapGet ha (refAddr scratch l)) :=
      stateOk_heapOk hState l v hLookup
    have hCompNew :
        CComp fs scratch top hf (Asm.heapSet ha a new) v (Asm.heapGet ha (refAddr scratch l)) :=
      ccomp_heapSet_ge_top (a := a) (new := new) hGe hCompOld
    have hAddrNe : refAddr scratch l ≠ a := by
      have hRefMod : refAddr scratch l % 4 = 0 := refAddr_mod scratch l
      omega
    rw [Asm.heapGet_heapSet_ne (h := ha) (a := a) (b := refAddr scratch l) (v := new) hAddrNe]
    exact hCompNew

theorem slotsOk_after_setHptr {nRegs : Nat}
    {fs : List Flat.Func} {scratch top top' : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hSlots : SlotsOk fs scratch top hf sls rs ha)
    (hLe : top ≤ top') :
    SlotsOk fs scratch top' hf sls (Asm.setReg rs (hptr nRegs) top') ha := by
  intro sl v hGet
  have hCompOld : CComp fs scratch top hf ha v (Asm.get rs ha (genSlotR nRegs sl)) :=
    hSlots sl v hGet
  have hCompTop : CComp fs scratch top' hf ha v (Asm.get rs ha (genSlotR nRegs sl)) :=
    ccomp_increase_top hLe hCompOld
  cases hsl : genSlot' nRegs sl with
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      simpa [genSlotR, genSlot', hsl', Asm.get] using hCompTop
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      have hNe : regOfSlot nRegs f ≠ hptr nRegs := regOfSlot_ne_hptr f
      rw [show Asm.get (Asm.setReg rs (hptr nRegs) top') ha (genSlotR nRegs sl) =
          Asm.getReg (Asm.setReg rs (hptr nRegs) top') (regOfSlot nRegs f) by
            simp [genSlotR, genSlot', hsl', Asm.get]]
      rw [Asm.getReg_setReg_ne (rs := rs) (r := hptr nRegs) (s := regOfSlot nRegs f) (v := top')
        (by simpa [eq_comm] using hNe)]
      simpa [genSlotR, genSlot', hsl', Asm.get] using hCompTop

theorem slotsOk_after_setRptr {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hSlots : SlotsOk fs scratch top hf sls rs ha)
    (w : Nat) :
    SlotsOk fs scratch top hf sls (Asm.setReg rs (rptr nRegs) w) ha := by
  intro sl v hGet
  have hCompOld : CComp fs scratch top hf ha v (Asm.get rs ha (genSlotR nRegs sl)) :=
    hSlots sl v hGet
  cases hsl : genSlot' nRegs sl with
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      simpa [genSlotR, genSlot', hsl', Asm.get] using hCompOld
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      have hNe : regOfSlot nRegs f ≠ rptr nRegs := regOfSlot_ne_rptr f
      rw [show Asm.get (Asm.setReg rs (rptr nRegs) w) ha (genSlotR nRegs sl) =
          Asm.getReg (Asm.setReg rs (rptr nRegs) w) (regOfSlot nRegs f) by
            simp [genSlotR, genSlot', hsl', Asm.get]]
      rw [Asm.getReg_setReg_ne (rs := rs) (r := rptr nRegs) (s := regOfSlot nRegs f) (v := w)
        (by simpa [eq_comm] using hNe)]
      simpa [genSlotR, genSlot', hsl', Asm.get] using hCompOld

theorem stateOk_after_setHptr {nRegs : Nat}
    {fs : List Flat.Func} {scratch top top' : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hLe : top ≤ top')
    (hMod : top' % 4 = 1) :
    StateOk fs scratch top' hf sls (Asm.setReg rs (hptr nRegs) top') ha := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Asm.setReg_size]
    exact stateOk_regsSize hState
  · exact Asm.getReg_setReg_eq
      (rs := rs) (r := hptr nRegs) (v := top') (by
        simpa [hptr, stateOk_regsSize hState] using (show 0 < rs.size by
          rw [stateOk_regsSize hState]
          omega))
  · rw [Asm.getReg_setReg_ne (rs := rs) (r := hptr nRegs) (s := rptr nRegs) (v := top') (by
      intro hEq
      have : (0 : Nat) = 1 := by
        simpa [hptr, rptr] using congrArg Fin.val hEq
      omega)]
    exact stateOk_rptr hState
  · exact stateOk_slotsLen hState
  · exact Nat.le_trans (stateOk_heapBase_le_top hState) hLe
  · exact hMod
  · exact slotsOk_after_setHptr (hSlots := stateOk_slotsOk hState) hLe
  · exact heapOk_increase_top (hHeap := stateOk_heapOk hState) hLe

theorem slotsOk_after_setSlot_at_top {nRegs : Nat}
    {fs : List Flat.Func} {scratch top top' : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {sl : Nat} {v : Flat.Val} {w : Nat}
    (hSlots : SlotsOk fs scratch top hf sls rs ha)
    (hSize : rs.size = 4 + nRegs)
    (hLt : sl < sls.length)
    (hSlot : sl < scratch)
    (hTopLe : top ≤ top')
    (hComp : CComp fs scratch top' hf ha v w) :
    SlotsOk fs scratch top' hf (Flat.updateAt sls sl (some v))
      (Asm.set rs ha (genSlotL nRegs sl) w).1
      (Asm.set rs ha (genSlotL nRegs sl) w).2 := by
  intro s v' hGet
  by_cases hEq : s = sl
  · subst s
    have hComp' :
        CComp fs scratch top' (hf := hf) (Asm.set rs ha (genSlotL nRegs sl) w).2 v w :=
      ccomp_after_setSlot (rs := rs) (sl := sl) (new := w) hSlot hComp
    have hGetSlot : Flat.get (Flat.updateAt sls sl (some v)) (.Slot sl) = some v :=
      Flat.get_updateAt_slot_eq_of_lt hLt
    rw [hGetSlot] at hGet
    cases hGet
    rw [get_slot_after_set_same (rs := rs) (ha := ha) (sl := sl) (w := w) hSize]
    exact hComp'
  · have hGetOld :
        Flat.get (Flat.updateAt sls sl (some v)) (.Slot s) = Flat.get sls (.Slot s) :=
      Flat.get_updateAt_slot_ne (slots := sls) (n := s) (m := sl) (v := some v) hEq
    have hOld : Flat.get sls (.Slot s) = some v' := by
      rw [← hGetOld]
      exact hGet
    have hCompOld : CComp fs scratch top hf ha v' (Asm.get rs ha (genSlotR nRegs s)) :=
      hSlots s v' hOld
    have hCompTop :
        CComp fs scratch top' hf ha v' (Asm.get rs ha (genSlotR nRegs s)) :=
      ccomp_increase_top hTopLe hCompOld
    have hCompOld' :
        CComp fs scratch top' hf (Asm.set rs ha (genSlotL nRegs sl) w).2 v'
          (Asm.get rs ha (genSlotR nRegs s)) :=
      ccomp_after_setSlot (rs := rs) (sl := sl) (new := w) hSlot hCompTop
    rw [get_slot_after_set_other (rs := rs) (ha := ha) (sl := sl) (s := s) (w := w) hEq]
    exact hCompOld'

theorem stateOk_after_genPrimop_unit {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {sl : Nat}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hLt : sl < sls.length) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs sl) .Unit)).2.2 = none ∧
    StateOk fs scratch top hf (Flat.updateAt sls sl (some .VUnit))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs sl) .Unit)).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs sl) .Unit)).2.1 := by
  constructor
  · simp [genPrimop, Asm.evalIs]
  · simpa [genPrimop, Asm.evalIs] using
      (stateOk_after_logical_setSlot
        (hState := hState) (hLt := hLt) (CComp.CompUnit _))

theorem stateOk_after_genPrimop_const {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {sl : Nat} {b : LeanCompiler.Untyped.Base.Base}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hLt : sl < sls.length) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs sl) (.Const b))).2.2 = none ∧
    StateOk fs scratch top hf (Flat.updateAt sls sl (some (.VBase b)))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs sl) (.Const b))).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs sl) (.Const b))).2.1 := by
  constructor
  · simp [genPrimop, Asm.evalIs]
  · simpa [genPrimop, Asm.evalIs, Asm.evalI, Asm.set] using
      (stateOk_after_setSlot
        (hState := hState) (hLt := hLt) (CComp.CompBase b))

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

theorem ccomp_ref_eq {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {l w : Nat}
    (hComp : CComp fs scratch top hf ha (.VRef l) w) :
    w = refAddr scratch l := by
  cases hComp
  rfl

theorem ccomp_base_eq {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {b : LeanCompiler.Untyped.Base.Base} {w : Nat}
    (hComp : CComp fs scratch top hf ha (.VBase b) w) :
    w = LeanCompiler.Untyped.Base.encode b := by
  cases hComp
  rfl

theorem ccomp_proc_eq {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {l w : Nat}
    (hComp : CComp fs scratch top hf ha (.VProc l) w) :
    w = genLabel fs l := by
  cases hComp
  rfl

theorem ccomp_pair_left {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {v1 v2 : Flat.Val} {a : Nat}
    (hComp : CComp fs scratch top hf ha (.VPair v1 v2) a) :
    CComp fs scratch top hf ha v1 (Asm.heapGet ha a) := by
  cases hComp with
  | CompPair _ _ _ _ _ _ hx _ =>
      exact hx

theorem ccomp_pair_right {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {v1 v2 : Flat.Val} {a : Nat}
    (hComp : CComp fs scratch top hf ha (.VPair v1 v2) a) :
    CComp fs scratch top hf ha v2 (Asm.heapGet ha (a + 1)) := by
  cases hComp with
  | CompPair _ _ _ _ _ _ _ hy =>
      exact hy

theorem ccomp_inl_tag {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {v : Flat.Val} {a : Nat}
    (hComp : CComp fs scratch top hf ha (.VInl v) a) :
    Asm.heapGet ha a = 0 := by
  cases hComp with
  | CompInl _ _ _ _ _ hTag _ =>
      exact hTag

theorem ccomp_inl_field {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {v : Flat.Val} {a : Nat}
    (hComp : CComp fs scratch top hf ha (.VInl v) a) :
    CComp fs scratch top hf ha v (Asm.heapGet ha (a + 1)) := by
  cases hComp with
  | CompInl _ _ _ _ _ _ hv =>
      exact hv

theorem ccomp_inr_tag {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {v : Flat.Val} {a : Nat}
    (hComp : CComp fs scratch top hf ha (.VInr v) a) :
    Asm.heapGet ha a = 1 := by
  cases hComp with
  | CompInr _ _ _ _ _ hTag _ =>
      exact hTag

theorem ccomp_inr_field {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {v : Flat.Val} {a : Nat}
    (hComp : CComp fs scratch top hf ha (.VInr v) a) :
    CComp fs scratch top hf ha v (Asm.heapGet ha (a + 1)) := by
  cases hComp with
  | CompInr _ _ _ _ _ _ hv =>
      exact hv

theorem ccomp_change_hf {nRegs : Nat} :
    ∀ {fs : List Flat.Func} {scratch top : Nat} {hf hf' : List Flat.Val}
      {ha : Asm.Heap nRegs} {v : Flat.Val} {w : Nat},
      CComp fs scratch top hf ha v w →
      CComp fs scratch top hf' ha v w := by
  intro fs scratch top hf hf' ha v w hComp
  induction hComp with
  | CompProc l =>
      exact CComp.CompProc l
  | CompUnit n =>
      exact CComp.CompUnit n
  | CompPair x y a hBase hTop hMod hx hy ihx ihy =>
      exact CComp.CompPair x y a hBase hTop hMod ihx ihy
  | CompInl v a hBase hTop hMod hTag hv ih =>
      exact CComp.CompInl v a hBase hTop hMod hTag ih
  | CompInr v a hBase hTop hMod hTag hv ih =>
      exact CComp.CompInr v a hBase hTop hMod hTag ih
  | CompRef l =>
      exact CComp.CompRef l
  | CompBase b =>
      exact CComp.CompBase b

theorem ccomp_heapSet_refAddr {nRegs : Nat} :
    ∀ {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
      {v : Flat.Val} {w l new : Nat},
      CComp fs scratch top hf ha v w →
      CComp fs scratch top hf (Asm.heapSet ha (refAddr scratch l) new) v w := by
  intro fs scratch top hf ha v w l new hComp
  induction hComp generalizing l new with
  | CompProc l0 =>
      exact CComp.CompProc l0
  | CompUnit n =>
      exact CComp.CompUnit n
  | CompPair x y a hBase hTop hMod hx hy ihx ihy =>
      have hRefMod : refAddr scratch l % 4 = 0 := refAddr_mod scratch l
      have haNe : a ≠ refAddr scratch l := by
        omega
      have ha1Mod : (a + 1) % 4 = 2 := by
        omega
      have ha1Ne : a + 1 ≠ refAddr scratch l := by
        omega
      have hx' :
          CComp fs scratch top hf (Asm.heapSet ha (refAddr scratch l) new) x
            (Asm.heapGet (Asm.heapSet ha (refAddr scratch l) new) a) := by
        rw [Asm.heapGet_heapSet_ne
          (h := ha) (a := refAddr scratch l) (b := a) (v := new) haNe]
        exact ihx
      have hy' :
          CComp fs scratch top hf (Asm.heapSet ha (refAddr scratch l) new) y
            (Asm.heapGet (Asm.heapSet ha (refAddr scratch l) new) (a + 1)) := by
        rw [Asm.heapGet_heapSet_ne
          (h := ha) (a := refAddr scratch l) (b := a + 1) (v := new) ha1Ne]
        exact ihy
      exact CComp.CompPair x y a hBase hTop hMod hx' hy'
  | CompInl v a hBase hTop hMod hTag hv ih =>
      have hRefMod : refAddr scratch l % 4 = 0 := refAddr_mod scratch l
      have haNe : a ≠ refAddr scratch l := by
        omega
      have ha1Mod : (a + 1) % 4 = 2 := by
        omega
      have ha1Ne : a + 1 ≠ refAddr scratch l := by
        omega
      have hTag' : Asm.heapGet (Asm.heapSet ha (refAddr scratch l) new) a = 0 := by
        rw [Asm.heapGet_heapSet_ne
          (h := ha) (a := refAddr scratch l) (b := a) (v := new) haNe]
        exact hTag
      have hv' :
          CComp fs scratch top hf (Asm.heapSet ha (refAddr scratch l) new) v
            (Asm.heapGet (Asm.heapSet ha (refAddr scratch l) new) (a + 1)) := by
        rw [Asm.heapGet_heapSet_ne
          (h := ha) (a := refAddr scratch l) (b := a + 1) (v := new) ha1Ne]
        exact ih
      exact CComp.CompInl v a hBase hTop hMod hTag' hv'
  | CompInr v a hBase hTop hMod hTag hv ih =>
      have hRefMod : refAddr scratch l % 4 = 0 := refAddr_mod scratch l
      have haNe : a ≠ refAddr scratch l := by
        omega
      have ha1Mod : (a + 1) % 4 = 2 := by
        omega
      have ha1Ne : a + 1 ≠ refAddr scratch l := by
        omega
      have hTag' : Asm.heapGet (Asm.heapSet ha (refAddr scratch l) new) a = 1 := by
        rw [Asm.heapGet_heapSet_ne
          (h := ha) (a := refAddr scratch l) (b := a) (v := new) haNe]
        exact hTag
      have hv' :
          CComp fs scratch top hf (Asm.heapSet ha (refAddr scratch l) new) v
            (Asm.heapGet (Asm.heapSet ha (refAddr scratch l) new) (a + 1)) := by
        rw [Asm.heapGet_heapSet_ne
          (h := ha) (a := refAddr scratch l) (b := a + 1) (v := new) ha1Ne]
        exact ih
      exact CComp.CompInr v a hBase hTop hMod hTag' hv'
  | CompRef l0 =>
      exact CComp.CompRef l0
  | CompBase b =>
      exact CComp.CompBase b

theorem get_slot_after_refWrite {nRegs : Nat}
    {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs} {scratch sl l : Nat} {new : Nat}
    (hSlot : sl < scratch) :
    Asm.get rs (Asm.heapSet ha (refAddr scratch l) new) (genSlotR nRegs sl) =
      Asm.get rs ha (genSlotR nRegs sl) := by
  cases hsl : genSlot' nRegs sl with
  | some f =>
      have hsl' : genSlotAux nRegs sl = some f := by
        simpa [genSlot'] using hsl
      simp [genSlotR, genSlot', hsl', Asm.get]
  | none =>
      have hsl' : genSlotAux nRegs sl = none := by
        simpa [genSlot'] using hsl
      have hAddrNe : sl - nRegs ≠ refAddr scratch l :=
        slotAddr_ne_refAddr (nRegs := nRegs) (scratch := scratch) (sl := sl) (l := l) hSlot
      simpa [genSlotR, genSlot', hsl', Asm.get] using
        (Asm.heapGet_heapSet_ne
          (h := ha) (a := refAddr scratch l) (b := sl - nRegs) (v := new) hAddrNe)

theorem refAddr_injective {scratch l1 l2 : Nat}
    (hEq : refAddr scratch l1 = refAddr scratch l2) :
    l1 = l2 := by
  simp [refAddr] at hEq
  omega

theorem stateOk_after_refWrite {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {l : Nat} {v : Flat.Val} {w : Nat}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hComp : CComp fs scratch top hf ha v w) :
    StateOk fs scratch top (Flat.updateAt hf l v) sls rs
      (Asm.heapSet ha (refAddr scratch l) w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stateOk_regsSize hState
  · exact stateOk_hptr hState
  · simpa [Flat.updateAt_length] using stateOk_rptr hState
  · exact stateOk_slotsLen hState
  · exact stateOk_heapBase_le_top hState
  · exact stateOk_top_mod hState
  · intro sl v' hGet
    have hLookup : Flat.lookup? sls sl = some (some v') := by
      cases hslot : Flat.lookup? sls sl with
      | none =>
          simp [Flat.get, hslot] at hGet
      | some ov =>
          cases ov with
          | none =>
              simp [Flat.get, hslot] at hGet
          | some v0 =>
              simp [Flat.get, hslot] at hGet
              cases hGet
              rfl
    have hLtSlots : sl < sls.length :=
      LeanCompiler.Untyped.TailList.lookup?_some_lt hLookup
    have hLtScratch : sl < scratch :=
      Nat.lt_of_lt_of_le hLtSlots (stateOk_slotsLen hState)
    have hCompOld :
        CComp fs scratch top hf ha v' (Asm.get rs ha (genSlotR nRegs sl)) :=
      stateOk_slotsOk hState sl v' hGet
    have hCompNew :
        CComp fs scratch top hf (Asm.heapSet ha (refAddr scratch l) w) v'
          (Asm.get rs ha (genSlotR nRegs sl)) :=
      ccomp_heapSet_refAddr (l := l) (new := w) hCompOld
    have hCompNew' :
        CComp fs scratch top (Flat.updateAt hf l v) (Asm.heapSet ha (refAddr scratch l) w) v'
          (Asm.get rs ha (genSlotR nRegs sl)) :=
      ccomp_change_hf (hf' := Flat.updateAt hf l v) hCompNew
    rw [get_slot_after_refWrite
      (rs := rs) (ha := ha) (scratch := scratch) (sl := sl) (l := l) (new := w) hLtScratch]
    exact hCompNew'
  · intro l' v' hLookup
    by_cases hEq : l' = l
    · subst l'
      have hLt : l < hf.length := by
        have hLt' : l < (Flat.updateAt hf l v).length :=
          LeanCompiler.Untyped.TailList.lookup?_some_lt hLookup
        simpa [Flat.updateAt_length] using hLt'
      have hLookupEq : Flat.lookup? (Flat.updateAt hf l v) l = some v :=
        Flat.lookup?_updateAt_eq_of_lt (xs := hf) (n := l) (v := v) hLt
      rw [hLookupEq] at hLookup
      cases hLookup
      have hCompNew :
          CComp fs scratch top hf (Asm.heapSet ha (refAddr scratch l) w) v w :=
        ccomp_heapSet_refAddr (l := l) (new := w) hComp
      have hCompNew' :
          CComp fs scratch top (Flat.updateAt hf l v) (Asm.heapSet ha (refAddr scratch l) w) v w :=
        ccomp_change_hf (hf' := Flat.updateAt hf l v) hCompNew
      rw [Asm.heapGet_heapSet_eq]
      exact hCompNew'
    · have hLookupOld : Flat.lookup? hf l' = some v' := by
        have hKeep :
            Flat.lookup? (Flat.updateAt hf l v) l' = Flat.lookup? hf l' :=
          Flat.lookup?_updateAt_ne (xs := hf) (n := l') (m := l) (v := v) hEq
        rw [hKeep] at hLookup
        exact hLookup
      have hCompOld :
          CComp fs scratch top hf ha v' (Asm.heapGet ha (refAddr scratch l')) :=
        stateOk_heapOk hState l' v' hLookupOld
      have hCompNew :
          CComp fs scratch top hf (Asm.heapSet ha (refAddr scratch l) w) v'
            (Asm.heapGet ha (refAddr scratch l')) :=
        ccomp_heapSet_refAddr (l := l) (new := w) hCompOld
      have hCompNew' :
          CComp fs scratch top (Flat.updateAt hf l v) (Asm.heapSet ha (refAddr scratch l) w) v'
            (Asm.heapGet ha (refAddr scratch l')) :=
        ccomp_change_hf (hf' := Flat.updateAt hf l v) hCompNew
      have hAddrNe : refAddr scratch l' ≠ refAddr scratch l := by
        intro hEqAddr
        apply hEq
        exact refAddr_injective hEqAddr
      rw [Asm.heapGet_heapSet_ne
        (h := ha) (a := refAddr scratch l) (b := refAddr scratch l') (v := w) hAddrNe]
      exact hCompNew'

theorem stateOk_after_genPrimop_read {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {dst src l : Nat} {v : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hDst : dst < sls.length)
    (hGet : Flat.get sls (.Slot src) = some (.VRef l))
    (hLookup : Flat.lookup? hf l = some v) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Read (.Slot src)))).2.2 = none ∧
    StateOk fs scratch top hf (Flat.updateAt sls dst (some v))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Read (.Slot src)))).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Read (.Slot src)))).2.1 := by
  have hCompSrc : CComp fs scratch top hf ha (.VRef l) (Asm.get rs ha (genSlotR nRegs src)) :=
    ccomp_of_genVar (hState := hState) hGet
  have hAddr : Asm.get rs ha (genSlotR nRegs src) = refAddr scratch l :=
    ccomp_ref_eq hCompSrc
  have hValComp0 : CComp fs scratch top hf ha v (Asm.heapGet ha (refAddr scratch l)) :=
    ccomp_of_heapLookup (hState := hState) hLookup
  have hValComp : CComp fs scratch top hf ha v (Asm.heapGet ha (Asm.get rs ha (genSlotR nRegs src))) := by
    rw [hAddr]
    exact hValComp0
  cases hsrc : genSlot' nRegs src with
  | some fsrc =>
      have hsrc' : genSlotAux nRegs src = some fsrc := by
        simpa [genSlot'] using hsrc
      constructor
      · simp [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI]
      · simpa [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI] using
          (stateOk_after_setSlot (hState := hState) (hLt := hDst) hValComp)
  | none =>
      have hsrc' : genSlotAux nRegs src = none := by
        simpa [genSlot'] using hsrc
      constructor
      · simp [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI]
      · have hStateTmp : StateOk fs scratch top hf sls
            (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genSlotR nRegs src))) ha :=
            stateOk_after_setTmp hState (Asm.get rs ha (genSlotR nRegs src))
        simpa [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI,
          stateOk_regsSize hState, show 2 < 4 + nRegs by omega] using
          (stateOk_after_setSlot (hState := hStateTmp) (hLt := hDst) hValComp)

theorem stateOk_after_genPrimop_fst {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {dst : Nat} {x : Flat.Var} {v1 v2 : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hDst : dst < sls.length)
    (hGet : Flat.get sls x = some (.VPair v1 v2)) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.EFst x))).2.2 = none ∧
    StateOk fs scratch top hf (Flat.updateAt sls dst (some v1))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.EFst x))).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.EFst x))).2.1 := by
  have hCompPair :
      CComp fs scratch top hf ha (.VPair v1 v2) (Asm.get rs ha (genVar nRegs fs x)) :=
    ccomp_of_genVar (hState := hState) hGet
  have hValComp :
      CComp fs scratch top hf ha v1 (Asm.heapGet ha (Asm.get rs ha (genVar nRegs fs x))) :=
    ccomp_pair_left hCompPair
  cases x with
  | FuncVar l =>
      simp [Flat.get] at hGet
  | Slot src =>
      cases hsrc : genSlot' nRegs src with
      | some fsrc =>
          have hsrc' : genSlotAux nRegs src = some fsrc := by
            simpa [genSlot'] using hsrc
          constructor
          · simp [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI]
          · simpa [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI] using
              (stateOk_after_setSlot (hState := hState) (hLt := hDst) hValComp)
      | none =>
          have hsrc' : genSlotAux nRegs src = none := by
            simpa [genSlot'] using hsrc
          constructor
          · simp [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI]
          · have hStateTmp : StateOk fs scratch top hf sls
                (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src)))) ha :=
                stateOk_after_setTmp hState (Asm.get rs ha (genVar nRegs fs (.Slot src)))
            simpa [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI,
              stateOk_regsSize hState, show 2 < 4 + nRegs by omega] using
              (stateOk_after_setSlot (hState := hStateTmp) (hLt := hDst) hValComp)

theorem stateOk_after_genPrimop_snd {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {dst : Nat} {x : Flat.Var} {v1 v2 : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hDst : dst < sls.length)
    (hGet : Flat.get sls x = some (.VPair v1 v2)) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.ESnd x))).2.2 = none ∧
    StateOk fs scratch top hf (Flat.updateAt sls dst (some v2))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.ESnd x))).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.ESnd x))).2.1 := by
  have hCompPair :
      CComp fs scratch top hf ha (.VPair v1 v2) (Asm.get rs ha (genVar nRegs fs x)) :=
    ccomp_of_genVar (hState := hState) hGet
  have hValComp :
      CComp fs scratch top hf ha v2 (Asm.heapGet ha (Asm.get rs ha (genVar nRegs fs x) + 1)) :=
    ccomp_pair_right hCompPair
  cases x with
  | FuncVar l =>
      simp [Flat.get] at hGet
  | Slot src =>
      cases hsrc : genSlot' nRegs src with
      | some fsrc =>
          have hsrc' : genSlotAux nRegs src = some fsrc := by
            simpa [genSlot'] using hsrc
          constructor
          · simp [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI]
          · simpa [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI] using
              (stateOk_after_setSlot (hState := hState) (hLt := hDst) hValComp)
      | none =>
          have hsrc' : genSlotAux nRegs src = none := by
            simpa [genSlot'] using hsrc
          constructor
          · simp [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI]
          · have hStateTmp : StateOk fs scratch top hf sls
                (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src)))) ha :=
                stateOk_after_setTmp hState (Asm.get rs ha (genVar nRegs fs (.Slot src)))
            simpa [genPrimop, Codegen.read, genVar, genSlotR, genSlot', hsrc', Asm.evalIs, Asm.evalI,
              stateOk_regsSize hState, show 2 < 4 + nRegs by omega] using
              (stateOk_after_setSlot (hState := hStateTmp) (hLt := hDst) hValComp)

theorem stateOk_after_genPrimop_write {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {dst : Nat} {x1 x2 : Flat.Var} {l : Nat} {v : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hDst : dst < sls.length)
    (hRef : Flat.get sls x1 = some (.VRef l))
    (hVal : Flat.get sls x2 = some v) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Write x1 x2))).2.2 = none ∧
    StateOk fs scratch top (Flat.updateAt hf l v) (Flat.updateAt sls dst (some .VUnit))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Write x1 x2))).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Write x1 x2))).2.1 := by
  have hCompVal :
      CComp fs scratch top hf ha v (Asm.get rs ha (genVar nRegs fs x2)) :=
    ccomp_of_genVar (hState := hState) hVal
  cases x1 with
  | FuncVar l0 =>
      simp [Flat.get] at hRef
  | Slot src =>
      have hCompRef :
          CComp fs scratch top hf ha (.VRef l) (Asm.get rs ha (genVar nRegs fs (.Slot src))) :=
        ccomp_of_genVar (hState := hState) hRef
      have hAddr : Asm.get rs ha (genVar nRegs fs (.Slot src)) = refAddr scratch l :=
        ccomp_ref_eq hCompRef
      cases hsrc : genSlot' nRegs src with
      | some fsrc =>
          have hsrc' : genSlotAux nRegs src = some fsrc := by
            simpa [genSlot'] using hsrc
          have hAddrReg : Asm.getReg rs (regOfSlot nRegs fsrc) = refAddr scratch l := by
            simpa [genVar, genSlotR, genSlot', hsrc', Asm.get] using hAddr
          constructor
          · simp [genPrimop, Codegen.write, genVar, genSlotR, genSlot', hsrc',
              Asm.evalIs, Asm.evalI]
          · have hStateWrite :
                StateOk fs scratch top (Flat.updateAt hf l v) sls rs
                  (Asm.heapSet ha (refAddr scratch l) (Asm.get rs ha (genVar nRegs fs x2))) :=
              stateOk_after_refWrite (hState := hState) hCompVal
            have hFinal :
                StateOk fs scratch top (Flat.updateAt hf l v)
                  (Flat.updateAt sls dst (some .VUnit))
                  (Asm.set rs (Asm.heapSet ha (refAddr scratch l) (Asm.get rs ha (genVar nRegs fs x2)))
                    (genSlotL nRegs dst) 0).1
                  (Asm.set rs (Asm.heapSet ha (refAddr scratch l) (Asm.get rs ha (genVar nRegs fs x2)))
                    (genSlotL nRegs dst) 0).2 :=
              stateOk_after_setSlot (hState := hStateWrite) (hLt := hDst) (CComp.CompUnit 0)
            have hFinal' := hFinal
            rw [← hAddrReg] at hFinal'
            simpa [genPrimop, Codegen.write, genVar, genSlotR, genSlot', hsrc',
              Asm.evalIs, Asm.evalI, Asm.set] using hFinal'
      | none =>
          have hsrc' : genSlotAux nRegs src = none := by
            simpa [genSlot'] using hsrc
          constructor
          · simp [genPrimop, Codegen.write, genVar, genSlotR, genSlot', hsrc',
              Asm.evalIs, Asm.evalI]
          · have hStateTmp : StateOk fs scratch top hf sls
                (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src)))) ha :=
              stateOk_after_setTmp hState (Asm.get rs ha (genVar nRegs fs (.Slot src)))
            have hCompValTmp :
                CComp fs scratch top hf ha v
                  (Asm.get (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src))))
                    ha (genVar nRegs fs x2)) := by
              rw [get_genVar_after_setTmp
                (fs := fs) (rs := rs) (ha := ha) (x := x2)
                (w := Asm.get rs ha (genVar nRegs fs (.Slot src)))]
              exact hCompVal
            have hStateWrite :
                StateOk fs scratch top (Flat.updateAt hf l v) sls
                  (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src))))
                  (Asm.heapSet ha (refAddr scratch l)
                    (Asm.get (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src))))
                      ha (genVar nRegs fs x2))) :=
              stateOk_after_refWrite (hState := hStateTmp) hCompValTmp
            have hFinal :
                StateOk fs scratch top (Flat.updateAt hf l v)
                  (Flat.updateAt sls dst (some .VUnit))
                  (Asm.set (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src))))
                    (Asm.heapSet ha (refAddr scratch l)
                      (Asm.get (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src))))
                        ha (genVar nRegs fs x2)))
                    (genSlotL nRegs dst) 0).1
                  (Asm.set (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src))))
                    (Asm.heapSet ha (refAddr scratch l)
                      (Asm.get (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src))))
                        ha (genVar nRegs fs x2)))
                    (genSlotL nRegs dst) 0).2 :=
              stateOk_after_setSlot (hState := hStateWrite) (hLt := hDst) (CComp.CompUnit 0)
            have hEval :
                Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Write (.Slot src) x2)) =
                  ( (Asm.set (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src))))
                      (Asm.heapSet ha (Asm.get rs ha (genVar nRegs fs (.Slot src)))
                        (Asm.get (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src))))
                          ha (genVar nRegs fs x2)))
                      (genSlotL nRegs dst) 0).1
                  , (Asm.set (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src))))
                      (Asm.heapSet ha (Asm.get rs ha (genVar nRegs fs (.Slot src)))
                        (Asm.get (Asm.setReg rs (tmp nRegs) (Asm.get rs ha (genVar nRegs fs (.Slot src))))
                          ha (genVar nRegs fs x2)))
                      (genSlotL nRegs dst) 0).2
                  , none) := by
              simp [genPrimop, Codegen.write, genVar, genSlotR, genSlot', hsrc',
                Asm.evalIs, Asm.evalI, Asm.set, stateOk_regsSize hState,
                show 2 < 4 + nRegs by omega]
            have hFinal' := hFinal
            rw [← hAddr] at hFinal'
            rw [hEval]
            exact hFinal'

theorem ccomp_pair_at_top {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {v1 v2 : Flat.Val} {w1 w2 : Nat}
    (hBase : heapBase scratch ≤ top)
    (hMod : top % 4 = 1)
    (hX : CComp fs scratch top hf ha v1 w1)
    (hY : CComp fs scratch top hf ha v2 w2) :
    CComp fs scratch (top + 4) hf
      (Asm.heapSet (Asm.heapSet ha top w1) (top + 1) w2)
      (.VPair v1 v2) top := by
  have hX2 : CComp fs scratch top hf (Asm.heapSet (Asm.heapSet ha top w1) (top + 1) w2) v1 w1 :=
    ccomp_heapSet_ge_top (a := top + 1) (new := w2) (by omega)
      (ccomp_heapSet_ge_top (a := top) (new := w1) (by omega) hX)
  have hY2 : CComp fs scratch top hf (Asm.heapSet (Asm.heapSet ha top w1) (top + 1) w2) v2 w2 :=
    ccomp_heapSet_ge_top (a := top + 1) (new := w2) (by omega)
      (ccomp_heapSet_ge_top (a := top) (new := w1) (by omega) hY)
  have hGet1 : Asm.heapGet (Asm.heapSet (Asm.heapSet ha top w1) (top + 1) w2) top = w1 := by
    rw [Asm.heapGet_heapSet_ne
      (h := Asm.heapSet ha top w1) (a := top + 1) (b := top) (v := w2) (by omega)]
    rw [Asm.heapGet_heapSet_eq]
  have hGet2 : Asm.heapGet (Asm.heapSet (Asm.heapSet ha top w1) (top + 1) w2) (top + 1) = w2 := by
    rw [Asm.heapGet_heapSet_eq]
  have hX4 : CComp fs scratch (top + 4) hf
      (Asm.heapSet (Asm.heapSet ha top w1) (top + 1) w2) v1 w1 :=
    ccomp_increase_top (show top ≤ top + 4 by omega) hX2
  have hY4 : CComp fs scratch (top + 4) hf
      (Asm.heapSet (Asm.heapSet ha top w1) (top + 1) w2) v2 w2 :=
    ccomp_increase_top (show top ≤ top + 4 by omega) hY2
  have hField1 : CComp fs scratch (top + 4) hf
      (Asm.heapSet (Asm.heapSet ha top w1) (top + 1) w2) v1
      (Asm.heapGet (Asm.heapSet (Asm.heapSet ha top w1) (top + 1) w2) top) := by
    rw [hGet1]
    exact hX4
  have hField2 : CComp fs scratch (top + 4) hf
      (Asm.heapSet (Asm.heapSet ha top w1) (top + 1) w2) v2
      (Asm.heapGet (Asm.heapSet (Asm.heapSet ha top w1) (top + 1) w2) (top + 1)) := by
    rw [hGet2]
    exact hY4
  exact CComp.CompPair v1 v2 top hBase (by omega) hMod hField1 hField2

theorem ccomp_inl_at_top {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {v : Flat.Val} {w : Nat}
    (hBase : heapBase scratch ≤ top)
    (hMod : top % 4 = 1)
    (hV : CComp fs scratch top hf ha v w) :
    CComp fs scratch (top + 4) hf
      (Asm.heapSet (Asm.heapSet ha top 0) (top + 1) w)
      (.VInl v) top := by
  have hV2 : CComp fs scratch top hf
      (Asm.heapSet (Asm.heapSet ha top 0) (top + 1) w) v w :=
    ccomp_heapSet_ge_top (a := top + 1) (new := w) (by omega)
      (ccomp_heapSet_ge_top (a := top) (new := 0) (by omega) hV)
  have hGetTag :
      Asm.heapGet (Asm.heapSet (Asm.heapSet ha top 0) (top + 1) w) top = 0 := by
    rw [Asm.heapGet_heapSet_ne
      (h := Asm.heapSet ha top 0) (a := top + 1) (b := top) (v := w) (by omega)]
    rw [Asm.heapGet_heapSet_eq]
  have hGetVal :
      Asm.heapGet (Asm.heapSet (Asm.heapSet ha top 0) (top + 1) w) (top + 1) = w := by
    rw [Asm.heapGet_heapSet_eq]
  have hV4 : CComp fs scratch (top + 4) hf
      (Asm.heapSet (Asm.heapSet ha top 0) (top + 1) w) v w :=
    ccomp_increase_top (show top ≤ top + 4 by omega) hV2
  have hField : CComp fs scratch (top + 4) hf
      (Asm.heapSet (Asm.heapSet ha top 0) (top + 1) w) v
      (Asm.heapGet (Asm.heapSet (Asm.heapSet ha top 0) (top + 1) w) (top + 1)) := by
    rw [hGetVal]
    exact hV4
  exact CComp.CompInl v top hBase (by omega) hMod hGetTag hField

theorem ccomp_inr_at_top {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    {v : Flat.Val} {w : Nat}
    (hBase : heapBase scratch ≤ top)
    (hMod : top % 4 = 1)
    (hV : CComp fs scratch top hf ha v w) :
    CComp fs scratch (top + 4) hf
      (Asm.heapSet (Asm.heapSet ha top 1) (top + 1) w)
      (.VInr v) top := by
  have hV2 : CComp fs scratch top hf
      (Asm.heapSet (Asm.heapSet ha top 1) (top + 1) w) v w :=
    ccomp_heapSet_ge_top (a := top + 1) (new := w) (by omega)
      (ccomp_heapSet_ge_top (a := top) (new := 1) (by omega) hV)
  have hGetTag :
      Asm.heapGet (Asm.heapSet (Asm.heapSet ha top 1) (top + 1) w) top = 1 := by
    rw [Asm.heapGet_heapSet_ne
      (h := Asm.heapSet ha top 1) (a := top + 1) (b := top) (v := w) (by omega)]
    rw [Asm.heapGet_heapSet_eq]
  have hGetVal :
      Asm.heapGet (Asm.heapSet (Asm.heapSet ha top 1) (top + 1) w) (top + 1) = w := by
    rw [Asm.heapGet_heapSet_eq]
  have hV4 : CComp fs scratch (top + 4) hf
      (Asm.heapSet (Asm.heapSet ha top 1) (top + 1) w) v w :=
    ccomp_increase_top (show top ≤ top + 4 by omega) hV2
  have hField : CComp fs scratch (top + 4) hf
      (Asm.heapSet (Asm.heapSet ha top 1) (top + 1) w) v
      (Asm.heapGet (Asm.heapSet (Asm.heapSet ha top 1) (top + 1) w) (top + 1)) := by
    rw [hGetVal]
    exact hV4
  exact CComp.CompInr v top hBase (by omega) hMod hGetTag hField

theorem ccomp_inl_unit_at_top {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    (hBase : heapBase scratch ≤ top)
    (hMod : top % 4 = 1) :
    CComp fs scratch (top + 4) hf (Asm.heapSet ha top 0) (.VInl .VUnit) top := by
  have hTag : Asm.heapGet (Asm.heapSet ha top 0) top = 0 := by
    rw [Asm.heapGet_heapSet_eq]
  have hUnit : CComp fs scratch (top + 4) hf (Asm.heapSet ha top 0) .VUnit
      (Asm.heapGet (Asm.heapSet ha top 0) (top + 1)) :=
    CComp.CompUnit _
  exact CComp.CompInl .VUnit top hBase (by omega) hMod hTag hUnit

theorem ccomp_inr_unit_at_top {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val} {ha : Asm.Heap nRegs}
    (hBase : heapBase scratch ≤ top)
    (hMod : top % 4 = 1) :
    CComp fs scratch (top + 4) hf (Asm.heapSet ha top 1) (.VInr .VUnit) top := by
  have hTag : Asm.heapGet (Asm.heapSet ha top 1) top = 1 := by
    rw [Asm.heapGet_heapSet_eq]
  have hUnit : CComp fs scratch (top + 4) hf (Asm.heapSet ha top 1) .VUnit
      (Asm.heapGet (Asm.heapSet ha top 1) (top + 1)) :=
    CComp.CompUnit _
  exact CComp.CompInr .VUnit top hBase (by omega) hMod hTag hUnit

theorem evalIs_cons_inl {nRegs : Nat}
    {rs rs' : Asm.Regs nRegs} {h h' : Asm.Heap nRegs}
    {i : Asm.Instr nRegs} {is : List (Asm.Instr nRegs)}
    (hEval : Asm.evalI rs h i = .inl (rs', h')) :
    Asm.evalIs rs h (i :: is) = Asm.evalIs rs' h' is := by
  unfold Asm.evalIs
  rw [hEval]
  simp
  cases is with
  | nil =>
      rfl
  | cons j js =>
      cases j <;> simp [Asm.evalIs]

theorem stateOk_after_fresh_refWrite {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {w : Nat}
    (hState : StateOk fs scratch top hf sls rs ha) :
    StateOk fs scratch top hf sls rs (Asm.heapSet ha (refAddr scratch hf.length) w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stateOk_regsSize hState
  · exact stateOk_hptr hState
  · exact stateOk_rptr hState
  · exact stateOk_slotsLen hState
  · exact stateOk_heapBase_le_top hState
  · exact stateOk_top_mod hState
  · intro sl v' hGet
    have hLookup : Flat.lookup? sls sl = some (some v') := by
      cases hslot : Flat.lookup? sls sl with
      | none =>
          simp [Flat.get, hslot] at hGet
      | some ov =>
          cases ov with
          | none =>
              simp [Flat.get, hslot] at hGet
          | some v0 =>
              simp [Flat.get, hslot] at hGet
              cases hGet
              rfl
    have hLtSlots : sl < sls.length :=
      LeanCompiler.Untyped.TailList.lookup?_some_lt hLookup
    have hLtScratch : sl < scratch :=
      Nat.lt_of_lt_of_le hLtSlots (stateOk_slotsLen hState)
    have hCompOld :
        CComp fs scratch top hf ha v' (Asm.get rs ha (genSlotR nRegs sl)) :=
      stateOk_slotsOk hState sl v' hGet
    have hCompNew :
        CComp fs scratch top hf (Asm.heapSet ha (refAddr scratch hf.length) w) v'
          (Asm.get rs ha (genSlotR nRegs sl)) :=
      ccomp_heapSet_refAddr (l := hf.length) (new := w) hCompOld
    rw [get_slot_after_refWrite
      (rs := rs) (ha := ha) (scratch := scratch) (sl := sl) (l := hf.length) (new := w) hLtScratch]
    exact hCompNew
  · intro l v' hLookup
    have hCompOld :
        CComp fs scratch top hf ha v' (Asm.heapGet ha (refAddr scratch l)) :=
      stateOk_heapOk hState l v' hLookup
    have hCompNew :
        CComp fs scratch top hf (Asm.heapSet ha (refAddr scratch hf.length) w) v'
          (Asm.heapGet ha (refAddr scratch l)) :=
      ccomp_heapSet_refAddr (l := hf.length) (new := w) hCompOld
    have hLt : l < hf.length :=
      LeanCompiler.Untyped.TailList.lookup?_some_lt hLookup
    have hAddrNe : refAddr scratch l ≠ refAddr scratch hf.length := by
      intro hEq
      simp [refAddr] at hEq
      omega
    rw [Asm.heapGet_heapSet_ne
      (h := ha) (a := refAddr scratch hf.length) (b := refAddr scratch l) (v := w) hAddrNe]
    exact hCompNew

theorem stateOk_after_genPrimop_new {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {dst : Nat} {x : Flat.Var} {v : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hDst : dst < sls.length)
    (hGet : Flat.get sls x = some v) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.New x))).2.2 = none ∧
    StateOk fs scratch top (v :: hf) (Flat.updateAt sls dst (some (.VRef hf.length)))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.New x))).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.New x))).2.1 := by
  let w := Asm.get rs ha (genVar nRegs fs x)
  let a := refAddr scratch hf.length
  let ha1 := Asm.heapSet ha a w
  let st := Asm.set rs ha1 (genSlotL nRegs dst) a
  let rsf := Asm.setReg st.1 (rptr nRegs) (refAddr scratch (hf.length + 1))
  have hComp : CComp fs scratch top hf ha v w := by
    dsimp [w]
    exact ccomp_of_genVar (hState := hState) hGet
  have hState1 : StateOk fs scratch top hf sls rs ha1 := by
    dsimp [ha1, a, w]
    exact stateOk_after_fresh_refWrite (hState := hState)
  have hDstSlot : dst < scratch :=
    Nat.lt_of_lt_of_le hDst (stateOk_slotsLen hState)
  have hState2 :
      StateOk fs scratch top hf (Flat.updateAt sls dst (some (.VRef hf.length))) st.1 st.2 := by
    dsimp [st, a]
    simpa using
      (stateOk_after_setSlot
        (hState := hState1) (hLt := hDst) (CComp.CompRef hf.length))
  have hRptr : Asm.getReg rs (rptr nRegs) = a := by
    dsimp [a]
    exact stateOk_rptr hState
  have hRptr' : rs[1]?.getD 0 = a := by
    simpa [Asm.getReg, rptr] using hRptr
  have hRptrSt : Asm.getReg st.1 (rptr nRegs) = a := by
    dsimp [a]
    exact stateOk_rptr hState2
  have hEval1 :
      Asm.evalI rs ha (.Assgn (.LMemReg (rptr nRegs) 0) (genVar nRegs fs x)) = .inl (rs, ha1) := by
    dsimp [ha1]
    simp [Asm.evalI, Asm.set, hRptr']
    apply congrArg (Array.setIfInBounds (Asm.ensureHeapSize ha a) a)
    simpa [w, Asm.get, genVar, genSlotR]
  have hEval2 :
      Asm.evalI rs ha1 (.Assgn (genSlotL nRegs dst) (.RReg (rptr nRegs))) = .inl st := by
    dsimp [st]
    simp [Asm.evalI, Asm.set, hRptr']
  have hEval3 :
      Asm.evalI st.1 st.2 (.Inc (rptr nRegs) 4) = .inl (rsf, st.2) := by
    have hNext : a + 4 = refAddr scratch (hf.length + 1) := by
      dsimp [a, refAddr]
      omega
    dsimp [rsf]
    simp [Asm.evalI]
    simpa [Asm.setReg, Asm.getReg, rptr, hNext] using
      congrArg (fun n => Array.setIfInBounds st.1 1 (n + 4)) hRptrSt
  have hEval :
      Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.New x)) =
        (rsf, st.2, none) := by
    change Asm.evalIs rs ha
        [ .Assgn (.LMemReg (rptr nRegs) 0) (genVar nRegs fs x)
        , .Assgn (genSlotL nRegs dst) (.RReg (rptr nRegs))
        , .Inc (rptr nRegs) 4
        ] =
      (rsf, st.2, none)
    rw [evalIs_cons_inl hEval1]
    have hStep2 :
        Asm.evalIs rs ha1
          [ .Assgn (genSlotL nRegs dst) (.RReg (rptr nRegs))
          , .Inc (rptr nRegs) 4
          ] =
        Asm.evalIs st.1 st.2 [.Inc (rptr nRegs) 4] := by
      simpa using
        (evalIs_cons_inl
          (rs := rs) (h := ha1) (rs' := st.1) (h' := st.2)
          (i := .Assgn (genSlotL nRegs dst) (.RReg (rptr nRegs)))
          (is := [.Inc (rptr nRegs) 4]) hEval2)
    rw [hStep2]
    have hStep3 :
        Asm.evalIs st.1 st.2 [.Inc (rptr nRegs) 4] =
        Asm.evalIs rsf st.2 [] := by
      simpa using
        (evalIs_cons_inl
          (rs := st.1) (h := st.2)
          (rs' := rsf) (h' := st.2)
          (i := .Inc (rptr nRegs) 4) (is := []) hEval3)
    rw [hStep3]
    rfl
  have hCompFresh1 : CComp fs scratch top hf ha1 v w := by
    dsimp [ha1]
    exact ccomp_heapSet_refAddr (l := hf.length) (new := w) hComp
  have hCompFresh2 : CComp fs scratch top hf st.2 v w := by
    dsimp [st]
    exact ccomp_after_setSlot (rs := rs) (ha := ha1) (sl := dst) (new := a) hDstSlot hCompFresh1
  constructor
  · rw [hEval]
  · rw [hEval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Asm.setReg_size]
      exact stateOk_regsSize hState2
    · rw [Asm.getReg_setReg_ne (rs := st.1) (r := rptr nRegs) (s := hptr nRegs)
        (v := refAddr scratch (hf.length + 1)) (by
          intro hEq
          have : (1 : Nat) = 0 := by
            simpa [rptr, hptr] using congrArg Fin.val hEq
          omega)]
      exact stateOk_hptr hState2
    · exact Asm.getReg_setReg_eq
        (rs := st.1) (r := rptr nRegs) (v := refAddr scratch (hf.length + 1)) (by
          simpa [rptr, stateOk_regsSize hState2] using (show 1 < st.1.size by
            rw [stateOk_regsSize hState2]
            omega))
    · simpa [Flat.updateAt_length] using stateOk_slotsLen hState2
    · exact stateOk_heapBase_le_top hState2
    · exact stateOk_top_mod hState2
    · have hSlotsOld :
          SlotsOk fs scratch top hf (Flat.updateAt sls dst (some (.VRef hf.length))) rsf st.2 := by
        dsimp [rsf]
        exact slotsOk_after_setRptr
          (hSlots := stateOk_slotsOk hState2) (w := refAddr scratch (hf.length + 1))
      intro sl v' hGet'
      exact ccomp_change_hf (hf' := v :: hf) (hSlotsOld sl v' hGet')
    · intro l v' hLookup
      by_cases hEq : l = hf.length
      · subst l
        have hLookupFresh : Flat.lookup? (v :: hf) hf.length = some v := by
          simpa [Flat.lookup?] using
            (LeanCompiler.Untyped.TailList.lookup?_cons_eq_length v hf)
        rw [hLookupFresh] at hLookup
        cases hLookup
        have hHeapFresh : Asm.heapGet st.2 (refAddr scratch hf.length) = Asm.heapGet ha1 (refAddr scratch hf.length) := by
          dsimp [st]
          exact heapGet_after_setSlot_refAddr
            (rs := rs) (ha := ha1) (scratch := scratch) (sl := dst) (new := a) (l := hf.length) hDstSlot
        rw [hHeapFresh]
        rw [Asm.heapGet_heapSet_eq]
        exact ccomp_change_hf (hf' := v :: hf) hCompFresh2
      · have hLookupOld : Flat.lookup? hf l = some v' := by
          have hKeep :
              Flat.lookup? (v :: hf) l = Flat.lookup? hf l := by
            simpa [Flat.lookup?] using
              (LeanCompiler.Untyped.TailList.lookup?_cons_ne_length v hf (n := l) (by
                simpa [eq_comm] using hEq))
          rw [hKeep] at hLookup
          exact hLookup
        exact ccomp_change_hf (hf' := v :: hf) (stateOk_heapOk hState2 l v' hLookupOld)

set_option maxHeartbeats 800000 in
theorem stateOk_after_genPrimop_pair {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {dst : Nat} {x y : Flat.Var} {v1 v2 : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hDst : dst < sls.length)
    (hGetX : Flat.get sls x = some v1)
    (hGetY : Flat.get sls y = some v2) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Pair x y))).2.2 = none ∧
    StateOk fs scratch (top + 4) hf (Flat.updateAt sls dst (some (.VPair v1 v2)))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Pair x y))).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Pair x y))).2.1 := by
  let w1 := Asm.get rs ha (genVar nRegs fs x)
  let ha1 := Asm.heapSet ha top w1
  let w2 := Asm.get rs ha (genVar nRegs fs y)
  let ha2 := Asm.heapSet ha1 (top + 1) w2
  let st := Asm.set rs ha2 (genSlotL nRegs dst) top
  have hCompX : CComp fs scratch top hf ha v1 w1 := by
    dsimp [w1]
    exact ccomp_of_genVar (hState := hState) hGetX
  have hCompY : CComp fs scratch top hf ha v2 w2 := by
    dsimp [w2]
    exact ccomp_of_genVar (hState := hState) hGetY
  have hState1 : StateOk fs scratch top hf sls rs ha1 := by
    dsimp [ha1, w1]
    exact stateOk_after_heapSet_nonref (hState := hState) (hGe := Nat.le_refl _) (by
      intro hZero
      have hMod := stateOk_top_mod hState
      omega)
  have hState2 : StateOk fs scratch top hf sls rs ha2 := by
    dsimp [ha2]
    exact stateOk_after_heapSet_nonref (hState := hState1) (hGe := Nat.le_succ _) (by
      intro hZero
      have hMod := stateOk_top_mod hState1
      omega)
  have hDstSlot : dst < scratch :=
    Nat.lt_of_lt_of_le hDst (stateOk_slotsLen hState)
  have hPairComp : CComp fs scratch (top + 4) hf ha2 (.VPair v1 v2) top := by
    dsimp [ha2, ha1, w1, w2]
    exact ccomp_pair_at_top
      (hBase := stateOk_heapBase_le_top hState)
      (hMod := stateOk_top_mod hState)
      hCompX hCompY
  have hSlotsTop :
      SlotsOk fs scratch (top + 4) hf (Flat.updateAt sls dst (some (.VPair v1 v2)))
        st.1 st.2 := by
    dsimp [st]
    exact slotsOk_after_setSlot_at_top
      (hSlots := stateOk_slotsOk hState2)
      (hSize := stateOk_regsSize hState2)
      (hLt := hDst) (hSlot := hDstSlot) (hTopLe := show top ≤ top + 4 by omega) hPairComp
  have hHeapOld : HeapOk fs scratch top hf st.2 := by
    dsimp [st]
    exact heapOk_after_setSlot (hHeap := stateOk_heapOk hState2) (hSlot := hDstSlot)
  have hHeapTop : HeapOk fs scratch (top + 4) hf st.2 :=
    heapOk_increase_top (hHeap := hHeapOld) (hLe := by omega)
  have hSizeSt : st.1.size = 4 + nRegs := by
    simpa [st] using
      (show (Asm.set rs ha2 (genSlotL nRegs dst) top).1.size = 4 + nRegs by
        rw [regsSize_after_setSlot]
        exact stateOk_regsSize hState2)
  have hRptrSt : Asm.getReg st.1 (rptr nRegs) = refAddr scratch hf.length := by
    simpa [st] using
      (show Asm.getReg (Asm.set rs ha2 (genSlotL nRegs dst) top).1 (rptr nRegs) =
          refAddr scratch hf.length by
        rw [rptr_after_setSlot]
        exact stateOk_rptr hState2)
  have hEval :
      Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Pair x y)) =
        (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none) := by
    have hTopReg : rs[0]?.getD 0 = top := by
      simpa [Asm.getReg, hptr] using stateOk_hptr hState
    have hGetY1 :
        Asm.get rs ha1 (genVar nRegs fs y) = Asm.get rs ha (genVar nRegs fs y) := by
      dsimp [ha1, w1]
      exact get_genVar_after_heapSet_above_heapBase
        (hState := hState) (hGet := hGetY) (hHeap := stateOk_heapBase_le_top hState)
    have hEval1 :
        Asm.evalI rs ha (.Assgn (.LMemReg (hptr nRegs) 0) (genVar nRegs fs x)) = .inl (rs, ha1) := by
      dsimp [ha1, w1]
      simp [Asm.evalI, Asm.set, hTopReg]
    have hEval2 :
        Asm.evalI rs ha1 (.Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs y)) = .inl (rs, ha2) := by
      dsimp [ha2, w2]
      simp [Asm.evalI, Asm.set, hTopReg]
      simpa [Asm.heapSet] using
        congrArg (fun w => Asm.heapSet ha1 (top + 1) w) hGetY1
    cases hdst : genSlot' nRegs dst with
    | some f =>
        have hdst' : genSlotAux nRegs dst = some f := by
          simpa [genSlot'] using hdst
        have hHptrSt : Asm.getReg st.1 (hptr nRegs) = top := by
          simpa [st, genSlotL, genSlot', hdst', Asm.set] using
            (show Asm.getReg (Asm.setReg rs (regOfSlot nRegs f) top) (hptr nRegs) = top by
              rw [Asm.getReg_setReg_ne (rs := rs) (r := regOfSlot nRegs f) (s := hptr nRegs)
                (v := top) (by simpa [eq_comm] using regOfSlot_ne_hptr f)]
              exact stateOk_hptr hState)
        have hEval3 :
            Asm.evalI rs ha2 (.Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))) = .inl st := by
          dsimp [st]
          simp [Asm.evalI, Asm.set, genSlotL, genSlot', hdst', hTopReg]
        have hEval4 :
            Asm.evalI st.1 st.2 (.Inc (hptr nRegs) 4) =
              .inl (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2) := by
          simp [Asm.evalI]
          simpa [Asm.setReg, Asm.getReg, hptr] using
            congrArg (fun n => Array.setIfInBounds st.1 0 (n + 4)) hHptrSt
        change Asm.evalIs rs ha
            [ .Assgn (.LMemReg (hptr nRegs) 0) (genVar nRegs fs x)
            , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs y)
            , .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
            , .Inc (hptr nRegs) 4
            ] =
          (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none)
        rw [evalIs_cons_inl hEval1, evalIs_cons_inl hEval2]
        have hStep3 :
            Asm.evalIs rs ha2
              [ .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
              , .Inc (hptr nRegs) 4
              ] =
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] := by
          simpa using
            (evalIs_cons_inl
              (rs := rs) (h := ha2) (rs' := st.1) (h' := st.2)
              (i := .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs)))
              (is := [.Inc (hptr nRegs) 4]) hEval3)
        rw [hStep3]
        have hStep4 :
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] =
            Asm.evalIs (Asm.setReg st.1 (hptr nRegs) (top + 4)) st.2 [] := by
          simpa using
            (evalIs_cons_inl
              (rs := st.1) (h := st.2)
              (rs' := Asm.setReg st.1 (hptr nRegs) (top + 4)) (h' := st.2)
              (i := .Inc (hptr nRegs) 4) (is := []) hEval4)
        rw [hStep4]
        rfl
    | none =>
        have hdst' : genSlotAux nRegs dst = none := by
          simpa [genSlot'] using hdst
        have hHptrSt : Asm.getReg st.1 (hptr nRegs) = top := by
          simpa [st, genSlotL, genSlot', hdst', Asm.set] using stateOk_hptr hState
        have hEval3 :
            Asm.evalI rs ha2 (.Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))) = .inl st := by
          dsimp [st]
          simp [Asm.evalI, Asm.set, genSlotL, genSlot', hdst', hTopReg]
        have hEval4 :
            Asm.evalI st.1 st.2 (.Inc (hptr nRegs) 4) =
              .inl (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2) := by
          simp [Asm.evalI]
          simpa [Asm.setReg, Asm.getReg, hptr] using
            congrArg (fun n => Array.setIfInBounds st.1 0 (n + 4)) hHptrSt
        change Asm.evalIs rs ha
            [ .Assgn (.LMemReg (hptr nRegs) 0) (genVar nRegs fs x)
            , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs y)
            , .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
            , .Inc (hptr nRegs) 4
            ] =
          (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none)
        rw [evalIs_cons_inl hEval1, evalIs_cons_inl hEval2]
        have hStep3 :
            Asm.evalIs rs ha2
              [ .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
              , .Inc (hptr nRegs) 4
              ] =
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] := by
          simpa using
            (evalIs_cons_inl
              (rs := rs) (h := ha2) (rs' := st.1) (h' := st.2)
              (i := .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs)))
              (is := [.Inc (hptr nRegs) 4]) hEval3)
        rw [hStep3]
        have hStep4 :
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] =
            Asm.evalIs (Asm.setReg st.1 (hptr nRegs) (top + 4)) st.2 [] := by
          simpa using
            (evalIs_cons_inl
              (rs := st.1) (h := st.2)
              (rs' := Asm.setReg st.1 (hptr nRegs) (top + 4)) (h' := st.2)
              (i := .Inc (hptr nRegs) 4) (is := []) hEval4)
        rw [hStep4]
        rfl
  constructor
  · rw [hEval]
  · rw [hEval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Asm.setReg_size]
      exact hSizeSt
    · exact Asm.getReg_setReg_eq
        (rs := st.1) (r := hptr nRegs) (v := top + 4) (by
          simpa [hptr, hSizeSt] using (show 0 < st.1.size by
            rw [hSizeSt]
            omega))
    · rw [Asm.getReg_setReg_ne (rs := st.1) (r := hptr nRegs) (s := rptr nRegs) (v := top + 4) (by
        intro hEq
        have : (0 : Nat) = 1 := by
          simpa [hptr, rptr] using congrArg Fin.val hEq
        omega)]
      exact hRptrSt
    · simpa using stateOk_slotsLen hState
    · have := stateOk_heapBase_le_top hState
      omega
    · have hMod := stateOk_top_mod hState
      omega
    · exact slotsOk_after_setHptr (hSlots := hSlotsTop) (hLe := Nat.le_refl _)
    · exact hHeapTop

set_option maxHeartbeats 800000 in
theorem stateOk_after_genPrimop_inl {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {dst : Nat} {x : Flat.Var} {v : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hDst : dst < sls.length)
    (hGet : Flat.get sls x = some v) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.EInl x))).2.2 = none ∧
    StateOk fs scratch (top + 4) hf (Flat.updateAt sls dst (some (.VInl v)))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.EInl x))).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.EInl x))).2.1 := by
  let w := Asm.get rs ha (genVar nRegs fs x)
  let ha1 := Asm.heapSet ha top 0
  let ha2 := Asm.heapSet ha1 (top + 1) w
  let st := Asm.set rs ha2 (genSlotL nRegs dst) top
  have hComp : CComp fs scratch top hf ha v w := by
    dsimp [w]
    exact ccomp_of_genVar (hState := hState) hGet
  have hState1 : StateOk fs scratch top hf sls rs ha1 := by
    dsimp [ha1]
    exact stateOk_after_heapSet_nonref (hState := hState) (hGe := Nat.le_refl _) (by
      intro hZero
      have hMod := stateOk_top_mod hState
      omega)
  have hState2 : StateOk fs scratch top hf sls rs ha2 := by
    dsimp [ha2]
    exact stateOk_after_heapSet_nonref (hState := hState1) (hGe := Nat.le_succ _) (by
      intro hZero
      have hMod := stateOk_top_mod hState1
      omega)
  have hDstSlot : dst < scratch :=
    Nat.lt_of_lt_of_le hDst (stateOk_slotsLen hState)
  have hInlComp : CComp fs scratch (top + 4) hf ha2 (.VInl v) top := by
    dsimp [ha2, ha1, w]
    exact ccomp_inl_at_top
      (hBase := stateOk_heapBase_le_top hState)
      (hMod := stateOk_top_mod hState)
      hComp
  have hSlotsTop :
      SlotsOk fs scratch (top + 4) hf (Flat.updateAt sls dst (some (.VInl v)))
        st.1 st.2 := by
    dsimp [st]
    exact slotsOk_after_setSlot_at_top
      (hSlots := stateOk_slotsOk hState2)
      (hSize := stateOk_regsSize hState2)
      (hLt := hDst) (hSlot := hDstSlot) (hTopLe := show top ≤ top + 4 by omega) hInlComp
  have hHeapOld : HeapOk fs scratch top hf st.2 := by
    dsimp [st]
    exact heapOk_after_setSlot (hHeap := stateOk_heapOk hState2) (hSlot := hDstSlot)
  have hHeapTop : HeapOk fs scratch (top + 4) hf st.2 :=
    heapOk_increase_top (hHeap := hHeapOld) (hLe := by omega)
  have hSizeSt : st.1.size = 4 + nRegs := by
    simpa [st] using
      (show (Asm.set rs ha2 (genSlotL nRegs dst) top).1.size = 4 + nRegs by
        rw [regsSize_after_setSlot]
        exact stateOk_regsSize hState2)
  have hRptrSt : Asm.getReg st.1 (rptr nRegs) = refAddr scratch hf.length := by
    simpa [st] using
      (show Asm.getReg (Asm.set rs ha2 (genSlotL nRegs dst) top).1 (rptr nRegs) =
          refAddr scratch hf.length by
        rw [rptr_after_setSlot]
        exact stateOk_rptr hState2)
  have hEval :
      Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.EInl x)) =
        (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none) := by
    have hTopReg : rs[0]?.getD 0 = top := by
      simpa [Asm.getReg, hptr] using stateOk_hptr hState
    have hGet1 :
        Asm.get rs ha1 (genVar nRegs fs x) = Asm.get rs ha (genVar nRegs fs x) := by
      dsimp [ha1]
      exact get_genVar_after_heapSet_above_heapBase
        (hState := hState) (hGet := hGet) (hHeap := stateOk_heapBase_le_top hState)
    have hEval1 :
        Asm.evalI rs ha (.Assgn (.LMemReg (hptr nRegs) 0) (.RImm 0)) = .inl (rs, ha1) := by
      dsimp [ha1]
      simp [Asm.evalI, Asm.set, hTopReg]
    have hEval2 :
        Asm.evalI rs ha1 (.Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs x)) = .inl (rs, ha2) := by
      dsimp [ha2, w]
      simp [Asm.evalI, Asm.set, hTopReg]
      simpa [Asm.heapSet] using
        congrArg (fun w => Asm.heapSet ha1 (top + 1) w) hGet1
    cases hdst : genSlot' nRegs dst with
    | some f =>
        have hdst' : genSlotAux nRegs dst = some f := by
          simpa [genSlot'] using hdst
        have hHptrSt : Asm.getReg st.1 (hptr nRegs) = top := by
          simpa [st, genSlotL, genSlot', hdst', Asm.set] using
            (show Asm.getReg (Asm.setReg rs (regOfSlot nRegs f) top) (hptr nRegs) = top by
              rw [Asm.getReg_setReg_ne (rs := rs) (r := regOfSlot nRegs f) (s := hptr nRegs)
                (v := top) (by simpa [eq_comm] using regOfSlot_ne_hptr f)]
              exact stateOk_hptr hState)
        have hEval3 :
            Asm.evalI rs ha2 (.Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))) = .inl st := by
          dsimp [st]
          simp [Asm.evalI, Asm.set, genSlotL, genSlot', hdst', hTopReg]
        have hEval4 :
            Asm.evalI st.1 st.2 (.Inc (hptr nRegs) 4) =
              .inl (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2) := by
          simp [Asm.evalI]
          simpa [Asm.setReg, Asm.getReg, hptr] using
            congrArg (fun n => Array.setIfInBounds st.1 0 (n + 4)) hHptrSt
        change Asm.evalIs rs ha
            [ .Assgn (.LMemReg (hptr nRegs) 0) (.RImm 0)
            , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs x)
            , .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
            , .Inc (hptr nRegs) 4
            ] =
          (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none)
        rw [evalIs_cons_inl hEval1, evalIs_cons_inl hEval2]
        have hStep3 :
            Asm.evalIs rs ha2
              [ .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
              , .Inc (hptr nRegs) 4
              ] =
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] := by
          simpa using
            (evalIs_cons_inl
              (rs := rs) (h := ha2) (rs' := st.1) (h' := st.2)
              (i := .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs)))
              (is := [.Inc (hptr nRegs) 4]) hEval3)
        rw [hStep3]
        have hStep4 :
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] =
            Asm.evalIs (Asm.setReg st.1 (hptr nRegs) (top + 4)) st.2 [] := by
          simpa using
            (evalIs_cons_inl
              (rs := st.1) (h := st.2)
              (rs' := Asm.setReg st.1 (hptr nRegs) (top + 4)) (h' := st.2)
              (i := .Inc (hptr nRegs) 4) (is := []) hEval4)
        rw [hStep4]
        rfl
    | none =>
        have hdst' : genSlotAux nRegs dst = none := by
          simpa [genSlot'] using hdst
        have hHptrSt : Asm.getReg st.1 (hptr nRegs) = top := by
          simpa [st, genSlotL, genSlot', hdst', Asm.set] using stateOk_hptr hState
        have hEval3 :
            Asm.evalI rs ha2 (.Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))) = .inl st := by
          dsimp [st]
          simp [Asm.evalI, Asm.set, genSlotL, genSlot', hdst', hTopReg]
        have hEval4 :
            Asm.evalI st.1 st.2 (.Inc (hptr nRegs) 4) =
              .inl (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2) := by
          simp [Asm.evalI]
          simpa [Asm.setReg, Asm.getReg, hptr] using
            congrArg (fun n => Array.setIfInBounds st.1 0 (n + 4)) hHptrSt
        change Asm.evalIs rs ha
            [ .Assgn (.LMemReg (hptr nRegs) 0) (.RImm 0)
            , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs x)
            , .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
            , .Inc (hptr nRegs) 4
            ] =
          (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none)
        rw [evalIs_cons_inl hEval1, evalIs_cons_inl hEval2]
        have hStep3 :
            Asm.evalIs rs ha2
              [ .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
              , .Inc (hptr nRegs) 4
              ] =
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] := by
          simpa using
            (evalIs_cons_inl
              (rs := rs) (h := ha2) (rs' := st.1) (h' := st.2)
              (i := .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs)))
              (is := [.Inc (hptr nRegs) 4]) hEval3)
        rw [hStep3]
        have hStep4 :
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] =
            Asm.evalIs (Asm.setReg st.1 (hptr nRegs) (top + 4)) st.2 [] := by
          simpa using
            (evalIs_cons_inl
              (rs := st.1) (h := st.2)
              (rs' := Asm.setReg st.1 (hptr nRegs) (top + 4)) (h' := st.2)
              (i := .Inc (hptr nRegs) 4) (is := []) hEval4)
        rw [hStep4]
        rfl
  constructor
  · rw [hEval]
  · rw [hEval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Asm.setReg_size]
      exact hSizeSt
    · exact Asm.getReg_setReg_eq
        (rs := st.1) (r := hptr nRegs) (v := top + 4) (by
          simpa [hptr, hSizeSt] using (show 0 < st.1.size by
            rw [hSizeSt]
            omega))
    · rw [Asm.getReg_setReg_ne (rs := st.1) (r := hptr nRegs) (s := rptr nRegs) (v := top + 4) (by
        intro hEq
        have : (0 : Nat) = 1 := by
          simpa [hptr, rptr] using congrArg Fin.val hEq
        omega)]
      exact hRptrSt
    · simpa using stateOk_slotsLen hState
    · have := stateOk_heapBase_le_top hState
      omega
    · have hMod := stateOk_top_mod hState
      omega
    · exact slotsOk_after_setHptr (hSlots := hSlotsTop) (hLe := Nat.le_refl _)
    · exact hHeapTop

set_option maxHeartbeats 800000 in
theorem stateOk_after_genPrimop_inr {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {dst : Nat} {x : Flat.Var} {v : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hDst : dst < sls.length)
    (hGet : Flat.get sls x = some v) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.EInr x))).2.2 = none ∧
    StateOk fs scratch (top + 4) hf (Flat.updateAt sls dst (some (.VInr v)))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.EInr x))).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.EInr x))).2.1 := by
  let w := Asm.get rs ha (genVar nRegs fs x)
  let ha1 := Asm.heapSet ha top 1
  let ha2 := Asm.heapSet ha1 (top + 1) w
  let st := Asm.set rs ha2 (genSlotL nRegs dst) top
  have hComp : CComp fs scratch top hf ha v w := by
    dsimp [w]
    exact ccomp_of_genVar (hState := hState) hGet
  have hState1 : StateOk fs scratch top hf sls rs ha1 := by
    dsimp [ha1]
    exact stateOk_after_heapSet_nonref (hState := hState) (hGe := Nat.le_refl _) (by
      intro hZero
      have hMod := stateOk_top_mod hState
      omega)
  have hState2 : StateOk fs scratch top hf sls rs ha2 := by
    dsimp [ha2]
    exact stateOk_after_heapSet_nonref (hState := hState1) (hGe := Nat.le_succ _) (by
      intro hZero
      have hMod := stateOk_top_mod hState1
      omega)
  have hDstSlot : dst < scratch :=
    Nat.lt_of_lt_of_le hDst (stateOk_slotsLen hState)
  have hInrComp : CComp fs scratch (top + 4) hf ha2 (.VInr v) top := by
    dsimp [ha2, ha1, w]
    exact ccomp_inr_at_top
      (hBase := stateOk_heapBase_le_top hState)
      (hMod := stateOk_top_mod hState)
      hComp
  have hSlotsTop :
      SlotsOk fs scratch (top + 4) hf (Flat.updateAt sls dst (some (.VInr v)))
        st.1 st.2 := by
    dsimp [st]
    exact slotsOk_after_setSlot_at_top
      (hSlots := stateOk_slotsOk hState2)
      (hSize := stateOk_regsSize hState2)
      (hLt := hDst) (hSlot := hDstSlot) (hTopLe := show top ≤ top + 4 by omega) hInrComp
  have hHeapOld : HeapOk fs scratch top hf st.2 := by
    dsimp [st]
    exact heapOk_after_setSlot (hHeap := stateOk_heapOk hState2) (hSlot := hDstSlot)
  have hHeapTop : HeapOk fs scratch (top + 4) hf st.2 :=
    heapOk_increase_top (hHeap := hHeapOld) (hLe := by omega)
  have hSizeSt : st.1.size = 4 + nRegs := by
    simpa [st] using
      (show (Asm.set rs ha2 (genSlotL nRegs dst) top).1.size = 4 + nRegs by
        rw [regsSize_after_setSlot]
        exact stateOk_regsSize hState2)
  have hRptrSt : Asm.getReg st.1 (rptr nRegs) = refAddr scratch hf.length := by
    simpa [st] using
      (show Asm.getReg (Asm.set rs ha2 (genSlotL nRegs dst) top).1 (rptr nRegs) =
          refAddr scratch hf.length by
        rw [rptr_after_setSlot]
        exact stateOk_rptr hState2)
  have hEval :
      Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.EInr x)) =
        (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none) := by
    have hTopReg : rs[0]?.getD 0 = top := by
      simpa [Asm.getReg, hptr] using stateOk_hptr hState
    have hGet1 :
        Asm.get rs ha1 (genVar nRegs fs x) = Asm.get rs ha (genVar nRegs fs x) := by
      dsimp [ha1]
      exact get_genVar_after_heapSet_above_heapBase
        (hState := hState) (hGet := hGet) (hHeap := stateOk_heapBase_le_top hState)
    have hEval1 :
        Asm.evalI rs ha (.Assgn (.LMemReg (hptr nRegs) 0) (.RImm 1)) = .inl (rs, ha1) := by
      dsimp [ha1]
      simp [Asm.evalI, Asm.set, hTopReg]
    have hEval2 :
        Asm.evalI rs ha1 (.Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs x)) = .inl (rs, ha2) := by
      dsimp [ha2, w]
      simp [Asm.evalI, Asm.set, hTopReg]
      simpa [Asm.heapSet] using
        congrArg (fun w => Asm.heapSet ha1 (top + 1) w) hGet1
    cases hdst : genSlot' nRegs dst with
    | some f =>
        have hdst' : genSlotAux nRegs dst = some f := by
          simpa [genSlot'] using hdst
        have hHptrSt : Asm.getReg st.1 (hptr nRegs) = top := by
          simpa [st, genSlotL, genSlot', hdst', Asm.set] using
            (show Asm.getReg (Asm.setReg rs (regOfSlot nRegs f) top) (hptr nRegs) = top by
              rw [Asm.getReg_setReg_ne (rs := rs) (r := regOfSlot nRegs f) (s := hptr nRegs)
                (v := top) (by simpa [eq_comm] using regOfSlot_ne_hptr f)]
              exact stateOk_hptr hState)
        have hEval3 :
            Asm.evalI rs ha2 (.Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))) = .inl st := by
          dsimp [st]
          simp [Asm.evalI, Asm.set, genSlotL, genSlot', hdst', hTopReg]
        have hEval4 :
            Asm.evalI st.1 st.2 (.Inc (hptr nRegs) 4) =
              .inl (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2) := by
          simp [Asm.evalI]
          simpa [Asm.setReg, Asm.getReg, hptr] using
            congrArg (fun n => Array.setIfInBounds st.1 0 (n + 4)) hHptrSt
        change Asm.evalIs rs ha
            [ .Assgn (.LMemReg (hptr nRegs) 0) (.RImm 1)
            , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs x)
            , .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
            , .Inc (hptr nRegs) 4
            ] =
          (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none)
        rw [evalIs_cons_inl hEval1, evalIs_cons_inl hEval2]
        have hStep3 :
            Asm.evalIs rs ha2
              [ .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
              , .Inc (hptr nRegs) 4
              ] =
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] := by
          simpa using
            (evalIs_cons_inl
              (rs := rs) (h := ha2) (rs' := st.1) (h' := st.2)
              (i := .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs)))
              (is := [.Inc (hptr nRegs) 4]) hEval3)
        rw [hStep3]
        have hStep4 :
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] =
            Asm.evalIs (Asm.setReg st.1 (hptr nRegs) (top + 4)) st.2 [] := by
          simpa using
            (evalIs_cons_inl
              (rs := st.1) (h := st.2)
              (rs' := Asm.setReg st.1 (hptr nRegs) (top + 4)) (h' := st.2)
              (i := .Inc (hptr nRegs) 4) (is := []) hEval4)
        rw [hStep4]
        rfl
    | none =>
        have hdst' : genSlotAux nRegs dst = none := by
          simpa [genSlot'] using hdst
        have hHptrSt : Asm.getReg st.1 (hptr nRegs) = top := by
          simpa [st, genSlotL, genSlot', hdst', Asm.set] using stateOk_hptr hState
        have hEval3 :
            Asm.evalI rs ha2 (.Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))) = .inl st := by
          dsimp [st]
          simp [Asm.evalI, Asm.set, genSlotL, genSlot', hdst', hTopReg]
        have hEval4 :
            Asm.evalI st.1 st.2 (.Inc (hptr nRegs) 4) =
              .inl (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2) := by
          simp [Asm.evalI]
          simpa [Asm.setReg, Asm.getReg, hptr] using
            congrArg (fun n => Array.setIfInBounds st.1 0 (n + 4)) hHptrSt
        change Asm.evalIs rs ha
            [ .Assgn (.LMemReg (hptr nRegs) 0) (.RImm 1)
            , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs x)
            , .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
            , .Inc (hptr nRegs) 4
            ] =
          (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none)
        rw [evalIs_cons_inl hEval1, evalIs_cons_inl hEval2]
        have hStep3 :
            Asm.evalIs rs ha2
              [ .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
              , .Inc (hptr nRegs) 4
              ] =
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] := by
          simpa using
            (evalIs_cons_inl
              (rs := rs) (h := ha2) (rs' := st.1) (h' := st.2)
              (i := .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs)))
              (is := [.Inc (hptr nRegs) 4]) hEval3)
        rw [hStep3]
        have hStep4 :
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] =
            Asm.evalIs (Asm.setReg st.1 (hptr nRegs) (top + 4)) st.2 [] := by
          simpa using
            (evalIs_cons_inl
              (rs := st.1) (h := st.2)
              (rs' := Asm.setReg st.1 (hptr nRegs) (top + 4)) (h' := st.2)
              (i := .Inc (hptr nRegs) 4) (is := []) hEval4)
        rw [hStep4]
        rfl
  constructor
  · rw [hEval]
  · rw [hEval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Asm.setReg_size]
      exact hSizeSt
    · exact Asm.getReg_setReg_eq
        (rs := st.1) (r := hptr nRegs) (v := top + 4) (by
          simpa [hptr, hSizeSt] using (show 0 < st.1.size by
            rw [hSizeSt]
            omega))
    · rw [Asm.getReg_setReg_ne (rs := st.1) (r := hptr nRegs) (s := rptr nRegs) (v := top + 4) (by
        intro hEq
        have : (0 : Nat) = 1 := by
          simpa [hptr, rptr] using congrArg Fin.val hEq
        omega)]
      exact hRptrSt
    · simpa using stateOk_slotsLen hState
    · have := stateOk_heapBase_le_top hState
      omega
    · have hMod := stateOk_top_mod hState
      omega
    · exact slotsOk_after_setHptr (hSlots := hSlotsTop) (hLe := Nat.le_refl _)
    · exact hHeapTop

set_option maxHeartbeats 800000 in
theorem stateOk_after_genPrimop_eq_true {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {dst : Nat} {x y : Flat.Var} {b : LeanCompiler.Untyped.Base.Base}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hDst : dst < sls.length)
    (hGetX : Flat.get sls x = some (.VBase b))
    (hGetY : Flat.get sls y = some (.VBase b)) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Eq x y))).2.2 = none ∧
    StateOk fs scratch (top + 4) hf (Flat.updateAt sls dst (some (.VInr .VUnit)))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Eq x y))).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Eq x y))).2.1 := by
  let rs1 := Asm.setReg rs (tmp nRegs) 1
  let ha1 := Asm.heapSet ha top 1
  let st := Asm.set rs1 ha1 (genSlotL nRegs dst) top
  have hCompX :
      CComp fs scratch top hf ha (.VBase b) (Asm.get rs ha (genVar nRegs fs x)) :=
    ccomp_of_genVar (hState := hState) hGetX
  have hCompY :
      CComp fs scratch top hf ha (.VBase b) (Asm.get rs ha (genVar nRegs fs y)) :=
    ccomp_of_genVar (hState := hState) hGetY
  have hEncX : Asm.get rs ha (genVar nRegs fs x) = LeanCompiler.Untyped.Base.encode b :=
    ccomp_base_eq hCompX
  have hEncY : Asm.get rs ha (genVar nRegs fs y) = LeanCompiler.Untyped.Base.encode b :=
    ccomp_base_eq hCompY
  have hState1 : StateOk fs scratch top hf sls rs1 ha := by
    dsimp [rs1]
    exact stateOk_after_setTmp hState 1
  have hState2 : StateOk fs scratch top hf sls rs1 ha1 := by
    dsimp [ha1]
    exact stateOk_after_heapSet_nonref (hState := hState1) (hGe := Nat.le_refl _) (by
      intro hZero
      have hMod := stateOk_top_mod hState1
      omega)
  have hDstSlot : dst < scratch :=
    Nat.lt_of_lt_of_le hDst (stateOk_slotsLen hState)
  have hResComp : CComp fs scratch (top + 4) hf ha1 (.VInr .VUnit) top := by
    dsimp [ha1]
    exact ccomp_inr_unit_at_top
      (hBase := stateOk_heapBase_le_top hState)
      (hMod := stateOk_top_mod hState)
  have hSlotsTop :
      SlotsOk fs scratch (top + 4) hf (Flat.updateAt sls dst (some (.VInr .VUnit)))
        st.1 st.2 := by
    dsimp [st]
    exact slotsOk_after_setSlot_at_top
      (hSlots := stateOk_slotsOk hState2)
      (hSize := stateOk_regsSize hState2)
      (hLt := hDst) (hSlot := hDstSlot) (hTopLe := show top ≤ top + 4 by omega) hResComp
  have hHeapOld : HeapOk fs scratch top hf st.2 := by
    dsimp [st]
    exact heapOk_after_setSlot (hHeap := stateOk_heapOk hState2) (hSlot := hDstSlot)
  have hHeapTop : HeapOk fs scratch (top + 4) hf st.2 :=
    heapOk_increase_top (hHeap := hHeapOld) (hLe := by omega)
  have hSizeSt : st.1.size = 4 + nRegs := by
    simpa [st] using
      (show (Asm.set rs1 ha1 (genSlotL nRegs dst) top).1.size = 4 + nRegs by
        rw [regsSize_after_setSlot]
        exact stateOk_regsSize hState2)
  have hRptrSt : Asm.getReg st.1 (rptr nRegs) = refAddr scratch hf.length := by
    simpa [st] using
      (show Asm.getReg (Asm.set rs1 ha1 (genSlotL nRegs dst) top).1 (rptr nRegs) =
          refAddr scratch hf.length by
        rw [rptr_after_setSlot]
        exact stateOk_rptr hState2)
  have hEval :
      Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Eq x y)) =
        (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none) := by
    have hTopReg : rs[0]?.getD 0 = top := by
      simpa [Asm.getReg, hptr] using stateOk_hptr hState
    have hTopReg1 : rs1[0]?.getD 0 = top := by
      simpa [rs1, Asm.getReg, hptr] using stateOk_hptr hState1
    have hTmpReg1 : Asm.getReg rs1 (tmp nRegs) = 1 := by
      dsimp [rs1]
      exact Asm.getReg_setReg_eq
        (rs := rs) (r := tmp nRegs) (v := 1) (by
          simpa [tmp, stateOk_regsSize hState] using (show 2 < rs.size by
            rw [stateOk_regsSize hState]
            omega))
    have hTmpReg1' : rs1[2]?.getD 0 = 1 := by
      simpa [Asm.getReg, tmp] using hTmpReg1
    have hEqVals : Asm.get rs ha (genVar nRegs fs x) = Asm.get rs ha (genVar nRegs fs y) := by
      rw [hEncX, hEncY]
    have hEqVals' :
        (match
            match x with
            | .FuncVar l => Asm.Rval.RImm (genLabel fs l)
            | .Slot sl =>
                match genSlotAux nRegs sl with
                | some f => Asm.Rval.RReg ⟨4 + f.1, Nat.add_lt_add_left f.2 4⟩
                | none => Asm.Rval.RMemImm (sl - nRegs)
          with
          | .RImm l => l
          | .RReg r => rs[↑r]?.getD 0
          | .RMemReg r n => ha[rs[↑r]?.getD 0 + n]?.getD 0
          | .RMemImm n => ha[n]?.getD 0) =
        (match
            match y with
            | .FuncVar l => Asm.Rval.RImm (genLabel fs l)
            | .Slot sl =>
                match genSlotAux nRegs sl with
                | some f => Asm.Rval.RReg ⟨4 + f.1, Nat.add_lt_add_left f.2 4⟩
                | none => Asm.Rval.RMemImm (sl - nRegs)
          with
          | .RImm l => l
          | .RReg r => rs[↑r]?.getD 0
          | .RMemReg r n => ha[rs[↑r]?.getD 0 + n]?.getD 0
          | .RMemImm n => ha[n]?.getD 0) := by
      simpa [Asm.get, genVar, genSlotR] using hEqVals
    have hEval1 :
        Asm.evalI rs ha (.Eq (tmp nRegs) (genVar nRegs fs x) (genVar nRegs fs y)) = .inl (rs1, ha) := by
      dsimp [rs1]
      have hBit :
          (if
              (match
                  match x with
                  | .FuncVar l => Asm.Rval.RImm (genLabel fs l)
                  | .Slot sl =>
                      match genSlotAux nRegs sl with
                      | some f => Asm.Rval.RReg ⟨4 + f.1, Nat.add_lt_add_left f.2 4⟩
                      | none => Asm.Rval.RMemImm (sl - nRegs)
                with
                | .RImm l => l
                | .RReg r => rs[↑r]?.getD 0
                | .RMemReg r n => ha[rs[↑r]?.getD 0 + n]?.getD 0
                | .RMemImm n => ha[n]?.getD 0) =
                match
                  match y with
                  | .FuncVar l => Asm.Rval.RImm (genLabel fs l)
                  | .Slot sl =>
                      match genSlotAux nRegs sl with
                      | some f => Asm.Rval.RReg ⟨4 + f.1, Nat.add_lt_add_left f.2 4⟩
                      | none => Asm.Rval.RMemImm (sl - nRegs)
                with
                | .RImm l => l
                | .RReg r => rs[↑r]?.getD 0
                | .RMemReg r n => ha[rs[↑r]?.getD 0 + n]?.getD 0
                | .RMemImm n => ha[n]?.getD 0 then
            1
          else
            0) = 1 := by
        simpa [if_pos hEqVals']
      simp [Asm.evalI]
      exact congrArg (Array.setIfInBounds rs 2) hBit
    have hEval2 :
        Asm.evalI rs1 ha (.Assgn (.LMemReg (hptr nRegs) 0) (.RReg (tmp nRegs))) = .inl (rs1, ha1) := by
      dsimp [ha1]
      simp [Asm.evalI, Asm.set, hTopReg1, hTmpReg1']
    cases hdst : genSlot' nRegs dst with
    | some f =>
        have hdst' : genSlotAux nRegs dst = some f := by
          simpa [genSlot'] using hdst
        have hHptrSt : Asm.getReg st.1 (hptr nRegs) = top := by
          simpa [st, genSlotL, genSlot', hdst', Asm.set] using
            (show Asm.getReg (Asm.setReg rs1 (regOfSlot nRegs f) top) (hptr nRegs) = top by
              rw [Asm.getReg_setReg_ne (rs := rs1) (r := regOfSlot nRegs f) (s := hptr nRegs)
                (v := top) (by simpa [eq_comm] using regOfSlot_ne_hptr f)]
              exact stateOk_hptr hState1)
        have hEval3 :
            Asm.evalI rs1 ha1 (.Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))) = .inl st := by
          dsimp [st]
          simp [Asm.evalI, Asm.set, genSlotL, genSlot', hdst', hTopReg1]
        have hEval4 :
            Asm.evalI st.1 st.2 (.Inc (hptr nRegs) 4) =
              .inl (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2) := by
          simp [Asm.evalI]
          simpa [Asm.setReg, Asm.getReg, hptr] using
            congrArg (fun n => Array.setIfInBounds st.1 0 (n + 4)) hHptrSt
        change Asm.evalIs rs ha
            [ .Eq (tmp nRegs) (genVar nRegs fs x) (genVar nRegs fs y)
            , .Assgn (.LMemReg (hptr nRegs) 0) (.RReg (tmp nRegs))
            , .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
            , .Inc (hptr nRegs) 4
            ] =
          (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none)
        rw [evalIs_cons_inl hEval1, evalIs_cons_inl hEval2]
        have hStep3 :
            Asm.evalIs rs1 ha1
              [ .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
              , .Inc (hptr nRegs) 4
              ] =
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] := by
          simpa using
            (evalIs_cons_inl
              (rs := rs1) (h := ha1) (rs' := st.1) (h' := st.2)
              (i := .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs)))
              (is := [.Inc (hptr nRegs) 4]) hEval3)
        rw [hStep3]
        have hStep4 :
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] =
            Asm.evalIs (Asm.setReg st.1 (hptr nRegs) (top + 4)) st.2 [] := by
          simpa using
            (evalIs_cons_inl
              (rs := st.1) (h := st.2)
              (rs' := Asm.setReg st.1 (hptr nRegs) (top + 4)) (h' := st.2)
              (i := .Inc (hptr nRegs) 4) (is := []) hEval4)
        rw [hStep4]
        rfl
    | none =>
        have hdst' : genSlotAux nRegs dst = none := by
          simpa [genSlot'] using hdst
        have hHptrSt : Asm.getReg st.1 (hptr nRegs) = top := by
          simpa [st, genSlotL, genSlot', hdst', Asm.set] using stateOk_hptr hState1
        have hEval3 :
            Asm.evalI rs1 ha1 (.Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))) = .inl st := by
          dsimp [st]
          simp [Asm.evalI, Asm.set, genSlotL, genSlot', hdst', hTopReg1]
        have hEval4 :
            Asm.evalI st.1 st.2 (.Inc (hptr nRegs) 4) =
              .inl (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2) := by
          simp [Asm.evalI]
          simpa [Asm.setReg, Asm.getReg, hptr] using
            congrArg (fun n => Array.setIfInBounds st.1 0 (n + 4)) hHptrSt
        change Asm.evalIs rs ha
            [ .Eq (tmp nRegs) (genVar nRegs fs x) (genVar nRegs fs y)
            , .Assgn (.LMemReg (hptr nRegs) 0) (.RReg (tmp nRegs))
            , .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
            , .Inc (hptr nRegs) 4
            ] =
          (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none)
        rw [evalIs_cons_inl hEval1, evalIs_cons_inl hEval2]
        have hStep3 :
            Asm.evalIs rs1 ha1
              [ .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
              , .Inc (hptr nRegs) 4
              ] =
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] := by
          simpa using
            (evalIs_cons_inl
              (rs := rs1) (h := ha1) (rs' := st.1) (h' := st.2)
              (i := .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs)))
              (is := [.Inc (hptr nRegs) 4]) hEval3)
        rw [hStep3]
        have hStep4 :
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] =
            Asm.evalIs (Asm.setReg st.1 (hptr nRegs) (top + 4)) st.2 [] := by
          simpa using
            (evalIs_cons_inl
              (rs := st.1) (h := st.2)
              (rs' := Asm.setReg st.1 (hptr nRegs) (top + 4)) (h' := st.2)
              (i := .Inc (hptr nRegs) 4) (is := []) hEval4)
        rw [hStep4]
        rfl
  constructor
  · rw [hEval]
  · rw [hEval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Asm.setReg_size]
      exact hSizeSt
    · exact Asm.getReg_setReg_eq
        (rs := st.1) (r := hptr nRegs) (v := top + 4) (by
          simpa [hptr, hSizeSt] using (show 0 < st.1.size by
            rw [hSizeSt]
            omega))
    · rw [Asm.getReg_setReg_ne (rs := st.1) (r := hptr nRegs) (s := rptr nRegs) (v := top + 4) (by
        intro hEq
        have : (0 : Nat) = 1 := by
          simpa [hptr, rptr] using congrArg Fin.val hEq
        omega)]
      exact hRptrSt
    · simpa using stateOk_slotsLen hState
    · have := stateOk_heapBase_le_top hState
      omega
    · have hMod := stateOk_top_mod hState
      omega
    · exact slotsOk_after_setHptr (hSlots := hSlotsTop) (hLe := Nat.le_refl _)
    · exact hHeapTop

set_option maxHeartbeats 800000 in
theorem stateOk_after_genPrimop_eq_false {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {dst : Nat} {x y : Flat.Var}
    {b1 b2 : LeanCompiler.Untyped.Base.Base}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hDst : dst < sls.length)
    (hGetX : Flat.get sls x = some (.VBase b1))
    (hGetY : Flat.get sls y = some (.VBase b2))
    (hNe : b1 ≠ b2) :
    (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Eq x y))).2.2 = none ∧
    StateOk fs scratch (top + 4) hf (Flat.updateAt sls dst (some (.VInl .VUnit)))
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Eq x y))).1
      (Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Eq x y))).2.1 := by
  let rs1 := Asm.setReg rs (tmp nRegs) 0
  let ha1 := Asm.heapSet ha top 0
  let st := Asm.set rs1 ha1 (genSlotL nRegs dst) top
  have hCompX :
      CComp fs scratch top hf ha (.VBase b1) (Asm.get rs ha (genVar nRegs fs x)) :=
    ccomp_of_genVar (hState := hState) hGetX
  have hCompY :
      CComp fs scratch top hf ha (.VBase b2) (Asm.get rs ha (genVar nRegs fs y)) :=
    ccomp_of_genVar (hState := hState) hGetY
  have hEncX : Asm.get rs ha (genVar nRegs fs x) = LeanCompiler.Untyped.Base.encode b1 :=
    ccomp_base_eq hCompX
  have hEncY : Asm.get rs ha (genVar nRegs fs y) = LeanCompiler.Untyped.Base.encode b2 :=
    ccomp_base_eq hCompY
  have hState1 : StateOk fs scratch top hf sls rs1 ha := by
    dsimp [rs1]
    exact stateOk_after_setTmp hState 0
  have hState2 : StateOk fs scratch top hf sls rs1 ha1 := by
    dsimp [ha1]
    exact stateOk_after_heapSet_nonref (hState := hState1) (hGe := Nat.le_refl _) (by
      intro hZero
      have hMod := stateOk_top_mod hState1
      omega)
  have hDstSlot : dst < scratch :=
    Nat.lt_of_lt_of_le hDst (stateOk_slotsLen hState)
  have hResComp : CComp fs scratch (top + 4) hf ha1 (.VInl .VUnit) top := by
    dsimp [ha1]
    exact ccomp_inl_unit_at_top
      (hBase := stateOk_heapBase_le_top hState)
      (hMod := stateOk_top_mod hState)
  have hSlotsTop :
      SlotsOk fs scratch (top + 4) hf (Flat.updateAt sls dst (some (.VInl .VUnit)))
        st.1 st.2 := by
    dsimp [st]
    exact slotsOk_after_setSlot_at_top
      (hSlots := stateOk_slotsOk hState2)
      (hSize := stateOk_regsSize hState2)
      (hLt := hDst) (hSlot := hDstSlot) (hTopLe := show top ≤ top + 4 by omega) hResComp
  have hHeapOld : HeapOk fs scratch top hf st.2 := by
    dsimp [st]
    exact heapOk_after_setSlot (hHeap := stateOk_heapOk hState2) (hSlot := hDstSlot)
  have hHeapTop : HeapOk fs scratch (top + 4) hf st.2 :=
    heapOk_increase_top (hHeap := hHeapOld) (hLe := by omega)
  have hSizeSt : st.1.size = 4 + nRegs := by
    simpa [st] using
      (show (Asm.set rs1 ha1 (genSlotL nRegs dst) top).1.size = 4 + nRegs by
        rw [regsSize_after_setSlot]
        exact stateOk_regsSize hState2)
  have hRptrSt : Asm.getReg st.1 (rptr nRegs) = refAddr scratch hf.length := by
    simpa [st] using
      (show Asm.getReg (Asm.set rs1 ha1 (genSlotL nRegs dst) top).1 (rptr nRegs) =
          refAddr scratch hf.length by
        rw [rptr_after_setSlot]
        exact stateOk_rptr hState2)
  have hEval :
      Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) (.Eq x y)) =
        (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none) := by
    have hTopReg : rs[0]?.getD 0 = top := by
      simpa [Asm.getReg, hptr] using stateOk_hptr hState
    have hTopReg1 : rs1[0]?.getD 0 = top := by
      simpa [rs1, Asm.getReg, hptr] using stateOk_hptr hState1
    have hTmpReg1 : Asm.getReg rs1 (tmp nRegs) = 0 := by
      dsimp [rs1]
      exact Asm.getReg_setReg_eq
        (rs := rs) (r := tmp nRegs) (v := 0) (by
          simpa [tmp, stateOk_regsSize hState] using (show 2 < rs.size by
            rw [stateOk_regsSize hState]
            omega))
    have hTmpReg1' : rs1[2]?.getD 0 = 0 := by
      simpa [Asm.getReg, tmp] using hTmpReg1
    have hEncNe : LeanCompiler.Untyped.Base.encode b1 ≠ LeanCompiler.Untyped.Base.encode b2 := by
      intro hEq
      apply hNe
      exact LeanCompiler.Untyped.Base.encode_inj hEq
    have hNeVals : Asm.get rs ha (genVar nRegs fs x) ≠ Asm.get rs ha (genVar nRegs fs y) := by
      rw [hEncX, hEncY]
      exact hEncNe
    have hNeVals' :
        (match
            match x with
            | .FuncVar l => Asm.Rval.RImm (genLabel fs l)
            | .Slot sl =>
                match genSlotAux nRegs sl with
                | some f => Asm.Rval.RReg ⟨4 + f.1, Nat.add_lt_add_left f.2 4⟩
                | none => Asm.Rval.RMemImm (sl - nRegs)
          with
          | .RImm l => l
          | .RReg r => rs[↑r]?.getD 0
          | .RMemReg r n => ha[rs[↑r]?.getD 0 + n]?.getD 0
          | .RMemImm n => ha[n]?.getD 0) ≠
        (match
            match y with
            | .FuncVar l => Asm.Rval.RImm (genLabel fs l)
            | .Slot sl =>
                match genSlotAux nRegs sl with
                | some f => Asm.Rval.RReg ⟨4 + f.1, Nat.add_lt_add_left f.2 4⟩
                | none => Asm.Rval.RMemImm (sl - nRegs)
          with
          | .RImm l => l
          | .RReg r => rs[↑r]?.getD 0
          | .RMemReg r n => ha[rs[↑r]?.getD 0 + n]?.getD 0
          | .RMemImm n => ha[n]?.getD 0) := by
      simpa [Asm.get, genVar, genSlotR] using hNeVals
    have hEval1 :
        Asm.evalI rs ha (.Eq (tmp nRegs) (genVar nRegs fs x) (genVar nRegs fs y)) = .inl (rs1, ha) := by
      dsimp [rs1]
      have hBit :
          (if
              (match
                  match x with
                  | .FuncVar l => Asm.Rval.RImm (genLabel fs l)
                  | .Slot sl =>
                      match genSlotAux nRegs sl with
                      | some f => Asm.Rval.RReg ⟨4 + f.1, Nat.add_lt_add_left f.2 4⟩
                      | none => Asm.Rval.RMemImm (sl - nRegs)
                with
                | .RImm l => l
                | .RReg r => rs[↑r]?.getD 0
                | .RMemReg r n => ha[rs[↑r]?.getD 0 + n]?.getD 0
                | .RMemImm n => ha[n]?.getD 0) =
                match
                  match y with
                  | .FuncVar l => Asm.Rval.RImm (genLabel fs l)
                  | .Slot sl =>
                      match genSlotAux nRegs sl with
                      | some f => Asm.Rval.RReg ⟨4 + f.1, Nat.add_lt_add_left f.2 4⟩
                      | none => Asm.Rval.RMemImm (sl - nRegs)
                with
                | .RImm l => l
                | .RReg r => rs[↑r]?.getD 0
                | .RMemReg r n => ha[rs[↑r]?.getD 0 + n]?.getD 0
                | .RMemImm n => ha[n]?.getD 0 then
            1
          else
            0) = 0 := by
        simpa [if_neg hNeVals']
      simp [Asm.evalI]
      exact congrArg (Array.setIfInBounds rs 2) hBit
    have hEval2 :
        Asm.evalI rs1 ha (.Assgn (.LMemReg (hptr nRegs) 0) (.RReg (tmp nRegs))) = .inl (rs1, ha1) := by
      dsimp [ha1]
      simp [Asm.evalI, Asm.set, hTopReg1, hTmpReg1']
    cases hdst : genSlot' nRegs dst with
    | some f =>
        have hdst' : genSlotAux nRegs dst = some f := by
          simpa [genSlot'] using hdst
        have hHptrSt : Asm.getReg st.1 (hptr nRegs) = top := by
          simpa [st, genSlotL, genSlot', hdst', Asm.set] using
            (show Asm.getReg (Asm.setReg rs1 (regOfSlot nRegs f) top) (hptr nRegs) = top by
              rw [Asm.getReg_setReg_ne (rs := rs1) (r := regOfSlot nRegs f) (s := hptr nRegs)
                (v := top) (by simpa [eq_comm] using regOfSlot_ne_hptr f)]
              exact stateOk_hptr hState1)
        have hEval3 :
            Asm.evalI rs1 ha1 (.Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))) = .inl st := by
          dsimp [st]
          simp [Asm.evalI, Asm.set, genSlotL, genSlot', hdst', hTopReg1]
        have hEval4 :
            Asm.evalI st.1 st.2 (.Inc (hptr nRegs) 4) =
              .inl (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2) := by
          simp [Asm.evalI]
          simpa [Asm.setReg, Asm.getReg, hptr] using
            congrArg (fun n => Array.setIfInBounds st.1 0 (n + 4)) hHptrSt
        change Asm.evalIs rs ha
            [ .Eq (tmp nRegs) (genVar nRegs fs x) (genVar nRegs fs y)
            , .Assgn (.LMemReg (hptr nRegs) 0) (.RReg (tmp nRegs))
            , .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
            , .Inc (hptr nRegs) 4
            ] =
          (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none)
        rw [evalIs_cons_inl hEval1, evalIs_cons_inl hEval2]
        have hStep3 :
            Asm.evalIs rs1 ha1
              [ .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
              , .Inc (hptr nRegs) 4
              ] =
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] := by
          simpa using
            (evalIs_cons_inl
              (rs := rs1) (h := ha1) (rs' := st.1) (h' := st.2)
              (i := .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs)))
              (is := [.Inc (hptr nRegs) 4]) hEval3)
        rw [hStep3]
        have hStep4 :
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] =
            Asm.evalIs (Asm.setReg st.1 (hptr nRegs) (top + 4)) st.2 [] := by
          simpa using
            (evalIs_cons_inl
              (rs := st.1) (h := st.2)
              (rs' := Asm.setReg st.1 (hptr nRegs) (top + 4)) (h' := st.2)
              (i := .Inc (hptr nRegs) 4) (is := []) hEval4)
        rw [hStep4]
        rfl
    | none =>
        have hdst' : genSlotAux nRegs dst = none := by
          simpa [genSlot'] using hdst
        have hHptrSt : Asm.getReg st.1 (hptr nRegs) = top := by
          simpa [st, genSlotL, genSlot', hdst', Asm.set] using stateOk_hptr hState1
        have hEval3 :
            Asm.evalI rs1 ha1 (.Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))) = .inl st := by
          dsimp [st]
          simp [Asm.evalI, Asm.set, genSlotL, genSlot', hdst', hTopReg1]
        have hEval4 :
            Asm.evalI st.1 st.2 (.Inc (hptr nRegs) 4) =
              .inl (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2) := by
          simp [Asm.evalI]
          simpa [Asm.setReg, Asm.getReg, hptr] using
            congrArg (fun n => Array.setIfInBounds st.1 0 (n + 4)) hHptrSt
        change Asm.evalIs rs ha
            [ .Eq (tmp nRegs) (genVar nRegs fs x) (genVar nRegs fs y)
            , .Assgn (.LMemReg (hptr nRegs) 0) (.RReg (tmp nRegs))
            , .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
            , .Inc (hptr nRegs) 4
            ] =
          (Asm.setReg st.1 (hptr nRegs) (top + 4), st.2, none)
        rw [evalIs_cons_inl hEval1, evalIs_cons_inl hEval2]
        have hStep3 :
            Asm.evalIs rs1 ha1
              [ .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs))
              , .Inc (hptr nRegs) 4
              ] =
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] := by
          simpa using
            (evalIs_cons_inl
              (rs := rs1) (h := ha1) (rs' := st.1) (h' := st.2)
              (i := .Assgn (genSlotL nRegs dst) (.RReg (hptr nRegs)))
              (is := [.Inc (hptr nRegs) 4]) hEval3)
        rw [hStep3]
        have hStep4 :
            Asm.evalIs st.1 st.2 [.Inc (hptr nRegs) 4] =
            Asm.evalIs (Asm.setReg st.1 (hptr nRegs) (top + 4)) st.2 [] := by
          simpa using
            (evalIs_cons_inl
              (rs := st.1) (h := st.2)
              (rs' := Asm.setReg st.1 (hptr nRegs) (top + 4)) (h' := st.2)
              (i := .Inc (hptr nRegs) 4) (is := []) hEval4)
        rw [hStep4]
        rfl
  constructor
  · rw [hEval]
  · rw [hEval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Asm.setReg_size]
      exact hSizeSt
    · exact Asm.getReg_setReg_eq
        (rs := st.1) (r := hptr nRegs) (v := top + 4) (by
          simpa [hptr, hSizeSt] using (show 0 < st.1.size by
            rw [hSizeSt]
            omega))
    · rw [Asm.getReg_setReg_ne (rs := st.1) (r := hptr nRegs) (s := rptr nRegs) (v := top + 4) (by
        intro hEq
        have : (0 : Nat) = 1 := by
          simpa [hptr, rptr] using congrArg Fin.val hEq
        omega)]
      exact hRptrSt
    · simpa using stateOk_slotsLen hState
    · have hBase := stateOk_heapBase_le_top hState
      omega
    · have hMod := stateOk_top_mod hState
      omega
    · exact slotsOk_after_setHptr (hSlots := hSlotsTop) (hLe := Nat.le_refl _)
    · exact hHeapTop

theorem stateOk_with_filler_slots {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha)
    {nSlots : Nat} (hLen : nSlots ≤ scratch) :
    StateOk fs scratch top hf (Flat.filler nSlots) rs ha := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stateOk_regsSize hState
  · exact stateOk_hptr hState
  · exact stateOk_rptr hState
  · simpa using hLen
  · exact stateOk_heapBase_le_top hState
  · exact stateOk_top_mod hState
  · intro sl v hGet
    rw [Flat.get_filler_slot nSlots sl] at hGet
    cases hGet
  · exact stateOk_heapOk hState

theorem evalState_eq_of_jumpNone {α β : Type} {st : α × β × Option Nat}
    (hNone : st.2.2 = none) :
    st = (st.1, st.2.1, none) := by
  cases st with
  | mk a rest =>
      cases rest with
      | mk b j =>
          cases hNone
          rfl

theorem stateOk_after_genPrimop {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf h2 : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {dst : Nat} {p : Flat.Primop} {v : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hDst : dst < sls.length)
    (hEval : Flat.EvalP sls hf p h2 v) :
    ∃ top' rs' ha',
      Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs dst) p) = (rs', ha', none) ∧
      StateOk fs scratch top' h2 (Flat.updateAt sls dst (some v)) rs' ha' := by
  cases hEval with
  | EvalUnit =>
      have hRes := stateOk_after_genPrimop_unit (nRegs := nRegs) (fs := fs)
        (hState := hState) (sl := dst) hDst
      refine ⟨top, _, _, ?_, hRes.2⟩
      exact evalState_eq_of_jumpNone hRes.1
  | EvalPair x1 x2 v1 v2 hGet1 hGet2 =>
      have hRes := stateOk_after_genPrimop_pair (nRegs := nRegs) (fs := fs)
        (hState := hState) (dst := dst) (x := x1) (y := x2) hDst hGet1 hGet2
      refine ⟨top + 4, _, _, ?_, hRes.2⟩
      exact evalState_eq_of_jumpNone hRes.1
  | EvalFst x v1 v2 hGet =>
      have hRes := stateOk_after_genPrimop_fst (nRegs := nRegs) (fs := fs)
        (hState := hState) (dst := dst) (x := x) hDst hGet
      refine ⟨top, _, _, ?_, hRes.2⟩
      exact evalState_eq_of_jumpNone hRes.1
  | EvalSnd x v1 v2 hGet =>
      have hRes := stateOk_after_genPrimop_snd (nRegs := nRegs) (fs := fs)
        (hState := hState) (dst := dst) (x := x) hDst hGet
      refine ⟨top, _, _, ?_, hRes.2⟩
      exact evalState_eq_of_jumpNone hRes.1
  | EvalInl x v hGet =>
      have hRes := stateOk_after_genPrimop_inl (nRegs := nRegs) (fs := fs)
        (hState := hState) (dst := dst) (x := x) hDst hGet
      refine ⟨top + 4, _, _, ?_, hRes.2⟩
      exact evalState_eq_of_jumpNone hRes.1
  | EvalInr x v hGet =>
      have hRes := stateOk_after_genPrimop_inr (nRegs := nRegs) (fs := fs)
        (hState := hState) (dst := dst) (x := x) hDst hGet
      refine ⟨top + 4, _, _, ?_, hRes.2⟩
      exact evalState_eq_of_jumpNone hRes.1
  | EvalNew x v hGet =>
      have hRes := stateOk_after_genPrimop_new (nRegs := nRegs) (fs := fs)
        (hState := hState) (dst := dst) (x := x) hDst hGet
      refine ⟨top, _, _, ?_, hRes.2⟩
      exact evalState_eq_of_jumpNone hRes.1
  | EvalRead x l v hGet hLookup =>
      cases x with
      | FuncVar fn =>
          simp [Flat.get] at hGet
      | Slot src =>
          have hRes := stateOk_after_genPrimop_read (nRegs := nRegs) (fs := fs)
            (hState := hState) (dst := dst) (src := src) (l := l) (v := v) hDst hGet hLookup
          refine ⟨top, _, _, ?_, hRes.2⟩
          exact evalState_eq_of_jumpNone hRes.1
  | EvalWrite x1 x2 l v hGet1 hGet2 =>
      have hRes := stateOk_after_genPrimop_write (nRegs := nRegs) (fs := fs)
        (hState := hState) (dst := dst) (x1 := x1) (x2 := x2) (l := l) (v := v)
        hDst hGet1 hGet2
      refine ⟨top, _, _, ?_, hRes.2⟩
      exact evalState_eq_of_jumpNone hRes.1
  | EvalConst b =>
      have hRes := stateOk_after_genPrimop_const (nRegs := nRegs) (fs := fs)
        (hState := hState) (sl := dst) (b := b) hDst
      refine ⟨top, _, _, ?_, hRes.2⟩
      exact evalState_eq_of_jumpNone hRes.1
  | EvalEqT x1 x2 b hGet1 hGet2 =>
      have hRes := stateOk_after_genPrimop_eq_true (nRegs := nRegs) (fs := fs)
        (hState := hState) (dst := dst) (x := x1) (y := x2) (b := b) hDst hGet1 hGet2
      refine ⟨top + 4, _, _, ?_, hRes.2⟩
      exact evalState_eq_of_jumpNone hRes.1
  | EvalEqF x1 x2 b1 b2 hGet1 hGet2 hNe =>
      have hRes := stateOk_after_genPrimop_eq_false (nRegs := nRegs) (fs := fs)
        (hState := hState) (dst := dst) (x := x1) (y := x2) (b1 := b1) (b2 := b2)
        hDst hGet1 hGet2 hNe
      refine ⟨top + 4, _, _, ?_, hRes.2⟩
      exact evalState_eq_of_jumpNone hRes.1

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
    (scratch nSlots : Nat) (hSlots : nSlots ≤ scratch) :
    StateOk fs scratch (heapBase scratch) [] (Flat.filler nSlots)
      (Asm.setReg
        (Asm.setReg (Asm.zeroRegs nRegs) (hptr nRegs) (heapBase scratch))
        (rptr nRegs) (refBase scratch))
      (#[] : Asm.Heap nRegs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · simpa using hSlots
  · exact Nat.le_refl _
  · exact heapBase_mod scratch
  · intro sl v hGet
    have hNone : Flat.get (Flat.filler nSlots) (.Slot sl) = none :=
      Flat.get_filler_slot nSlots sl
    rw [hNone] at hGet
    cases hGet
  · intro l v hLookup
    simp at hLookup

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

@[simp] def callSlots (fc : Flat.Func) (fn : Nat) (xv : Flat.Val) : List (Option Flat.Val) :=
  Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn), some xv]

theorem callSlots_length (fc : Flat.Func) (fn : Nat) (xv : Flat.Val) :
    (callSlots fc fn xv).length = Nat.pred (Nat.pred fc.nslots) + 2 := by
  simp [callSlots]

theorem callSlots_length_le {scratch nslots : Nat}
    (hTwo : 2 ≤ scratch) (hSlots : nslots ≤ scratch) :
    Nat.pred (Nat.pred nslots) + 2 ≤ scratch := by
  cases nslots with
  | zero =>
      simpa using hTwo
  | succ n =>
      cases n with
      | zero =>
          simpa using hTwo
      | succ n =>
          simpa using hSlots

theorem stateOk_change_slots {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls sls' : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hLen : sls'.length ≤ scratch)
    (hGetEq : ∀ x, Flat.get sls' x = Flat.get sls x) :
    StateOk fs scratch top hf sls' rs ha := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stateOk_regsSize hState
  · exact stateOk_hptr hState
  · exact stateOk_rptr hState
  · exact hLen
  · exact stateOk_heapBase_le_top hState
  · exact stateOk_top_mod hState
  · intro sl v hGet
    have hGet' : Flat.get sls (.Slot sl) = some v := by
      rw [← hGetEq (.Slot sl)]
      exact hGet
    exact stateOk_slotsOk hState sl v hGet'
  · exact stateOk_heapOk hState

theorem callSlots_get_zero (fc : Flat.Func) (fn : Nat) (xv : Flat.Val) :
    Flat.get (callSlots fc fn xv) (.Slot 0) = some xv := by
  rw [show callSlots fc fn xv =
      (Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)]) ++ [some xv] by
        simp [callSlots, List.append_assoc]]
  change (match TailList.lookup?
      ((Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)]) ++ [some xv]) 0 with
    | some o => o
    | none => none) = some xv
  rw [TailList.lookup?_append_singleton_zero]

theorem callSlots_get_one (fc : Flat.Func) (fn : Nat) (xv : Flat.Val) :
    Flat.get (callSlots fc fn xv) (.Slot 1) = some (.VProc fn) := by
  rw [show callSlots fc fn xv =
      (Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)]) ++ [some xv] by
        simp [callSlots, List.append_assoc]]
  change (match TailList.lookup?
      ((Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)]) ++ [some xv]) 1 with
    | some o => o
    | none => none) = some (.VProc fn)
  have hSucc :
      TailList.lookup?
        ((Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)]) ++ [some xv]) 1 =
      TailList.lookup? (Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)]) 0 := by
    exact TailList.lookup?_append_singleton_succ
      (xs := Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)])
      (x := some xv) (n := 0)
  rw [hSucc]
  rw [TailList.lookup?_append_singleton_zero]

theorem callSlots_get_succSucc (fc : Flat.Func) (fn : Nat) (xv : Flat.Val) (sl : Nat) :
    Flat.get (callSlots fc fn xv) (.Slot (sl + 2)) = none := by
  rw [show callSlots fc fn xv =
      (Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)]) ++ [some xv] by
        simp [callSlots, List.append_assoc]]
  change (match TailList.lookup?
      ((Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)]) ++ [some xv]) (sl + 2) with
    | some o => o
    | none => none) = none
  have hSucc1 :
      TailList.lookup?
        ((Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)]) ++ [some xv]) (sl + 2) =
      TailList.lookup? (Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)]) (sl + 1) := by
    exact TailList.lookup?_append_singleton_succ
      (xs := Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)])
      (x := some xv) (n := sl + 1)
  have hSucc2 :
      TailList.lookup?
        (Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn)]) (sl + 1) =
      TailList.lookup? (Flat.filler (Nat.pred (Nat.pred fc.nslots))) sl := by
    exact TailList.lookup?_append_singleton_succ
      (xs := Flat.filler (Nat.pred (Nat.pred fc.nslots)))
      (x := some (.VProc fn)) (n := sl)
  rw [hSucc1, hSucc2]
  change Flat.get (Flat.filler (Nat.pred (Nat.pred fc.nslots))) (.Slot sl) = none
  exact Flat.get_filler_slot (Nat.pred (Nat.pred fc.nslots)) sl

theorem updatedCallSlots_get_zero (fc : Flat.Func) (fn : Nat) (xv : Flat.Val) :
    Flat.get
      (Flat.updateAt
        (Flat.updateAt (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) 0 (some xv))
        1 (some (.VProc fn)))
      (.Slot 0) = some xv := by
  rw [Flat.get_updateAt_slot_ne
    (slots := Flat.updateAt (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) 0 (some xv))
    (n := 0) (m := 1) (v := some (.VProc fn)) (by decide)]
  exact Flat.get_updateAt_slot_eq_of_lt (slots := Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2))
    (n := 0) (v := some xv) (by simp)

theorem updatedCallSlots_get_one (fc : Flat.Func) (fn : Nat) (xv : Flat.Val) :
    Flat.get
      (Flat.updateAt
        (Flat.updateAt (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) 0 (some xv))
        1 (some (.VProc fn)))
      (.Slot 1) = some (.VProc fn) := by
  have hLt : 1 < (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)).length := by
    simp
  have hLt' :
      1 < (Flat.updateAt (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) 0 (some xv)).length := by
    rw [Flat.updateAt_length]
    exact hLt
  exact Flat.get_updateAt_slot_eq_of_lt
    (slots := Flat.updateAt (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) 0 (some xv))
    (n := 1) (v := some (.VProc fn)) hLt'

theorem updatedCallSlots_get_succSucc (fc : Flat.Func) (fn : Nat) (xv : Flat.Val) (sl : Nat) :
    Flat.get
      (Flat.updateAt
        (Flat.updateAt (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) 0 (some xv))
        1 (some (.VProc fn)))
      (.Slot (sl + 2)) = none := by
  rw [Flat.get_updateAt_slot_ne
    (slots := Flat.updateAt (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) 0 (some xv))
    (n := sl + 2) (m := 1) (v := some (.VProc fn)) (by omega)]
  rw [Flat.get_updateAt_slot_ne
    (slots := Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2))
    (n := sl + 2) (m := 0) (v := some xv) (by omega)]
  exact Flat.get_filler_slot (Nat.pred (Nat.pred fc.nslots) + 2) (sl + 2)

theorem callSlots_get_eq_updated (fc : Flat.Func) (fn : Nat) (xv : Flat.Val) :
    ∀ x,
      Flat.get (callSlots fc fn xv) x =
        Flat.get
          (Flat.updateAt
            (Flat.updateAt (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) 0 (some xv))
            1 (some (.VProc fn)))
          x := by
  intro x
  cases x with
  | FuncVar l =>
      simp [callSlots, Flat.get]
  | Slot sl =>
      cases sl with
      | zero =>
          rw [callSlots_get_zero, updatedCallSlots_get_zero]
      | succ sl =>
          cases sl with
          | zero =>
              rw [callSlots_get_one, updatedCallSlots_get_one]
          | succ sl =>
              rw [callSlots_get_succSucc, updatedCallSlots_get_succSucc]

def CodeAt {nRegs : Nat} (bls : List (Asm.Block nRegs)) (fs : List Flat.Func)
    (l : Nat) (e : Flat.Exp) : Prop :=
  ∃ tail, List.drop l bls = genCode nRegs fs l e ++ tail

def FuncsAt {nRegs : Nat} (bls : List (Asm.Block nRegs)) (fs : List Flat.Func) : Prop :=
  ∀ fn fc,
    Flat.lookup? fs fn = some fc →
      ∃ tail,
        List.drop (genLabel fs fn) bls =
          [([ .Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))
            , .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))
            ], .Jmp (.RImm (genLabel fs fn + 1)))] ++
          genCode nRegs fs (genLabel fs fn + 1) fc.body ++ tail

theorem funcsAt_genFuncs_aux {nRegs : Nat} {fsAll : List Flat.Func} :
    ∀ (start : Nat) (fs : List Flat.Func) (fn : Nat) (fc : Flat.Func),
      Flat.lookup? fs fn = some fc →
        ∃ tail,
          List.drop (genLabel fs fn) (genFuncs nRegs fsAll start fs) =
            [([ .Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))
              , .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))
              ], .Jmp (.RImm (start + genLabel fs fn + 1)))] ++
            genCode nRegs fsAll (start + genLabel fs fn + 1) fc.body ++ tail := by
  intro start fs fn fc hLookup
  revert start fn fc hLookup
  induction fs with
  | nil =>
      intro start fn fc hLookup
      simp [Flat.lookup?] at hLookup
  | cons f fs ih =>
      intro start fn fc hLookup
      by_cases hTop : fn = fs.length
      · have hEq : f = fc := by
          simpa [Flat.lookup?, hTop] using hLookup
        cases hEq
        refine ⟨genFuncs nRegs fsAll (start + (genCode nRegs fsAll (start + 1) f.body).length + 1) fs, ?_⟩
        simp [genFuncs, genLabel, hTop, List.append_assoc]
      · have hLookupTail : Flat.lookup? fs fn = some fc := by
          simpa [Flat.lookup?, hTop] using hLookup
        rcases ih
            (start := start + (genCode nRegs fsAll (start + 1) f.body).length + 1)
            (fn := fn) (fc := fc) hLookupTail with
          ⟨tail, hTail⟩
        refine ⟨tail, ?_⟩
        have hLabel :
            genLabel (f :: fs) fn =
              (genCode nRegs fsAll (start + 1) f.body).length + 1 + genLabel fs fn := by
          simp [genLabel, hTop, genCode_length, Nat.succ_eq_add_one, Nat.add_assoc,
            Nat.add_left_comm, Nat.add_comm]
        let entry : Asm.Block nRegs :=
          ([ .Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))
           , .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))
           ], .Jmp (.RImm (start + 1)))
        let recBlocks :=
          genFuncs nRegs fsAll (start + (genCode nRegs fsAll (start + 1) f.body).length + 1) fs
        have hDrop :
            List.drop (genLabel (f :: fs) fn) (genFuncs nRegs fsAll start (f :: fs)) =
              List.drop (genLabel fs fn) recBlocks := by
          rw [hLabel, genFuncs]
          simpa [entry, recBlocks, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            (List.drop_length_add_append
              (l₁ := entry :: genCode nRegs fsAll (start + 1) f.body)
              (l₂ := recBlocks) (i := genLabel fs fn))
        calc
          List.drop (genLabel (f :: fs) fn) (genFuncs nRegs fsAll start (f :: fs)) =
              List.drop (genLabel fs fn) recBlocks := hDrop
          _ =
              [([ .Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))
                , .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))
                ], .Jmp (.RImm (start + genLabel (f :: fs) fn + 1)))] ++
              genCode nRegs fsAll (start + genLabel (f :: fs) fn + 1) fc.body ++ tail := by
            simpa [recBlocks, hTop, hLabel, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm,
              Nat.add_comm] using hTail

theorem funcsAt_genProg {nRegs : Nat} (pr : Flat.Prog) :
    FuncsAt (genProg nRegs pr).1 pr.funcs := by
  intro fn fc hLookup
  let funcBlocks := genFuncs nRegs pr.funcs 0 pr.funcs
  let mainBlocks := genCode nRegs pr.funcs funcBlocks.length pr.body
  rcases funcsAt_genFuncs_aux (nRegs := nRegs) (fsAll := pr.funcs) 0 pr.funcs fn fc hLookup with
    ⟨tail, hTail⟩
  have hDropNe : List.drop (genLabel pr.funcs fn) funcBlocks ≠ [] := by
    rw [hTail]
    simp
  have hLe : genLabel pr.funcs fn ≤ funcBlocks.length := Nat.le_of_lt
      (List.length_lt_of_drop_ne_nil hDropNe)
  refine ⟨tail ++ mainBlocks, ?_⟩
  have hDropAppend :
      List.drop (genLabel pr.funcs fn) (funcBlocks ++ mainBlocks) =
        List.drop (genLabel pr.funcs fn) funcBlocks ++ mainBlocks := by
    simpa [funcBlocks, mainBlocks] using
      (List.drop_append_of_le_length
        (l₁ := funcBlocks) (l₂ := mainBlocks) (i := genLabel pr.funcs fn) hLe)
  rw [show (genProg nRegs pr).1 = funcBlocks ++ mainBlocks by
    simp [genProg, funcBlocks, mainBlocks]]
  rw [hDropAppend, hTail]
  simp [List.append_assoc]

theorem funcsAt_entry_lookup {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {fn : Nat} {fc : Flat.Func}
    (hFuncs : FuncsAt bls fs)
    (hLookup : Flat.lookup? fs fn = some fc) :
    bls[genLabel fs fn]? =
      some ([ .Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))
            , .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))
            ], .Jmp (.RImm (genLabel fs fn + 1))) := by
  rcases hFuncs fn fc hLookup with ⟨tail, hDrop⟩
  have hHead :
      bls[genLabel fs fn]? = (List.drop (genLabel fs fn) bls).head? := by
    simpa using (List.head?_drop (l := bls) (i := genLabel fs fn)).symm
  rw [hDrop] at hHead
  simpa using hHead

theorem funcsAt_body {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {fn : Nat} {fc : Flat.Func}
    (hFuncs : FuncsAt bls fs)
    (hLookup : Flat.lookup? fs fn = some fc) :
    CodeAt bls fs (genLabel fs fn + 1) fc.body := by
  rcases hFuncs fn fc hLookup with ⟨tail, hDrop⟩
  refine ⟨tail, ?_⟩
  calc
    List.drop (genLabel fs fn + 1) bls =
      List.drop 1 (List.drop (genLabel fs fn) bls) := by
        simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = genCode nRegs fs (genLabel fs fn + 1) fc.body ++ tail := by
      rw [hDrop]
      simp

theorem codeAt_lookup {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {l : Nat} {e : Flat.Exp} (hCode : CodeAt bls fs l e) :
    bls[l]? = (genCode nRegs fs l e).head? := by
  rcases hCode with ⟨tail, hDrop⟩
  have hHead : bls[l]? = (List.drop l bls).head? := by
    simpa using (List.head?_drop (l := bls) (i := l)).symm
  rw [hDrop] at hHead
  cases e <;> simpa [genCode] using hHead

theorem codeAt_assign_tail {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {l sl : Nat} {p : Flat.Primop} {e : Flat.Exp}
    (hCode : CodeAt bls fs l (.Assign sl p e)) :
    CodeAt bls fs (l + 1) e := by
  rcases hCode with ⟨tail, hDrop⟩
  refine ⟨tail, ?_⟩
  calc
    List.drop (l + 1) bls = List.drop 1 (List.drop l bls) := by
      simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = genCode nRegs fs (l + 1) e ++ tail := by
      rw [hDrop]
      simp [genCode]

theorem codeAt_case_left {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {l sl1 sl2 : Nat} {x : Flat.Var} {e1 e2 : Flat.Exp}
    (hCode : CodeAt bls fs l (.ECase x sl1 e1 sl2 e2)) :
    CodeAt bls fs (l + 1) e1 := by
  rcases hCode with ⟨tail, hDrop⟩
  refine ⟨([([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)],
      .Jmp (.RImm (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1)))] ++
      genCode nRegs fs (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail), ?_⟩
  have h :
      List.drop (l + 1) bls = List.drop 1 (List.drop l bls) := by
      simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have h' :
      List.drop 1 (List.drop l bls) = genCode nRegs fs (l + 1) e1 ++
        [([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)],
          .Jmp (.RImm (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1)))] ++
        genCode nRegs fs (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail := by
      rw [hDrop]
      simp [genCode]
  have hFlat :
      List.drop (l + 1) bls = genCode nRegs fs (l + 1) e1 ++
        [([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)],
          .Jmp (.RImm (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1)))] ++
        genCode nRegs fs (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail := by
    exact h.trans h'
  simpa [List.append_assoc] using hFlat

theorem codeAt_case_right_prep_lookup {nRegs : Nat} {bls : List (Asm.Block nRegs)}
    {fs : List Flat.Func} {l sl1 sl2 : Nat} {x : Flat.Var} {e1 e2 : Flat.Exp}
    (hCode : CodeAt bls fs l (.ECase x sl1 e1 sl2 e2)) :
    bls[l + 1 + (genCode nRegs fs (l + 1) e1).length]? =
      some ([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)],
        .Jmp (.RImm (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1))) := by
  rcases hCode with ⟨tail, hDrop⟩
  let prep : Asm.Block nRegs :=
    ([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)],
      .Jmp (.RImm (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1)))
  have hDropLeft :
      List.drop (l + 1) bls =
        genCode nRegs fs (l + 1) e1 ++ prep :: genCode nRegs fs
          (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail := by
    calc
      List.drop (l + 1) bls = List.drop 1 (List.drop l bls) := by
        simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = genCode nRegs fs (l + 1) e1 ++ prep :: genCode nRegs fs
          (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail := by
        rw [hDrop]
        simp [genCode, prep, List.append_assoc]
  have hDrop' :
      List.drop (l + 1 + (genCode nRegs fs (l + 1) e1).length) bls =
        [prep] ++
        genCode nRegs fs (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail := by
    calc
      List.drop (l + 1 + (genCode nRegs fs (l + 1) e1).length) bls =
          List.drop (genCode nRegs fs (l + 1) e1).length (List.drop (l + 1) bls) := by
            simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ =
          [prep] ++
          genCode nRegs fs (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail := by
        rw [hDropLeft]
        simpa [List.drop_length_add_append, List.append_assoc]
  have hHead :
      bls[l + 1 + (genCode nRegs fs (l + 1) e1).length]? =
        (List.drop (l + 1 + (genCode nRegs fs (l + 1) e1).length) bls).head? := by
    simpa using
      (List.head?_drop (l := bls) (i := l + 1 + (genCode nRegs fs (l + 1) e1).length)).symm
  rw [hDrop'] at hHead
  simpa [prep] using hHead

theorem codeAt_case_right {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {l sl1 sl2 : Nat} {x : Flat.Var} {e1 e2 : Flat.Exp}
    (hCode : CodeAt bls fs l (.ECase x sl1 e1 sl2 e2)) :
    CodeAt bls fs (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 := by
  rcases hCode with ⟨tail, hDrop⟩
  let prep : Asm.Block nRegs :=
    ([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)],
      .Jmp (.RImm (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1)))
  have hDropLeft :
      List.drop (l + 1) bls =
        genCode nRegs fs (l + 1) e1 ++ prep :: genCode nRegs fs
          (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail := by
    calc
      List.drop (l + 1) bls = List.drop 1 (List.drop l bls) := by
        simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = genCode nRegs fs (l + 1) e1 ++ prep :: genCode nRegs fs
          (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail := by
        rw [hDrop]
        simp [genCode, prep, List.append_assoc]
  have hDrop' :
      List.drop (l + 1 + (genCode nRegs fs (l + 1) e1).length) bls =
        [prep] ++
        genCode nRegs fs (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail := by
    calc
      List.drop (l + 1 + (genCode nRegs fs (l + 1) e1).length) bls =
          List.drop (genCode nRegs fs (l + 1) e1).length (List.drop (l + 1) bls) := by
            simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ =
          [prep] ++
          genCode nRegs fs (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail := by
        rw [hDropLeft]
        simpa [List.drop_length_add_append, List.append_assoc]
  refine ⟨tail, ?_⟩
  calc
    List.drop (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) bls =
      List.drop 1 (List.drop (l + 1 + (genCode nRegs fs (l + 1) e1).length) bls) := by
        simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = genCode nRegs fs (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 ++ tail := by
      rw [hDrop']
      simp

theorem codeAt_genProg_body {nRegs : Nat} (pr : Flat.Prog) :
    CodeAt (genProg nRegs pr).1 pr.funcs
      (genFuncs nRegs pr.funcs 0 pr.funcs).length pr.body := by
  refine ⟨[], ?_⟩
  simp [genProg, CodeAt]

theorem evalLabel_halt {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {l : Nat} {x : Flat.Var} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs} :
    CodeAt bls fs l (.EHalt x) →
      Asm.EvalLabel bls rs ha l ha (.Ans (Asm.get rs ha (genVar nRegs fs x))) := by
  intro hCode
  refine ⟨([], .Halt (genVar nRegs fs x)), ?_, ?_⟩
  · simpa [genCode] using codeAt_lookup (nRegs := nRegs) (hCode := hCode)
  · exact Asm.EvalBlock.Halt (by simp [Asm.evalIs])

theorem evalLabel_fail {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {l : Nat} {x : Flat.Var} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs} :
    CodeAt bls fs l (.EUncaught x) →
      Asm.EvalLabel bls rs ha l ha (.Ex (Asm.get rs ha (genVar nRegs fs x))) := by
  intro hCode
  refine ⟨([], .Fail (genVar nRegs fs x)), ?_, ?_⟩
  · simpa [genCode] using codeAt_lookup (nRegs := nRegs) (hCode := hCode)
  · exact Asm.EvalBlock.Fail (by simp [Asm.evalIs])

theorem evalLabel_assign {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {l sl : Nat} {p : Flat.Primop} {e : Flat.Exp}
    {rs rs' : Asm.Regs nRegs} {ha ha' h2 : Asm.Heap nRegs} {r2 : Asm.Result}
    (hCode : CodeAt bls fs l (.Assign sl p e))
    (hPrim : Asm.evalIs rs ha (genPrimop nRegs fs (genSlotL nRegs sl) p) = (rs', ha', none))
    (hNext : Asm.EvalLabel bls rs' ha' (l + 1) h2 r2) :
    Asm.EvalLabel bls rs ha l h2 r2 := by
  rcases hNext with ⟨b, hLookupNext, hEvalNext⟩
  refine ⟨(genPrimop nRegs fs (genSlotL nRegs sl) p, .Jmp (.RImm (l + 1))), ?_, ?_⟩
  · simpa [genCode] using codeAt_lookup (nRegs := nRegs) (hCode := hCode)
  · exact Asm.EvalBlock.Jmp hPrim (by simp [Asm.get]) hLookupNext hEvalNext

theorem stateOk_after_call_entry {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {x : Flat.Var} {fn : Nat} {fc : Flat.Func} {xv : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hTwo : 2 ≤ scratch)
    (hFcSlots : fc.nslots ≤ scratch)
    (hGetX : Flat.get sls x = some xv) :
    let xw := Asm.get rs ha (genVar nRegs fs x)
    let rsCall := Asm.setReg (Asm.setReg rs (self nRegs) (genLabel fs fn)) (arg nRegs) xw
    let st0 := Asm.set rsCall ha (genSlotL nRegs 0) xw
    let st1 := Asm.set st0.1 st0.2 (genSlotL nRegs 1) (genLabel fs fn)
    StateOk fs scratch top hf (callSlots fc fn xv) st1.1 st1.2 := by
  intro xw rsCall st0 st1
  have hCompX : CComp fs scratch top hf ha xv xw := by
    simpa [xw] using ccomp_of_genVar (nRegs := nRegs) (hState := hState) (hGet := hGetX)
  have hStateCall : StateOk fs scratch top hf sls rsCall ha := by
    dsimp [rsCall]
    exact stateOk_after_setTmp
      (stateOk_after_setSelf (nRegs := nRegs) hState (genLabel fs fn)) xw
  have hStateFill : StateOk fs scratch top hf
      (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) rsCall ha := by
    exact stateOk_with_filler_slots (hState := hStateCall)
      (callSlots_length_le (scratch := scratch) (nslots := fc.nslots) hTwo hFcSlots)
  have hState0 : StateOk fs scratch top hf
      (Flat.updateAt (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) 0 (some xv))
      st0.1 st0.2 := by
    dsimp [st0]
    have hLt0 : 0 < (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)).length := by
      simp
    exact stateOk_after_setSlot (nRegs := nRegs) (hState := hStateFill) (hLt := hLt0) hCompX
  have hState1 : StateOk fs scratch top hf
      (Flat.updateAt
        (Flat.updateAt (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) 0 (some xv))
        1 (some (.VProc fn)))
      st1.1 st1.2 := by
    dsimp [st1]
    have hLt1 : 1 < (Flat.updateAt (Flat.filler (Nat.pred (Nat.pred fc.nslots) + 2)) 0 (some xv)).length := by
      rw [Flat.updateAt_length]
      simp
    exact stateOk_after_setSlot (nRegs := nRegs) (hState := hState0) (hLt := by
      exact hLt1) (CComp.CompProc fn)
  have hCallLen : (callSlots fc fn xv).length ≤ scratch := by
    simpa [callSlots_length] using callSlots_length_le (scratch := scratch) (nslots := fc.nslots) hTwo hFcSlots
  exact stateOk_change_slots
    (hState := hState1)
    (hLen := hCallLen)
    (hGetEq := callSlots_get_eq_updated (fc := fc) (fn := fn) (xv := xv))

theorem evalLabel_call {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {scratch top : Nat} {hf : List Flat.Val} {sls : List (Option Flat.Val)}
    {l fn : Nat} {fc : Flat.Func} {f x : Flat.Var}
    {rs : Asm.Regs nRegs} {ha h2 : Asm.Heap nRegs} {r2 : Asm.Result}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hCode : CodeAt bls fs l (.Call f x))
    (hFuncs : FuncsAt bls fs)
    (hGetF : Flat.get sls f = some (.VProc fn))
    (hLookup : Flat.lookup? fs fn = some fc) :
    let xw := Asm.get rs ha (genVar nRegs fs x)
    let rsCall := Asm.setReg (Asm.setReg rs (self nRegs) (genLabel fs fn)) (arg nRegs) xw
    let st0 := Asm.set rsCall ha (genSlotL nRegs 0) xw
    let st1 := Asm.set st0.1 st0.2 (genSlotL nRegs 1) (genLabel fs fn)
    Asm.EvalLabel bls st1.1 st1.2 (genLabel fs fn + 1) h2 r2 →
      Asm.EvalLabel bls rs ha l h2 r2 := by
  intro xw rsCall st0 st1 hNext
  rcases hNext with ⟨bBody, hLookupBody, hEvalBody⟩
  have hFComp : CComp fs scratch top hf ha (.VProc fn) (Asm.get rs ha (genVar nRegs fs f)) :=
    ccomp_of_genVar (nRegs := nRegs) (hState := hState) (hGet := hGetF)
  have hFWord : Asm.get rs ha (genVar nRegs fs f) = genLabel fs fn :=
    ccomp_proc_eq hFComp
  have hRegsSize : rs.size = 4 + nRegs := stateOk_regsSize hState
  have hCallStep1 :
      Asm.evalI rs ha (.Assgn (.LReg (self nRegs)) (genVar nRegs fs f)) =
        .inl (Asm.setReg rs (self nRegs) (genLabel fs fn), ha) := by
    change Sum.inl (Asm.set rs ha (.LReg (self nRegs)) (Asm.get rs ha (genVar nRegs fs f))) =
      .inl (Asm.setReg rs (self nRegs) (genLabel fs fn), ha)
    rw [hFWord]
    rfl
  have hCallStep2 :
      Asm.evalI (Asm.setReg rs (self nRegs) (genLabel fs fn)) ha
          (.Assgn (.LReg (arg nRegs)) (genVar nRegs fs x)) =
        .inl (rsCall, ha) := by
    have hXPres :
        Asm.get (Asm.setReg rs (self nRegs) (genLabel fs fn)) ha (genVar nRegs fs x) =
          Asm.get rs ha (genVar nRegs fs x) :=
      get_genVar_after_setSelf
        (nRegs := nRegs) (fs := fs)
        (rs := rs) (ha := ha) (x := x) (w := genLabel fs fn)
    have hXWord :
        Asm.get (Asm.setReg rs (self nRegs) (genLabel fs fn)) ha (genVar nRegs fs x) = xw := by
      simpa [xw] using hXPres
    change Sum.inl
        (Asm.set (Asm.setReg rs (self nRegs) (genLabel fs fn)) ha (.LReg (arg nRegs))
          (Asm.get (Asm.setReg rs (self nRegs) (genLabel fs fn)) ha (genVar nRegs fs x))) =
      .inl (rsCall, ha)
    rw [hXWord]
    rfl
  have hEvalCallIs :
      Asm.evalIs rs ha
        [ .Assgn (.LReg (self nRegs)) (genVar nRegs fs f)
        , .Assgn (.LReg (arg nRegs)) (genVar nRegs fs x)
        ] = (rsCall, ha, none) := by
    calc
      Asm.evalIs rs ha
          [ .Assgn (.LReg (self nRegs)) (genVar nRegs fs f)
          , .Assgn (.LReg (arg nRegs)) (genVar nRegs fs x)
          ] =
          Asm.evalIs (Asm.setReg rs (self nRegs) (genLabel fs fn)) ha
            [ .Assgn (.LReg (arg nRegs)) (genVar nRegs fs x) ] := by
              simpa using Asm.evalIs_cons_inl (is := [ .Assgn (.LReg (arg nRegs)) (genVar nRegs fs x) ]) hCallStep1
      _ = (rsCall, ha, none) := by
            rw [Asm.evalIs, hCallStep2]
            rfl
  have hArgWord :
      Asm.get rsCall ha (.RReg (arg nRegs)) = xw := by
    have hArgLt : (arg nRegs).1 < (Asm.setReg rs (self nRegs) (genLabel fs fn)).size := by
      rw [Asm.setReg_size]
      simpa [arg, tmp, hRegsSize] using (show 2 < 4 + nRegs by omega)
    change Asm.getReg rsCall (arg nRegs) = xw
    simpa [rsCall] using
      (Asm.getReg_setReg_eq
        (rs := Asm.setReg rs (self nRegs) (genLabel fs fn))
        (r := arg nRegs) (v := xw) hArgLt)
  have hSelfWordCall :
      Asm.get rsCall ha (.RReg (self nRegs)) = genLabel fs fn := by
    have hSelfLt : (self nRegs).1 < rs.size := by
      simpa [self, hRegsSize] using (show 3 < 4 + nRegs by omega)
    rw [show Asm.get rsCall ha (.RReg (self nRegs)) =
        Asm.getReg rsCall (self nRegs) by simp [Asm.get]]
    rw [show rsCall = Asm.setReg (Asm.setReg rs (self nRegs) (genLabel fs fn)) (arg nRegs) xw by rfl]
    rw [Asm.getReg_setReg_ne
      (rs := Asm.setReg rs (self nRegs) (genLabel fs fn))
      (r := arg nRegs) (s := self nRegs) (v := xw) (by
        intro hEq
        have : (2 : Nat) = 3 := by
          simpa [arg, tmp, self] using congrArg Fin.val hEq
        omega)]
    exact Asm.getReg_setReg_eq
      (rs := rs) (r := self nRegs) (v := genLabel fs fn) hSelfLt
  have hEntryStep1 :
      Asm.evalI rsCall ha (.Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))) =
        .inl st0 := by
    change Sum.inl (Asm.set rsCall ha (genSlotL nRegs 0) (Asm.get rsCall ha (.RReg (arg nRegs)))) =
      .inl st0
    rw [hArgWord]
  have hSelfWordSt0 :
      Asm.get st0.1 st0.2 (.RReg (self nRegs)) = genLabel fs fn := by
    change Asm.getReg st0.1 (self nRegs) = genLabel fs fn
    simpa [st0] using
      (show Asm.getReg (Asm.set rsCall ha (genSlotL nRegs 0) xw).1 (self nRegs) = genLabel fs fn by
        rw [self_after_setSlot]
        simpa [Asm.get] using hSelfWordCall)
  have hEntryStep2 :
      Asm.evalI st0.1 st0.2 (.Assgn (genSlotL nRegs 1) (.RReg (self nRegs))) =
        .inl st1 := by
    change Sum.inl (Asm.set st0.1 st0.2 (genSlotL nRegs 1) (Asm.get st0.1 st0.2 (.RReg (self nRegs)))) =
      .inl st1
    rw [hSelfWordSt0]
  have hEvalEntryIs :
      Asm.evalIs rsCall ha
        [ .Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))
        , .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))
        ] = (st1.1, st1.2, none) := by
    calc
      Asm.evalIs rsCall ha
          [ .Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))
          , .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))
          ] =
          Asm.evalIs st0.1 st0.2 [ .Assgn (genSlotL nRegs 1) (.RReg (self nRegs)) ] := by
            exact Asm.evalIs_cons_inl
              (is := [ .Assgn (genSlotL nRegs 1) (.RReg (self nRegs)) ]) hEntryStep1
      _ = (st1.1, st1.2, none) := by
            rw [Asm.evalIs, hEntryStep2]
            rfl
  have hEntryLookup :
      bls[genLabel fs fn]? =
        some ([ .Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))
              , .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))
              ], .Jmp (.RImm (genLabel fs fn + 1))) :=
    funcsAt_entry_lookup (nRegs := nRegs) hFuncs hLookup
  have hEntryEval :
      Asm.EvalBlock bls rsCall ha
        ([ .Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))
         , .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))
         ], .Jmp (.RImm (genLabel fs fn + 1))) h2 r2 := by
    exact Asm.EvalBlock.Jmp hEvalEntryIs (by simp [Asm.get]) hLookupBody hEvalBody
  have hCallTarget :
      Asm.get rsCall ha (genVar nRegs fs f) = genLabel fs fn := by
    calc
      Asm.get rsCall ha (genVar nRegs fs f)
          = Asm.get (Asm.setReg (Asm.setReg rs (self nRegs) (genLabel fs fn)) (arg nRegs) xw)
              ha (genVar nRegs fs f) := by
                rfl
      _ = Asm.get (Asm.setReg rs (self nRegs) (genLabel fs fn)) ha (genVar nRegs fs f) := by
            exact get_genVar_after_setTmp
              (nRegs := nRegs) (fs := fs)
              (rs := Asm.setReg rs (self nRegs) (genLabel fs fn)) (ha := ha) (x := f) (w := xw)
      _ = Asm.get rs ha (genVar nRegs fs f) := by
            exact get_genVar_after_setSelf
              (nRegs := nRegs) (fs := fs)
              (rs := rs) (ha := ha) (x := f) (w := genLabel fs fn)
      _ = genLabel fs fn := hFWord
  refine ⟨([ .Assgn (.LReg (self nRegs)) (genVar nRegs fs f)
           , .Assgn (.LReg (arg nRegs)) (genVar nRegs fs x)
           ], .Jmp (genVar nRegs fs f)), ?_, ?_⟩
  · simpa [genCode] using codeAt_lookup (nRegs := nRegs) (hCode := hCode)
  · exact Asm.EvalBlock.Jmp hEvalCallIs hCallTarget hEntryLookup hEntryEval

theorem stateOk_after_case_left {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {x : Flat.Var} {sl1 : Nat} {v : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hGet : Flat.get sls x = some (.VInl v))
    (hLt : sl1 < sls.length) :
    let addr := Asm.get rs ha (genVar nRegs fs x)
    let rsTmp := Asm.setReg rs (tmp nRegs) addr
    let st := Asm.set rsTmp ha (genSlotL nRegs sl1) (Asm.heapGet ha (addr + 1))
    StateOk fs scratch top hf (Flat.updateAt sls sl1 (some v)) st.1 st.2 := by
  intro addr rsTmp st
  have hCompInl : CComp fs scratch top hf ha (.VInl v) addr := by
    simpa [addr] using ccomp_of_genVar (nRegs := nRegs) (hState := hState) (hGet := hGet)
  have hField : CComp fs scratch top hf ha v (Asm.heapGet ha (addr + 1)) :=
    ccomp_inl_field hCompInl
  have hStateTmp : StateOk fs scratch top hf sls rsTmp ha := by
    dsimp [rsTmp]
    exact stateOk_after_setTmp (nRegs := nRegs) hState addr
  dsimp [st]
  exact stateOk_after_setSlot (nRegs := nRegs) (hState := hStateTmp) (hLt := hLt) hField

theorem evalLabel_case_left {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {scratch top : Nat} {hf : List Flat.Val} {sls : List (Option Flat.Val)}
    {l sl1 sl2 : Nat} {x : Flat.Var} {e1 e2 : Flat.Exp} {v : Flat.Val}
    {rs : Asm.Regs nRegs} {ha h2 : Asm.Heap nRegs} {r2 : Asm.Result}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hCode : CodeAt bls fs l (.ECase x sl1 e1 sl2 e2))
    (hGet : Flat.get sls x = some (.VInl v)) :
    let addr := Asm.get rs ha (genVar nRegs fs x)
    let rsTmp := Asm.setReg rs (tmp nRegs) addr
    let st := Asm.set rsTmp ha (genSlotL nRegs sl1) (Asm.heapGet ha (addr + 1))
    Asm.EvalLabel bls st.1 st.2 (l + 1) h2 r2 →
      Asm.EvalLabel bls rs ha l h2 r2 := by
  intro addr rsTmp st hNext
  rcases hNext with ⟨bNext, hLookupNext, hEvalNext⟩
  have hCompInl : CComp fs scratch top hf ha (.VInl v) addr := by
    simpa [addr] using ccomp_of_genVar (nRegs := nRegs) (hState := hState) (hGet := hGet)
  have hTag : Asm.heapGet ha addr = 0 := ccomp_inl_tag hCompInl
  have hRegsSize : rs.size = 4 + nRegs := stateOk_regsSize hState
  have hTmpLt : (tmp nRegs).1 < rs.size := by
    simpa [tmp, hRegsSize] using (show 2 < 4 + nRegs by omega)
  have hStep1 :
      Asm.evalI rs ha (.Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x)) =
        .inl (rsTmp, ha) := by
    simp [Asm.evalI, Asm.set, rsTmp, addr]
  have hTmpWord : Asm.getReg rsTmp (tmp nRegs) = addr := by
    dsimp [rsTmp]
    exact Asm.getReg_setReg_eq (rs := rs) (r := tmp nRegs) (v := addr) hTmpLt
  have hStep2 :
      Asm.evalI rsTmp ha (.Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)) =
        .inl (rsTmp, ha) := by
    have hRead : Asm.get rsTmp ha (.RMemReg (tmp nRegs) 0) = 0 := by
      rw [Asm.get, hTmpWord, Nat.add_zero]
      exact hTag
    change (if Asm.get rsTmp ha (.RMemReg (tmp nRegs) 0) = 0 then
        Sum.inl (rsTmp, ha) else
        Sum.inr (l + 1 + (genCode nRegs fs (l + 1) e1).length)) = .inl (rsTmp, ha)
    rw [hRead]
    rfl
  have hStep3 :
      Asm.evalI rsTmp ha (.Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)) =
        .inl st := by
    have hRead : Asm.get rsTmp ha (.RMemReg (tmp nRegs) 1) = Asm.heapGet ha (addr + 1) := by
      rw [Asm.get, hTmpWord]
    change Sum.inl (Asm.set rsTmp ha (genSlotL nRegs sl1) (Asm.get rsTmp ha (.RMemReg (tmp nRegs) 1))) =
      .inl st
    rw [hRead]
  have hEvalCaseIs :
      Asm.evalIs rs ha
        [ .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x)
        , .Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)
        , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
        ] = (st.1, st.2, none) := by
    calc
      Asm.evalIs rs ha
          [ .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x)
          , .Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)
          , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
          ] =
          Asm.evalIs rsTmp ha
            [ .Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)
            , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
            ] := by
              simpa using Asm.evalIs_cons_inl
                (is := [ .Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)
                        , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1) ]) hStep1
      _ = Asm.evalIs rsTmp ha [ .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1) ] := by
            simpa using Asm.evalIs_cons_inl
              (is := [ .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1) ]) hStep2
      _ = (st.1, st.2, none) := by
            rw [Asm.evalIs, hStep3]
            rfl
  refine ⟨([ .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x)
           , .Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)
           , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
           ], .Jmp (.RImm (l + 1))), ?_, ?_⟩
  · simpa [genCode] using codeAt_lookup (nRegs := nRegs) (hCode := hCode)
  · exact Asm.EvalBlock.Jmp hEvalCaseIs (by simp [Asm.get]) hLookupNext hEvalNext

theorem stateOk_after_case_right_prep {nRegs : Nat}
    {fs : List Flat.Func} {scratch top : Nat} {hf : List Flat.Val}
    {sls : List (Option Flat.Val)} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
    {x : Flat.Var} {sl2 : Nat} {v : Flat.Val}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hGet : Flat.get sls x = some (.VInr v))
    (hLt : sl2 < sls.length) :
    let addr := Asm.get rs ha (genVar nRegs fs x)
    let rsTmp := Asm.setReg rs (tmp nRegs) addr
    let st := Asm.set rsTmp ha (genSlotL nRegs sl2) (Asm.heapGet ha (addr + 1))
    StateOk fs scratch top hf (Flat.updateAt sls sl2 (some v)) st.1 st.2 := by
  intro addr rsTmp st
  have hCompInr : CComp fs scratch top hf ha (.VInr v) addr := by
    simpa [addr] using ccomp_of_genVar (nRegs := nRegs) (hState := hState) (hGet := hGet)
  have hField : CComp fs scratch top hf ha v (Asm.heapGet ha (addr + 1)) :=
    ccomp_inr_field hCompInr
  have hStateTmp : StateOk fs scratch top hf sls rsTmp ha := by
    dsimp [rsTmp]
    exact stateOk_after_setTmp (nRegs := nRegs) hState addr
  dsimp [st]
  exact stateOk_after_setSlot (nRegs := nRegs) (hState := hStateTmp) (hLt := hLt) hField

theorem evalLabel_case_right {nRegs : Nat} {bls : List (Asm.Block nRegs)} {fs : List Flat.Func}
    {scratch top : Nat} {hf : List Flat.Val} {sls : List (Option Flat.Val)}
    {l sl1 sl2 : Nat} {x : Flat.Var} {e1 e2 : Flat.Exp} {v : Flat.Val}
    {rs : Asm.Regs nRegs} {ha h2 : Asm.Heap nRegs} {r2 : Asm.Result}
    (hState : StateOk fs scratch top hf sls rs ha)
    (hCode : CodeAt bls fs l (.ECase x sl1 e1 sl2 e2))
    (hGet : Flat.get sls x = some (.VInr v)) :
    let addr := Asm.get rs ha (genVar nRegs fs x)
    let rsTmp := Asm.setReg rs (tmp nRegs) addr
    let st := Asm.set rsTmp ha (genSlotL nRegs sl2) (Asm.heapGet ha (addr + 1))
    Asm.EvalLabel bls st.1 st.2
      (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) h2 r2 →
      Asm.EvalLabel bls rs ha l h2 r2 := by
  intro addr rsTmp st hNext
  rcases hNext with ⟨bNext, hLookupNext, hEvalNext⟩
  have hCompInr : CComp fs scratch top hf ha (.VInr v) addr := by
    simpa [addr] using ccomp_of_genVar (nRegs := nRegs) (hState := hState) (hGet := hGet)
  have hTag : Asm.heapGet ha addr = 1 := ccomp_inr_tag hCompInr
  have hRegsSize : rs.size = 4 + nRegs := stateOk_regsSize hState
  have hTmpLt : (tmp nRegs).1 < rs.size := by
    simpa [tmp, hRegsSize] using (show 2 < 4 + nRegs by omega)
  have hStep1 :
      Asm.evalI rs ha (.Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x)) =
        .inl (rsTmp, ha) := by
    simp [Asm.evalI, Asm.set, rsTmp, addr]
  have hTmpWord : Asm.getReg rsTmp (tmp nRegs) = addr := by
    dsimp [rsTmp]
    exact Asm.getReg_setReg_eq (rs := rs) (r := tmp nRegs) (v := addr) hTmpLt
  have hStep2 :
      Asm.evalI rsTmp ha (.Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)) =
        .inr (l + 1 + (genCode nRegs fs (l + 1) e1).length) := by
    have hRead : Asm.get rsTmp ha (.RMemReg (tmp nRegs) 0) = 1 := by
      rw [Asm.get, hTmpWord, Nat.add_zero]
      exact hTag
    change (if Asm.get rsTmp ha (.RMemReg (tmp nRegs) 0) = 0 then
        Sum.inl (rsTmp, ha) else
        Sum.inr (l + 1 + (genCode nRegs fs (l + 1) e1).length)) =
      .inr (l + 1 + (genCode nRegs fs (l + 1) e1).length)
    rw [hRead]
    rfl
  have hEvalCaseIs :
      Asm.evalIs rs ha
        [ .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x)
        , .Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)
        , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
        ] = (rsTmp, ha, some (l + 1 + (genCode nRegs fs (l + 1) e1).length)) := by
    calc
      Asm.evalIs rs ha
          [ .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x)
          , .Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)
          , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
          ] =
          Asm.evalIs rsTmp ha
            [ .Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)
            , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
            ] := by
              simpa using Asm.evalIs_cons_inl
                (is := [ .Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)
                        , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1) ]) hStep1
      _ = (rsTmp, ha, some (l + 1 + (genCode nRegs fs (l + 1) e1).length)) := by
            rw [Asm.evalIs, hStep2]
  have hPrepStep :
      Asm.evalI rsTmp ha (.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)) =
        .inl st := by
    have hRead : Asm.get rsTmp ha (.RMemReg (tmp nRegs) 1) = Asm.heapGet ha (addr + 1) := by
      rw [Asm.get, hTmpWord]
    change Sum.inl (Asm.set rsTmp ha (genSlotL nRegs sl2) (Asm.get rsTmp ha (.RMemReg (tmp nRegs) 1))) =
      .inl st
    rw [hRead]
  have hEvalPrepIs :
      Asm.evalIs rsTmp ha [ .Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1) ] =
        (st.1, st.2, none) := by
    exact Asm.evalIs_cons_inl (is := []) hPrepStep
  have hPrepLookup :
      bls[l + 1 + (genCode nRegs fs (l + 1) e1).length]? =
        some ([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)],
          .Jmp (.RImm (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1))) :=
    codeAt_case_right_prep_lookup (nRegs := nRegs) hCode
  have hPrepEval :
      Asm.EvalBlock bls rsTmp ha
        ([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)],
          .Jmp (.RImm (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1))) h2 r2 := by
    exact Asm.EvalBlock.Jmp hEvalPrepIs (by simp [Asm.get]) hLookupNext hEvalNext
  refine ⟨([ .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x)
           , .Jnz (.RMemReg (tmp nRegs) 0) (l + 1 + (genCode nRegs fs (l + 1) e1).length)
           , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
           ], .Jmp (.RImm (l + 1))), ?_, ?_⟩
  · simpa [genCode] using codeAt_lookup (nRegs := nRegs) (hCode := hCode)
  · exact Asm.EvalBlock.Jnz hEvalCaseIs hPrepLookup hPrepEval

theorem funcs_foldl_max_ge_init (fs : List Flat.Func) (base : Nat) :
    base ≤ fs.foldl (fun n f => Nat.max n f.nslots) base := by
  induction fs generalizing base with
  | nil =>
      simp
  | cons f fs ih =>
      simp
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem lookup_nslots_le_foldl_max {fs : List Flat.Func} {base fn : Nat} {fc : Flat.Func}
    (hLookup : Flat.lookup? fs fn = some fc) :
    fc.nslots ≤ fs.foldl (fun n f => Nat.max n f.nslots) base := by
  induction fs generalizing base fn fc with
  | nil =>
      simp [Flat.lookup?] at hLookup
  | cons f fs ih =>
      by_cases hTop : fn = fs.length
      · have hEq : f = fc := by
          simpa [Flat.lookup?, hTop] using hLookup
        cases hEq
        exact Nat.le_trans
          (Nat.le_max_right _ _)
          (funcs_foldl_max_ge_init fs (Nat.max base f.nslots))
      · have hLookupTail : Flat.lookup? fs fn = some fc := by
          simpa [Flat.lookup?, hTop] using hLookup
        simpa using ih (base := Nat.max base f.nslots) (fn := fn) (fc := fc) hLookupTail

theorem evalLabel_of_flatEval {nRegs : Nat} :
    ∀ {fs : List Flat.Func} {scratch : Nat} {h : List Flat.Val}
      {sls : List (Option Flat.Val)} {e : Flat.Exp} {r1 : Flat.Result},
      Flat.Eval fs h sls e r1 →
        2 ≤ scratch →
        (∀ fn fc, Flat.lookup? fs fn = some fc → fc.nslots ≤ scratch) →
        ∀ {top : Nat} {rs : Asm.Regs nRegs} {ha : Asm.Heap nRegs}
          {bls : List (Asm.Block nRegs)} {l : Nat},
          StateOk fs scratch top h sls rs ha →
          CodeAt bls fs l e →
          FuncsAt bls fs →
            ∃ h2 r2, Asm.EvalLabel bls rs ha l h2 r2 ∧ CompR h2 r1 r2 := by
  intro fs scratch h sls e r1 hEval
  induction hEval with
  | EvalHalt h sls x v hGet =>
      intro hTwo hSlots top rs ha bls l hState hCode hFuncs
      have hComp : CComp fs scratch top h ha v (Asm.get rs ha (genVar nRegs fs x)) :=
        ccomp_of_genVar (nRegs := nRegs) (hState := hState) (hGet := hGet)
      refine ⟨ha, .Ans (Asm.get rs ha (genVar nRegs fs x)), evalLabel_halt (nRegs := nRegs) hCode, ?_⟩
      exact CompR.CompAns v _ (comp_of_ccomp hComp)
  | EvalCall h sls f fn fc x xv r hGetF hGetX hLookup hBody ih =>
      intro hTwo hSlots top rs ha bls l hState hCode hFuncs
      have hFcSlots : fc.nslots ≤ scratch := hSlots fn fc hLookup
      have hStateEntry := stateOk_after_call_entry
        (nRegs := nRegs) (x := x) (fn := fn) (fc := fc) (xv := xv)
        (hState := hState) (hTwo := hTwo) (hFcSlots := hFcSlots) (hGetX := hGetX)
      have hCodeBody : CodeAt bls fs (genLabel fs fn + 1) fc.body :=
        funcsAt_body (nRegs := nRegs) hFuncs hLookup
      rcases ih hTwo hSlots hStateEntry hCodeBody hFuncs with ⟨h2, r2, hAsmBody, hCompR⟩
      refine ⟨h2, r2, ?_, hCompR⟩
      exact evalLabel_call
        (nRegs := nRegs) (f := f) (x := x) (fn := fn) (fc := fc)
        (hState := hState) (hCode := hCode) (hFuncs := hFuncs)
        (hGetF := hGetF) (hLookup := hLookup) hAsmBody
  | EvalAssign sls h1 p h2 v sl e r hPrim hlt hCont ih =>
      intro hTwo hSlots top rs ha bls l hState hCode hFuncs
      rcases stateOk_after_genPrimop (nRegs := nRegs) (hState := hState) (hDst := hlt) (hEval := hPrim) with
        ⟨top', rs', ha', hAsmPrim, hState'⟩
      have hCodeNext : CodeAt bls fs (l + 1) e := codeAt_assign_tail (nRegs := nRegs) hCode
      rcases ih hTwo hSlots hState' hCodeNext hFuncs with ⟨h3, r3, hAsmNext, hCompR⟩
      refine ⟨h3, r3, evalLabel_assign (nRegs := nRegs) hCode hAsmPrim hAsmNext, hCompR⟩
  | EvalCaseL sls x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      intro hTwo hSlots top rs ha bls l hState hCode hFuncs
      have hState' := stateOk_after_case_left
        (nRegs := nRegs) (hState := hState) (hGet := hGet) (hLt := hlt)
      have hCodeLeft : CodeAt bls fs (l + 1) e1 := codeAt_case_left (nRegs := nRegs) hCode
      rcases ih hTwo hSlots hState' hCodeLeft hFuncs with ⟨h2, r2, hAsmNext, hCompR⟩
      refine ⟨h2, r2, ?_, hCompR⟩
      exact evalLabel_case_left (nRegs := nRegs) (hState := hState) (hCode := hCode)
        (hGet := hGet) hAsmNext
  | EvalCaseR sls x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      intro hTwo hSlots top rs ha bls l hState hCode hFuncs
      have hState' := stateOk_after_case_right_prep
        (nRegs := nRegs) (hState := hState) (hGet := hGet) (hLt := hlt)
      have hCodeRight : CodeAt bls fs
          (l + 1 + (genCode nRegs fs (l + 1) e1).length + 1) e2 :=
        codeAt_case_right (nRegs := nRegs) hCode
      rcases ih hTwo hSlots hState' hCodeRight hFuncs with ⟨h2, r2, hAsmNext, hCompR⟩
      refine ⟨h2, r2, ?_, hCompR⟩
      exact evalLabel_case_right (nRegs := nRegs) (hState := hState) (hCode := hCode)
        (hGet := hGet) hAsmNext
  | EvalUncaught h sls x v hGet =>
      intro hTwo hSlots top rs ha bls l hState hCode hFuncs
      have hComp : CComp fs scratch top h ha v (Asm.get rs ha (genVar nRegs fs x)) :=
        ccomp_of_genVar (nRegs := nRegs) (hState := hState) (hGet := hGet)
      refine ⟨ha, .Ex (Asm.get rs ha (genVar nRegs fs x)), evalLabel_fail (nRegs := nRegs) hCode, ?_⟩
      exact CompR.CompEx v _ (comp_of_ccomp hComp)

theorem evalPr_of_body {nRegs : Nat} (pr : Flat.Prog)
    {h2 : Asm.Heap nRegs} {r2 : Asm.Result}
    (hBody :
      Asm.EvalLabel (genProg nRegs pr).1
        (Asm.setReg
          (Asm.setReg (Asm.zeroRegs nRegs) (hptr nRegs) (heapBase
            (pr.funcs.foldl (fun n f => Nat.max n f.nslots) (Nat.succ (Nat.succ pr.nslots))))
          )
          (rptr nRegs) (refBase
            (pr.funcs.foldl (fun n f => Nat.max n f.nslots) (Nat.succ (Nat.succ pr.nslots))))
        )
        (#[] : Asm.Heap nRegs)
        (genFuncs nRegs pr.funcs 0 pr.funcs).length h2 r2) :
    Asm.EvalPr (genProg nRegs pr) h2 r2 := by
  let scratch := pr.funcs.foldl (fun n f => Nat.max n f.nslots) (Nat.succ (Nat.succ pr.nslots))
  let rsInit :=
    Asm.setReg
      (Asm.setReg (Asm.zeroRegs nRegs) (hptr nRegs) (heapBase scratch))
      (rptr nRegs) (refBase scratch)
  let main := (genFuncs nRegs pr.funcs 0 pr.funcs).length
  rcases hBody with ⟨b, hLookup, hEval⟩
  have hStart :
      Asm.EvalBlock (genProg nRegs pr).1 (Asm.zeroRegs nRegs) (#[] : Asm.Heap nRegs)
        ([ .Assgn (.LReg (hptr nRegs)) (.RImm (heapBase scratch))
         , .Assgn (.LReg (rptr nRegs)) (.RImm (refBase scratch))
         ], .Jmp (.RImm main)) h2 r2 := by
    exact Asm.EvalBlock.Jmp
      (rs' := rsInit) (h' := (#[] : Asm.Heap nRegs)) (l := main) (b' := b)
      (by simpa [scratch, rsInit] using (evalIs_genProg_init (nRegs := nRegs) (scratch := scratch)))
      (by simp [Asm.get, main, rsInit])
      hLookup hEval
  simpa [Asm.EvalPr, genProg, scratch, rsInit, main] using hStart

theorem genProg_correct {nRegs : Nat} :
    ∀ (pr : Flat.Prog) (r1 : Flat.Result),
      Flat.evalPr pr r1 →
        ∃ (h2 : Asm.Heap nRegs) (r2 : Asm.Result),
          Asm.EvalPr (genProg nRegs pr) h2 r2 ∧ CompR h2 r1 r2 := by
  intro pr r1 hEval
  let scratch := pr.funcs.foldl (fun n f => Nat.max n f.nslots) (Nat.succ (Nat.succ pr.nslots))
  have hTwo : 2 ≤ scratch := by
    have hInit : 2 ≤ Nat.succ (Nat.succ pr.nslots) := by omega
    exact Nat.le_trans hInit (funcs_foldl_max_ge_init pr.funcs (Nat.succ (Nat.succ pr.nslots)))
  have hMainSlots : pr.nslots ≤ scratch := by
    have hInit : pr.nslots ≤ Nat.succ (Nat.succ pr.nslots) := by omega
    exact Nat.le_trans hInit (funcs_foldl_max_ge_init pr.funcs (Nat.succ (Nat.succ pr.nslots)))
  have hFuncSlots : ∀ fn fc, Flat.lookup? pr.funcs fn = some fc → fc.nslots ≤ scratch := by
    intro fn fc hLookup
    exact lookup_nslots_le_foldl_max (base := Nat.succ (Nat.succ pr.nslots)) hLookup
  have hStateInit :
      StateOk pr.funcs scratch (heapBase scratch) [] (Flat.filler pr.nslots)
        (Asm.setReg
          (Asm.setReg (Asm.zeroRegs nRegs) (hptr nRegs) (heapBase scratch))
          (rptr nRegs) (refBase scratch))
        (#[] : Asm.Heap nRegs) := by
    exact stateOk_after_genProg_init (nRegs := nRegs) (fs := pr.funcs) scratch pr.nslots hMainSlots
  have hCodeMain : CodeAt (genProg nRegs pr).1 pr.funcs
      (genFuncs nRegs pr.funcs 0 pr.funcs).length pr.body :=
    codeAt_genProg_body (nRegs := nRegs) pr
  have hFuncs : FuncsAt (genProg nRegs pr).1 pr.funcs :=
    funcsAt_genProg (nRegs := nRegs) pr
  rcases evalLabel_of_flatEval (nRegs := nRegs) hEval hTwo hFuncSlots hStateInit hCodeMain hFuncs with
    ⟨h2, r2, hAsmBody, hCompR⟩
  exact ⟨h2, r2, evalPr_of_body (nRegs := nRegs) pr hAsmBody, hCompR⟩

end LeanCompiler.Untyped.CodegenCorrect
