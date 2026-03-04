namespace LeanCompiler.Untyped.Asm

inductive Result : Type where
  | Ans : Nat → Result
  | Ex : Nat → Result
  deriving DecidableEq, Repr, Inhabited

abbrev Reg (nRegs : Nat) := Fin (4 + nRegs)
abbrev Label := Nat

instance {nRegs : Nat} : Inhabited (Reg nRegs) := by
  refine ⟨⟨0, ?_⟩⟩
  have hbase : 0 < 4 := by decide
  have hle : 4 ≤ 4 + nRegs := Nat.le_add_right 4 nRegs
  exact Nat.lt_of_lt_of_le hbase hle

inductive Lval (nRegs : Nat) : Type where
  | LReg : Reg nRegs → Lval nRegs
  | LMemReg : Reg nRegs → Nat → Lval nRegs
  | LMemImm : Nat → Lval nRegs
  deriving DecidableEq, Repr, Inhabited

inductive Rval (nRegs : Nat) : Type where
  | RImm : Nat → Rval nRegs
  | RReg : Reg nRegs → Rval nRegs
  | RMemReg : Reg nRegs → Nat → Rval nRegs
  | RMemImm : Nat → Rval nRegs
  deriving DecidableEq, Repr, Inhabited

inductive Instr (nRegs : Nat) : Type where
  | Assgn : Lval nRegs → Rval nRegs → Instr nRegs
  | Inc : Reg nRegs → Nat → Instr nRegs
  | Jnz : Rval nRegs → Label → Instr nRegs
  | Eq : Reg nRegs → Rval nRegs → Rval nRegs → Instr nRegs
  deriving DecidableEq, Repr, Inhabited

inductive Jump (nRegs : Nat) : Type where
  | Halt : Rval nRegs → Jump nRegs
  | Fail : Rval nRegs → Jump nRegs
  | Jmp : Rval nRegs → Jump nRegs
  deriving DecidableEq, Repr, Inhabited

abbrev Block (nRegs : Nat) : Type := List (Instr nRegs) × Jump nRegs
abbrev Prog (nRegs : Nat) : Type := List (Block nRegs) × Block nRegs

abbrev Regs (_nRegs : Nat) : Type := Array Nat
abbrev Heap (_nRegs : Nat) : Type := Array Nat

@[simp] def getReg {nRegs : Nat} (rs : Regs nRegs) (r : Reg nRegs) : Nat :=
  rs.getD r.1 0

@[simp] def setReg {nRegs : Nat} (rs : Regs nRegs) (r : Reg nRegs) (v : Nat) : Regs nRegs :=
  rs.set! r.1 v

@[simp] def heapGet {nRegs : Nat} (h : Heap nRegs) (a : Nat) : Nat :=
  h.getD a 0

def ensureHeapSize {nRegs : Nat} (h : Heap nRegs) (a : Nat) : Heap nRegs :=
  let missing := a + 1 - h.size
  (List.range missing).foldl (fun acc _ => acc.push 0) h

@[simp] def heapSet {nRegs : Nat} (h : Heap nRegs) (a : Nat) (v : Nat) : Heap nRegs :=
  let h' := ensureHeapSize h a
  h'.set! a v

@[simp] def set {nRegs : Nat} (rs : Regs nRegs) (h : Heap nRegs) (lv : Lval nRegs) (v : Nat) :
    Regs nRegs × Heap nRegs :=
  match lv with
  | .LReg r => (setReg rs r v, h)
  | .LMemReg r n => (rs, heapSet h (getReg rs r + n) v)
  | .LMemImm n => (rs, heapSet h n v)

@[simp] def get {nRegs : Nat} (rs : Regs nRegs) (h : Heap nRegs) (rv : Rval nRegs) : Nat :=
  match rv with
  | .RImm l => l
  | .RReg r => getReg rs r
  | .RMemReg r n => heapGet h (getReg rs r + n)
  | .RMemImm n => heapGet h n

@[simp] def evalI {nRegs : Nat} (rs : Regs nRegs) (h : Heap nRegs) (i : Instr nRegs) :
    Sum (Regs nRegs × Heap nRegs) Nat :=
  match i with
  | .Assgn lv rv => .inl (set rs h lv (get rs h rv))
  | .Inc r n => .inl (setReg rs r (getReg rs r + n), h)
  | .Jnz rv l =>
      if get rs h rv = 0 then
        .inl (rs, h)
      else
        .inr l
  | .Eq r rv1 rv2 =>
      .inl (setReg rs r (if get rs h rv1 = get rs h rv2 then 1 else 0), h)

@[simp] def evalIs {nRegs : Nat} (rs : Regs nRegs) (h : Heap nRegs) (is : List (Instr nRegs)) :
    Regs nRegs × Heap nRegs × Option Nat :=
  match is with
  | [] => (rs, h, none)
  | i :: is' =>
      match evalI rs h i with
      | .inl (rs', h') => evalIs rs' h' is'
      | .inr n => (rs, h, some n)

inductive EvalBlock {nRegs : Nat} (bls : List (Block nRegs)) :
    Regs nRegs → Heap nRegs → Block nRegs → Heap nRegs → Result → Prop where
  | Halt {rs : Regs nRegs} {h h' : Heap nRegs} {is : List (Instr nRegs)}
      {rv : Rval nRegs} {rs' : Regs nRegs} :
      evalIs rs h is = (rs', h', none) →
      EvalBlock bls rs h (is, .Halt rv) h' (.Ans (get rs' h' rv))
  | Fail {rs : Regs nRegs} {h h' : Heap nRegs} {is : List (Instr nRegs)}
      {rv : Rval nRegs} {rs' : Regs nRegs} :
      evalIs rs h is = (rs', h', none) →
      EvalBlock bls rs h (is, .Fail rv) h' (.Ex (get rs' h' rv))
  | Jmp {rs : Regs nRegs} {h : Heap nRegs} {is : List (Instr nRegs)}
      {rv : Rval nRegs} {rs' : Regs nRegs} {h' h2 : Heap nRegs}
      {l : Nat} {b' : Block nRegs} {r2 : Result} :
      evalIs rs h is = (rs', h', none) →
      get rs' h' rv = l →
      bls[l]? = some b' →
      EvalBlock bls rs' h' b' h2 r2 →
      EvalBlock bls rs h (is, .Jmp rv) h2 r2
  | Jnz {rs : Regs nRegs} {h : Heap nRegs} {is : List (Instr nRegs)}
      {j : Jump nRegs} {rs' : Regs nRegs} {h' h2 : Heap nRegs}
      {l : Nat} {b' : Block nRegs} {r2 : Result} :
      evalIs rs h is = (rs', h', some l) →
      bls[l]? = some b' →
      EvalBlock bls rs' h' b' h2 r2 →
      EvalBlock bls rs h (is, j) h2 r2

def EvalLabel {nRegs : Nat} (bls : List (Block nRegs))
    (rs : Regs nRegs) (h : Heap nRegs) (l : Nat) (h2 : Heap nRegs) (r : Result) : Prop :=
  ∃ b, bls[l]? = some b ∧ EvalBlock bls rs h b h2 r

-- Executable evaluator (partial because assembly programs may diverge).
-- Proofs should use `EvalBlock`/`EvalPr`.
partial def runBlock {nRegs : Nat}
    (bls : List (Block nRegs))
    (rs : Regs nRegs) (h : Heap nRegs)
    (b : Block nRegs) : Heap nRegs × Result :=
  let (is, j) := b
  let (rs', h', jumpTarget?) := evalIs rs h is
  match jumpTarget? with
  | some l =>
      match bls[l]? with
      | some b' => runBlock bls rs' h' b'
      | none => (h', .Ex 0)
  | none =>
      match j with
      | .Halt rv => (h', .Ans (get rs' h' rv))
      | .Fail rv => (h', .Ex (get rs' h' rv))
      | .Jmp rv =>
          match bls[get rs' h' rv]? with
          | some b' => runBlock bls rs' h' b'
          | none => (h', .Ex 0)

@[simp] def zeroRegs (nRegs : Nat) : Regs nRegs :=
  Array.replicate (4 + nRegs) 0

theorem mapRangeToArrayZero (n : Nat) :
    (List.map (fun _ => 0) (List.range n)).toArray = Array.replicate n 0 := by
  have hMap : List.map (fun _ => 0) (List.range n) = List.replicate n 0 := by
    induction n with
    | zero =>
        simp
    | succ n ih =>
        simp [List.range_succ, List.replicate_succ', ih]
  apply Array.toList_inj.1
  simp [hMap]

@[simp] theorem zeroRegs_size (nRegs : Nat) :
    (zeroRegs nRegs).size = 4 + nRegs := by
  simp [zeroRegs]

@[simp] theorem getReg_zeroRegs {nRegs : Nat} (r : Reg nRegs) :
    getReg (zeroRegs nRegs) r = 0 := by
  simp [getReg, zeroRegs]

@[simp] theorem setReg_size {nRegs : Nat} (rs : Regs nRegs) (r : Reg nRegs) (v : Nat) :
    (setReg rs r v).size = rs.size := by
  simp [setReg]

theorem getReg_setReg_eq {nRegs : Nat} (rs : Regs nRegs) (r : Reg nRegs) (v : Nat)
    (h : r.1 < rs.size) :
    getReg (setReg rs r v) r = v := by
  simp [getReg, setReg, h]

theorem getReg_setReg_ne {nRegs : Nat} (rs : Regs nRegs) (r s : Reg nRegs) (v : Nat)
    (hNe : s ≠ r) :
    getReg (setReg rs r v) s = getReg rs s := by
  rw [getReg, getReg, setReg, Array.set!_eq_setIfInBounds,
    Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_setIfInBounds_ne (by
    intro hEq
    apply hNe
    exact Fin.ext hEq.symm)]

theorem ensureHeapSize_eq_append_replicate {nRegs : Nat} (h : Heap nRegs) (a : Nat) :
    ensureHeapSize h a = h ++ Array.replicate (a + 1 - h.size) 0 := by
  rw [ensureHeapSize, List.foldl_push_eq_append]
  simpa using congrArg (fun xs => h ++ xs) (mapRangeToArrayZero (a + 1 - h.size))

theorem heapGet_ensureHeapSize {nRegs : Nat} (h : Heap nRegs) (a b : Nat) :
    heapGet (ensureHeapSize h a) b = heapGet h b := by
  rw [heapGet, heapGet, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    ensureHeapSize_eq_append_replicate]
  by_cases hlt : b < h.size
  · simp [Array.getElem?_append_left, hlt]
  · have hge : h.size ≤ b := Nat.le_of_not_gt hlt
    rw [Array.getElem?_append_right hge, Array.getElem?_eq_none hge]
    simp [Array.getElem?_replicate]
    split <;> simp

theorem lt_size_ensureHeapSize {nRegs : Nat} (h : Heap nRegs) (a : Nat) :
    a < (ensureHeapSize h a).size := by
  rw [ensureHeapSize_eq_append_replicate]
  simp
  omega

@[simp] theorem heapGet_heapSet_eq {nRegs : Nat} (h : Heap nRegs) (a v : Nat) :
    heapGet (heapSet h a v) a = v := by
  simp [heapSet, heapGet, lt_size_ensureHeapSize]

theorem heapGet_heapSet_ne {nRegs : Nat} (h : Heap nRegs) {a b v : Nat} (hNe : b ≠ a) :
    heapGet (heapSet h a v) b = heapGet h b := by
  rw [heapSet, heapGet, heapGet, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.set!_eq_setIfInBounds]
  rw [Array.getElem?_setIfInBounds_ne hNe.symm]
  simpa [heapGet, Array.getD_eq_getD_getElem?] using heapGet_ensureHeapSize h a b

def EvalPr {nRegs : Nat} (p : Prog nRegs) (h : Heap nRegs) (r : Result) : Prop :=
  EvalBlock p.1 (zeroRegs nRegs) #[] p.2 h r

theorem evalIs_cons_inl {nRegs : Nat}
    {rs rs' : Regs nRegs} {h h' : Heap nRegs}
    {i : Instr nRegs} {is : List (Instr nRegs)}
    (hEvalI : evalI rs h i = .inl (rs', h')) :
    evalIs rs h (i :: is) = evalIs rs' h' is := by
  rw [evalIs, hEvalI]

theorem evalBlock_cons {nRegs : Nat} {bls : List (Block nRegs)}
    {rs rs' : Regs nRegs} {h h' h2 : Heap nRegs}
    {i : Instr nRegs} {is : List (Instr nRegs)} {j : Jump nRegs} {r : Result}
    (hEvalI : evalI rs h i = .inl (rs', h'))
    (hEvalB : EvalBlock bls rs' h' (is, j) h2 r) :
    EvalBlock bls rs h (i :: is, j) h2 r := by
  cases hEvalB with
  | Halt hEvalIs =>
      exact EvalBlock.Halt (by rw [evalIs_cons_inl hEvalI]; exact hEvalIs)
  | Fail hEvalIs =>
      exact EvalBlock.Fail (by rw [evalIs_cons_inl hEvalI]; exact hEvalIs)
  | Jmp hEvalIs hGet hLookup hTail =>
      exact EvalBlock.Jmp
        (by rw [evalIs_cons_inl hEvalI]; exact hEvalIs)
        hGet hLookup hTail
  | Jnz hEvalIs hLookup hTail =>
      exact EvalBlock.Jnz
        (by rw [evalIs_cons_inl hEvalI]; exact hEvalIs)
        hLookup hTail

theorem evalBlock_app {nRegs : Nat} {bls : List (Block nRegs)}
    {rs rs' : Regs nRegs} {h h' h2 : Heap nRegs}
    {is is' : List (Instr nRegs)} {j : Jump nRegs} {r : Result}
    (hEvalIs : evalIs rs h is' = (rs', h', none))
    (hEvalB : EvalBlock bls rs' h' (is, j) h2 r) :
    EvalBlock bls rs h (is' ++ is, j) h2 r := by
  induction is' generalizing rs h with
  | nil =>
      rw [evalIs] at hEvalIs
      cases hEvalIs
      simpa using hEvalB
  | cons i is' ih =>
      cases hEvalI : evalI rs h i with
      | inl st =>
          cases st with
          | mk rs1 h1 =>
              have hTail : evalIs rs1 h1 is' = (rs', h', none) := by
                rw [evalIs, hEvalI] at hEvalIs
                exact hEvalIs
              exact evalBlock_cons hEvalI (ih hTail)
      | inr l =>
          rw [evalIs, hEvalI] at hEvalIs
          cases hEvalIs

def runPr {nRegs : Nat} (p : Prog nRegs) : Heap nRegs × Result :=
  runBlock p.1 (zeroRegs nRegs) #[] p.2

abbrev evalBlock := @runBlock
abbrev evalPr := @runPr

end LeanCompiler.Untyped.Asm
