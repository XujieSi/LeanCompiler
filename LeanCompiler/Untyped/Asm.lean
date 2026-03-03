namespace LeanCompiler.Untyped.Asm

inductive Result : Type where
  | Ans : Nat → Result
  | Ex : Nat → Result
  deriving DecidableEq, Repr, Inhabited

abbrev Reg (nRegs : Nat) := Fin (3 + nRegs)
abbrev Label := Nat

instance {nRegs : Nat} : Inhabited (Reg nRegs) := by
  refine ⟨⟨0, ?_⟩⟩
  have hbase : 0 < 3 := by decide
  have hle : 3 ≤ 3 + nRegs := Nat.le_add_right 3 nRegs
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

partial def evalBlock {nRegs : Nat}
    (bls : List (Block nRegs))
    (rs : Regs nRegs) (h : Heap nRegs)
    (b : Block nRegs) : Heap nRegs × Result :=
  let (is, j) := b
  let (rs', h', jumpTarget?) := evalIs rs h is
  match jumpTarget? with
  | some l =>
      match bls[l]? with
      | some b' => evalBlock bls rs' h' b'
      | none => (h', .Ex 0)
  | none =>
      match j with
      | .Halt rv => (h', .Ans (get rs' h' rv))
      | .Fail rv => (h', .Ex (get rs' h' rv))
      | .Jmp rv =>
          match bls[get rs' h' rv]? with
          | some b' => evalBlock bls rs' h' b'
          | none => (h', .Ex 0)

@[simp] def zeroRegs (nRegs : Nat) : Regs nRegs :=
  Array.replicate (3 + nRegs) 0

def evalPr {nRegs : Nat} (p : Prog nRegs) : Heap nRegs × Result :=
  evalBlock p.1 (zeroRegs nRegs) #[] p.2

inductive EvalB {nRegs : Nat} (bls : List (Block nRegs)) :
    Regs nRegs → Heap nRegs → Block nRegs → Heap nRegs → Result → Prop where
  | EvalHalt : ∀ rs h is rs' h' rv,
      evalIs rs h is = (rs', h', none) →
      EvalB bls rs h (is, .Halt rv) h' (.Ans (get rs' h' rv))
  | EvalFail : ∀ rs h is rs' h' rv,
      evalIs rs h is = (rs', h', none) →
      EvalB bls rs h (is, .Fail rv) h' (.Ex (get rs' h' rv))
  | EvalJmp : ∀ rs h is rs' h' rv b h'' r,
      evalIs rs h is = (rs', h', none) →
      bls[get rs' h' rv]? = some b →
      EvalB bls rs' h' b h'' r →
      EvalB bls rs h (is, .Jmp rv) h'' r
  | EvalJnz : ∀ rs h is j rs' h' l b h'' r,
      evalIs rs h is = (rs', h', some l) →
      bls[l]? = some b →
      EvalB bls rs' h' b h'' r →
      EvalB bls rs h (is, j) h'' r

def EvalPr {nRegs : Nat} (p : Prog nRegs) (h : Heap nRegs) (r : Result) : Prop :=
  EvalB p.1 (zeroRegs nRegs) #[] p.2 h r

end LeanCompiler.Untyped.Asm
