import LeanCompiler.Untyped.Base
import LeanCompiler.Untyped.Flat
import LeanCompiler.Untyped.Asm

namespace LeanCompiler.Untyped.Codegen

open LeanCompiler.Untyped.Base
open LeanCompiler.Untyped.Flat
open LeanCompiler.Untyped.Asm

section nRegs

variable (nRegs : Nat)

@[simp] def hptr : Asm.Reg nRegs :=
  ⟨0, by
    have hbase : 0 < 4 := by decide
    have hle : 4 ≤ 4 + nRegs := Nat.le_add_right 4 nRegs
    exact Nat.lt_of_lt_of_le hbase hle⟩

@[simp] def rptr : Asm.Reg nRegs :=
  ⟨1, by
    have hbase : 1 < 4 := by decide
    have hle : 4 ≤ 4 + nRegs := Nat.le_add_right 4 nRegs
    exact Nat.lt_of_lt_of_le hbase hle⟩

@[simp] def tmp : Asm.Reg nRegs :=
  ⟨2, by
    have hbase : 2 < 4 := by decide
    have hle : 4 ≤ 4 + nRegs := Nat.le_add_right 4 nRegs
    exact Nat.lt_of_lt_of_le hbase hle⟩

@[simp] def arg : Asm.Reg nRegs :=
  tmp nRegs

@[simp] def self : Asm.Reg nRegs :=
  ⟨3, by
    have hbase : 3 < 4 := by decide
    have hle : 4 ≤ 4 + nRegs := Nat.le_add_right 4 nRegs
    exact Nat.lt_of_lt_of_le hbase hle⟩

@[simp] def genSlotAux : (m : Nat) → Nat → Option (Fin m)
  | 0, _ => none
  | _ + 1, 0 => some ⟨0, Nat.succ_pos _⟩
  | m + 1, sl + 1 =>
      match genSlotAux m sl with
      | some f => some ⟨f.1 + 1, Nat.succ_lt_succ f.2⟩
      | none => none

@[simp] def genSlot' (sl : Nat) : Option (Fin nRegs) :=
  genSlotAux nRegs sl

@[simp] def regOfSlot (f : Fin nRegs) : Asm.Reg nRegs :=
  ⟨4 + f.1, Nat.add_lt_add_left f.2 4⟩

@[simp] def genSlotL (sl : Nat) : Asm.Lval nRegs :=
  match genSlot' nRegs sl with
  | some f => .LReg (regOfSlot nRegs f)
  | none => .LMemImm (sl - nRegs)

@[simp] def genSlotR (sl : Nat) : Asm.Rval nRegs :=
  match genSlot' nRegs sl with
  | some f => .RReg (regOfSlot nRegs f)
  | none => .RMemImm (sl - nRegs)

@[simp] def blockCount : Flat.Exp → Nat
  | .EHalt _ => 1
  | .Call _ _ => 1
  | .Assign _ _ e' => Nat.succ (blockCount e')
  | .ECase _ _ e1 _ e2 => blockCount e1 + blockCount e2 + 2
  | .EUncaught _ => 1

@[simp] def genLabel : List Flat.Func → Nat → Nat
  | [], _ => 0
  | f :: fs', l =>
      if l = fs'.length then
        0
      else
        Nat.succ (blockCount f.body + genLabel fs' l)

@[simp] def genVar (fs : List Flat.Func) (v : Flat.Var) : Asm.Rval nRegs :=
  match v with
  | .FuncVar l => .RImm (genLabel fs l)
  | .Slot sl => genSlotR nRegs sl

@[simp] def refBase (nSlots : Nat) : Nat :=
  4 * nSlots

@[simp] def heapBase (nSlots : Nat) : Nat :=
  refBase nSlots + 1

@[simp] def read (dst : Asm.Lval nRegs) (src : Asm.Rval nRegs) (n : Nat) : List (Asm.Instr nRegs) :=
  match src with
  | .RImm n' => [.Assgn dst (.RMemImm (n + n'))]
  | .RReg r => [.Assgn dst (.RMemReg r n)]
  | .RMemReg r n' => [.Assgn (.LReg (tmp nRegs)) (.RMemReg r n'), .Assgn dst (.RMemReg (tmp nRegs) n)]
  | .RMemImm n' => [.Assgn (.LReg (tmp nRegs)) (.RMemImm n'), .Assgn dst (.RMemReg (tmp nRegs) n)]

@[simp] def write (dst : Asm.Rval nRegs) (n : Nat) (src : Asm.Rval nRegs) : List (Asm.Instr nRegs) :=
  match dst with
  | .RImm n' => [.Assgn (.LMemImm (n + n')) src]
  | .RReg r => [.Assgn (.LMemReg r n) src]
  | .RMemReg r n' => [.Assgn (.LReg (tmp nRegs)) (.RMemReg r n'), .Assgn (.LMemReg (tmp nRegs) n) src]
  | .RMemImm n' => [.Assgn (.LReg (tmp nRegs)) (.RMemImm n'), .Assgn (.LMemReg (tmp nRegs) n) src]

@[simp] def genPrimop (fs : List Flat.Func) (lv : Asm.Lval nRegs) (p : Flat.Primop) :
    List (Asm.Instr nRegs) :=
  match p with
  | .Unit => []

  | .Pair x y =>
      [ .Assgn (.LMemReg (hptr nRegs) 0) (genVar nRegs fs x)
      , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs y)
      , .Assgn lv (.RReg (hptr nRegs))
      , .Inc (hptr nRegs) 4
      ]
  | .EFst x => read nRegs lv (genVar nRegs fs x) 0
  | .ESnd x => read nRegs lv (genVar nRegs fs x) 1

  | .EInl x =>
      [ .Assgn (.LMemReg (hptr nRegs) 0) (.RImm 0)
      , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs x)
      , .Assgn lv (.RReg (hptr nRegs))
      , .Inc (hptr nRegs) 4
      ]
  | .EInr x =>
      [ .Assgn (.LMemReg (hptr nRegs) 0) (.RImm 1)
      , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs x)
      , .Assgn lv (.RReg (hptr nRegs))
      , .Inc (hptr nRegs) 4
      ]

  | .New x =>
      [ .Assgn (.LMemReg (rptr nRegs) 0) (genVar nRegs fs x)
      , .Assgn lv (.RReg (rptr nRegs))
      , .Inc (rptr nRegs) 4
      ]
  | .Read x => read nRegs lv (genVar nRegs fs x) 0
  | .Write x y =>
      write nRegs (genVar nRegs fs x) 0 (genVar nRegs fs y) ++
        [ .Assgn lv (.RImm 0) ]

  | .Const b =>
      [ .Assgn lv (.RImm (encode b)) ]

  | .Eq x y =>
      [ .Eq (tmp nRegs) (genVar nRegs fs x) (genVar nRegs fs y)
      , .Assgn (.LMemReg (hptr nRegs) 0) (.RReg (tmp nRegs))
      , .Assgn lv (.RReg (hptr nRegs))
      , .Inc (hptr nRegs) 4
      ]

def genCode (fs : List Flat.Func) (l : Nat) : Flat.Exp → List (Asm.Block nRegs)
  | .EHalt x =>
      [([], .Halt (genVar nRegs fs x))]
  | .Call f x =>
      [([ .Assgn (.LReg (self nRegs)) (genVar nRegs fs f)
        , .Assgn (.LReg (arg nRegs)) (genVar nRegs fs x)
        ], .Jmp (genVar nRegs fs f))]
  | .Assign sl p e' =>
      [(genPrimop nRegs fs (genSlotL nRegs sl) p, .Jmp (.RImm (l + 1)))] ++
        genCode fs (l + 1) e'
  | .ECase x sl1 e1 sl2 e2 =>
      let code1 := genCode fs (l + 1) e1
      let rightPrep := l + 1 + code1.length
      let code2 := genCode fs (rightPrep + 1) e2
      [([ .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x)
        , .Jnz (.RMemReg (tmp nRegs) 0) rightPrep
        , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
        ], .Jmp (.RImm (l + 1)))] ++
        code1 ++
        [([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)], .Jmp (.RImm (rightPrep + 1)))] ++
        code2
  | .EUncaught x =>
      [([], .Fail (genVar nRegs fs x))]

@[simp] theorem genCode_length (fs : List Flat.Func) (l : Nat) (e : Flat.Exp) :
    (genCode nRegs fs l e).length = blockCount e := by
  induction e generalizing l with
  | EHalt x =>
      simp [genCode, blockCount]
  | Call f x =>
      simp [genCode, blockCount]
  | Assign sl p e' ih =>
      simp [genCode, blockCount, ih, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  | ECase x sl1 e1 sl2 e2 ih1 ih2 =>
      simp [genCode, blockCount, ih1, ih2, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      rw [show 2 = 1 + 1 by decide, Nat.add_assoc]
  | EUncaught x =>
      simp [genCode, blockCount]

def genFuncs (fsAll : List Flat.Func) : Nat → List Flat.Func → List (Asm.Block nRegs)
  | _, [] => []
  | start, f :: fs' =>
      let body := genCode nRegs fsAll (start + 1) f.body
      ([([ .Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))
         , .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))
         ], .Jmp (.RImm (start + 1)))]) ++
        body ++
        genFuncs fsAll (start + body.length + 1) fs'

def genProg (pr : Flat.Prog) : Asm.Prog nRegs :=
  let nSlots := pr.funcs.foldl (fun n f => Nat.max n f.nslots) (Nat.succ (Nat.succ pr.nslots))
  let funcBlocks := genFuncs nRegs pr.funcs 0 pr.funcs
  let mainBlocks := genCode nRegs pr.funcs funcBlocks.length pr.body
  (funcBlocks ++ mainBlocks,
    ([ .Assgn (.LReg (hptr nRegs)) (.RImm (heapBase nSlots))
     , .Assgn (.LReg (rptr nRegs)) (.RImm (refBase nSlots))
     ], .Jmp (.RImm funcBlocks.length)))

end nRegs

end LeanCompiler.Untyped.Codegen
