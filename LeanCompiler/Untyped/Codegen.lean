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
    have hbase : 0 < 3 := by decide
    have hle : 3 ≤ 3 + nRegs := Nat.le_add_right 3 nRegs
    exact Nat.lt_of_lt_of_le hbase hle⟩

@[simp] def tmp : Asm.Reg nRegs :=
  ⟨1, by
    have hbase : 1 < 3 := by decide
    have hle : 3 ≤ 3 + nRegs := Nat.le_add_right 3 nRegs
    exact Nat.lt_of_lt_of_le hbase hle⟩

@[simp] def arg : Asm.Reg nRegs :=
  tmp nRegs

@[simp] def self : Asm.Reg nRegs :=
  ⟨2, by
    have hbase : 2 < 3 := by decide
    have hle : 3 ≤ 3 + nRegs := Nat.le_add_right 3 nRegs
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
  ⟨f.1 + 3, by
    have h : f.1 + 3 < nRegs + 3 := Nat.add_lt_add_right f.2 3
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h⟩

@[simp] def genSlotL (sl : Nat) : Asm.Lval nRegs :=
  match genSlot' nRegs sl with
  | some f => .LReg (regOfSlot nRegs f)
  | none => .LMemImm (sl - nRegs)

@[simp] def genSlotR (sl : Nat) : Asm.Rval nRegs :=
  match genSlot' nRegs sl with
  | some f => .RReg (regOfSlot nRegs f)
  | none => .RMemImm (sl - nRegs)

@[simp] def internalLabels : Flat.Exp → Nat
  | .EHalt _ => 0
  | .Call _ _ => 0
  | .Assign _ _ e' => internalLabels e'
  | .ECase _ _ e1 _ e2 => Nat.succ (internalLabels e1 + internalLabels e2)
  | .EUncaught _ => 0

@[simp] def genLabel : List Flat.Func → Nat → Nat
  | [], _ => 0
  | f :: fs', l =>
      if l = fs'.length then
        0
      else
        Nat.succ (internalLabels f.body + genLabel fs' l)

@[simp] def genVar (fs : List Flat.Func) (v : Flat.Var) : Asm.Rval nRegs :=
  match v with
  | .FuncVar l => .RImm (genLabel fs l)
  | .Slot sl => genSlotR nRegs sl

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

@[simp] def genPrimop (fs : List Flat.Func) (lv : Asm.Lval nRegs) (p : Flat.Primop) : List (Asm.Instr nRegs) :=
  match p with
  | .Unit => []

  | .Pair x y =>
      [ .Assgn (.LMemReg (hptr nRegs) 0) (genVar nRegs fs x)
      , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs y)
      , .Assgn lv (.RReg (hptr nRegs))
      , .Inc (hptr nRegs) 2
      ]
  | .EFst x => read nRegs lv (genVar nRegs fs x) 0
  | .ESnd x => read nRegs lv (genVar nRegs fs x) 1

  | .EInl x =>
      [ .Assgn (.LMemReg (hptr nRegs) 0) (.RImm 0)
      , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs x)
      , .Assgn lv (.RReg (hptr nRegs))
      , .Inc (hptr nRegs) 2
      ]
  | .EInr x =>
      [ .Assgn (.LMemReg (hptr nRegs) 0) (.RImm 1)
      , .Assgn (.LMemReg (hptr nRegs) 1) (genVar nRegs fs x)
      , .Assgn lv (.RReg (hptr nRegs))
      , .Inc (hptr nRegs) 2
      ]

  | .New x =>
      [ .Assgn (.LMemReg (hptr nRegs) 0) (genVar nRegs fs x)
      , .Assgn lv (.RReg (hptr nRegs))
      , .Inc (hptr nRegs) 1
      ]
  | .Read x => read nRegs lv (genVar nRegs fs x) 0
  | .Write x y => write nRegs (genVar nRegs fs x) 0 (genVar nRegs fs y)

  | .Const b =>
      [ .Assgn lv (.RImm (encode b)) ]

  | .Eq x y =>
      [ .Eq (tmp nRegs) (genVar nRegs fs x) (genVar nRegs fs y)
      , .Assgn (.LMemReg (hptr nRegs) 0) (.RReg (tmp nRegs))
      , .Assgn lv (.RReg (hptr nRegs))
      , .Inc (hptr nRegs) 2
      ]

partial def genExp (fs : List Flat.Func) (l : Nat) (e : Flat.Exp) :
    Asm.Block nRegs × List (Asm.Block nRegs) :=
  match e with
  | .EHalt x =>
      (([], .Halt (genVar nRegs fs x)), [])
  | .Call f x =>
      (([ .Assgn (.LReg (self nRegs)) (genVar nRegs fs f)
       , .Assgn (.LReg (arg nRegs)) (genVar nRegs fs x)
       ], .Jmp (genVar nRegs fs f)), [])
  | .Assign sl p e' =>
      let out := genExp fs l e'
      ((genPrimop nRegs fs (genSlotL nRegs sl) p ++ out.1.1, out.1.2), out.2)
  | .ECase x sl1 e1 sl2 e2 =>
      let out1 := genExp fs l e1
      let out2 := genExp fs (Nat.succ (out1.2.length + l)) e2
      (([ .Assgn (.LReg (tmp nRegs)) (genVar nRegs fs x)
        , .Jnz (.RMemReg (tmp nRegs) 0) (out1.2.length + l)
        , .Assgn (genSlotL nRegs sl1) (.RMemReg (tmp nRegs) 1)
        ] ++ out1.1.1,
        out1.1.2),
      out1.2 ++ ([.Assgn (genSlotL nRegs sl2) (.RMemReg (tmp nRegs) 1)] ++ out2.1.1, out2.1.2) :: out2.2)
  | .EUncaught x =>
      (([], .Fail (genVar nRegs fs x)), [])

def genProg (pr : Flat.Prog) : Asm.Prog nRegs :=
  let nSlots := pr.funcs.foldl (fun n f => Nat.max n f.nslots) (Nat.succ (Nat.succ pr.nslots))
  let bls :=
    pr.funcs.foldl
      (fun bls f =>
        let out := genExp nRegs pr.funcs (Nat.succ bls.length) f.body
        bls ++
          [([ .Assgn (genSlotL nRegs 0) (.RReg (arg nRegs))
            , .Assgn (genSlotL nRegs 1) (.RReg (self nRegs))
            ] ++ out.1.1,
            out.1.2)] ++
          out.2)
      []
  let out := genExp nRegs pr.funcs bls.length pr.body
  (bls ++ out.2,
    ([.Assgn (.LReg (hptr nRegs)) (.RImm nSlots)] ++ out.1.1, out.1.2))

end nRegs

end LeanCompiler.Untyped.Codegen
