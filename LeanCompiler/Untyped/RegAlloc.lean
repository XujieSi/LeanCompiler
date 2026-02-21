import LeanCompiler.Untyped.Flat

namespace LeanCompiler.Untyped.RegAlloc

open LeanCompiler.Untyped.Flat

abbrev NSet := List Nat
abbrev ESet := List (Nat × Nat)

@[simp] def setMem (x : Nat) (s : NSet) : Bool :=
  s.any (fun y => y == x)

@[simp] def setAdd (x : Nat) (s : NSet) : NSet :=
  if setMem x s then s else x :: s

@[simp] def setRemove (x : Nat) (s : NSet) : NSet :=
  s.filter (fun y => not (y == x))

@[simp] def setUnion (s1 s2 : NSet) : NSet :=
  s1.foldl (fun acc x => setAdd x acc) s2

@[simp] def edgeCanon (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

@[simp] def edgeMem (e : Nat × Nat) (es : ESet) : Bool :=
  es.any (fun e' => e' == e)

@[simp] def edgeAdd (a b : Nat) (es : ESet) : ESet :=
  if a == b then
    es
  else
    let e := edgeCanon a b
    if edgeMem e es then es else e :: es

@[simp] def edgeUnion (es1 es2 : ESet) : ESet :=
  es1.foldl (fun acc e => if edgeMem e acc then acc else e :: acc) es2

@[simp] def all (sl : Nat) (s : NSet) : ESet :=
  s.foldl (fun acc sl' => edgeAdd sl sl' acc) []

@[simp] def liveV (v : Flat.Var) : NSet :=
  match v with
  | .Slot n => [n]
  | .FuncVar _ => []

@[simp] def liveP (p : Flat.Primop) : NSet :=
  match p with
  | .Unit => []
  | .Pair x y => setUnion (liveV x) (liveV y)
  | .EFst x => liveV x
  | .ESnd x => liveV x
  | .EInl x => liveV x
  | .EInr x => liveV x
  | .New x => liveV x
  | .Read x => liveV x
  | .Write x y => setUnion (liveV x) (liveV y)
  | .Const _ => []
  | .Eq x y => setUnion (liveV x) (liveV y)

@[simp] def pure (p : Flat.Primop) : Bool :=
  match p with
  | .New _ => false
  | .Write _ _ => false
  | _ => true

abbrev SlotAlloc := Nat → Option Nat

@[simp] def allocEmpty : SlotAlloc :=
  fun _ => none

@[simp] def allocSet (ra : SlotAlloc) (sl reg : Nat) : SlotAlloc :=
  fun x => if x = sl then some reg else ra x

@[simp] def allocSlot (ra : SlotAlloc) (sl : Nat) : Nat :=
  match ra sl with
  | some r => r
  | none => sl

@[simp] theorem allocSet_apply_eq (ra : SlotAlloc) (sl reg : Nat) :
    allocSet ra sl reg sl = some reg := by
  simp [allocSet]

@[simp] theorem allocSet_apply_ne (ra : SlotAlloc) (sl reg x : Nat) (h : x ≠ sl) :
    allocSet ra sl reg x = ra x := by
  simp [allocSet, h]

@[simp] theorem allocSlot_allocSet_eq (ra : SlotAlloc) (sl reg : Nat) :
    allocSlot (allocSet ra sl reg) sl = reg := by
  simp [allocSlot]

@[simp] theorem allocSlot_allocSet_ne (ra : SlotAlloc) (sl reg x : Nat) (h : x ≠ sl) :
    allocSlot (allocSet ra sl reg) x = allocSlot ra x := by
  simp [allocSlot, allocSet, h]

@[simp] def allocVar (ra : SlotAlloc) (v : Flat.Var) : Flat.Var :=
  match v with
  | .Slot n => .Slot (allocSlot ra n)
  | .FuncVar n => .FuncVar n

@[simp] theorem allocVar_slot (ra : SlotAlloc) (n : Nat) :
    allocVar ra (.Slot n) = .Slot (allocSlot ra n) := rfl

@[simp] theorem allocVar_funcVar (ra : SlotAlloc) (n : Nat) :
    allocVar ra (.FuncVar n) = .FuncVar n := rfl

def SlotRel (ra : SlotAlloc) (src dst : List (Option Flat.Val)) : Prop :=
  ∀ n, Flat.get dst (.Slot (allocSlot ra n)) = Flat.get src (.Slot n)

abbrev SlotCompatible (ra : SlotAlloc) (sls : List (Option Flat.Val)) : Prop :=
  SlotRel ra sls sls

def AllocInjective (ra : SlotAlloc) : Prop :=
  Function.Injective (allocSlot ra)

theorem slotRel_update_of_injective
    {ra : SlotAlloc} {src dst : List (Option Flat.Val)}
    {sl : Nat} {v : Flat.Val} :
    SlotRel ra src dst →
      AllocInjective ra →
      sl < src.length →
      allocSlot ra sl < dst.length →
        SlotRel ra
          (Flat.updateAt src sl (some v))
          (Flat.updateAt dst (allocSlot ra sl) (some v)) := by
  intro hRel hInj hSrc hDst
  intro n
  by_cases hns : n = sl
  · subst hns
    rw [Flat.get_updateAt_slot_eq_of_lt
      (slots := dst) (n := allocSlot ra n) (v := some v) hDst]
    rw [Flat.get_updateAt_slot_eq_of_lt
      (slots := src) (n := n) (v := some v) hSrc]
  · have hAllocNe : allocSlot ra n ≠ allocSlot ra sl := by
      intro hEq
      apply hns
      exact hInj hEq
    rw [Flat.get_updateAt_slot_ne
      (slots := dst) (n := allocSlot ra n) (m := allocSlot ra sl) (v := some v) hAllocNe]
    rw [Flat.get_updateAt_slot_ne
      (slots := src) (n := n) (m := sl) (v := some v) hns]
    exact hRel n

@[simp] theorem get_allocVar_of_slotRel
    {ra : SlotAlloc} {src dst : List (Option Flat.Val)} {v : Flat.Var} :
    SlotRel ra src dst →
      Flat.get dst (allocVar ra v) = Flat.get src v := by
  intro hRel
  cases v with
  | Slot n =>
      simpa [allocVar] using hRel n
  | FuncVar n =>
      simp [allocVar]

@[simp] theorem get_allocVar_of_compatible
    {ra : SlotAlloc} {sls : List (Option Flat.Val)} {v : Flat.Var} :
    SlotCompatible ra sls →
      Flat.get sls (allocVar ra v) = Flat.get sls v := by
  intro hCompat
  exact get_allocVar_of_slotRel (ra := ra) (src := sls) (dst := sls) (v := v) hCompat

@[simp] def allocPrimop (ra : SlotAlloc) (p : Flat.Primop) : Flat.Primop :=
  match p with
  | .Unit => .Unit
  | .Pair x y => .Pair (allocVar ra x) (allocVar ra y)
  | .EFst x => .EFst (allocVar ra x)
  | .ESnd x => .ESnd (allocVar ra x)
  | .EInl x => .EInl (allocVar ra x)
  | .EInr x => .EInr (allocVar ra x)
  | .New x => .New (allocVar ra x)
  | .Read x => .Read (allocVar ra x)
  | .Write x y => .Write (allocVar ra x) (allocVar ra y)
  | .Const b => .Const b
  | .Eq x y => .Eq (allocVar ra x) (allocVar ra y)

theorem evalP_allocPrimop_of_slotRel
    {src dst : List (Option Flat.Val)} {h h' : List Flat.Val}
    {p : Flat.Primop} {v : Flat.Val} {ra : SlotAlloc} :
    SlotRel ra src dst →
      Flat.EvalP src h p h' v →
        Flat.EvalP dst h (allocPrimop ra p) h' v := by
  intro hRel hEval
  have hget : ∀ x, Flat.get dst (allocVar ra x) = Flat.get src x :=
    fun x => get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := x) hRel
  induction hEval with
  | EvalUnit =>
      simpa [allocPrimop] using (Flat.EvalP.EvalUnit (slots := dst) (h := h))
  | EvalPair x1 x2 v1 v2 hx1 hx2 =>
      refine Flat.EvalP.EvalPair (slots := dst) (h := h)
        (x1 := allocVar ra x1) (x2 := allocVar ra x2) (v1 := v1) (v2 := v2) ?_ ?_
      · exact (hget x1).trans hx1
      · exact (hget x2).trans hx2
  | EvalFst x v1 v2 hx =>
      refine Flat.EvalP.EvalFst (slots := dst) (h := h)
        (x := allocVar ra x) (v1 := v1) (v2 := v2) ?_
      exact (hget x).trans hx
  | EvalSnd x v1 v2 hx =>
      refine Flat.EvalP.EvalSnd (slots := dst) (h := h)
        (x := allocVar ra x) (v1 := v1) (v2 := v2) ?_
      exact (hget x).trans hx
  | EvalInl x v hx =>
      refine Flat.EvalP.EvalInl (slots := dst) (h := h)
        (x := allocVar ra x) (v := v) ?_
      exact (hget x).trans hx
  | EvalInr x v hx =>
      refine Flat.EvalP.EvalInr (slots := dst) (h := h)
        (x := allocVar ra x) (v := v) ?_
      exact (hget x).trans hx
  | EvalNew x v hx =>
      refine Flat.EvalP.EvalNew (slots := dst) (h := h)
        (x := allocVar ra x) (v := v) ?_
      exact (hget x).trans hx
  | EvalRead x l v hx hl =>
      refine Flat.EvalP.EvalRead (slots := dst) (h := h)
        (x := allocVar ra x) (l := l) (v := v) ?_ hl
      exact (hget x).trans hx
  | EvalWrite x1 x2 l v hx1 hx2 =>
      refine Flat.EvalP.EvalWrite (slots := dst) (h := h)
        (x1 := allocVar ra x1) (x2 := allocVar ra x2) (l := l) (v := v) ?_ ?_
      · exact (hget x1).trans hx1
      · exact (hget x2).trans hx2
  | EvalConst b =>
      simpa [allocPrimop] using (Flat.EvalP.EvalConst (slots := dst) (h := h) (b := b))
  | EvalEqT x1 x2 b hx1 hx2 =>
      refine Flat.EvalP.EvalEqT (slots := dst) (h := h)
        (x1 := allocVar ra x1) (x2 := allocVar ra x2) (b := b) ?_ ?_
      · exact (hget x1).trans hx1
      · exact (hget x2).trans hx2
  | EvalEqF x1 x2 b1 b2 hx1 hx2 hne =>
      refine Flat.EvalP.EvalEqF (slots := dst) (h := h)
        (x1 := allocVar ra x1) (x2 := allocVar ra x2) (b1 := b1) (b2 := b2) ?_ ?_ hne
      · exact (hget x1).trans hx1
      · exact (hget x2).trans hx2

theorem evalP_allocPrimop
    {sls : List (Option Flat.Val)} {h h' : List Flat.Val}
    {p : Flat.Primop} {v : Flat.Val} {ra : SlotAlloc} :
    SlotCompatible ra sls →
      Flat.EvalP sls h p h' v →
        Flat.EvalP sls h (allocPrimop ra p) h' v := by
  intro hCompat hEval
  exact evalP_allocPrimop_of_slotRel
    (ra := ra) (src := sls) (dst := sls) hCompat hEval

structure AllocResult : Type where
  live : NSet
  interf : ESet
  build : SlotAlloc → Flat.Exp

instance : Inhabited AllocResult where
  default := { live := [], interf := [], build := fun _ => default }

@[simp] def neighbors (interf : ESet) (sl : Nat) : NSet :=
  interf.foldl
    (fun acc e =>
      match e with
      | (a, b) =>
          if a == sl then setAdd b acc
          else if b == sl then setAdd a acc
          else acc)
    []

@[simp] def pickColor (used : NSet) : Nat :=
  let rec go (c fuel : Nat) : Nat :=
    match fuel with
    | 0 => c
    | fuel + 1 =>
        if setMem c used then go (c + 1) fuel else c
  go 0 (used.length + 1)

@[simp] def chooseReg (interf : ESet) (ra : SlotAlloc) (sl : Nat) : Nat :=
  let used :=
    (neighbors interf sl).foldl
      (fun acc sl' =>
        match ra sl' with
        | some r => setAdd r acc
        | none => acc)
      []
  pickColor used

@[simp] def chooseRegs (nslots : Nat) (interf : ESet) (ra0 : SlotAlloc) : SlotAlloc :=
  (List.range nslots).foldl
    (fun ra sl =>
      match ra sl with
      | some _ => ra
      | none => allocSet ra sl (chooseReg interf ra sl))
    ra0

@[simp] def raMax (nslots : Nat) (ra : SlotAlloc) : Nat :=
  (List.range nslots).foldl (fun m sl => Nat.max m (allocSlot ra sl + 1)) 0

partial def allocExp : Flat.Exp → AllocResult
  | .EHalt x =>
      { live := liveV x
        interf := []
        build := fun ra => .EHalt (allocVar ra x) }
  | .EUncaught x =>
      { live := liveV x
        interf := []
        build := fun ra => .EUncaught (allocVar ra x) }

  | .Call f x =>
      { live := setUnion (liveV f) (liveV x)
        interf := []
        build := fun ra => .Call (allocVar ra f) (allocVar ra x) }

  | .Assign sl p e' =>
      let er := allocExp e'
      let erase := pure p && not (setMem sl er.live)
      let after := setRemove sl er.live
      { live := setUnion (if erase then [] else liveP p) after
        interf := edgeUnion (all sl after) er.interf
        build :=
          if erase then
            er.build
          else
            fun ra => .Assign (allocSlot ra sl) (allocPrimop ra p) (er.build ra) }

  | .ECase x sl1 e1 sl2 e2 =>
      let er1 := allocExp e1
      let er2 := allocExp e2
      let l1 := setRemove sl1 er1.live
      let l2 := setRemove sl2 er2.live
      { live := setUnion (liveV x) (setUnion l1 l2)
        interf := edgeUnion (all sl1 l1) (edgeUnion (all sl2 l2) (edgeUnion er1.interf er2.interf))
        build := fun ra => .ECase (allocVar ra x) (allocSlot ra sl1) (er1.build ra) (allocSlot ra sl2) (er2.build ra) }

def allocFunc (f : Flat.Func) : Flat.Func :=
  let er := allocExp f.body
  let ra0 := allocSet (allocSet allocEmpty 0 0) 1 1
  let ra := chooseRegs f.nslots er.interf ra0
  { nslots := raMax f.nslots ra
    body := er.build ra }

def allocProg (pr : Flat.Prog) : Flat.Prog :=
  let fs := pr.funcs.map allocFunc
  let er := allocExp pr.body
  let ra := chooseRegs pr.nslots er.interf allocEmpty
  { funcs := fs
    nslots := raMax pr.nslots ra
    body := er.build ra }

@[simp] theorem allocProg_funcs (pr : Flat.Prog) :
    (allocProg pr).funcs = pr.funcs.map allocFunc := by
  simp [allocProg]

@[simp] theorem allocProg_funcs_length (pr : Flat.Prog) :
    (allocProg pr).funcs.length = pr.funcs.length := by
  simp [allocProg]

-- Placeholder theorem surface.
axiom allocProg_correct :
  ∀ (pr : Flat.Prog) (_r : Flat.Result),
    Flat.evalPr pr _r →
      Flat.evalPr (allocProg pr) _r

end LeanCompiler.Untyped.RegAlloc
