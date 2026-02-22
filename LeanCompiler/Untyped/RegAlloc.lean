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

@[simp] theorem foldl_keep_init {α β : Type} (xs : List α) (init : β) :
    xs.foldl (fun acc _ => acc) init = init := by
  induction xs generalizing init with
  | nil =>
      rfl
  | cons x xs ih =>
      simpa using ih init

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

@[simp] def allocExpDirect (ra : SlotAlloc) : Flat.Exp → Flat.Exp
  | .EHalt x =>
      .EHalt (allocVar ra x)
  | .Call f x =>
      .Call (allocVar ra f) (allocVar ra x)
  | .Assign sl p e =>
      .Assign (allocSlot ra sl) (allocPrimop ra p) (allocExpDirect ra e)
  | .ECase x sl1 e1 sl2 e2 =>
      .ECase (allocVar ra x) (allocSlot ra sl1) (allocExpDirect ra e1) (allocSlot ra sl2) (allocExpDirect ra e2)
  | .EUncaught x =>
      .EUncaught (allocVar ra x)

theorem eval_allocExpDirect_of_slotRel
    {funcs h src e r ra} :
    Flat.Eval funcs h src e r →
      ∀ {dst},
        SlotRel ra src dst →
        AllocInjective ra →
        (∀ n, n < src.length → allocSlot ra n < dst.length) →
          Flat.Eval funcs h dst (allocExpDirect ra e) r := by
  intro hEval
  induction hEval with
  | EvalHalt h src x v hGet =>
      intro dst hRel _hInj _hBound
      refine Flat.Eval.EvalHalt (funcs := funcs) (h := h) (sls := dst)
        (x := allocVar ra x) (v := v) ?_
      exact (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := x) hRel).trans hGet
  | EvalCall h src f fn fc x xv r hGetF hGetX hLookup hBody _ih =>
      intro dst hRel _hInj _hBound
      refine Flat.Eval.EvalCall (funcs := funcs) (h := h) (sls := dst)
        (f := allocVar ra f) (fn := fn) (fc := fc) (x := allocVar ra x) (xv := xv) (r := r) ?_ ?_ ?_ ?_
      · exact (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := f) hRel).trans hGetF
      · exact (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := x) hRel).trans hGetX
      · exact hLookup
      · exact hBody
  | EvalAssign src h1 p h2 v sl e r hPrim hlt hCont ih =>
      intro dst hRel hInj hBound
      have hPrim' : Flat.EvalP dst h1 (allocPrimop ra p) h2 v :=
        evalP_allocPrimop_of_slotRel (ra := ra) (src := src) (dst := dst) hRel hPrim
      have hsl' : allocSlot ra sl < dst.length := hBound sl hlt
      have hRel' : SlotRel ra (Flat.updateAt src sl (some v))
          (Flat.updateAt dst (allocSlot ra sl) (some v)) :=
        slotRel_update_of_injective
          (ra := ra) (src := src) (dst := dst) (sl := sl) (v := v)
          hRel hInj hlt hsl'
      have hBound' :
          ∀ n, n < (Flat.updateAt src sl (some v)).length →
            allocSlot ra n < (Flat.updateAt dst (allocSlot ra sl) (some v)).length := by
        intro n hn
        have hnSrc : n < src.length := by
          simpa [Flat.updateAt_length] using hn
        have hDstN : allocSlot ra n < dst.length := hBound n hnSrc
        simpa [Flat.updateAt_length] using hDstN
      have hCont' := ih
        (dst := Flat.updateAt dst (allocSlot ra sl) (some v))
        hRel' hInj hBound'
      exact Flat.Eval.EvalAssign
        (funcs := funcs) (sls := dst) (h1 := h1)
        (p := allocPrimop ra p) (h2 := h2) (v := v)
        (sl := allocSlot ra sl) (e := allocExpDirect ra e) (r := r)
        hPrim' hsl' hCont'
  | EvalCaseL src x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      intro dst hRel hInj hBound
      have hGet' : Flat.get dst (allocVar ra x) = some (.VInl v) :=
        (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := x) hRel).trans hGet
      have hsl1' : allocSlot ra sl1 < dst.length := hBound sl1 hlt
      have hRel' : SlotRel ra (Flat.updateAt src sl1 (some v))
          (Flat.updateAt dst (allocSlot ra sl1) (some v)) :=
        slotRel_update_of_injective
          (ra := ra) (src := src) (dst := dst) (sl := sl1) (v := v)
          hRel hInj hlt hsl1'
      have hBound' :
          ∀ n, n < (Flat.updateAt src sl1 (some v)).length →
            allocSlot ra n < (Flat.updateAt dst (allocSlot ra sl1) (some v)).length := by
        intro n hn
        have hnSrc : n < src.length := by
          simpa [Flat.updateAt_length] using hn
        have hDstN : allocSlot ra n < dst.length := hBound n hnSrc
        simpa [Flat.updateAt_length] using hDstN
      have hCont' := ih
        (dst := Flat.updateAt dst (allocSlot ra sl1) (some v))
        hRel' hInj hBound'
      exact Flat.Eval.EvalCaseL
        (funcs := funcs) (sls := dst) (x := allocVar ra x) (v := v)
        (h := h) (sl1 := allocSlot ra sl1) (e1 := allocExpDirect ra e1)
        (r := r) (sl2 := allocSlot ra sl2) (e2 := allocExpDirect ra e2)
        hGet' hsl1' hCont'
  | EvalCaseR src x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      intro dst hRel hInj hBound
      have hGet' : Flat.get dst (allocVar ra x) = some (.VInr v) :=
        (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := x) hRel).trans hGet
      have hsl2' : allocSlot ra sl2 < dst.length := hBound sl2 hlt
      have hRel' : SlotRel ra (Flat.updateAt src sl2 (some v))
          (Flat.updateAt dst (allocSlot ra sl2) (some v)) :=
        slotRel_update_of_injective
          (ra := ra) (src := src) (dst := dst) (sl := sl2) (v := v)
          hRel hInj hlt hsl2'
      have hBound' :
          ∀ n, n < (Flat.updateAt src sl2 (some v)).length →
            allocSlot ra n < (Flat.updateAt dst (allocSlot ra sl2) (some v)).length := by
        intro n hn
        have hnSrc : n < src.length := by
          simpa [Flat.updateAt_length] using hn
        have hDstN : allocSlot ra n < dst.length := hBound n hnSrc
        simpa [Flat.updateAt_length] using hDstN
      have hCont' := ih
        (dst := Flat.updateAt dst (allocSlot ra sl2) (some v))
        hRel' hInj hBound'
      exact Flat.Eval.EvalCaseR
        (funcs := funcs) (sls := dst) (x := allocVar ra x) (v := v)
        (h := h) (sl1 := allocSlot ra sl1) (e1 := allocExpDirect ra e1)
        (r := r) (sl2 := allocSlot ra sl2) (e2 := allocExpDirect ra e2)
        hGet' hsl2' hCont'
  | EvalUncaught h src x v hGet =>
      intro dst hRel _hInj _hBound
      refine Flat.Eval.EvalUncaught (funcs := funcs) (h := h) (sls := dst)
        (x := allocVar ra x) (v := v) ?_
      exact (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := x) hRel).trans hGet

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

@[simp] theorem pickColor_nil :
    pickColor [] = 0 := by
  native_decide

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

theorem foldl_max_mono_init (ra : SlotAlloc) :
    ∀ (xs : List Nat) (m1 m2 : Nat),
      m1 ≤ m2 →
        xs.foldl (fun acc sl => Nat.max acc (allocSlot ra sl + 1)) m1 ≤
          xs.foldl (fun acc sl => Nat.max acc (allocSlot ra sl + 1)) m2 := by
  intro xs
  induction xs with
  | nil =>
      intro m1 m2 h
      simpa using h
  | cons a xs ih =>
      intro m1 m2 h
      apply ih
      exact (Nat.max_le).2 ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

theorem le_foldl_max_acc (ra : SlotAlloc) :
    ∀ (xs : List Nat) (m : Nat),
      m ≤ xs.foldl (fun acc sl => Nat.max acc (allocSlot ra sl + 1)) m := by
  intro xs
  induction xs with
  | nil =>
      intro m
      simp
  | cons a xs ih =>
      intro m
      have h1 : m ≤ Nat.max m (allocSlot ra a + 1) := Nat.le_max_left _ _
      have h2 :
          Nat.max m (allocSlot ra a + 1) ≤
            xs.foldl (fun acc sl => Nat.max acc (allocSlot ra sl + 1))
              (Nat.max m (allocSlot ra a + 1)) := by
        exact ih (Nat.max m (allocSlot ra a + 1))
      exact Nat.le_trans h1 h2

theorem allocSlot_succ_le_foldl_of_mem (ra : SlotAlloc) :
    ∀ {xs : List Nat} {n : Nat},
      n ∈ xs →
        allocSlot ra n + 1 ≤ xs.foldl (fun acc sl => Nat.max acc (allocSlot ra sl + 1)) 0 := by
  intro xs
  induction xs with
  | nil =>
      intro n hMem
      cases hMem
  | cons a xs ih =>
      intro n hMem
      cases hMem with
      | head =>
          have h1 : allocSlot ra a + 1 ≤ Nat.max 0 (allocSlot ra a + 1) := Nat.le_max_right _ _
          have h2 :
              Nat.max 0 (allocSlot ra a + 1) ≤
                xs.foldl (fun acc sl => Nat.max acc (allocSlot ra sl + 1))
                  (Nat.max 0 (allocSlot ra a + 1)) := by
            exact le_foldl_max_acc ra xs (Nat.max 0 (allocSlot ra a + 1))
          exact Nat.le_trans h1 h2
      | tail _ hMemTail =>
          have hTail :
              allocSlot ra n + 1 ≤
                xs.foldl (fun acc sl => Nat.max acc (allocSlot ra sl + 1)) 0 := by
            exact ih hMemTail
          have hMono :
              xs.foldl (fun acc sl => Nat.max acc (allocSlot ra sl + 1)) 0 ≤
                xs.foldl (fun acc sl => Nat.max acc (allocSlot ra sl + 1))
                  (Nat.max 0 (allocSlot ra a + 1)) := by
            exact foldl_max_mono_init ra xs 0 (Nat.max 0 (allocSlot ra a + 1)) (Nat.le_max_left _ _)
          exact Nat.le_trans hTail hMono

theorem allocSlot_lt_raMax
    {nslots : Nat} {ra : SlotAlloc} {n : Nat} :
    n < nslots →
      allocSlot ra n < raMax nslots ra := by
  intro hlt
  have hMem : n ∈ List.range nslots := (List.mem_range).2 hlt
  have hLe :
      allocSlot ra n + 1 ≤
        (List.range nslots).foldl (fun acc sl => Nat.max acc (allocSlot ra sl + 1)) 0 := by
    exact allocSlot_succ_le_foldl_of_mem ra hMem
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (allocSlot ra n)) (by simpa [raMax] using hLe)

def allocExp : Flat.Exp → AllocResult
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

def noEraseExp : Flat.Exp → Bool
  | .EHalt _ =>
      true
  | .Call _ _ =>
      true
  | .EUncaught _ =>
      true
  | .Assign sl p e' =>
      let er := allocExp e'
      let erase := pure p && not (setMem sl er.live)
      (not erase) && noEraseExp e'
  | .ECase _ _ e1 _ e2 =>
      noEraseExp e1 && noEraseExp e2

def noCallExp : Flat.Exp → Bool
  | .EHalt _ =>
      true
  | .Call _ _ =>
      false
  | .Assign _ _ e' =>
      noCallExp e'
  | .ECase _ _ e1 _ e2 =>
      noCallExp e1 && noCallExp e2
  | .EUncaught _ =>
      true

theorem eval_noCall_funcs_irrel
    {funcs funcs' h sls e r} :
    noCallExp e = true →
      Flat.Eval funcs h sls e r →
        Flat.Eval funcs' h sls e r := by
  intro hNo hEval
  induction hEval generalizing funcs' with
  | EvalHalt h sls x v hGet =>
      exact Flat.Eval.EvalHalt (funcs := funcs') (h := h) (sls := sls) (x := x) (v := v) hGet
  | EvalCall h sls f fn fc x xv r hGetF hGetX hLookup hBody ih =>
      simp [noCallExp] at hNo
  | EvalAssign sls h1 p h2 v sl e r hPrim hlt hCont ih =>
      have hNoTail : noCallExp e = true := by
        simpa [noCallExp] using hNo
      exact Flat.Eval.EvalAssign
        (funcs := funcs') (sls := sls) (h1 := h1) (p := p) (h2 := h2) (v := v)
        (sl := sl) (e := e) (r := r) hPrim hlt (ih hNoTail)
  | EvalCaseL sls x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      have hNo1 : noCallExp e1 = true := by
        cases h1 : noCallExp e1 <;> cases h2 : noCallExp e2 <;> simp [noCallExp, h1, h2] at hNo
        rfl
      exact Flat.Eval.EvalCaseL
        (funcs := funcs') (sls := sls) (x := x) (v := v) (h := h)
        (sl1 := sl1) (e1 := e1) (r := r) (sl2 := sl2) (e2 := e2)
        hGet hlt (ih hNo1)
  | EvalCaseR sls x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      have hNo2 : noCallExp e2 = true := by
        cases h1 : noCallExp e1 <;> cases h2 : noCallExp e2 <;> simp [noCallExp, h1, h2] at hNo
        rfl
      exact Flat.Eval.EvalCaseR
        (funcs := funcs') (sls := sls) (x := x) (v := v) (h := h)
        (sl1 := sl1) (e1 := e1) (r := r) (sl2 := sl2) (e2 := e2)
        hGet hlt (ih hNo2)
  | EvalUncaught h sls x v hGet =>
      exact Flat.Eval.EvalUncaught (funcs := funcs') (h := h) (sls := sls) (x := x) (v := v) hGet

theorem allocExp_build_eq_allocExpDirect_of_noEraseExp :
    ∀ {e ra},
      noEraseExp e = true →
        (allocExp e).build ra = allocExpDirect ra e := by
  intro e
  induction e with
  | EHalt x =>
      intro ra _hNo
      simp [allocExp, allocExpDirect]
  | Call f x =>
      intro ra _hNo
      simp [allocExp, allocExpDirect]
  | Assign sl p e ih =>
      intro ra hNo
      dsimp [noEraseExp] at hNo
      have hNo' : (pure p = false ∨ sl ∈ (allocExp e).live) ∧ noEraseExp e = true := by
        simpa [setMem] using hNo
      rcases hNo' with ⟨hNotErase, hTail⟩
      have ih' := ih (ra := ra) hTail
      let C : Prop := pure p = true ∧ ∀ x, x ∈ (allocExp e).live → ¬x = sl
      by_cases hC : C
      · exfalso
        have hPureTrue : pure p = true := hC.1
        have hFresh : ∀ x, x ∈ (allocExp e).live → ¬x = sl := hC.2
        cases hNotErase with
        | inl hPureFalse =>
            have hPureFalse' : pure p = false := by
              simpa [pure] using hPureFalse
            have hTF : true = false := hPureTrue.symm.trans hPureFalse'
            cases hTF
        | inr hMem =>
            exact (hFresh sl hMem) rfl
      · have hIf :
            (if C then
              (allocExp e).build
            else
              fun ra => .Assign (allocSlot ra sl) (allocPrimop ra p) ((allocExp e).build ra)) ra =
              .Assign (allocSlot ra sl) (allocPrimop ra p) ((allocExp e).build ra) := by
            simp [hC]
        calc
          (allocExp (.Assign sl p e)).build ra
              =
                (if C then
                  (allocExp e).build
                else
                  fun ra => .Assign (allocSlot ra sl) (allocPrimop ra p) ((allocExp e).build ra)) ra := by
                simp [allocExp, C, pure]
          _ = .Assign (allocSlot ra sl) (allocPrimop ra p) ((allocExp e).build ra) := hIf
          _ = .Assign (allocSlot ra sl) (allocPrimop ra p) (allocExpDirect ra e) := by
                simp [ih']
  | ECase x sl1 e1 sl2 e2 ih1 ih2 =>
      intro ra hNo
      dsimp [noEraseExp] at hNo
      cases h1 : noEraseExp e1 <;> cases h2 : noEraseExp e2 <;> simp [h1, h2] at hNo
      have ih1' := ih1 (ra := ra) h1
      have ih2' := ih2 (ra := ra) h2
      simp [allocExp, allocExpDirect, ih1', ih2']
  | EUncaught x =>
      intro ra _hNo
      simp [allocExp, allocExpDirect]

theorem eval_allocExp_build_of_slotRel_of_noEraseExp
    {funcs h src e r ra dst} :
    Flat.Eval funcs h src e r →
      noEraseExp e = true →
      SlotRel ra src dst →
      AllocInjective ra →
      (∀ n, n < src.length → allocSlot ra n < dst.length) →
        Flat.Eval funcs h dst ((allocExp e).build ra) r := by
  intro hEval hNo hRel hInj hBound
  rw [allocExp_build_eq_allocExpDirect_of_noEraseExp (e := e) (ra := ra) hNo]
  exact eval_allocExpDirect_of_slotRel (ra := ra) hEval hRel hInj hBound

def funcRA0 : SlotAlloc :=
  allocSet (allocSet allocEmpty 0 0) 1 1

def funcRA (f : Flat.Func) : SlotAlloc :=
  chooseRegs f.nslots (allocExp f.body).interf funcRA0

def allocFunc (f : Flat.Func) : Flat.Func :=
  let er := allocExp f.body
  let ra := funcRA f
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

def callSrcSlots (fc : Flat.Func) (fn : Nat) (xv : Flat.Val) : List (Option Flat.Val) :=
  Flat.filler (Nat.pred (Nat.pred fc.nslots)) ++ [some (.VProc fn), some xv]

def callDstSlots (fc : Flat.Func) (fn : Nat) (xv : Flat.Val) : List (Option Flat.Val) :=
  Flat.filler (Nat.pred (Nat.pred (raMax fc.nslots (funcRA fc)))) ++ [some (.VProc fn), some xv]

def FuncNoErase (funcs : List Flat.Func) : Prop :=
  ∀ fn fc, Flat.lookup? funcs fn = some fc → noEraseExp fc.body = true

def FuncAllocInjective (funcs : List Flat.Func) : Prop :=
  ∀ fn fc,
    Flat.lookup? funcs fn = some fc →
      AllocInjective (funcRA fc)

def FuncCallRel (funcs : List Flat.Func) : Prop :=
  ∀ fn fc xv,
    Flat.lookup? funcs fn = some fc →
      SlotRel (funcRA fc) (callSrcSlots fc fn xv) (callDstSlots fc fn xv) ∧
      (∀ n, n < (callSrcSlots fc fn xv).length →
        allocSlot (funcRA fc) n < (callDstSlots fc fn xv).length)

def FuncTwoSlots (funcs : List Flat.Func) : Prop :=
  ∀ fn fc, Flat.lookup? funcs fn = some fc → fc.nslots = 2

def funcsNoEraseB (funcs : List Flat.Func) : Bool :=
  funcs.all (fun fc => noEraseExp fc.body)

def funcsTwoSlotsB (funcs : List Flat.Func) : Bool :=
  funcs.all (fun fc => fc.nslots == 2)

theorem funcNoErase_of_funcsNoEraseB
    {funcs : List Flat.Func} :
    funcsNoEraseB funcs = true →
      FuncNoErase funcs := by
  intro hAll fn fc hLookup
  induction funcs generalizing fn with
  | nil =>
      cases hLookup
  | cons f fs ih =>
      have hHead : noEraseExp f.body = true := by
        have hAnd : noEraseExp f.body = true ∧ funcsNoEraseB fs = true := by
          simpa [funcsNoEraseB] using hAll
        exact hAnd.1
      have hTail : funcsNoEraseB fs = true := by
        have hAnd : noEraseExp f.body = true ∧ funcsNoEraseB fs = true := by
          simpa [funcsNoEraseB] using hAll
        exact hAnd.2
      cases fn with
      | zero =>
          simp [Flat.lookup?] at hLookup
          cases hLookup
          simpa using hHead
      | succ fn =>
          have hLookupTail : Flat.lookup? fs fn = some fc := by
            simpa [Flat.lookup?] using hLookup
          exact ih (fn := fn) hTail hLookupTail

theorem funcTwoSlots_of_funcsTwoSlotsB
    {funcs : List Flat.Func} :
    funcsTwoSlotsB funcs = true →
      FuncTwoSlots funcs := by
  intro hAll fn fc hLookup
  induction funcs generalizing fn with
  | nil =>
      cases hLookup
  | cons f fs ih =>
      have hHeadB : (f.nslots == 2) = true := by
        have hAnd : (f.nslots == 2) = true ∧ funcsTwoSlotsB fs = true := by
          simpa [funcsTwoSlotsB] using hAll
        exact hAnd.1
      have hTail : funcsTwoSlotsB fs = true := by
        have hAnd : (f.nslots == 2) = true ∧ funcsTwoSlotsB fs = true := by
          simpa [funcsTwoSlotsB] using hAll
        exact hAnd.2
      cases fn with
      | zero =>
          simp [Flat.lookup?] at hLookup
          cases hLookup
          simpa using hHeadB
      | succ fn =>
          have hLookupTail : Flat.lookup? fs fn = some fc := by
            simpa [Flat.lookup?] using hLookup
          exact ih (fn := fn) hTail hLookupTail

@[simp] theorem allocSlot_funcRA0 (n : Nat) :
    allocSlot funcRA0 n = n := by
  cases n with
  | zero =>
      simp [funcRA0, allocSlot, allocSet]
  | succ n =>
      cases n with
      | zero =>
          simp [funcRA0, allocSlot, allocSet]
      | succ n =>
          simp [funcRA0, allocSlot, allocSet]

theorem allocInjective_funcRA0 :
    AllocInjective funcRA0 := by
  intro a b hEq
  rw [allocSlot_funcRA0] at hEq
  rw [allocSlot_funcRA0] at hEq
  exact hEq

theorem chooseRegs_two_funcRA0 (interf : ESet) :
    chooseRegs 2 interf funcRA0 = funcRA0 := by
  funext n
  have hRange : List.range 2 = [0, 1] := by
    native_decide
  rw [chooseRegs, hRange]
  simp [funcRA0, allocSet, allocEmpty]

theorem raMax_two_funcRA0 :
    raMax 2 funcRA0 = 2 := by
  native_decide

theorem funcRA_eq_funcRA0_of_nslots_two
    {fc : Flat.Func} :
    fc.nslots = 2 →
      funcRA fc = funcRA0 := by
  intro hSlots
  rw [funcRA, hSlots]
  exact chooseRegs_two_funcRA0 (interf := (allocExp fc.body).interf)

theorem raMax_funcRA_of_nslots_two
    {fc : Flat.Func} :
    fc.nslots = 2 →
      raMax fc.nslots (funcRA fc) = 2 := by
  intro hSlots
  rw [hSlots, funcRA_eq_funcRA0_of_nslots_two (fc := fc) hSlots]
  exact raMax_two_funcRA0

theorem slotRel_call_of_nslots_two
    {fc : Flat.Func} {fn : Nat} {xv : Flat.Val} :
    fc.nslots = 2 →
      SlotRel (funcRA fc) (callSrcSlots fc fn xv) (callDstSlots fc fn xv) := by
  intro hSlots
  have hRA : funcRA fc = funcRA0 := funcRA_eq_funcRA0_of_nslots_two (fc := fc) hSlots
  intro n
  rw [callSrcSlots, callDstSlots, hSlots]
  rw [hRA]
  rw [raMax_two_funcRA0]
  cases n with
  | zero =>
      simp [Flat.get, allocSlot, funcRA0, allocSet, Flat.lookup?]
  | succ n =>
      cases n with
      | zero =>
          simp [Flat.get, allocSlot, funcRA0, allocSet, Flat.lookup?]
      | succ n =>
          simp [Flat.get, allocSlot, funcRA0, allocSet, Flat.lookup?]

theorem callBound_of_nslots_two
    {fc : Flat.Func} {fn : Nat} {xv : Flat.Val} :
    fc.nslots = 2 →
      (∀ n, n < (callSrcSlots fc fn xv).length →
        allocSlot (funcRA fc) n < (callDstSlots fc fn xv).length) := by
  intro hSlots n hn
  have hRA : funcRA fc = funcRA0 := funcRA_eq_funcRA0_of_nslots_two (fc := fc) hSlots
  rw [callSrcSlots, hSlots] at hn
  rw [callDstSlots, hSlots]
  rw [hRA]
  rw [raMax_two_funcRA0]
  have hn' : n < 2 := by
    simpa using hn
  have hSlotEq : (match funcRA0 n with | some r => r | none => n) = n := by
    simpa [allocSlot] using (allocSlot_funcRA0 n)
  simpa [hSlotEq] using hn'

theorem funcAllocInjective_of_twoSlots
    {funcs : List Flat.Func} :
    FuncTwoSlots funcs →
      FuncAllocInjective funcs := by
  intro hTwo fn fc hLookup
  have hSlots : fc.nslots = 2 := hTwo fn fc hLookup
  rw [funcRA_eq_funcRA0_of_nslots_two (fc := fc) hSlots]
  exact allocInjective_funcRA0

theorem funcCallRel_of_twoSlots
    {funcs : List Flat.Func} :
    FuncTwoSlots funcs →
      FuncCallRel funcs := by
  intro hTwo fn fc xv hLookup
  have hSlots : fc.nslots = 2 := hTwo fn fc hLookup
  refine ⟨?_, ?_⟩
  · exact slotRel_call_of_nslots_two (fc := fc) (fn := fn) (xv := xv) hSlots
  · exact callBound_of_nslots_two (fc := fc) (fn := fn) (xv := xv) hSlots

theorem lookup_allocFunc_map
    {funcs : List Flat.Func} {fn : Nat} {fc : Flat.Func} :
    Flat.lookup? funcs fn = some fc →
      Flat.lookup? (funcs.map allocFunc) fn = some (allocFunc fc) := by
  intro hLookup
  simpa [Flat.lookup?] using congrArg (Option.map allocFunc) hLookup

theorem slotRel_filler (ra : SlotAlloc) (nsrc ndst : Nat) :
    SlotRel ra (Flat.filler nsrc) (Flat.filler ndst) := by
  intro n
  have hDst : Flat.get (Flat.filler ndst) (.Slot (allocSlot ra n)) = none := by
    simpa using (Flat.get_filler_slot ndst (allocSlot ra n))
  have hSrc : Flat.get (Flat.filler nsrc) (.Slot n) = none := by
    simpa using (Flat.get_filler_slot nsrc n)
  rw [hDst, hSrc]

theorem eval_allocExpDirect_of_slotRel_mapFuncs
    {funcs h src e r} :
    FuncNoErase funcs →
    FuncAllocInjective funcs →
    FuncCallRel funcs →
    Flat.Eval funcs h src e r →
      ∀ {ra dst},
        SlotRel ra src dst →
        AllocInjective ra →
        (∀ n, n < src.length → allocSlot ra n < dst.length) →
          Flat.Eval (funcs.map allocFunc) h dst (allocExpDirect ra e) r := by
  intro hNoEraseFuncs hInjFuncs hCallRel hEval
  induction hEval with
  | EvalHalt h src x v hGet =>
      intro ra dst hRel _hInj _hBound
      refine Flat.Eval.EvalHalt (funcs := funcs.map allocFunc) (h := h) (sls := dst)
        (x := allocVar ra x) (v := v) ?_
      exact (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := x) hRel).trans hGet
  | EvalCall h src f fn fc x xv r hGetF hGetX hLookup hBody ih =>
      intro ra dst hRel _hInj _hBound
      have hLookup' : Flat.lookup? (funcs.map allocFunc) fn = some (allocFunc fc) := by
        exact lookup_allocFunc_map (funcs := funcs) (fn := fn) (fc := fc) hLookup
      have hNoEraseFc : noEraseExp fc.body = true := hNoEraseFuncs fn fc hLookup
      have hInjFc : AllocInjective (funcRA fc) := hInjFuncs fn fc hLookup
      have hCallRelFc :
          SlotRel (funcRA fc) (callSrcSlots fc fn xv) (callDstSlots fc fn xv) := by
        exact (hCallRel fn fc xv hLookup).1
      have hCallBoundFc :
          ∀ n, n < (callSrcSlots fc fn xv).length →
            allocSlot (funcRA fc) n < (callDstSlots fc fn xv).length := by
        exact (hCallRel fn fc xv hLookup).2
      have hBodyAllocDirect :
          Flat.Eval (funcs.map allocFunc) h (callDstSlots fc fn xv)
            (allocExpDirect (funcRA fc) fc.body) r := by
        exact ih (ra := funcRA fc) (dst := callDstSlots fc fn xv)
          hCallRelFc hInjFc hCallBoundFc
      have hBodyAlloc :
          Flat.Eval (funcs.map allocFunc) h
            (Flat.filler (Nat.pred (Nat.pred (allocFunc fc).nslots)) ++ [some (.VProc fn), some xv])
            (allocFunc fc).body r := by
        have hEqBody :
            (allocExp fc.body).build (funcRA fc) = allocExpDirect (funcRA fc) fc.body := by
          exact allocExp_build_eq_allocExpDirect_of_noEraseExp
            (e := fc.body) (ra := funcRA fc) hNoEraseFc
        have hBodyAllocBuild :
            Flat.Eval (funcs.map allocFunc) h (callDstSlots fc fn xv)
              ((allocExp fc.body).build (funcRA fc)) r := by
          rw [hEqBody]
          exact hBodyAllocDirect
        simpa [callDstSlots, allocFunc, funcRA] using hBodyAllocBuild
      refine Flat.Eval.EvalCall (funcs := funcs.map allocFunc) (h := h) (sls := dst)
        (f := allocVar ra f) (fn := fn) (fc := allocFunc fc) (x := allocVar ra x) (xv := xv) (r := r)
        ?_ ?_ ?_ ?_
      · exact (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := f) hRel).trans hGetF
      · exact (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := x) hRel).trans hGetX
      · exact hLookup'
      · exact hBodyAlloc
  | EvalAssign src h1 p h2 v sl e r hPrim hlt hCont ih =>
      intro ra dst hRel hInj hBound
      have hPrim' : Flat.EvalP dst h1 (allocPrimop ra p) h2 v :=
        evalP_allocPrimop_of_slotRel (ra := ra) (src := src) (dst := dst) hRel hPrim
      have hsl' : allocSlot ra sl < dst.length := hBound sl hlt
      have hRel' : SlotRel ra (Flat.updateAt src sl (some v))
          (Flat.updateAt dst (allocSlot ra sl) (some v)) :=
        slotRel_update_of_injective
          (ra := ra) (src := src) (dst := dst) (sl := sl) (v := v)
          hRel hInj hlt hsl'
      have hBound' :
          ∀ n, n < (Flat.updateAt src sl (some v)).length →
            allocSlot ra n < (Flat.updateAt dst (allocSlot ra sl) (some v)).length := by
        intro n hn
        have hnSrc : n < src.length := by
          simpa [Flat.updateAt_length] using hn
        have hDstN : allocSlot ra n < dst.length := hBound n hnSrc
        simpa [Flat.updateAt_length] using hDstN
      have hCont' := ih
        (ra := ra) (dst := Flat.updateAt dst (allocSlot ra sl) (some v))
        hRel' hInj hBound'
      exact Flat.Eval.EvalAssign
        (funcs := funcs.map allocFunc) (sls := dst) (h1 := h1)
        (p := allocPrimop ra p) (h2 := h2) (v := v)
        (sl := allocSlot ra sl) (e := allocExpDirect ra e) (r := r)
        hPrim' hsl' hCont'
  | EvalCaseL src x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      intro ra dst hRel hInj hBound
      have hGet' : Flat.get dst (allocVar ra x) = some (.VInl v) :=
        (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := x) hRel).trans hGet
      have hsl1' : allocSlot ra sl1 < dst.length := hBound sl1 hlt
      have hRel' : SlotRel ra (Flat.updateAt src sl1 (some v))
          (Flat.updateAt dst (allocSlot ra sl1) (some v)) :=
        slotRel_update_of_injective
          (ra := ra) (src := src) (dst := dst) (sl := sl1) (v := v)
          hRel hInj hlt hsl1'
      have hBound' :
          ∀ n, n < (Flat.updateAt src sl1 (some v)).length →
            allocSlot ra n < (Flat.updateAt dst (allocSlot ra sl1) (some v)).length := by
        intro n hn
        have hnSrc : n < src.length := by
          simpa [Flat.updateAt_length] using hn
        have hDstN : allocSlot ra n < dst.length := hBound n hnSrc
        simpa [Flat.updateAt_length] using hDstN
      have hCont' := ih
        (ra := ra) (dst := Flat.updateAt dst (allocSlot ra sl1) (some v))
        hRel' hInj hBound'
      exact Flat.Eval.EvalCaseL
        (funcs := funcs.map allocFunc) (sls := dst) (x := allocVar ra x) (v := v)
        (h := h) (sl1 := allocSlot ra sl1) (e1 := allocExpDirect ra e1)
        (r := r) (sl2 := allocSlot ra sl2) (e2 := allocExpDirect ra e2)
        hGet' hsl1' hCont'
  | EvalCaseR src x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      intro ra dst hRel hInj hBound
      have hGet' : Flat.get dst (allocVar ra x) = some (.VInr v) :=
        (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := x) hRel).trans hGet
      have hsl2' : allocSlot ra sl2 < dst.length := hBound sl2 hlt
      have hRel' : SlotRel ra (Flat.updateAt src sl2 (some v))
          (Flat.updateAt dst (allocSlot ra sl2) (some v)) :=
        slotRel_update_of_injective
          (ra := ra) (src := src) (dst := dst) (sl := sl2) (v := v)
          hRel hInj hlt hsl2'
      have hBound' :
          ∀ n, n < (Flat.updateAt src sl2 (some v)).length →
            allocSlot ra n < (Flat.updateAt dst (allocSlot ra sl2) (some v)).length := by
        intro n hn
        have hnSrc : n < src.length := by
          simpa [Flat.updateAt_length] using hn
        have hDstN : allocSlot ra n < dst.length := hBound n hnSrc
        simpa [Flat.updateAt_length] using hDstN
      have hCont' := ih
        (ra := ra) (dst := Flat.updateAt dst (allocSlot ra sl2) (some v))
        hRel' hInj hBound'
      exact Flat.Eval.EvalCaseR
        (funcs := funcs.map allocFunc) (sls := dst) (x := allocVar ra x) (v := v)
        (h := h) (sl1 := allocSlot ra sl1) (e1 := allocExpDirect ra e1)
        (r := r) (sl2 := allocSlot ra sl2) (e2 := allocExpDirect ra e2)
        hGet' hsl2' hCont'
  | EvalUncaught h src x v hGet =>
      intro ra dst hRel _hInj _hBound
      refine Flat.Eval.EvalUncaught (funcs := funcs.map allocFunc) (h := h) (sls := dst)
        (x := allocVar ra x) (v := v) ?_
      exact (get_allocVar_of_slotRel (ra := ra) (src := src) (dst := dst) (v := x) hRel).trans hGet

theorem eval_allocExp_build_of_slotRel_of_noEraseExp_mapFuncs
    {funcs h src e r ra dst} :
    FuncNoErase funcs →
    FuncAllocInjective funcs →
    FuncCallRel funcs →
    Flat.Eval funcs h src e r →
      noEraseExp e = true →
      SlotRel ra src dst →
      AllocInjective ra →
      (∀ n, n < src.length → allocSlot ra n < dst.length) →
        Flat.Eval (funcs.map allocFunc) h dst ((allocExp e).build ra) r := by
  intro hNoEraseFuncs hInjFuncs hCallRel hEval hNo hRel hInj hBound
  rw [allocExp_build_eq_allocExpDirect_of_noEraseExp (e := e) (ra := ra) hNo]
  exact eval_allocExpDirect_of_slotRel_mapFuncs
    (funcs := funcs) (h := h) (src := src) (e := e) (r := r)
    hNoEraseFuncs hInjFuncs hCallRel hEval hRel hInj hBound

theorem allocProg_correct_noErase_of_funcsStable
    {pr : Flat.Prog} {r : Flat.Result}
    (hFuncs :
      pr.funcs.map allocFunc = pr.funcs)
    (hNoErase : noEraseExp pr.body = true)
    (hInj :
      AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty)) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  intro hEval
  have hEvalBody : Flat.Eval pr.funcs [] (Flat.filler pr.nslots) pr.body r := hEval
  let er : AllocResult := allocExp pr.body
  let ra : SlotAlloc := chooseRegs pr.nslots er.interf allocEmpty
  have hInj' : AllocInjective ra := by
    simpa [ra, er] using hInj
  have hRel :
      SlotRel ra (Flat.filler pr.nslots) (Flat.filler (raMax pr.nslots ra)) := by
    exact slotRel_filler ra pr.nslots (raMax pr.nslots ra)
  have hBoundFiller :
      ∀ n, n < (Flat.filler pr.nslots).length →
        allocSlot ra n < (Flat.filler (raMax pr.nslots ra)).length := by
    intro n hn
    have hn' : n < pr.nslots := by
      simpa using hn
    have hlt : allocSlot ra n < raMax pr.nslots ra := by
      exact allocSlot_lt_raMax (nslots := pr.nslots) (ra := ra) (n := n) hn'
    simpa using hlt
  have hEvalAlloc :
      Flat.Eval pr.funcs [] (Flat.filler (raMax pr.nslots ra)) ((allocExp pr.body).build ra) r := by
    have hEvalAlloc' :=
      eval_allocExp_build_of_slotRel_of_noEraseExp
        (funcs := pr.funcs) (h := [])
        (src := Flat.filler pr.nslots) (e := pr.body) (r := r)
        (ra := ra) (dst := Flat.filler (raMax pr.nslots ra))
        hEvalBody hNoErase hRel hInj' hBoundFiller
    simpa [er, ra] using hEvalAlloc'
  simpa [Flat.evalPr, allocProg, hFuncs, er, ra] using hEvalAlloc

theorem allocProg_correct_noErase_noCall
    {pr : Flat.Prog} {r : Flat.Result}
    (hNoErase : noEraseExp pr.body = true)
    (hNoCall : noCallExp pr.body = true)
    (hInj :
      AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty)) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  intro hEval
  have hEvalBody : Flat.Eval pr.funcs [] (Flat.filler pr.nslots) pr.body r := hEval
  have hEvalBodyMap :
      Flat.Eval (pr.funcs.map allocFunc) [] (Flat.filler pr.nslots) pr.body r := by
    exact eval_noCall_funcs_irrel
      (funcs := pr.funcs) (funcs' := pr.funcs.map allocFunc)
      (h := []) (sls := Flat.filler pr.nslots) (e := pr.body) (r := r)
      hNoCall hEvalBody
  let er : AllocResult := allocExp pr.body
  let ra : SlotAlloc := chooseRegs pr.nslots er.interf allocEmpty
  have hInj' : AllocInjective ra := by
    simpa [ra, er] using hInj
  have hRel :
      SlotRel ra (Flat.filler pr.nslots) (Flat.filler (raMax pr.nslots ra)) := by
    exact slotRel_filler ra pr.nslots (raMax pr.nslots ra)
  have hBoundFiller :
      ∀ n, n < (Flat.filler pr.nslots).length →
        allocSlot ra n < (Flat.filler (raMax pr.nslots ra)).length := by
    intro n hn
    have hn' : n < pr.nslots := by
      simpa using hn
    have hlt : allocSlot ra n < raMax pr.nslots ra := by
      exact allocSlot_lt_raMax (nslots := pr.nslots) (ra := ra) (n := n) hn'
    simpa using hlt
  have hEvalAlloc :
      Flat.Eval (pr.funcs.map allocFunc) [] (Flat.filler (raMax pr.nslots ra)) ((allocExp pr.body).build ra) r := by
    have hEvalAlloc' :=
      eval_allocExp_build_of_slotRel_of_noEraseExp
        (funcs := pr.funcs.map allocFunc) (h := [])
        (src := Flat.filler pr.nslots) (e := pr.body) (r := r)
        (ra := ra) (dst := Flat.filler (raMax pr.nslots ra))
        hEvalBodyMap hNoErase hRel hInj' hBoundFiller
    simpa [er, ra] using hEvalAlloc'
  simpa [Flat.evalPr, allocProg, er, ra] using hEvalAlloc

theorem allocProg_correct_noErase_withCalls
    {pr : Flat.Prog} {r : Flat.Result}
    (hNoEraseBody : noEraseExp pr.body = true)
    (hNoEraseFuncs : FuncNoErase pr.funcs)
    (hInjBody :
      AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty))
    (hInjFuncs : FuncAllocInjective pr.funcs)
    (hCallRel : FuncCallRel pr.funcs) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  intro hEval
  have hEvalBody : Flat.Eval pr.funcs [] (Flat.filler pr.nslots) pr.body r := hEval
  let er : AllocResult := allocExp pr.body
  let ra : SlotAlloc := chooseRegs pr.nslots er.interf allocEmpty
  have hInj' : AllocInjective ra := by
    simpa [ra, er] using hInjBody
  have hRel :
      SlotRel ra (Flat.filler pr.nslots) (Flat.filler (raMax pr.nslots ra)) := by
    exact slotRel_filler ra pr.nslots (raMax pr.nslots ra)
  have hBoundFiller :
      ∀ n, n < (Flat.filler pr.nslots).length →
        allocSlot ra n < (Flat.filler (raMax pr.nslots ra)).length := by
    intro n hn
    have hn' : n < pr.nslots := by
      simpa using hn
    have hlt : allocSlot ra n < raMax pr.nslots ra := by
      exact allocSlot_lt_raMax (nslots := pr.nslots) (ra := ra) (n := n) hn'
    simpa using hlt
  have hEvalAlloc :
      Flat.Eval (pr.funcs.map allocFunc) [] (Flat.filler (raMax pr.nslots ra))
        ((allocExp pr.body).build ra) r := by
    have hEvalAlloc' :=
      eval_allocExp_build_of_slotRel_of_noEraseExp_mapFuncs
        (funcs := pr.funcs) (h := [])
        (src := Flat.filler pr.nslots) (e := pr.body) (r := r)
        (ra := ra) (dst := Flat.filler (raMax pr.nslots ra))
        hNoEraseFuncs hInjFuncs hCallRel hEvalBody hNoEraseBody hRel hInj' hBoundFiller
    simpa [er, ra] using hEvalAlloc'
  simpa [Flat.evalPr, allocProg, er, ra] using hEvalAlloc

theorem allocProg_correct_noErase_withCalls_twoSlotFuncs
    {pr : Flat.Prog} {r : Flat.Result}
    (hNoEraseBody : noEraseExp pr.body = true)
    (hNoEraseFuncs : FuncNoErase pr.funcs)
    (hInjBody :
      AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty))
    (hTwoSlots : FuncTwoSlots pr.funcs) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  apply allocProg_correct_noErase_withCalls
    (pr := pr) (r := r) hNoEraseBody hNoEraseFuncs hInjBody
  · exact funcAllocInjective_of_twoSlots (funcs := pr.funcs) hTwoSlots
  · exact funcCallRel_of_twoSlots (funcs := pr.funcs) hTwoSlots

theorem allocProg_correct_noErase_withCalls_checked_twoSlotFuncs
    {pr : Flat.Prog} {r : Flat.Result}
    (hNoEraseBody : noEraseExp pr.body = true)
    (hNoEraseFuncsB : funcsNoEraseB pr.funcs = true)
    (hInjBody :
      AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty))
    (hTwoSlotsB : funcsTwoSlotsB pr.funcs = true) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  apply allocProg_correct_noErase_withCalls_twoSlotFuncs
    (pr := pr) (r := r) hNoEraseBody
  · exact funcNoErase_of_funcsNoEraseB (funcs := pr.funcs) hNoEraseFuncsB
  · exact hInjBody
  · exact funcTwoSlots_of_funcsTwoSlotsB (funcs := pr.funcs) hTwoSlotsB

theorem allocProg_correct_empty_noErase
    {pr : Flat.Prog} {r : Flat.Result}
    (hFuncs : pr.funcs = [])
    (hNoErase : noEraseExp pr.body = true)
    (hInj :
      AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty)) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  apply allocProg_correct_noErase_of_funcsStable
    (pr := pr) (r := r)
  · simp [hFuncs]
  · exact hNoErase
  · exact hInj

theorem allocInjective_allocEmpty :
    AllocInjective allocEmpty := by
  intro a b hEq
  simpa [AllocInjective, allocSlot, allocEmpty] using hEq

@[simp] theorem chooseReg_allocEmpty_eq_zero (interf : ESet) (sl : Nat) :
    chooseReg interf allocEmpty sl = 0 := by
  simp [chooseReg, allocEmpty, pickColor, foldl_keep_init]
  native_decide

theorem allocInjective_chooseRegs_one (interf : ESet) :
    AllocInjective (chooseRegs 1 interf allocEmpty) := by
  intro a b hEq
  have hRa : chooseRegs 1 interf allocEmpty = allocSet allocEmpty 0 0 := by
    have hpc : pickColor.go [] 0 1 = 0 := by
      native_decide
    simp [chooseRegs, chooseReg, allocEmpty, foldl_keep_init, hpc]
  rw [hRa] at hEq
  cases a with
  | zero =>
      cases b with
      | zero =>
          rfl
      | succ b =>
          simp [allocSlot, allocSet, allocEmpty] at hEq
  | succ a =>
      cases b with
      | zero =>
          simp [allocSlot, allocSet, allocEmpty] at hEq
      | succ b =>
          simp [allocSlot, allocSet, allocEmpty] at hEq
          simpa using hEq

theorem allocProg_correct_checked_twoSlotFuncs_smallSlots
    {pr : Flat.Prog} {r : Flat.Result}
    (hSmall : pr.nslots ≤ 1)
    (hNoEraseBody : noEraseExp pr.body = true)
    (hNoEraseFuncsB : funcsNoEraseB pr.funcs = true)
    (hTwoSlotsB : funcsTwoSlotsB pr.funcs = true) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  cases hSlots : pr.nslots with
  | zero =>
      have hInj : AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty) := by
        simpa [hSlots, chooseRegs] using allocInjective_allocEmpty
      exact allocProg_correct_noErase_withCalls_checked_twoSlotFuncs
        (pr := pr) (r := r) hNoEraseBody hNoEraseFuncsB hInj hTwoSlotsB
  | succ n =>
      cases n with
      | zero =>
          have hInj : AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty) := by
            simpa [hSlots] using
              (allocInjective_chooseRegs_one (interf := (allocExp pr.body).interf))
          exact allocProg_correct_noErase_withCalls_checked_twoSlotFuncs
            (pr := pr) (r := r) hNoEraseBody hNoEraseFuncsB hInj hTwoSlotsB
      | succ n =>
          have hFalse : False := by
            simp [hSlots] at hSmall
          exact False.elim hFalse

theorem allocProg_correct_checked_emptyFuncs
    {pr : Flat.Prog} {r : Flat.Result}
    (hFuncs : pr.funcs = [])
    (hNoEraseBody : noEraseExp pr.body = true)
    (hInjBody :
      AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty)) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  apply allocProg_correct_noErase_withCalls_checked_twoSlotFuncs
    (pr := pr) (r := r) hNoEraseBody
  · simp [hFuncs, funcsNoEraseB]
  · exact hInjBody
  · simp [hFuncs, funcsTwoSlotsB]

theorem allocProg_correct_checked_emptyFuncs_smallSlots
    {pr : Flat.Prog} {r : Flat.Result}
    (hFuncs : pr.funcs = [])
    (hSmall : pr.nslots ≤ 1)
    (hNoEraseBody : noEraseExp pr.body = true) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  apply allocProg_correct_checked_twoSlotFuncs_smallSlots
    (pr := pr) (r := r) hSmall hNoEraseBody
  · simp [hFuncs, funcsNoEraseB]
  · simp [hFuncs, funcsTwoSlotsB]

theorem allocProg_correct_noErase_zeroSlots
    {pr : Flat.Prog} {r : Flat.Result}
    (hFuncs : pr.funcs.map allocFunc = pr.funcs)
    (hSlots : pr.nslots = 0)
    (hNoErase : noEraseExp pr.body = true) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  apply allocProg_correct_noErase_of_funcsStable
    (pr := pr) (r := r) hFuncs hNoErase
  simpa [hSlots, chooseRegs] using allocInjective_allocEmpty

theorem allocProg_correct_empty_noErase_zeroSlots
    {pr : Flat.Prog} {r : Flat.Result}
    (hFuncs : pr.funcs = [])
    (hSlots : pr.nslots = 0)
    (hNoErase : noEraseExp pr.body = true) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  apply allocProg_correct_noErase_zeroSlots
    (pr := pr) (r := r)
  · simp [hFuncs]
  · exact hSlots
  · exact hNoErase

theorem allocProg_correct_noErase_oneSlot
    {pr : Flat.Prog} {r : Flat.Result}
    (hFuncs : pr.funcs.map allocFunc = pr.funcs)
    (hSlots : pr.nslots = 1)
    (hNoErase : noEraseExp pr.body = true) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  apply allocProg_correct_noErase_of_funcsStable
    (pr := pr) (r := r) hFuncs hNoErase
  simpa [hSlots] using
    (allocInjective_chooseRegs_one (interf := (allocExp pr.body).interf))

theorem allocProg_correct_noErase_smallSlots
    {pr : Flat.Prog} {r : Flat.Result}
    (hFuncs : pr.funcs.map allocFunc = pr.funcs)
    (hSmall : pr.nslots ≤ 1)
    (hNoErase : noEraseExp pr.body = true) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  cases hSlots : pr.nslots with
  | zero =>
      exact allocProg_correct_noErase_zeroSlots
        (pr := pr) (r := r) hFuncs hSlots hNoErase
  | succ n =>
      cases n with
      | zero =>
          exact allocProg_correct_noErase_oneSlot
            (pr := pr) (r := r) hFuncs hSlots hNoErase
      | succ n =>
          have hFalse : False := by
            simp [hSlots] at hSmall
          exact False.elim hFalse

theorem allocProg_correct_noErase_noCall_smallSlots
    {pr : Flat.Prog} {r : Flat.Result}
    (hSmall : pr.nslots ≤ 1)
    (hNoErase : noEraseExp pr.body = true)
    (hNoCall : noCallExp pr.body = true) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  cases hSlots : pr.nslots with
  | zero =>
      have hInj : AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty) := by
        simpa [hSlots, chooseRegs] using allocInjective_allocEmpty
      exact allocProg_correct_noErase_noCall
        (pr := pr) (r := r) hNoErase hNoCall hInj
  | succ n =>
      cases n with
      | zero =>
          have hInj : AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty) := by
            simpa [hSlots] using
              (allocInjective_chooseRegs_one (interf := (allocExp pr.body).interf))
          exact allocProg_correct_noErase_noCall
            (pr := pr) (r := r) hNoErase hNoCall hInj
      | succ n =>
          have hFalse : False := by
            simp [hSlots] at hSmall
          exact False.elim hFalse

theorem allocProg_correct_empty_noErase_oneSlot
    {pr : Flat.Prog} {r : Flat.Result}
    (hFuncs : pr.funcs = [])
    (hSlots : pr.nslots = 1)
    (hNoErase : noEraseExp pr.body = true) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  apply allocProg_correct_noErase_oneSlot
    (pr := pr) (r := r)
  · simp [hFuncs]
  · exact hSlots
  · exact hNoErase

def demoZeroSlotProg : Flat.Prog :=
  { funcs := []
    nslots := 0
    body := .EHalt (.FuncVar 0) }

theorem demoZeroSlotProg_eval :
    Flat.evalPr demoZeroSlotProg (.Ans (.VProc 0)) := by
  show Flat.Eval [] [] (Flat.filler 0) (.EHalt (.FuncVar 0)) (.Ans (.VProc 0))
  refine Flat.Eval.EvalHalt (funcs := []) (h := []) (sls := Flat.filler 0)
    (x := .FuncVar 0) (v := .VProc 0) ?_
  simp [Flat.get]

theorem demoZeroSlotProg_alloc_correct :
    Flat.evalPr (allocProg demoZeroSlotProg) (.Ans (.VProc 0)) := by
  apply allocProg_correct_empty_noErase_zeroSlots
    (pr := demoZeroSlotProg) (r := .Ans (.VProc 0))
  · rfl
  · rfl
  · rfl
  exact demoZeroSlotProg_eval

def demoOneSlotProg : Flat.Prog :=
  { funcs := []
    nslots := 1
    body := .EHalt (.FuncVar 0) }

theorem demoOneSlotProg_eval :
    Flat.evalPr demoOneSlotProg (.Ans (.VProc 0)) := by
  show Flat.Eval [] [] (Flat.filler 1) (.EHalt (.FuncVar 0)) (.Ans (.VProc 0))
  refine Flat.Eval.EvalHalt (funcs := []) (h := []) (sls := Flat.filler 1)
    (x := .FuncVar 0) (v := .VProc 0) ?_
  simp [Flat.get]

theorem demoOneSlotProg_alloc_correct :
    Flat.evalPr (allocProg demoOneSlotProg) (.Ans (.VProc 0)) := by
  apply allocProg_correct_empty_noErase_oneSlot
    (pr := demoOneSlotProg) (r := .Ans (.VProc 0))
  · rfl
  · rfl
  · rfl
  exact demoOneSlotProg_eval

theorem allocProg_correct
    {pr : Flat.Prog} {r : Flat.Result}
    (hNoEraseBody : noEraseExp pr.body = true)
    (hNoEraseFuncs : FuncNoErase pr.funcs)
    (hInjBody :
      AllocInjective (chooseRegs pr.nslots (allocExp pr.body).interf allocEmpty))
    (hInjFuncs : FuncAllocInjective pr.funcs)
    (hCallRel : FuncCallRel pr.funcs) :
    Flat.evalPr pr r →
      Flat.evalPr (allocProg pr) r := by
  exact allocProg_correct_noErase_withCalls
    (pr := pr) (r := r) hNoEraseBody hNoEraseFuncs hInjBody hInjFuncs hCallRel

end LeanCompiler.Untyped.RegAlloc
