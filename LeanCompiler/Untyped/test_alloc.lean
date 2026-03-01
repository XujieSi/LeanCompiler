import LeanCompiler.Untyped.RegAlloc

namespace LeanCompiler.Untyped.RegAlloc

open LeanCompiler.Untyped.Flat

def AllocLiveRel (live : NSet) (ra : SlotAlloc) (src dst : List (Option Flat.Val)) : Prop :=
  ∀ sl, sl ∈ live → ∀ v, Flat.get src (.Slot sl) = some v → Flat.get dst (.Slot (allocSlot ra sl)) = some v

theorem get_allocVar_of_allocLiveRel
    {live : NSet} {ra : SlotAlloc} {src dst : List (Option Flat.Val)}
    (hRel : AllocLiveRel live ra src dst)
    {x : Flat.Var} (hxLive : ∀ sl, x = .Slot sl → sl ∈ live) :
    ∀ v, Flat.get src x = some v → Flat.get dst (allocVar ra x) = some v := by
  intro v hx
  cases x with
  | Slot sl =>
      simp [allocVar]
      apply hRel sl (hxLive sl rfl) v hx
  | FuncVar n =>
      exact hx

theorem evalP_allocPrimop_of_allocLiveRel
    {live : NSet} {src dst : List (Option Flat.Val)} {h h' : List Flat.Val}
    {p : Flat.Primop} {v : Flat.Val} {ra : SlotAlloc} :
    AllocLiveRel live ra src dst →
    (∀ sl, sl ∈ liveP p → sl ∈ live) →
      Flat.EvalP src h p h' v →
        Flat.EvalP dst h (allocPrimop ra p) h' v := by
  intro hRel hLive hEval
  have hget : ∀ x, (∀ sl, x = .Slot sl → sl ∈ liveP p) → ∀ v, Flat.get src x = some v → Flat.get dst (allocVar ra x) = some v := by
    intro x hxLive v hx
    exact get_allocVar_of_allocLiveRel hRel (by intro sl hEq; exact hLive sl (hxLive sl hEq)) v hx
  induction hEval with
  | EvalUnit =>
      simpa [allocPrimop] using (Flat.EvalP.EvalUnit (slots := dst) (h := h))
  | EvalPair x1 x2 v1 v2 hx1 hx2 =>
      refine Flat.EvalP.EvalPair (slots := dst) (h := h)
        (x1 := allocVar ra x1) (x2 := allocVar ra x2) (v1 := v1) (v2 := v2) ?_ ?_
      · exact hget x1 (by intro sl hEq; subst hEq; apply mem_setUnion_left; simp) v1 hx1
      · exact hget x2 (by intro sl hEq; subst hEq; apply mem_setUnion_right; simp) v2 hx2
  | EvalFst x v1 v2 hx =>
      refine Flat.EvalP.EvalFst (slots := dst) (h := h) (x := allocVar ra x) (v1 := v1) (v2 := v2) ?_
      exact hget x (by intro sl hEq; subst hEq; simp) (.VPair v1 v2) hx
  | EvalSnd x v1 v2 hx =>
      refine Flat.EvalP.EvalSnd (slots := dst) (h := h) (x := allocVar ra x) (v1 := v1) (v2 := v2) ?_
      exact hget x (by intro sl hEq; subst hEq; simp) (.VPair v1 v2) hx
  | EvalInl x v hx =>
      refine Flat.EvalP.EvalInl (slots := dst) (h := h) (x := allocVar ra x) (v := v) ?_
      exact hget x (by intro sl hEq; subst hEq; simp) v hx
  | EvalInr x v hx =>
      refine Flat.EvalP.EvalInr (slots := dst) (h := h) (x := allocVar ra x) (v := v) ?_
      exact hget x (by intro sl hEq; subst hEq; simp) v hx
  | EvalNew x v hx =>
      refine Flat.EvalP.EvalNew (slots := dst) (h := h) (x := allocVar ra x) (v := v) ?_
      exact hget x (by intro sl hEq; subst hEq; simp) v hx
  | EvalRead x l v hx hRead =>
      refine Flat.EvalP.EvalRead (slots := dst) (h := h) (x := allocVar ra x) (l := l) (v := v) ?_ hRead
      exact hget x (by intro sl hEq; subst hEq; simp) (.VRef l) hx
  | EvalWrite x1 x2 l v hx1 hx2 =>
      refine Flat.EvalP.EvalWrite (slots := dst) (h := h) (x1 := allocVar ra x1) (x2 := allocVar ra x2) (l := l) (v := v) ?_ ?_
      · exact hget x1 (by intro sl hEq; subst hEq; apply mem_setUnion_left; simp) (.VRef l) hx1
      · exact hget x2 (by intro sl hEq; subst hEq; apply mem_setUnion_right; simp) v hx2
  | EvalConst b =>
      simpa [allocPrimop] using (Flat.EvalP.EvalConst (slots := dst) (h := h) (b := b))
  | EvalEqT x1 x2 b hx1 hx2 =>
      refine Flat.EvalP.EvalEqT (slots := dst) (h := h) (x1 := allocVar ra x1) (x2 := allocVar ra x2) (b := b) ?_ ?_
      · exact hget x1 (by intro sl hEq; subst hEq; apply mem_setUnion_left; simp) (.VBase b) hx1
      · exact hget x2 (by intro sl hEq; subst hEq; apply mem_setUnion_right; simp) (.VBase b) hx2
  | EvalEqF x1 x2 b1 b2 hx1 hx2 hneq =>
      refine Flat.EvalP.EvalEqF (slots := dst) (h := h) (x1 := allocVar ra x1) (x2 := allocVar ra x2) (b1 := b1) (b2 := b2) ?_ ?_ hneq
      · exact hget x1 (by intro sl hEq; subst hEq; apply mem_setUnion_left; simp) (.VBase b1) hx1
      · exact hget x2 (by intro sl hEq; subst hEq; apply mem_setUnion_right; simp) (.VBase b2) hx2

def AllocInterfDisj (interf : ESet) (ra : SlotAlloc) (srclen : Nat) : Prop :=
  ∀ sl sl', edgeCanon sl sl' ∈ interf → sl < srclen → sl' < srclen → allocSlot ra sl ≠ allocSlot ra sl'

theorem lookup?_map {α β : Type} (f : α → β) (xs : List α) (n : Nat) :
    Flat.lookup? (xs.map f) n = (Flat.lookup? xs n).map f := by
  induction xs generalizing n with
  | nil =>
      cases n <;> simp [Flat.lookup?]
  | cons x xs ih =>
      cases n with
      | zero =>
          simp [Flat.lookup?]
      | succ n =>
          simp [Flat.lookup?]

theorem edgeAdd_no_self_loop {es sl1 sl2 sl} (h : (sl, sl) ∉ es) :
    (sl, sl) ∉ edgeAdd sl1 sl2 es := by
  intro hMem
  unfold edgeAdd at hMem
  split at hMem
  · exact h hMem
  · next hNeq =>
      dsimp only at hMem
      split at hMem
      · exact h hMem
      · simp only [List.mem_cons] at hMem
        cases hMem with
        | inl hEq =>
            revert hNeq hEq
            unfold edgeCanon
            split <;> intro hNeq hEq <;> injection hEq with h1 h2 <;> subst h1 <;> subst h2 <;> simp at hNeq
        | inr hTail =>
            exact h hTail

theorem foldl_edgeAdd_no_self_loop {xs : List Nat} {es : ESet} {sl0 sl} :
    (sl, sl) ∉ es →
    (sl, sl) ∉ xs.foldl (fun acc sl' => edgeAdd sl0 sl' acc) es := by
  intro hMem
  induction xs generalizing es with
  | nil => exact hMem
  | cons x xs ih =>
      exact ih (edgeAdd_no_self_loop hMem)

theorem all_no_self_loop (sl0 : Nat) (s : NSet) (sl : Nat) :
  (sl, sl) ∉ all sl0 s := by
  simp only [all]
  apply foldl_edgeAdd_no_self_loop
  simp

theorem foldl_edgeUnion_no_self_loop {es1 es2 : ESet} {sl : Nat} :
    (sl, sl) ∉ es1 →
    (sl, sl) ∉ es2 →
    (sl, sl) ∉ es1.foldl (fun acc e => if edgeMem e acc then acc else e :: acc) es2 := by
  intro h1 h2
  induction es1 generalizing es2 with
  | nil => exact h2
  | cons e es ih =>
      simp only [List.mem_cons, not_or] at h1
      rcases h1 with ⟨hNeq, hMemEs⟩
      apply ih hMemEs
      dsimp only
      split
      · exact h2
      · simp only [List.mem_cons, not_or]
        constructor
        · exact hNeq
        · exact h2

theorem edgeUnion_no_self_loop {es1 es2 : ESet} {sl : Nat} (h1 : (sl, sl) ∉ es1) (h2 : (sl, sl) ∉ es2) :
    (sl, sl) ∉ edgeUnion es1 es2 := by
  simp only [edgeUnion]
  exact foldl_edgeUnion_no_self_loop h1 h2

theorem allocExp_no_self_interf (e : Flat.Exp) (sl : Nat) :
  edgeCanon sl sl ∉ (allocExp e).interf := by
  have hCanon : edgeCanon sl sl = (sl, sl) := by simp [edgeCanon]
  rw [hCanon]
  induction e with
  | EHalt x => simp [allocExp]
  | EUncaught x => simp [allocExp]
  | Call f x => simp [allocExp]
  | Assign sl0 p e' ih =>
      simp only [allocExp]
      apply edgeUnion_no_self_loop
      · exact all_no_self_loop sl0 (setRemove sl0 (allocExp e').live) sl
      · exact ih
  | ECase x sl1 e1 sl2 e2 ih1 ih2 =>
      simp only [allocExp]
      apply edgeUnion_no_self_loop
      · exact all_no_self_loop sl1 _ sl
      · apply edgeUnion_no_self_loop
        · exact all_no_self_loop sl2 _ sl
        · apply edgeUnion_no_self_loop
          · exact ih1
          · exact ih2

theorem edgeUnion_subset_right (es1 es2 : ESet) (e : Nat × Nat) :
  e ∈ es2 → e ∈ edgeUnion es1 es2 := by
  intro h
  unfold edgeUnion
  have h_fold : ∀ (l : List (Nat × Nat)) acc, e ∈ acc → e ∈ l.foldl (fun acc e => if edgeMem e acc then acc else e :: acc) acc := by
    intro l
    induction l with
    | nil => exact fun acc h => h
    | cons x xs ih =>
        intro acc hAcc
        apply ih
        change e ∈ if edgeMem x acc then acc else x :: acc
        by_cases hMem : edgeMem x acc = true
        · rw [hMem]; simp; exact hAcc
        · have hMemF : edgeMem x acc = false := by
            cases hX : edgeMem x acc
            · rfl
            · contradiction
          rw [hMemF]; simp; right; exact hAcc
  exact h_fold es1 es2 h

def AllCanonical (es : ESet) : Prop :=
  ∀ e, e ∈ es → e = edgeCanon e.1 e.2

theorem bool_eq_false {b : Bool} (h : ¬ b = true) : b = false := by
  cases b
  · rfl
  · contradiction

theorem AllCanonical_nil : AllCanonical [] := by
  intro e h; contradiction

theorem edgeCanon_idemp {x y : Nat} : edgeCanon (edgeCanon x y).1 (edgeCanon x y).2 = edgeCanon x y := by
  unfold edgeCanon
  split
  · rfl
  · split
    · rfl
    · omega

theorem mem_of_edgeMem {es : ESet} {e : Nat × Nat} :
  edgeMem e es = true → e ∈ es := by
  intro hMem
  unfold edgeMem at hMem
  rw [List.any_eq_true] at hMem
  rcases hMem with ⟨e', he'In, he'Eq⟩
  have hEq : e' = e := eq_of_beq he'Eq
  subst hEq
  exact he'In

theorem edgeMem_of_mem {es : ESet} {e : Nat × Nat} :
  e ∈ es → edgeMem e es = true := by
  intro hIn
  unfold edgeMem
  rw [List.any_eq_true]
  exact ⟨e, hIn, beq_self_eq_true e⟩

theorem AllCanonical_edgeAdd {es : ESet} {x y : Nat} :
  AllCanonical es → AllCanonical (edgeAdd x y es) := by
  intro hCan e' hIn
  unfold edgeAdd at hIn
  by_cases hEq : (x == y) = true
  · rw [hEq] at hIn; simp at hIn; exact hCan e' hIn
  · have hEqF : (x == y) = false := bool_eq_false hEq
    rw [hEqF] at hIn
    change e' ∈ if edgeMem (edgeCanon x y) es then es else edgeCanon x y :: es at hIn
    by_cases hMem : edgeMem (edgeCanon x y) es = true
    · rw [hMem] at hIn; simp at hIn; exact hCan e' hIn
    · have hMemF : edgeMem (edgeCanon x y) es = false := bool_eq_false hMem
      rw [hMemF] at hIn; simp at hIn
      cases hIn with
      | inl heq => subst heq; exact edgeCanon_idemp.symm
      | inr hin => exact hCan e' hin

theorem AllCanonical_all {x : Nat} {xs : NSet} : AllCanonical (all x xs) := by
  unfold all
  have h_fold : ∀ (l : List Nat) acc, AllCanonical acc → AllCanonical (l.foldl (fun acc sl' => edgeAdd x sl' acc) acc) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons y ys ih =>
        intro acc h
        apply ih
        exact AllCanonical_edgeAdd h
  exact h_fold xs [] AllCanonical_nil

theorem AllCanonical_edgeUnion {es1 es2 : ESet} :
  AllCanonical es1 → AllCanonical es2 → AllCanonical (edgeUnion es1 es2) := by
  intro hCan1 hCan2
  unfold edgeUnion
  have h_fold : ∀ (l : List (Nat × Nat)) acc, AllCanonical l → AllCanonical acc → AllCanonical (l.foldl (fun a x => if edgeMem x a then a else x :: a) acc) := by
    intro l
    induction l with
    | nil => intro acc hCanL hCanAcc; exact hCanAcc
    | cons x xs ih =>
        intro acc hCanL hCanAcc
        apply ih
        · intro e h; apply hCanL; simp; right; exact h
        · intro e h
          change e ∈ if edgeMem x acc then acc else x :: acc at h
          by_cases hMem : edgeMem x acc = true
          · rw [hMem] at h; simp at h; exact hCanAcc e h
          · have hMemF : edgeMem x acc = false := bool_eq_false hMem
            rw [hMemF] at h; simp at h
            cases h with
            | inl hEq => subst hEq; apply hCanL; simp
            | inr hIn => exact hCanAcc e hIn
  exact h_fold es1 es2 hCan1 hCan2

theorem AllocExp_interf_canonical (e : Flat.Exp) :
  AllCanonical (allocExp e).interf := by
  induction e with
  | EHalt x => simp [allocExp]; exact AllCanonical_nil
  | Call f x => simp [allocExp]; exact AllCanonical_nil
  | Assign sl p e ih =>
      simp only [allocExp]
      apply AllCanonical_edgeUnion
      · exact AllCanonical_all
      · exact ih
  | ECase x sl1 e1 sl2 e2 ih1 ih2 =>
      simp only [allocExp]
      apply AllCanonical_edgeUnion
      · exact AllCanonical_all
      · apply AllCanonical_edgeUnion
        · exact AllCanonical_all
        · apply AllCanonical_edgeUnion
          · exact ih1
          · exact ih2
  | EUncaught x => simp [allocExp]; exact AllCanonical_nil

theorem mem_edgeAdd_of_neq {x y : Nat} {es : ESet} :
  x ≠ y → edgeCanon x y ∈ edgeAdd x y es := by
  intro hNeq
  unfold edgeAdd
  have hF : (x == y) = false := beq_false_of_ne hNeq
  rw [hF]
  change edgeCanon x y ∈ if edgeMem (edgeCanon x y) es then es else edgeCanon x y :: es
  by_cases hMem : edgeMem (edgeCanon x y) es = true
  · rw [hMem]; simp; exact mem_of_edgeMem hMem
  · have hMemF : edgeMem (edgeCanon x y) es = false := bool_eq_false hMem
    rw [hMemF]; simp

theorem all_mem_left {x : Nat} {xs : NSet} {y : Nat} :
  y ∈ xs → x ≠ y → edgeCanon x y ∈ all x xs := by
  intro hIn hNeq
  unfold all
  have h_fold : ∀ (l : List Nat) acc, (edgeCanon x y ∈ acc ∨ (y ∈ l ∧ x ≠ y)) → edgeCanon x y ∈ l.foldl (fun acc sl' => edgeAdd x sl' acc) acc := by
    intro l
    induction l with
    | nil =>
        intro acc h
        cases h with
        | inl hInAcc => exact hInAcc
        | inr hInL => cases hInL with | intro h1 h2 => contradiction
    | cons z zs ih =>
        intro acc h
        apply ih
        cases h with
        | inl hInAcc =>
            left
            change edgeCanon x y ∈ edgeAdd x z acc
            unfold edgeAdd
            by_cases hEq : (x == z) = true
            · rw [hEq]; simp; exact hInAcc
            · have hEqF : (x == z) = false := bool_eq_false hEq
              rw [hEqF]
              change edgeCanon x y ∈ if edgeMem (edgeCanon x z) acc then acc else edgeCanon x z :: acc
              by_cases hMem : edgeMem (edgeCanon x z) acc = true
              · rw [hMem]; simp; exact hInAcc
              · have hMemF : edgeMem (edgeCanon x z) acc = false := bool_eq_false hMem
                rw [hMemF]; simp
                right; exact hInAcc
        | inr hInL =>
            cases hInL with | intro hInL yNeq =>
            cases hInL with
            | head =>
                left
                exact mem_edgeAdd_of_neq yNeq
            | tail _ hMemL =>
                right
                exact ⟨hMemL, yNeq⟩
  exact h_fold xs [] (Or.inr ⟨hIn, hNeq⟩)

theorem edgeUnion_subset_left (es1 es2 : ESet) (e : Nat × Nat) :
  AllCanonical es1 → AllCanonical es2 → e = edgeCanon e.1 e.2 → e ∈ es1 → e ∈ edgeUnion es1 es2 := by
  intro hCan1 hCan2 hEq hMem
  unfold edgeUnion
  have h_fold : ∀ (l : List (Nat × Nat)) acc, AllCanonical l → AllCanonical acc → e ∈ l → e ∈ l.foldl (fun a x => if edgeMem x a then a else x :: a) acc := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
        intro acc hCanL hCanAcc hIn
        cases hIn with
        | head =>
            apply edgeUnion_subset_right xs
            change e ∈ if edgeMem e acc then acc else e :: acc
            by_cases hMem : edgeMem e acc = true
            · rw [hMem]; simp; exact mem_of_edgeMem hMem
            · have hMemF : edgeMem e acc = false := bool_eq_false hMem
              rw [hMemF]; simp
        | tail _ hInXs =>
            apply ih
            · intro e' h'; apply hCanL; simp; right; exact h'
            · change AllCanonical (if edgeMem x acc then acc else x :: acc)
              by_cases hMem : edgeMem x acc = true
              · rw [hMem]; simp; exact hCanAcc
              · have hMemF : edgeMem x acc = false := bool_eq_false hMem
                rw [hMemF]; simp
                intro e' h'
                cases (List.mem_cons.1 h') with
                | inl hEqE => subst hEqE; apply hCanL; simp
                | inr hInAcc => exact hCanAcc e' hInAcc
            · exact hInXs
  exact h_fold es1 es2 hCan1 hCan2 hMem

theorem AllocInterfDisj_subset {interf1 interf2 : ESet} {ra : SlotAlloc} {srclen : Nat} :
  (∀ e, e ∈ interf1 → e ∈ interf2) →
  AllocInterfDisj interf2 ra srclen →
  AllocInterfDisj interf1 ra srclen := by
  intro hSub hDisj sl sl' hEdge hlt1 hlt2
  exact hDisj sl sl' (hSub _ hEdge) hlt1 hlt2

theorem mem_setRemove {xs : NSet} {x y : Nat} :
  x ∈ setRemove y xs ↔ x ∈ xs ∧ x ≠ y := by
  unfold setRemove
  simp [List.mem_filter]

theorem funcRA_some_zero (fc : Flat.Func) :
  funcRA fc 0 = some 0 := by
  have h0 : funcRA0 0 = some 0 := by rfl
  exact chooseRegs_preserves_some h0 (nslots := fc.nslots) (interf := (allocExp fc.body).interf)

theorem funcRA_allocSlot_zero (fc : Flat.Func) :
  allocSlot (funcRA fc) 0 = 0 := by
  unfold allocSlot
  rw [funcRA_some_zero fc]

theorem funcRA_some_one (fc : Flat.Func) :
  funcRA fc 1 = some 1 := by
  have h1 : funcRA0 1 = some 1 := by rfl
  exact chooseRegs_preserves_some h1 (nslots := fc.nslots) (interf := (allocExp fc.body).interf)

theorem funcRA_allocSlot_one (fc : Flat.Func) :
  allocSlot (funcRA fc) 1 = 1 := by
  unfold allocSlot
  rw [funcRA_some_one fc]

theorem funcRA_complete (fc : Flat.Func) (sl : Nat) :
  sl < max 2 fc.nslots → ∃ r, funcRA fc sl = some r := by
  intro hlt
  if h : sl < fc.nslots then
    -- chooseRegs_complete_of_lt
    exact chooseRegs_complete_of_lt h (interf := (allocExp fc.body).interf) (ra0 := funcRA0)
  else
    have h_0_or_1 : sl = 0 ∨ sl = 1 := by omega
    cases h_0_or_1 with
    | inl h0 =>
        subst h0
        exact ⟨0, funcRA_some_zero fc⟩
    | inr h1 =>
        subst h1
        exact ⟨1, funcRA_some_one fc⟩

theorem length_call_env (nslots : Nat) :
  ([some xv, some (Flat.Val.VProc fn)] ++ Flat.filler nslots.pred.pred).length = max 2 nslots := by
  simp
  omega

theorem funcRA_bound (fc : Flat.Func) (xv : Flat.Val) (fn : Nat) (n : Nat) :
  n < ([some xv, some (Flat.Val.VProc fn)] ++ Flat.filler fc.nslots.pred.pred).length →
    allocSlot (funcRA fc) n < ([some xv, some (Flat.Val.VProc fn)] ++ Flat.filler (allocFunc fc).nslots.pred.pred).length := by
  intro hlt
  rw [length_call_env] at hlt ⊢
  -- (allocFunc fc).nslots = raMax fc.nslots (funcRA fc)
  have hMax : (allocFunc fc).nslots = raMax fc.nslots (funcRA fc) := rfl
  rw [hMax]
  -- case analysis on n < fc.nslots
  if hn : n < fc.nslots then
    have h1 := allocSlot_lt_raMax hn (ra := funcRA fc)
    omega
  else
    -- if not n < fc.nslots, but n < max 2 fc.nslots, then n must be 0 or 1.
    -- and raMax fc.nslots ra >= 2? wait, if fc.nslots <= 1, raMax could be < 2? No, raMax is >= allocSlot 0 + 1 = 1.
    -- actually we know allocSlot 0 = 0 and allocSlot 1 = 1. So if n = 0, allocSlot = 0 < max 2 ...
    -- wait, if n=0, allocSlot (funcRA fc) 0 = 0 < max 2 (raMax ...) which is true since max 2 ... >= 2.
    have h_0_or_1 : n = 0 ∨ n = 1 := by omega
    cases h_0_or_1 with
    | inl h0 =>
        subst h0
        rw [funcRA_allocSlot_zero fc]
        omega
    | inr h1 =>
        subst h1
        rw [funcRA_allocSlot_one fc]
        omega

theorem EvalCall_LiveRel (fc : Flat.Func) (xv : Flat.Val) (fn : Nat) :
  AllocLiveRel (allocExp fc.body).live (funcRA fc)
    ([some xv, some (Flat.Val.VProc fn)] ++ Flat.filler fc.nslots.pred.pred)
    ([some xv, some (Flat.Val.VProc fn)] ++ Flat.filler (allocFunc fc).nslots.pred.pred) := by
  intro sl hLive v hGet
  cases sl with
  | zero =>
      simp [Flat.get, Flat.lookup?] at hGet
      rw [funcRA_allocSlot_zero fc]
      simp [Flat.get, Flat.lookup?, hGet]
  | succ sl =>
      cases sl with
      | zero =>
          simp [Flat.get, Flat.lookup?] at hGet
          rw [funcRA_allocSlot_one fc]
          simp [Flat.get, Flat.lookup?, hGet]
      | succ sl =>
          simp [Flat.get, Flat.lookup?] at hGet
          have hNone : (match (Flat.filler (fc.nslots - 1 - 1))[sl]? with
                        | some o => o
                        | none => none) = none := by
            clear hLive xv fn v hGet
            generalize fc.nslots - 1 - 1 = n
            induction n generalizing sl with
            | zero => rfl
            | succ n ih =>
                cases sl with
                | zero => rfl
                | succ sl => exact ih sl
          have hContra : none = some v := Eq.trans hNone.symm hGet
          cases hContra

theorem funcRA0_sound {sl sl' : Nat} (hNeq : sl ≠ sl') (r1 r2 : Nat) :
  funcRA0 sl = some r1 → funcRA0 sl' = some r2 → r1 ≠ r2 := by
  unfold funcRA0 allocSet allocEmpty
  intro h1 h2
  split at h1
  · next h_sl_1 =>
      split at h2
      · next h_sl'_1 =>
          subst h_sl_1 h_sl'_1
          contradiction
      · next h_sl'_not_1 =>
          split at h2
          · next h_sl'_0 =>
              injection h1 with h1_eq
              injection h2 with h2_eq
              subst h1_eq h2_eq
              simp
          · contradiction
  · next h_sl_not_1 =>
      split at h1
      · next h_sl_0 =>
          split at h2
          · next h_sl'_1 =>
              injection h1 with h1_eq
              injection h2 with h2_eq
              subst h1_eq h2_eq
              simp
          · next h_sl'_not_1 =>
              split at h2
              · next h_sl'_0 =>
                  subst h_sl_0 h_sl'_0
                  contradiction
              · contradiction
      · contradiction

theorem Flat_get_updateAt_of_neq {slots : List (Option Flat.Val)} {sl sl' : Nat} {v : Option Flat.Val} (h : sl' ≠ sl) :
  Flat.get (updateAt slots sl v) (.Slot sl') = Flat.get slots (.Slot sl') := by
  simp [Flat.get, Flat.lookup?]
  revert sl sl'
  induction slots with
  | nil =>
      intro sl sl' hNeq
      simp [updateAt]
  | cons x xs ih =>
      intro sl sl' hNeq
      cases sl with
      | zero =>
          cases sl' with
          | zero => contradiction
          | succ sl' => simp [updateAt]
      | succ sl =>
          cases sl' with
          | zero => simp [updateAt]
          | succ sl' =>
              simp [updateAt]
              apply ih
              intro hEq
              apply hNeq
              rw [hEq]

theorem AllocLiveRel_updateAt_of_not_mem {live : NSet} {ra : SlotAlloc} {src dst : List (Option Flat.Val)} {sl : Nat} {v : Flat.Val} :
  sl ∉ live →
  AllocLiveRel live ra src dst →
  AllocLiveRel live ra (updateAt src sl (some v)) dst := by
  intro hNotMem hRel sl' hLive' v' hGet'
  have hNeq : sl' ≠ sl := by intro hEq; subst hEq; contradiction
  have hGetSrc : Flat.get src (.Slot sl') = some v' := by
    revert hGet'
    rw [Flat_get_updateAt_of_neq hNeq]
    exact id
  exact hRel sl' hLive' v' hGetSrc

theorem lt_length_of_get_some {sl : Nat} {xs : List (Option Flat.Val)} {v : Flat.Val} :
  Flat.get xs (.Slot sl) = some v → sl < xs.length := by
  simp [Flat.get, Flat.lookup?]
  revert sl
  induction xs with
  | nil => intro sl h; cases sl <;> simp at h
  | cons x xs ih =>
      intro sl h
      cases sl with
      | zero => exact Nat.zero_lt_succ _
      | succ sl =>
          apply Nat.succ_lt_succ
          exact ih h

theorem Flat_get_updateAt_eq {slots : List (Option Flat.Val)} {sl : Nat} {v : Option Flat.Val} :
  sl < slots.length →
  Flat.get (updateAt slots sl v) (.Slot sl) = v := by
  simp [Flat.get, Flat.lookup?]
  revert sl
  induction slots with
  | nil => intro sl hlt; contradiction
  | cons x xs ih =>
      intro sl hlt
      cases sl with
      | zero => rfl
      | succ sl =>
          simp [updateAt]
          apply ih
          exact Nat.lt_of_succ_lt_succ hlt

theorem AllocLiveRel_updateAt
    {interf : ESet} {live : NSet} {ra : SlotAlloc} {src dst : List (Option Flat.Val)} {sl : Nat} {v : Flat.Val} :
    AllocLiveRel live ra src dst →
    AllocInterfDisj interf ra src.length →
    sl < src.length →
    allocSlot ra sl < dst.length →
    (∀ sl', sl' ∈ live → sl' ≠ sl → edgeCanon sl sl' ∈ interf) →
    AllocLiveRel live ra (updateAt src sl (some v)) (updateAt dst (allocSlot ra sl) (some v)) := by
  intro hRel hDisj hlt hltDst hInterf sl' hLive' v' hGet'
  if hEq : sl' = sl then
    subst hEq
    revert hGet'
    rw [Flat_get_updateAt_eq hlt]
    intro hEq_v
    rw [Flat_get_updateAt_eq hltDst]
    exact hEq_v
  else
    have hNeq : sl' ≠ sl := hEq
    have hGetSrc : Flat.get src (.Slot sl') = some v' := by
      revert hGet'
      rw [Flat_get_updateAt_of_neq hNeq]
      exact id
    have hGetDst := hRel sl' hLive' v' hGetSrc
    have hEdge := hInterf sl' hLive' hNeq
    have hLiveLt := lt_length_of_get_some hGetSrc
    have hAllocNeq : allocSlot ra sl ≠ allocSlot ra sl' := hDisj sl sl' hEdge hlt hLiveLt
    have hAllocNeq' : allocSlot ra sl' ≠ allocSlot ra sl := hAllocNeq.symm
    rw [Flat_get_updateAt_of_neq hAllocNeq']
    exact hGetDst

theorem pure_eval_h_eq {slots h1 p h2 v} :
  pure p = true → Flat.EvalP slots h1 p h2 v → h1 = h2 := by
  intro hPure hEval
  cases hEval <;> simp [pure] at hPure <;> rfl

theorem erase_of_pure_false {sl p e} (hp : pure p = false) :
  (pure p && !(setMem sl (allocExp e).live)) = false := by
  rw [hp]
  rfl

theorem erase_of_mem_true {sl p e} (hsl : setMem sl (allocExp e).live = true) :
  (pure p && !(setMem sl (allocExp e).live)) = false := by
  rw [hsl]
  cases hp : pure p <;> rfl

theorem erase_of_pure_true_mem_false {sl p e} (hp : pure p = true) (hsl : setMem sl (allocExp e).live = false) :
  (pure p && !(setMem sl (allocExp e).live)) = true := by
  rw [hp, hsl]
  rfl

theorem allocExp_assign_live_erase {sl p e} (hErase : (pure p && !(setMem sl (allocExp e).live)) = true) :
  (allocExp (Flat.Exp.Assign sl p e)).live = setRemove sl (allocExp e).live := by
  have hLive : (allocExp (Flat.Exp.Assign sl p e)).live =
    setUnion (if (pure p && !(setMem sl (allocExp e).live)) then [] else liveP p) (setRemove sl (allocExp e).live) := rfl
  rw [hLive, hErase]
  simp [setUnion]

theorem allocExp_assign_erase {sl p e} (hErase : (pure p && !(setMem sl (allocExp e).live)) = true) :
  (allocExp (Flat.Exp.Assign sl p e)).build = (allocExp e).build := by
  have hBuild : (allocExp (Flat.Exp.Assign sl p e)).build =
    if (pure p && !(setMem sl (allocExp e).live)) then (allocExp e).build
    else fun ra => Flat.Exp.Assign (allocSlot ra sl) (allocPrimop ra p) ((allocExp e).build ra) := rfl
  rw [hBuild, hErase]
  rfl

theorem allocExp_assign_keep {sl p e} (hErase : (pure p && !(setMem sl (allocExp e).live)) = false) :
  (allocExp (Flat.Exp.Assign sl p e)).build = fun ra => Flat.Exp.Assign (allocSlot ra sl) (allocPrimop ra p) ((allocExp e).build ra) := by
  have hBuild : (allocExp (Flat.Exp.Assign sl p e)).build =
    if (pure p && !(setMem sl (allocExp e).live)) then (allocExp e).build
    else fun ra => Flat.Exp.Assign (allocSlot ra sl) (allocPrimop ra p) ((allocExp e).build ra) := rfl
  rw [hBuild, hErase]
  rfl

theorem EvalCall_InterfDisj (fc : Flat.Func) (xv : Flat.Val) (fn : Nat) :
  AllocInterfDisj (allocExp fc.body).interf (funcRA fc)
    ([some xv, some (Flat.Val.VProc fn)] ++ Flat.filler fc.nslots.pred.pred).length := by
  intro sl sl' hEdge hlt hlt'
  have hlen : ([some xv, some (Flat.Val.VProc fn)] ++ Flat.filler fc.nslots.pred.pred).length = max 2 fc.nslots := by simp; omega
  rw [hlen] at hlt hlt'
  have h1 := funcRA_complete fc sl hlt
  have h2 := funcRA_complete fc sl' hlt'
  rcases h1 with ⟨r1, hr1⟩
  rcases h2 with ⟨r2, hr2⟩
  have hNeq_sl : sl ≠ sl' := by
    intro hEq
    subst hEq
    have hNoSelf := allocExp_no_self_interf fc.body sl
    contradiction
  have hr1_neq_r2 : r1 ≠ r2 := by
    apply chooseRegs_sound (nslots := fc.nslots) (interf := (allocExp fc.body).interf) (ra0 := funcRA0) (sl := sl) (sl' := sl')
    · exact hEdge
    · exact allocExp_no_self_interf fc.body
    · exact funcRA0_sound hNeq_sl
    · exact hr1
    · exact hr2
  unfold allocSlot
  rw [hr1, hr2]
  simp
  exact hr1_neq_r2


theorem allocExp_correct_of_allocLiveRel
    {funcs funcs' h src e r} {ra : SlotAlloc} :
    Flat.Eval funcs h src e r →
      ∀ {dst},
        funcs' = funcs.map allocFunc →
        AllocLiveRel (allocExp e).live ra src dst →
        AllocInterfDisj (allocExp e).interf ra src.length →
        (∀ n, n < src.length → allocSlot ra n < dst.length) →
          Flat.Eval funcs' h dst ((allocExp e).build ra) r := by
  intro hEval
  induction hEval generalizing funcs' ra with
  | EvalHalt h sls x v hGet =>
      intro dst hFuncs hRel hDisj hBound
      refine Flat.Eval.EvalHalt (funcs := funcs') (h := h) (sls := dst) (x := allocVar ra x) (v := v) ?_
      exact get_allocVar_of_allocLiveRel hRel (by intro sl hEq; subst hEq; simp [allocExp, liveV]) v hGet
  | EvalCall h sls f fn fc x xv r hGetF hGetX hLookup hBody ih =>
      intro dst hFuncs hRel hDisj hBound
      have hGetF' : Flat.get dst (allocVar ra f) = some (.VProc fn) := by
        exact get_allocVar_of_allocLiveRel hRel (by intro sl hEq; subst hEq; apply mem_setUnion_left; simp [liveV]) (.VProc fn) hGetF
      have hGetX' : Flat.get dst (allocVar ra x) = some xv := by
        exact get_allocVar_of_allocLiveRel hRel (by intro sl hEq; subst hEq; apply mem_setUnion_right; simp [liveV]) xv hGetX
      have hLookup' : Flat.lookup? funcs' fn = some (allocFunc fc) := by
        subst hFuncs
        rw [lookup?_map]
        rw [hLookup]
        rfl
      refine Flat.Eval.EvalCall (funcs := funcs') (h := h) (sls := dst) (f := allocVar ra f)
        (fn := fn) (fc := allocFunc fc) (x := allocVar ra x) (xv := xv) (r := r) hGetF' hGetX' hLookup' ?_
      exact ih hFuncs (EvalCall_LiveRel fc xv fn) (EvalCall_InterfDisj fc xv fn) (funcRA_bound fc xv fn)
  | EvalAssign src h1 p h2 v sl e r hPrim hlt hCont ih =>
      intro dst hFuncs hRel hDisj hBound
      cases hp : pure p with
      | false =>
          have hEraseFalse : (pure p && !(setMem sl (allocExp e).live)) = false := erase_of_pure_false hp
          have hBuild : (allocExp (Flat.Exp.Assign sl p e)).build ra = Flat.Exp.Assign (allocSlot ra sl) (allocPrimop ra p) ((allocExp e).build ra) := by
            have hb := allocExp_assign_keep hEraseFalse
            exact congrFun hb ra
          rw [hBuild]
          have hPrim' : Flat.EvalP dst h1 (allocPrimop ra p) h2 v := by
            apply evalP_allocPrimop_of_allocLiveRel hRel _ hPrim
            intro sl_p hpLive
            have hLiveAssign : (allocExp (Flat.Exp.Assign sl p e)).live =
              setUnion (liveP p) (setRemove sl (allocExp e).live) := by
              have hLiveEq : (allocExp (Flat.Exp.Assign sl p e)).live =
                setUnion (if (pure p && !(setMem sl (allocExp e).live)) then [] else liveP p) (setRemove sl (allocExp e).live) := rfl
              rw [hLiveEq, hEraseFalse]
              rfl
            rw [hLiveAssign]
            apply mem_setUnion_left
            exact hpLive
          have hlt' : allocSlot ra sl < dst.length := hBound sl hlt
          have hCont' : Flat.Eval funcs' h2 (updateAt dst (allocSlot ra sl) (some v)) ((allocExp e).build ra) r := by
            have hRel' : AllocLiveRel (allocExp e).live ra (updateAt src sl (some v)) (updateAt dst (allocSlot ra sl) (some v)) := by
              intro sl' hLive' v' hGet'
              if hEq : sl' = sl then
                subst hEq
                revert hGet'
                rw [Flat_get_updateAt_eq hlt]
                intro hEq_v
                rw [Flat_get_updateAt_eq hlt']
                exact hEq_v
              else
                have hNeq : sl' ≠ sl := hEq
                have hLiveAssign : sl' ∈ (allocExp (Flat.Exp.Assign sl p e)).live := by
                  have hLiveEq : (allocExp (Flat.Exp.Assign sl p e)).live = setUnion (if pure p && !setMem sl (allocExp e).live then [] else liveP p) (setRemove sl (allocExp e).live) := rfl
                  rw [hLiveEq, hEraseFalse]
                  apply mem_setUnion_right
                  rw [mem_setRemove]
                  exact ⟨hLive', hNeq⟩
                have hGetSrc : Flat.get src (.Slot sl') = some v' := by
                  revert hGet'
                  rw [Flat_get_updateAt_of_neq hNeq]
                  exact id
                have hGetDst := hRel sl' hLiveAssign v' hGetSrc
                have hUnion : (allocExp (Flat.Exp.Assign sl p e)).interf = edgeUnion (all sl (setRemove sl (allocExp e).live)) (allocExp e).interf := rfl
                have hEdge : edgeCanon sl sl' ∈ (allocExp (Flat.Exp.Assign sl p e)).interf := by
                  rw [hUnion]
                  apply edgeUnion_subset_left
                  · exact AllCanonical_all
                  · exact AllocExp_interf_canonical e
                  · exact edgeCanon_idemp.symm
                  · apply all_mem_left
                    · rw [mem_setRemove]
                      exact ⟨hLive', hNeq⟩
                    · exact hNeq.symm
                have hLiveLt := lt_length_of_get_some hGetSrc
                have hAllocNeq : allocSlot ra sl ≠ allocSlot ra sl' := hDisj sl sl' hEdge hlt hLiveLt
                rw [Flat_get_updateAt_of_neq hAllocNeq.symm]
                exact hGetDst
            have hDisj' : AllocInterfDisj (allocExp e).interf ra (updateAt src sl (some v)).length := by
              have hLenEq : (updateAt src sl (some v)).length = src.length := by simp
              rw [hLenEq]
              apply AllocInterfDisj_subset (interf2 := (allocExp (Flat.Exp.Assign sl p e)).interf)
              · intro edge hEdge
                have hUnion : (allocExp (Flat.Exp.Assign sl p e)).interf = edgeUnion (all sl (setRemove sl (allocExp e).live)) (allocExp e).interf := rfl
                rw [hUnion]
                exact edgeUnion_subset_right _ _ _ hEdge
              · exact hDisj
            have hBound' : ∀ n < (updateAt src sl (some v)).length, allocSlot ra n < (updateAt dst (allocSlot ra sl) (some v)).length := by
              intro n hn
              have hSrcLen : (updateAt src sl (some v)).length = src.length := by simp
              have hDstLen : (updateAt dst (allocSlot ra sl) (some v)).length = dst.length := by simp
              rw [hSrcLen] at hn
              rw [hDstLen]
              exact hBound n hn
            exact ih hFuncs hRel' hDisj' hBound'
          refine Flat.Eval.EvalAssign (sls := dst) (h1 := h1) (p := allocPrimop ra p) (h2 := h2) (v := v) (sl := allocSlot ra sl) (e := (allocExp e).build ra) (r := r) hPrim' hlt' hCont'
      | true =>
          cases hsl : setMem sl (allocExp e).live with
          | true =>
              have hEraseFalse : (pure p && !(setMem sl (allocExp e).live)) = false := erase_of_mem_true hsl
              have hBuild : (allocExp (Flat.Exp.Assign sl p e)).build ra = Flat.Exp.Assign (allocSlot ra sl) (allocPrimop ra p) ((allocExp e).build ra) := by
                have hb := allocExp_assign_keep hEraseFalse
                exact congrFun hb ra
              rw [hBuild]
              have hPrim' : Flat.EvalP dst h1 (allocPrimop ra p) h2 v := by
                apply evalP_allocPrimop_of_allocLiveRel hRel _ hPrim
                intro sl_p hpLive
                have hLiveAssign : (allocExp (Flat.Exp.Assign sl p e)).live =
                  setUnion (liveP p) (setRemove sl (allocExp e).live) := by
                  have hLiveEq : (allocExp (Flat.Exp.Assign sl p e)).live =
                    setUnion (if (pure p && !(setMem sl (allocExp e).live)) then [] else liveP p) (setRemove sl (allocExp e).live) := rfl
                  rw [hLiveEq, hEraseFalse]
                  rfl
                rw [hLiveAssign]
                apply mem_setUnion_left
                exact hpLive
              have hlt' : allocSlot ra sl < dst.length := hBound sl hlt
              have hCont' : Flat.Eval funcs' h2 (updateAt dst (allocSlot ra sl) (some v)) ((allocExp e).build ra) r := by
                have hRel' : AllocLiveRel (allocExp e).live ra (updateAt src sl (some v)) (updateAt dst (allocSlot ra sl) (some v)) := by
                  intro sl' hLive' v' hGet'
                  if hEq : sl' = sl then
                    subst hEq
                    revert hGet'
                    rw [Flat_get_updateAt_eq hlt]
                    intro hEq_v
                    rw [Flat_get_updateAt_eq hlt']
                    exact hEq_v
                  else
                    have hNeq : sl' ≠ sl := hEq
                    have hLiveAssign : sl' ∈ (allocExp (Flat.Exp.Assign sl p e)).live := by
                      have hLiveEq : (allocExp (Flat.Exp.Assign sl p e)).live = setUnion (if pure p && !setMem sl (allocExp e).live then [] else liveP p) (setRemove sl (allocExp e).live) := rfl
                      rw [hLiveEq, hEraseFalse]
                      apply mem_setUnion_right
                      rw [mem_setRemove]
                      exact ⟨hLive', hNeq⟩
                    have hGetSrc : Flat.get src (.Slot sl') = some v' := by
                      revert hGet'
                      rw [Flat_get_updateAt_of_neq hNeq]
                      exact id
                    have hGetDst := hRel sl' hLiveAssign v' hGetSrc
                    have hUnion : (allocExp (Flat.Exp.Assign sl p e)).interf = edgeUnion (all sl (setRemove sl (allocExp e).live)) (allocExp e).interf := rfl
                    have hEdge : edgeCanon sl sl' ∈ (allocExp (Flat.Exp.Assign sl p e)).interf := by
                      rw [hUnion]
                      apply edgeUnion_subset_left
                      · exact AllCanonical_all
                      · exact AllocExp_interf_canonical e
                      · exact edgeCanon_idemp.symm
                      · apply all_mem_left
                        · rw [mem_setRemove]
                          exact ⟨hLive', hNeq⟩
                        · exact hNeq.symm
                    have hLiveLt := lt_length_of_get_some hGetSrc
                    have hAllocNeq : allocSlot ra sl ≠ allocSlot ra sl' := hDisj sl sl' hEdge hlt hLiveLt
                    rw [Flat_get_updateAt_of_neq hAllocNeq.symm]
                    exact hGetDst
                have hDisj' : AllocInterfDisj (allocExp e).interf ra (updateAt src sl (some v)).length := by
                  have hLenEq : (updateAt src sl (some v)).length = src.length := by simp
                  rw [hLenEq]
                  apply AllocInterfDisj_subset (interf2 := (allocExp (Flat.Exp.Assign sl p e)).interf)
                  · intro edge hEdge
                    have hUnion : (allocExp (Flat.Exp.Assign sl p e)).interf = edgeUnion (all sl (setRemove sl (allocExp e).live)) (allocExp e).interf := rfl
                    rw [hUnion]
                    exact edgeUnion_subset_right _ _ _ hEdge
                  · exact hDisj
                have hBound' : ∀ n < (updateAt src sl (some v)).length, allocSlot ra n < (updateAt dst (allocSlot ra sl) (some v)).length := by
                  intro n hn
                  have hSrcLen : (updateAt src sl (some v)).length = src.length := by simp
                  have hDstLen : (updateAt dst (allocSlot ra sl) (some v)).length = dst.length := by simp
                  rw [hSrcLen] at hn
                  rw [hDstLen]
                  exact hBound n hn
                exact ih hFuncs hRel' hDisj' hBound'
              refine Flat.Eval.EvalAssign (sls := dst) (h1 := h1) (p := allocPrimop ra p) (h2 := h2) (v := v) (sl := allocSlot ra sl) (e := (allocExp e).build ra) (r := r) hPrim' hlt' hCont'
          | false =>
              have hEraseTrue : (pure p && !(setMem sl (allocExp e).live)) = true := erase_of_pure_true_mem_false hp hsl
              have h1_eq_h2 : h1 = h2 := pure_eval_h_eq hp hPrim
              subst h1_eq_h2
              have hNotLive' : sl ∉ (allocExp e).live := (setMem_eq_false_iff_not_mem).1 hsl
              have hBuild : (allocExp (Flat.Exp.Assign sl p e)).build ra = (allocExp e).build ra := by
                have hb := allocExp_assign_erase hEraseTrue
                rw [hb]
              rw [hBuild]
              have hRel' : AllocLiveRel (allocExp e).live ra (updateAt src sl (some v)) dst := by
                apply AllocLiveRel_updateAt_of_not_mem hNotLive'
                intro sl' hLive' v' hGet'
                have hNeq : sl' ≠ sl := by
                  intro hEq
                  subst hEq
                  exact hNotLive' hLive'
                have hLiveAssign : sl' ∈ (allocExp (Flat.Exp.Assign sl p e)).live := by
                  have hLiveEq := allocExp_assign_live_erase hEraseTrue
                  rw [hLiveEq, mem_setRemove]
                  exact ⟨hLive', hNeq⟩
                exact hRel sl' hLiveAssign v' hGet'
              have hDisj' : AllocInterfDisj (allocExp e).interf ra (updateAt src sl (some v)).length := by
                have hLenEq : (updateAt src sl (some v)).length = src.length := by simp
                rw [hLenEq]
                apply AllocInterfDisj_subset (interf2 := (allocExp (Flat.Exp.Assign sl p e)).interf)
                · intro edge hEdge
                  have hUnion : (allocExp (Flat.Exp.Assign sl p e)).interf = edgeUnion (all sl (setRemove sl (allocExp e).live)) (allocExp e).interf := rfl
                  rw [hUnion]
                  exact edgeUnion_subset_right _ _ _ hEdge
                · exact hDisj
              have hBound' : ∀ n < (updateAt src sl (some v)).length, allocSlot ra n < dst.length := by
                intro n hn
                have hLenEq : (updateAt src sl (some v)).length = src.length := by simp
                rw [hLenEq] at hn
                exact hBound n hn
              exact ih hFuncs hRel' hDisj' hBound'
  | EvalCaseL src x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      intro dst hFuncs hRel hDisj hBound
      have hxLive : ∀ sl, x = .Slot sl → sl ∈ (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).live := by
        intro sl hEq
        subst hEq
        apply mem_setUnion_left
        simp [liveV]
      have hGet' : Flat.get dst (allocVar ra x) = some (.VInl v) := get_allocVar_of_allocLiveRel hRel hxLive (.VInl v) hGet
      have hlt' : allocSlot ra sl1 < dst.length := hBound sl1 hlt
      have hCont' : Flat.Eval funcs' h (updateAt dst (allocSlot ra sl1) (some v)) ((allocExp e1).build ra) r := by
        have hRel1 : AllocLiveRel (allocExp e1).live ra (updateAt src sl1 (some v)) (updateAt dst (allocSlot ra sl1) (some v)) := by
          intro sl' hLive' v' hGetSrc'
          if hEq : sl' = sl1 then
            subst hEq
            revert hGetSrc'
            rw [Flat_get_updateAt_eq hlt]
            intro hEq_v
            rw [Flat_get_updateAt_eq hlt']
            exact hEq_v
          else
            have hNeq : sl' ≠ sl1 := hEq
            have hLiveCase : sl' ∈ (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).live := by
              have hLiveEq : (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).live = setUnion (liveV x) (setUnion (setRemove sl1 (allocExp e1).live) (setRemove sl2 (allocExp e2).live)) := rfl
              rw [hLiveEq]
              apply mem_setUnion_right
              apply mem_setUnion_left
              rw [mem_setRemove]
              exact ⟨hLive', hNeq⟩
            have hGetSrcOrig : Flat.get src (.Slot sl') = some v' := by
              revert hGetSrc'
              rw [Flat_get_updateAt_of_neq hNeq]
              exact id
            have hGetDst := hRel sl' hLiveCase v' hGetSrcOrig
            have hUnion : (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).interf = edgeUnion (all sl1 (setRemove sl1 (allocExp e1).live)) (edgeUnion (all sl2 (setRemove sl2 (allocExp e2).live)) (edgeUnion (allocExp e1).interf (allocExp e2).interf)) := rfl
            have hEdge : edgeCanon sl1 sl' ∈ (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).interf := by
              rw [hUnion]
              apply edgeUnion_subset_left
              · exact AllCanonical_all
              · apply AllCanonical_edgeUnion
                · exact AllCanonical_all
                · apply AllCanonical_edgeUnion
                  · exact AllocExp_interf_canonical e1
                  · exact AllocExp_interf_canonical e2
              · exact edgeCanon_idemp.symm
              · apply all_mem_left
                · rw [mem_setRemove]
                  exact ⟨hLive', hNeq⟩
                · exact hNeq.symm
            have hLiveLt := lt_length_of_get_some hGetSrcOrig
            have hAllocNeq : allocSlot ra sl1 ≠ allocSlot ra sl' := hDisj sl1 sl' hEdge hlt hLiveLt
            rw [Flat_get_updateAt_of_neq hAllocNeq.symm]
            exact hGetDst
        have hDisj1 : AllocInterfDisj (allocExp e1).interf ra (updateAt src sl1 (some v)).length := by
          have hLenEq : (updateAt src sl1 (some v)).length = src.length := by simp
          rw [hLenEq]
          apply AllocInterfDisj_subset (interf2 := (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).interf)
          · intro edge hEdge
            have hUnion : (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).interf = edgeUnion (all sl1 (setRemove sl1 (allocExp e1).live)) (edgeUnion (all sl2 (setRemove sl2 (allocExp e2).live)) (edgeUnion (allocExp e1).interf (allocExp e2).interf)) := rfl
            rw [hUnion]
            apply edgeUnion_subset_right
            apply edgeUnion_subset_right
            apply edgeUnion_subset_left
            · exact AllocExp_interf_canonical e1
            · exact AllocExp_interf_canonical e2
            · exact AllocExp_interf_canonical e1 edge hEdge
            · exact hEdge
          · exact hDisj
        have hBound1 : ∀ n < (updateAt src sl1 (some v)).length, allocSlot ra n < (updateAt dst (allocSlot ra sl1) (some v)).length := by
          intro n hn
          have hSrcLen : (updateAt src sl1 (some v)).length = src.length := by simp
          have hDstLen : (updateAt dst (allocSlot ra sl1) (some v)).length = dst.length := by simp
          rw [hSrcLen] at hn
          rw [hDstLen]
          exact hBound n hn
        exact ih hFuncs hRel1 hDisj1 hBound1
      refine Flat.Eval.EvalCaseL (sls := dst) (x := allocVar ra x) (v := v) (h := h) (sl1 := allocSlot ra sl1) (e1 := (allocExp e1).build ra) (sl2 := allocSlot ra sl2) (e2 := (allocExp e2).build ra) (r := r) hGet' hlt' hCont'
  | EvalCaseR src x v h sl1 e1 r sl2 e2 hGet hlt hCont ih =>
      intro dst hFuncs hRel hDisj hBound
      have hxLive : ∀ sl, x = .Slot sl → sl ∈ (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).live := by
        intro sl hEq
        subst hEq
        apply mem_setUnion_left
        simp [liveV]
      have hGet' : Flat.get dst (allocVar ra x) = some (.VInr v) := get_allocVar_of_allocLiveRel hRel hxLive (.VInr v) hGet
      have hlt' : allocSlot ra sl2 < dst.length := hBound sl2 hlt
      have hCont' : Flat.Eval funcs' h (updateAt dst (allocSlot ra sl2) (some v)) ((allocExp e2).build ra) r := by
        have hRel1 : AllocLiveRel (allocExp e2).live ra (updateAt src sl2 (some v)) (updateAt dst (allocSlot ra sl2) (some v)) := by
          intro sl' hLive' v' hGetSrc'
          if hEq : sl' = sl2 then
            subst hEq
            revert hGetSrc'
            rw [Flat_get_updateAt_eq hlt]
            intro hEq_v
            rw [Flat_get_updateAt_eq hlt']
            exact hEq_v
          else
            have hNeq : sl' ≠ sl2 := hEq
            have hLiveCase : sl' ∈ (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).live := by
              have hLiveEq : (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).live = setUnion (liveV x) (setUnion (setRemove sl1 (allocExp e1).live) (setRemove sl2 (allocExp e2).live)) := rfl
              rw [hLiveEq]
              apply mem_setUnion_right
              apply mem_setUnion_right
              rw [mem_setRemove]
              exact ⟨hLive', hNeq⟩
            have hGetSrcOrig : Flat.get src (.Slot sl') = some v' := by
              revert hGetSrc'
              rw [Flat_get_updateAt_of_neq hNeq]
              exact id
            have hGetDst := hRel sl' hLiveCase v' hGetSrcOrig
            have hUnion : (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).interf = edgeUnion (all sl1 (setRemove sl1 (allocExp e1).live)) (edgeUnion (all sl2 (setRemove sl2 (allocExp e2).live)) (edgeUnion (allocExp e1).interf (allocExp e2).interf)) := rfl
            have hEdge : edgeCanon sl2 sl' ∈ (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).interf := by
              rw [hUnion]
              apply edgeUnion_subset_right
              apply edgeUnion_subset_left
              · exact AllCanonical_all
              · apply AllCanonical_edgeUnion
                · exact AllocExp_interf_canonical e1
                · exact AllocExp_interf_canonical e2
              · exact edgeCanon_idemp.symm
              · apply all_mem_left
                · rw [mem_setRemove]
                  exact ⟨hLive', hNeq⟩
                · exact hNeq.symm
            have hLiveLt := lt_length_of_get_some hGetSrcOrig
            have hAllocNeq : allocSlot ra sl2 ≠ allocSlot ra sl' := hDisj sl2 sl' hEdge hlt hLiveLt
            rw [Flat_get_updateAt_of_neq hAllocNeq.symm]
            exact hGetDst
        have hDisj1 : AllocInterfDisj (allocExp e2).interf ra (updateAt src sl2 (some v)).length := by
          have hLenEq : (updateAt src sl2 (some v)).length = src.length := by simp
          rw [hLenEq]
          apply AllocInterfDisj_subset (interf2 := (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).interf)
          · intro edge hEdge
            have hUnion : (allocExp (Flat.Exp.ECase x sl1 e1 sl2 e2)).interf = edgeUnion (all sl1 (setRemove sl1 (allocExp e1).live)) (edgeUnion (all sl2 (setRemove sl2 (allocExp e2).live)) (edgeUnion (allocExp e1).interf (allocExp e2).interf)) := rfl
            rw [hUnion]
            apply edgeUnion_subset_right
            apply edgeUnion_subset_right
            apply edgeUnion_subset_right
            exact hEdge
          · exact hDisj
        have hBound1 : ∀ n < (updateAt src sl2 (some v)).length, allocSlot ra n < (updateAt dst (allocSlot ra sl2) (some v)).length := by
          intro n hn
          have hSrcLen : (updateAt src sl2 (some v)).length = src.length := by simp
          have hDstLen : (updateAt dst (allocSlot ra sl2) (some v)).length = dst.length := by simp
          rw [hSrcLen] at hn
          rw [hDstLen]
          exact hBound n hn
        exact ih hFuncs hRel1 hDisj1 hBound1
      refine Flat.Eval.EvalCaseR (sls := dst) (x := allocVar ra x) (v := v) (h := h) (sl1 := allocSlot ra sl1) (e1 := (allocExp e1).build ra) (sl2 := allocSlot ra sl2) (e2 := (allocExp e2).build ra) (r := r) hGet' hlt' hCont'
  | EvalUncaught h sls x v hGet =>
      intro dst hFuncs hRel hDisj hBound
      refine Flat.Eval.EvalUncaught (funcs := funcs') (h := h) (sls := dst) (x := allocVar ra x) (v := v) ?_
      exact get_allocVar_of_allocLiveRel hRel (by intro sl hEq; subst hEq; simp [allocExp, liveV]) v hGet
