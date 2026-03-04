namespace LeanCompiler.Untyped.TailList

@[simp] def updateAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | x :: xs, n, v =>
      if n = xs.length then
        v :: xs
      else
        x :: updateAt xs n v

@[simp] def lookup? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: xs, n =>
      if n = xs.length then
        some x
      else
        lookup? xs n

@[simp] theorem updateAt_length {α : Type} (xs : List α) (n : Nat) (v : α) :
    (updateAt xs n v).length = xs.length := by
  induction xs with
  | nil =>
      simp [updateAt]
  | cons x xs ih =>
      by_cases h : n = xs.length
      · simp [updateAt, h]
      · simp [updateAt, h, ih]

theorem lookup?_some_lt {α : Type} :
    ∀ {xs : List α} {n : Nat} {x : α},
      lookup? xs n = some x →
      n < xs.length := by
  intro xs
  induction xs with
  | nil =>
      intro n x h
      simp [lookup?] at h
  | cons y ys ih =>
      intro n x h
      by_cases hTop : n = ys.length
      · simp [hTop]
      · have hRec : lookup? ys n = some x := by
          simpa [hTop] using h
        have hLt : n < ys.length := ih hRec
        exact Nat.lt_trans hLt (Nat.lt_succ_self ys.length)

@[simp] theorem lookup?_cons_eq_length {α : Type} (x : α) (xs : List α) :
    lookup? (x :: xs) xs.length = some x := by
  simp [lookup?]

theorem lookup?_cons_ne_length {α : Type} (x : α) (xs : List α) {n : Nat}
    (hNe : n ≠ xs.length) :
    lookup? (x :: xs) n = lookup? xs n := by
  simp [lookup?, hNe]

theorem lookup?_updateAt_eq_of_lt {α : Type} :
    ∀ {xs : List α} {n : Nat} {v : α},
      n < xs.length →
      lookup? (updateAt xs n v) n = some v := by
  intro xs
  induction xs with
  | nil =>
      intro n v h
      cases h
  | cons x xs ih =>
      intro n v h
      by_cases hTop : n = xs.length
      · simp [updateAt, hTop]
      · have hLt : n < xs.length := by
          have hLe : n ≤ xs.length := Nat.le_of_lt_succ h
          exact Nat.lt_of_le_of_ne hLe hTop
        simpa [updateAt, hTop] using ih (n := n) (v := v) hLt

theorem lookup?_updateAt_ne {α : Type} :
    ∀ {xs : List α} {n m : Nat} {v : α},
      n ≠ m →
      lookup? (updateAt xs m v) n = lookup? xs n := by
  intro xs
  induction xs with
  | nil =>
      intro n m v hNe
      simp [lookup?, updateAt]
  | cons x xs ih =>
      intro n m v hNe
      by_cases hTopN : n = xs.length
      · by_cases hTopM : m = xs.length
        · exact (hNe (hTopN.trans hTopM.symm)).elim
        · simp [updateAt, lookup?, hTopN, hTopM]
      · by_cases hTopM : m = xs.length
        · simp [updateAt, lookup?, hTopN, hTopM]
        · have hNe' : n ≠ m := hNe
          simpa [updateAt, lookup?, hTopN, hTopM] using ih (n := n) (m := m) (v := v) hNe'

@[simp] theorem lookup?_append_singleton_zero {α : Type} (xs : List α) (x : α) :
    lookup? (xs ++ [x]) 0 = some x := by
  induction xs with
  | nil =>
      simp [lookup?]
  | cons y ys ih =>
      simpa [lookup?, ih]

@[simp] theorem lookup?_append_singleton_succ {α : Type} (xs : List α) (x : α) (n : Nat) :
    lookup? (xs ++ [x]) (n + 1) = lookup? xs n := by
  induction xs generalizing n with
  | nil =>
      simp [lookup?]
  | cons y ys ih =>
      by_cases hTop : n = ys.length
      · simp [lookup?, hTop]
      · simp [lookup?, hTop, ih]

end LeanCompiler.Untyped.TailList
