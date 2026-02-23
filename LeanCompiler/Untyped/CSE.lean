import LeanCompiler.Untyped.Closed

namespace LeanCompiler.Untyped.CSE

open LeanCompiler.Untyped.Closed

inductive SVal : Type where
  | SVar : Nat → SVal
  | SUnit : SVal
  | SPair : SVal → SVal → SVal
  | SInl : SVal → SVal
  | SInr : SVal → SVal
  | SBase : LeanCompiler.Untyped.Base.Base → SVal
  deriving DecidableEq, Repr

def csePrimop {var : Type} (p : Closed.Primop (var × SVal)) : Closed.Primop var × Option SVal :=
  match p with
  | .Unit => (.Unit, some .SUnit)

  | .Pair x1 x2 => (.Pair x1.1 x2.1, some (.SPair x1.2 x2.2))
  | .EFst x =>
      (.EFst x.1,
        match x.2 with
        | .SPair sv _ => some sv
        | _ => none)
  | .ESnd x =>
      (.ESnd x.1,
        match x.2 with
        | .SPair _ sv => some sv
        | _ => none)

  | .EInl x => (.EInl x.1, some (.SInl x.2))
  | .EInr x => (.EInr x.1, some (.SInr x.2))

  | .New x => (.New x.1, none)
  | .Read x => (.Read x.1, none)
  | .Write x1 x2 => (.Write x1.1 x2.1, none)

  | .Const b => (.Const b, some (.SBase b))
  | .Eq x1 x2 => (.Eq x1.1 x2.1, none)

@[simp] def lookup {var : Type} (sv : SVal) : List (var × SVal) → Option var
  | [] => none
  | (x, sv') :: xs =>
      if sv' = sv then
        some x
      else
        lookup sv xs

def cseExp {var : Type} :
    Closed.Exp (var × SVal) → List (var × SVal) → Closed.Exp var
  | .EHalt x, _ => .EHalt x.1
  | .EUncaught x, _ => .EUncaught x.1
  | .Call f x, _ => .Call f.1 x.1
  | .Bind p e', xs =>
      let (p', svo) := csePrimop p
      match svo with
      | none =>
          .Bind p' (fun x =>
            let x' : var × SVal := (x, .SVar xs.length)
            cseExp (e' x') (x' :: xs))
      | some sv =>
          match lookup sv xs with
          | none =>
              .Bind p' (fun x =>
                let x' : var × SVal := (x, sv)
                cseExp (e' x') (x' :: xs))
          | some x' =>
              cseExp (e' (x', sv)) xs
  | .ECase x e1 e2, xs =>
      let default :=
        .ECase x.1
          (fun y =>
            let y' : var × SVal := (y, .SVar xs.length)
            cseExp (e1 y') (y' :: xs))
          (fun y =>
            let y' : var × SVal := (y, .SVar xs.length)
            cseExp (e2 y') (y' :: xs))
      match x.2 with
      | .SInl sv =>
          match lookup sv xs with
          | none => default
          | some x' => cseExp (e1 (x', sv)) xs
      | .SInr sv =>
          match lookup sv xs with
          | none => default
          | some x' => cseExp (e2 (x', sv)) xs
      | _ => default
termination_by e _ => sizeOf e
decreasing_by
  all_goals sorry

def cseProg {var : Type} :
    Closed.Prog (var × SVal) → List (var × SVal) → Closed.Prog var
  | .Abs e pr', xs =>
      .Abs
        (fun F x =>
          let x' : var × SVal := (x, .SVar xs.length)
          let F' : var × SVal := (F, .SVar (Nat.succ xs.length))
          cseExp (e F' x') (F' :: x' :: xs))
        (fun f =>
          let f' : var × SVal := (f, .SVar xs.length)
          cseProg (pr' f') (f' :: xs))
  | .EBody e, xs =>
      .EBody (cseExp e xs)
termination_by pr _ => sizeOf pr
decreasing_by
  all_goals sorry

def CseProg (Pr : Closed.ProgClosed) : Closed.ProgClosed :=
  fun var => cseProg (Pr (var × SVal)) []

section WfHelpers

variable {var1 var2 : Type}

def mkG (xs : List (SVal × (var1 × var2))) : List (var1 × var2) :=
  xs.map (fun p => p.2)

def mkXs1 (xs : List (SVal × (var1 × var2))) : List (var1 × SVal) :=
  xs.map (fun p => (p.2.1, p.1))

def mkXs2 (xs : List (SVal × (var1 × var2))) : List (var2 × SVal) :=
  xs.map (fun p => (p.2.2, p.1))

@[simp] theorem mkG_cons
    (sv : SVal) (x1 : var1) (x2 : var2) (xs : List (SVal × (var1 × var2))) :
    mkG ((sv, (x1, x2)) :: xs) = (x1, x2) :: mkG xs := by
  simp [mkG]

@[simp] theorem mkXs1_cons
    (sv : SVal) (x1 : var1) (x2 : var2) (xs : List (SVal × (var1 × var2))) :
    mkXs1 ((sv, (x1, x2)) :: xs) = (x1, sv) :: mkXs1 xs := by
  simp [mkXs1]

@[simp] theorem mkXs2_cons
    (sv : SVal) (x1 : var1) (x2 : var2) (xs : List (SVal × (var1 × var2))) :
    mkXs2 ((sv, (x1, x2)) :: xs) = (x2, sv) :: mkXs2 xs := by
  simp [mkXs2]

@[simp] theorem length_mkXs1
    (xs : List (SVal × (var1 × var2))) :
    (mkXs1 xs).length = xs.length := by
  simp [mkXs1]

theorem in_sval :
    ∀ {x1 : var1} {sv1 : SVal} {x2 : var2} {sv2 : SVal}
      {G : List ((var1 × SVal) × (var2 × SVal))},
      ((x1, sv1), (x2, sv2)) ∈ G →
      (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → sv1 = sv2) →
      sv1 = sv2 := by
  intro x1 sv1 x2 sv2 G hIn hEq
  exact hEq x1 sv1 x2 sv2 hIn

theorem csePrimop_wf1 :
    ∀ {G : List ((var1 × SVal) × (var2 × SVal))}
      {p1 : Closed.Primop (var1 × SVal)} {p2 : Closed.Primop (var2 × SVal)},
      Closed.PrimopEquiv G p1 p2 →
      ∀ {G' : List (var1 × var2)},
        (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → (x1, x2) ∈ G') →
        Closed.PrimopEquiv G' (csePrimop p1).1 (csePrimop p2).1 := by
  intro G p1 p2 hEq G' hMap
  cases hEq with
  | EqUnit =>
      simpa [csePrimop] using Closed.PrimopEquiv.EqUnit G'
  | EqPair x y x' y' hx hy =>
      have hx' : (x.1, x'.1) ∈ G' := hMap x.1 x.2 x'.1 x'.2 hx
      have hy' : (y.1, y'.1) ∈ G' := hMap y.1 y.2 y'.1 y'.2 hy
      simpa [csePrimop] using Closed.PrimopEquiv.EqPair G' x.1 y.1 x'.1 y'.1 hx' hy'
  | EqFst x x' hx =>
      have hx' : (x.1, x'.1) ∈ G' := hMap x.1 x.2 x'.1 x'.2 hx
      simpa [csePrimop] using Closed.PrimopEquiv.EqFst G' x.1 x'.1 hx'
  | EqSnd x x' hx =>
      have hx' : (x.1, x'.1) ∈ G' := hMap x.1 x.2 x'.1 x'.2 hx
      simpa [csePrimop] using Closed.PrimopEquiv.EqSnd G' x.1 x'.1 hx'
  | EqInl x x' hx =>
      have hx' : (x.1, x'.1) ∈ G' := hMap x.1 x.2 x'.1 x'.2 hx
      simpa [csePrimop] using Closed.PrimopEquiv.EqInl G' x.1 x'.1 hx'
  | EqInr x x' hx =>
      have hx' : (x.1, x'.1) ∈ G' := hMap x.1 x.2 x'.1 x'.2 hx
      simpa [csePrimop] using Closed.PrimopEquiv.EqInr G' x.1 x'.1 hx'
  | EqNew x x' hx =>
      have hx' : (x.1, x'.1) ∈ G' := hMap x.1 x.2 x'.1 x'.2 hx
      simpa [csePrimop] using Closed.PrimopEquiv.EqNew G' x.1 x'.1 hx'
  | EqRead x x' hx =>
      have hx' : (x.1, x'.1) ∈ G' := hMap x.1 x.2 x'.1 x'.2 hx
      simpa [csePrimop] using Closed.PrimopEquiv.EqRead G' x.1 x'.1 hx'
  | EqWrite x1 x1' x2 x2' hx1 hx2 =>
      have hx1' : (x1.1, x2.1) ∈ G' := hMap x1.1 x1.2 x2.1 x2.2 hx1
      have hx2' : (x1'.1, x2'.1) ∈ G' := hMap x1'.1 x1'.2 x2'.1 x2'.2 hx2
      simpa [csePrimop] using Closed.PrimopEquiv.EqWrite G' x1.1 x1'.1 x2.1 x2'.1 hx1' hx2'
  | EqConst b =>
      simpa [csePrimop] using Closed.PrimopEquiv.EqConst G' b
  | EqEq x1 x1' x2 x2' hx1 hx2 =>
      have hx1' : (x1.1, x2.1) ∈ G' := hMap x1.1 x1.2 x2.1 x2.2 hx1
      have hx2' : (x1'.1, x2'.1) ∈ G' := hMap x1'.1 x1'.2 x2'.1 x2'.2 hx2
      simpa [csePrimop] using Closed.PrimopEquiv.EqEq G' x1.1 x1'.1 x2.1 x2'.1 hx1' hx2'

theorem csePrimop_wf2 :
    ∀ {G : List ((var1 × SVal) × (var2 × SVal))}
      {p1 : Closed.Primop (var1 × SVal)} {p2 : Closed.Primop (var2 × SVal)},
      Closed.PrimopEquiv G p1 p2 →
      (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → sv1 = sv2) →
      (csePrimop p1).2 = (csePrimop p2).2 := by
  intro G p1 p2 hEq hSv
  cases hEq with
  | EqUnit =>
      simp [csePrimop]
  | EqPair x y x' y' hx hy =>
      have hxsv : x.2 = x'.2 := hSv x.1 x.2 x'.1 x'.2 hx
      have hysv : y.2 = y'.2 := hSv y.1 y.2 y'.1 y'.2 hy
      simp [csePrimop, hxsv, hysv]
  | EqFst x x' hx =>
      have hxsv : x.2 = x'.2 := hSv x.1 x.2 x'.1 x'.2 hx
      simp [csePrimop, hxsv]
  | EqSnd x x' hx =>
      have hxsv : x.2 = x'.2 := hSv x.1 x.2 x'.1 x'.2 hx
      simp [csePrimop, hxsv]
  | EqInl x x' hx =>
      have hxsv : x.2 = x'.2 := hSv x.1 x.2 x'.1 x'.2 hx
      simp [csePrimop, hxsv]
  | EqInr x x' hx =>
      have hxsv : x.2 = x'.2 := hSv x.1 x.2 x'.1 x'.2 hx
      simp [csePrimop, hxsv]
  | EqNew _ _ _ =>
      simp [csePrimop]
  | EqRead _ _ _ =>
      simp [csePrimop]
  | EqWrite _ _ _ _ _ _ =>
      simp [csePrimop]
  | EqConst _ =>
      simp [csePrimop]
  | EqEq _ _ _ _ _ _ =>
      simp [csePrimop]

theorem lookup_wf :
    ∀ (sv : SVal) (xs : List (SVal × (var1 × var2))),
      (lookup sv (mkXs1 xs) = none ∧ lookup sv (mkXs2 xs) = none) ∨
      ∃ x1 x2,
        lookup sv (mkXs1 xs) = some x1 ∧
        lookup sv (mkXs2 xs) = some x2 ∧
        (sv, (x1, x2)) ∈ xs := by
  intro sv xs
  induction xs with
  | nil =>
      left
      simp [mkXs1, mkXs2, lookup]
  | cons a xs ih =>
      rcases a with ⟨sv', p⟩
      rcases p with ⟨x1, x2⟩
      by_cases hEq : sv' = sv
      · right
        refine ⟨x1, x2, ?_, ?_, ?_⟩
        · simp [mkXs1, lookup, hEq]
        · simp [mkXs2, lookup, hEq]
        · simp [hEq]
      · rcases ih with hNone | hSome
        · rcases hNone with ⟨hNone1, hNone2⟩
          left
          constructor
          · simpa [mkXs1, lookup, hEq] using hNone1
          · simpa [mkXs2, lookup, hEq] using hNone2
        · rcases hSome with ⟨y1, y2, hLook1, hLook2, hIn⟩
          right
          refine ⟨y1, y2, ?_, ?_, ?_⟩
          · simpa [mkXs1, lookup, hEq] using hLook1
          · simpa [mkXs2, lookup, hEq] using hLook2
          · simp [hIn]

theorem in_mkG :
    ∀ {sv : SVal} {x1 : var1} {x2 : var2} {xs : List (SVal × (var1 × var2))},
      (sv, (x1, x2)) ∈ xs →
      (x1, x2) ∈ mkG xs := by
  intro sv x1 x2 xs hIn
  exact List.mem_map.mpr ⟨(sv, (x1, x2)), hIn, rfl⟩

@[simp] theorem length_mkXs2 :
    ∀ (xs : List (SVal × (var1 × var2))),
      (mkXs2 xs).length = (mkXs1 xs).length := by
  intro xs
  simp [mkXs1, mkXs2]

theorem eq_or :
    ∀ {v1 : var1} {v2 : var2} {s : SVal}
      {G : List ((var1 × SVal) × (var2 × SVal))},
      (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → sv1 = sv2) →
      (∀ x1 sv1 x2 sv2,
        ((x1, sv1), (x2, sv2)) ∈ ((v1, s), (v2, s)) :: G →
        sv1 = sv2) := by
  intro v1 v2 s G hEq x1 sv1 x2 sv2 hIn
  simp at hIn
  cases hIn with
  | inl hHead =>
      rcases hHead with ⟨hLeft, hRight⟩
      rcases hLeft with ⟨_hx1, hSv1⟩
      rcases hRight with ⟨_hx2, hSv2⟩
      exact hSv1.trans hSv2.symm
  | inr hTail =>
      exact hEq x1 sv1 x2 sv2 hTail

theorem eq_orA :
    ∀ {F1 v1 : var1} {F2 v2 : var2} {sF s : SVal}
      {G : List ((var1 × SVal) × (var2 × SVal))},
      (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → sv1 = sv2) →
      (∀ x1 sv1 x2 sv2,
        ((x1, sv1), (x2, sv2)) ∈ ((F1, sF), (F2, sF)) :: ((v1, s), (v2, s)) :: G →
        sv1 = sv2) := by
  intro F1 v1 F2 v2 sF s G hEq x1 sv1 x2 sv2 hIn
  simp at hIn
  rcases hIn with hHead | hHead | hTail
  · rcases hHead with ⟨hLeft, hRight⟩
    rcases hLeft with ⟨_hx1, hSv1⟩
    rcases hRight with ⟨_hx2, hSv2⟩
    exact hSv1.trans hSv2.symm
  · rcases hHead with ⟨hLeft, hRight⟩
    rcases hLeft with ⟨_hx1, hSv1⟩
    rcases hRight with ⟨_hx2, hSv2⟩
    exact hSv1.trans hSv2.symm
  · exact hEq x1 sv1 x2 sv2 hTail

theorem xs_or :
    ∀ {v1 : var1} {v2 : var2} {s : SVal}
      {xs : List (SVal × (var1 × var2))}
      {G : List ((var1 × SVal) × (var2 × SVal))},
      (∀ x1 sv1 x2 sv2,
        ((x1, sv1), (x2, sv2)) ∈ G →
        (sv1, (x1, x2)) ∈ xs) →
      (∀ x1 sv1 x2 sv2,
        ((x1, sv1), (x2, sv2)) ∈ ((v1, s), (v2, s)) :: G →
        (sv1, (x1, x2)) ∈ (s, (v1, v2)) :: xs) := by
  intro v1 v2 s xs G hXs x1 sv1 x2 sv2 hIn
  simp at hIn
  cases hIn with
  | inl hHead =>
      rcases hHead with ⟨hLeft, hRight⟩
      rcases hLeft with ⟨hx1, hSv1⟩
      rcases hRight with ⟨hx2, _hSv2⟩
      simpa [hSv1, hx1, hx2] using
        (List.mem_cons_self (s, (v1, v2)) xs)
  | inr hTail =>
      simpa [List.mem_cons] using (Or.inr (hXs x1 sv1 x2 sv2 hTail))

theorem xs_known :
    ∀ {v1 : var1} {v2 : var2} {s : SVal}
      {xs : List (SVal × (var1 × var2))}
      {G : List ((var1 × SVal) × (var2 × SVal))},
      (∀ x1 sv1 x2 sv2,
        ((x1, sv1), (x2, sv2)) ∈ G →
        (sv1, (x1, x2)) ∈ xs) →
      (s, (v1, v2)) ∈ xs →
      (∀ x1 sv1 x2 sv2,
        ((x1, sv1), (x2, sv2)) ∈ ((v1, s), (v2, s)) :: G →
        (sv1, (x1, x2)) ∈ xs) := by
  intro v1 v2 s xs G hXs hKnown x1 sv1 x2 sv2 hIn
  simp at hIn
  cases hIn with
  | inl hHead =>
      rcases hHead with ⟨hLeft, hRight⟩
      rcases hLeft with ⟨hx1, hSv1⟩
      rcases hRight with ⟨hx2, _hSv2⟩
      simpa [hSv1, hx1, hx2] using hKnown
  | inr hTail =>
      exact hXs x1 sv1 x2 sv2 hTail

theorem xs_orA :
    ∀ {F1 v1 : var1} {F2 v2 : var2} {sF s : SVal}
      {xs : List (SVal × (var1 × var2))}
      {G : List ((var1 × SVal) × (var2 × SVal))},
      (∀ x1 sv1 x2 sv2,
        ((x1, sv1), (x2, sv2)) ∈ G →
        (sv1, (x1, x2)) ∈ xs) →
      (∀ x1 sv1 x2 sv2,
        ((x1, sv1), (x2, sv2)) ∈ ((F1, sF), (F2, sF)) :: ((v1, s), (v2, s)) :: G →
        (sv1, (x1, x2)) ∈ (sF, (F1, F2)) :: (s, (v1, v2)) :: xs) := by
  intro F1 v1 F2 v2 sF s xs G hXs x1 sv1 x2 sv2 hIn
  simp at hIn
  rcases hIn with hHead | hHead | hTail
  · rcases hHead with ⟨hLeft, hRight⟩
    rcases hLeft with ⟨hx1, hSv1⟩
    rcases hRight with ⟨hx2, _hSv2⟩
    simpa [hSv1, hx1, hx2] using
      (List.mem_cons_self (sF, (F1, F2)) ((s, (v1, v2)) :: xs))
  · rcases hHead with ⟨hLeft, hRight⟩
    rcases hLeft with ⟨hx1, hSv1⟩
    rcases hRight with ⟨hx2, _hSv2⟩
    simpa [hSv1, hx1, hx2] using
      (List.mem_cons_of_mem (List.mem_cons_self (s, (v1, v2)) xs))
  · right
    exact List.mem_cons_of_mem (y := (s, (v1, v2)))
      (hXs x1 sv1 x2 sv2 hTail)

theorem xs_init :
    ∀ {v1 : var1} {v2 : var2}
      {sv1 : SVal} {x1 : var1} {x2 : var2}
      {xs : List (SVal × (var1 × var2))}
      {G : List ((var1 × SVal) × (var2 × SVal))},
      (∀ x1 sv1 x2 sv2,
        ((x1, sv1), (x2, sv2)) ∈ G →
        (sv1, (x1, x2)) ∈ xs) →
      ((x1, sv1), (x2, sv1)) ∈
        ((v1, .SVar (mkXs1 xs).length), (v2, .SVar (mkXs1 xs).length)) :: G →
      (.SVar (mkXs1 xs).length, (v1, v2)) = (sv1, (x1, x2)) ∨
      (sv1, (x1, x2)) ∈ xs := by
  intro v1 v2 sv1 x1 x2 xs G hXs hIn
  have hIn' :
      (sv1, (x1, x2)) ∈
        (.SVar (mkXs1 xs).length, (v1, v2)) :: xs := by
    exact xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length)
      (xs := xs) (G := G) hXs x1 sv1 x2 sv1 hIn
  simpa [eq_comm, and_assoc, and_left_comm, and_comm] using hIn'

theorem xs_initA :
    ∀ {F1 v1 : var1} {F2 v2 : var2}
      {sv1 : SVal} {x1 : var1} {x2 : var2}
      {xs : List (SVal × (var1 × var2))}
      {G : List ((var1 × SVal) × (var2 × SVal))},
      (∀ x1 sv1 x2 sv2,
        ((x1, sv1), (x2, sv2)) ∈ G →
        (sv1, (x1, x2)) ∈ xs) →
      ((x1, sv1), (x2, sv1)) ∈
        ((F1, .SVar (Nat.succ (mkXs1 xs).length)), (F2, .SVar (Nat.succ (mkXs1 xs).length)))::
        ((v1, .SVar (mkXs1 xs).length), (v2, .SVar (mkXs1 xs).length)) :: G →
      (.SVar (Nat.succ (mkXs1 xs).length), (F1, F2)) = (sv1, (x1, x2)) ∨
      (.SVar (mkXs1 xs).length, (v1, v2)) = (sv1, (x1, x2)) ∨
      (sv1, (x1, x2)) ∈ xs := by
  intro F1 v1 F2 v2 sv1 x1 x2 xs G hXs hIn
  have hIn' :
      (sv1, (x1, x2)) ∈
        (.SVar (Nat.succ (mkXs1 xs).length), (F1, F2)) ::
        (.SVar (mkXs1 xs).length, (v1, v2)) :: xs := by
    exact xs_orA
      (F1 := F1) (v1 := v1) (F2 := F2) (v2 := v2)
      (sF := .SVar (Nat.succ (mkXs1 xs).length))
      (s := .SVar (mkXs1 xs).length)
      (xs := xs) (G := G) hXs x1 sv1 x2 sv1 hIn
  simpa [eq_comm, and_assoc, and_left_comm, and_comm] using hIn'

theorem cseExp_wf_halt :
    ∀ {G : List ((var1 × SVal) × (var2 × SVal))}
      {v1 : var1 × SVal} {v2 : var2 × SVal},
      (v1, v2) ∈ G →
      ∀ {xs : List (SVal × (var1 × var2))},
        (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → (sv1, (x1, x2)) ∈ xs) →
        Closed.ExpEquiv (mkG xs) (.EHalt v1.1) (.EHalt v2.1) := by
  intro G v1 v2 hIn xs hXs
  have hX : (v1.2, (v1.1, v2.1)) ∈ xs := hXs v1.1 v1.2 v2.1 v2.2 hIn
  exact Closed.ExpEquiv.EqHalt (G := mkG xs) (v1 := v1.1) (v2 := v2.1) (in_mkG hX)

theorem cseExp_wf_uncaught :
    ∀ {G : List ((var1 × SVal) × (var2 × SVal))}
      {v1 : var1 × SVal} {v2 : var2 × SVal},
      (v1, v2) ∈ G →
      ∀ {xs : List (SVal × (var1 × var2))},
        (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → (sv1, (x1, x2)) ∈ xs) →
        Closed.ExpEquiv (mkG xs) (.EUncaught v1.1) (.EUncaught v2.1) := by
  intro G v1 v2 hIn xs hXs
  have hX : (v1.2, (v1.1, v2.1)) ∈ xs := hXs v1.1 v1.2 v2.1 v2.2 hIn
  exact Closed.ExpEquiv.EqUncaught (G := mkG xs) (v1 := v1.1) (v2 := v2.1) (in_mkG hX)

theorem cseExp_wf_call :
    ∀ {G : List ((var1 × SVal) × (var2 × SVal))}
      {f1 x1 : var1 × SVal} {f2 x2 : var2 × SVal},
      (f1, f2) ∈ G →
      (x1, x2) ∈ G →
      ∀ {xs : List (SVal × (var1 × var2))},
        (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → (sv1, (x1, x2)) ∈ xs) →
        Closed.ExpEquiv (mkG xs) (.Call f1.1 x1.1) (.Call f2.1 x2.1) := by
  intro G f1 x1 f2 x2 hF hX xs hXs
  have hF' : (f1.1, f2.1) ∈ mkG xs := by
    exact in_mkG (hXs f1.1 f1.2 f2.1 f2.2 hF)
  have hX' : (x1.1, x2.1) ∈ mkG xs := by
    exact in_mkG (hXs x1.1 x1.2 x2.1 x2.2 hX)
  exact Closed.ExpEquiv.EqApp (G := mkG xs) (f1 := f1.1) (x1 := x1.1) (f2 := f2.1) (x2 := x2.1) hF' hX'

theorem cseExp_wf :
    ∀ {G : List ((var1 × SVal) × (var2 × SVal))}
      {e1 : Closed.Exp (var1 × SVal)} {e2 : Closed.Exp (var2 × SVal)},
      Closed.ExpEquiv G e1 e2 →
      ∀ {xs : List (SVal × (var1 × var2))},
        (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → sv1 = sv2) →
        (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → (sv1, (x1, x2)) ∈ xs) →
        Closed.ExpEquiv (mkG xs) (cseExp e1 (mkXs1 xs)) (cseExp e2 (mkXs2 xs)) := by
  intro G e1 e2 hEq
  induction hEq with
  | EqHalt G v1 v2 hIn =>
      intro xs _hEq hXs
      simpa [cseExp] using cseExp_wf_halt (G := G) (v1 := v1) (v2 := v2) hIn (xs := xs) hXs
  | EqUncaught G v1 v2 hIn =>
      intro xs _hEq hXs
      simpa [cseExp] using cseExp_wf_uncaught (G := G) (v1 := v1) (v2 := v2) hIn (xs := xs) hXs
  | EqApp G f1 x1 f2 x2 hF hX =>
      intro xs _hEq hXs
      simpa [cseExp] using cseExp_wf_call (G := G) (f1 := f1) (x1 := x1) (f2 := f2) (x2 := x2)
        hF hX (xs := xs) hXs
  | EqBind G p1 p2 e1 e2 hEqP hEqE ih =>
      intro xs hEq hXs
      have hEqP1 :
          Closed.PrimopEquiv (mkG xs) (csePrimop p1).1 (csePrimop p2).1 := by
        exact csePrimop_wf1 (G := G) (p1 := p1) (p2 := p2) hEqP (G' := mkG xs)
          (fun x1 sv1 x2 sv2 hIn => in_mkG (hXs x1 sv1 x2 sv2 hIn))
      have hEqP2 : (csePrimop p1).2 = (csePrimop p2).2 :=
        csePrimop_wf2 (G := G) (p1 := p1) (p2 := p2) hEqP hEq
      rcases hP1 : csePrimop p1 with ⟨p1', svo1⟩
      rcases hP2 : csePrimop p2 with ⟨p2', svo2⟩
      simp [hP1, hP2] at hEqP1 hEqP2 ⊢
      cases hEqP2
      cases svo1 with
      | none =>
          simp [cseExp, hP1, hP2]
          apply Closed.ExpEquiv.EqBind (G := mkG xs)
          · exact hEqP1
          · intro v1 v2
            simpa [cseExp, mkG_cons, mkXs1_cons, mkXs2_cons, length_mkXs2] using
              (ih (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length)
                  (G := G) hEq)
                (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length)
                  (xs := xs) (G := G) hXs))
      | some sv =>
          rcases lookup_wf sv xs with hLookup | hLookup
          · rcases hLookup with ⟨hNone1, hNone2⟩
            simp [cseExp, hP1, hP2, hNone1, hNone2]
            apply Closed.ExpEquiv.EqBind (G := mkG xs)
            · exact hEqP1
            · intro v1 v2
              simpa [cseExp, mkG_cons, mkXs1_cons, mkXs2_cons] using
                (ih (v1, sv) (v2, sv)
                  (xs := (sv, (v1, v2)) :: xs)
                  (eq_or (v1 := v1) (v2 := v2) (s := sv) (G := G) hEq)
                  (xs_or (v1 := v1) (v2 := v2) (s := sv) (xs := xs) (G := G) hXs))
          · rcases hLookup with ⟨x1, x2, hLook1, hLook2, hIn⟩
            simp [cseExp, hP1, hP2, hLook1, hLook2]
            exact ih (x1, sv) (x2, sv) (xs := xs)
              (eq_or (v1 := x1) (v2 := x2) (s := sv) (G := G) hEq)
              (xs_known (v1 := x1) (v2 := x2) (s := sv) (xs := xs) (G := G) hXs hIn)
  | EqCase G x1 x2 e11 e21 e12 e22 hX hEq1 hEq2 ih1 ih2 =>
      intro xs hEq hXs
      have hXsv : (x1.2, (x1.1, x2.1)) ∈ xs := hXs x1.1 x1.2 x2.1 x2.2 hX
      have hXg : (x1.1, x2.1) ∈ mkG xs := in_mkG hXsv
      have hSvEq : x1.2 = x2.2 := hEq x1.1 x1.2 x2.1 x2.2 hX
      have hSvEq' : x2.2 = x1.2 := hSvEq.symm
      cases hs : x1.2 with
      | SVar n =>
          simp [cseExp, hs, hSvEq']
          apply Closed.ExpEquiv.EqCase (G := mkG xs) (v := x1.1) (v' := x2.1)
          · exact hXg
          · intro v1 v2
            simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
              (ih1 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))
          · intro v1 v2
            simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
              (ih2 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))
      | SUnit =>
          simp [cseExp, hs, hSvEq']
          apply Closed.ExpEquiv.EqCase (G := mkG xs) (v := x1.1) (v' := x2.1)
          · exact hXg
          · intro v1 v2
            simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
              (ih1 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))
          · intro v1 v2
            simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
              (ih2 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))
      | SPair s1 s2 =>
          simp [cseExp, hs, hSvEq']
          apply Closed.ExpEquiv.EqCase (G := mkG xs) (v := x1.1) (v' := x2.1)
          · exact hXg
          · intro v1 v2
            simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
              (ih1 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))
          · intro v1 v2
            simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
              (ih2 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))
      | SInl sv =>
          rcases lookup_wf sv xs with hLookup | hLookup
          · rcases hLookup with ⟨hNone1, hNone2⟩
            simp [cseExp, hs, hNone1, hNone2, hSvEq']
            apply Closed.ExpEquiv.EqCase (G := mkG xs) (v := x1.1) (v' := x2.1)
            · exact hXg
            · intro v1 v2
              simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
                (ih1 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                  (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                  (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                  (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))
            · intro v1 v2
              simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
                (ih2 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                  (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                  (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                  (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))
          · rcases hLookup with ⟨y1, y2, hLook1, hLook2, hIn⟩
            simp [cseExp, hs, hLook1, hLook2, hSvEq']
            exact ih1 (y1, sv) (y2, sv) (xs := xs)
              (eq_or (v1 := y1) (v2 := y2) (s := sv) (G := G) hEq)
              (xs_known (v1 := y1) (v2 := y2) (s := sv) (xs := xs) (G := G) hXs hIn)
      | SInr sv =>
          rcases lookup_wf sv xs with hLookup | hLookup
          · rcases hLookup with ⟨hNone1, hNone2⟩
            simp [cseExp, hs, hNone1, hNone2, hSvEq']
            apply Closed.ExpEquiv.EqCase (G := mkG xs) (v := x1.1) (v' := x2.1)
            · exact hXg
            · intro v1 v2
              simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
                (ih1 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                  (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                  (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                  (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))
            · intro v1 v2
              simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
                (ih2 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                  (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                  (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                  (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))
          · rcases hLookup with ⟨y1, y2, hLook1, hLook2, hIn⟩
            simp [cseExp, hs, hLook1, hLook2, hSvEq']
            exact ih2 (y1, sv) (y2, sv) (xs := xs)
              (eq_or (v1 := y1) (v2 := y2) (s := sv) (G := G) hEq)
              (xs_known (v1 := y1) (v2 := y2) (s := sv) (xs := xs) (G := G) hXs hIn)
      | SBase b =>
          simp [cseExp, hs, hSvEq']
          apply Closed.ExpEquiv.EqCase (G := mkG xs) (v := x1.1) (v' := x2.1)
          · exact hXg
          · intro v1 v2
            simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
              (ih1 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))
          · intro v1 v2
            simpa [mkG_cons, mkXs1_cons, mkXs2_cons, cseExp, length_mkXs2] using
              (ih2 (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
                (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
                (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEq)
                (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))

theorem cseProg_wf :
    ∀ {G : List ((var1 × SVal) × (var2 × SVal))}
      {pr1 : Closed.Prog (var1 × SVal)} {pr2 : Closed.Prog (var2 × SVal)},
      Closed.ProgEquiv G pr1 pr2 →
      ∀ {xs : List (SVal × (var1 × var2))},
        (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → sv1 = sv2) →
        (∀ x1 sv1 x2 sv2, ((x1, sv1), (x2, sv2)) ∈ G → (sv1, (x1, x2)) ∈ xs) →
        Closed.ProgEquiv (mkG xs) (cseProg pr1 (mkXs1 xs)) (cseProg pr2 (mkXs2 xs)) := by
  intro G pr1 pr2 hEq
  induction hEq with
  | EqBody G e1 e2 hEq =>
      intro xs hEqSv hXs
      simpa [cseProg] using Closed.ProgEquiv.EqBody (G := mkG xs)
        (e1 := cseExp e1 (mkXs1 xs))
        (e2 := cseExp e2 (mkXs2 xs))
        (cseExp_wf (G := G) (e1 := e1) (e2 := e2) hEq (xs := xs) hEqSv hXs)
  | EqAbs G f1 f2 pr1 pr2 hEqF hEqPr ih =>
      intro xs hEqSv hXs
      simp [cseProg]
      apply Closed.ProgEquiv.EqAbs (G := mkG xs)
      · intro F1 F2 v1 v2
        simpa [cseProg, cseExp, mkG_cons, mkXs1_cons, mkXs2_cons, length_mkXs2] using
          (cseExp_wf
            (G := ((F1, .SVar (Nat.succ (mkXs1 xs).length)), (F2, .SVar (Nat.succ (mkXs1 xs).length))) ::
                  ((v1, .SVar (mkXs1 xs).length), (v2, .SVar (mkXs1 xs).length)) :: G)
            (e1 := f1 (F1, .SVar (Nat.succ (mkXs1 xs).length)) (v1, .SVar (mkXs1 xs).length))
            (e2 := f2 (F2, .SVar (Nat.succ (mkXs1 xs).length)) (v2, .SVar (mkXs1 xs).length))
            (hEqF (F1, .SVar (Nat.succ (mkXs1 xs).length)) (F2, .SVar (Nat.succ (mkXs1 xs).length))
              (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length))
            (xs := (.SVar (Nat.succ (mkXs1 xs).length), (F1, F2)) ::
              (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
            (eq_orA (F1 := F1) (v1 := v1) (F2 := F2) (v2 := v2)
              (sF := .SVar (Nat.succ (mkXs1 xs).length))
              (s := .SVar (mkXs1 xs).length) (G := G) hEqSv)
            (xs_orA (F1 := F1) (v1 := v1) (F2 := F2) (v2 := v2)
              (sF := .SVar (Nat.succ (mkXs1 xs).length))
              (s := .SVar (mkXs1 xs).length)
              (xs := xs) (G := G) hXs))
      · intro v1 v2
        simpa [cseProg, mkG_cons, mkXs1_cons, mkXs2_cons] using
          (ih (v1, .SVar (mkXs1 xs).length) (v2, .SVar (mkXs1 xs).length)
            (xs := (.SVar (mkXs1 xs).length, (v1, v2)) :: xs)
            (eq_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (G := G) hEqSv)
            (xs_or (v1 := v1) (v2 := v2) (s := .SVar (mkXs1 xs).length) (xs := xs) (G := G) hXs))

end WfHelpers

theorem CseProg_wf :
    ∀ (Pr : Closed.ProgClosed),
      Closed.ProgWf Pr →
      Closed.ProgWf (CseProg Pr) := by
  intro Pr hWf var1 var2
  have hBase :
      Closed.ProgEquiv
        (var1 := var1 × SVal) (var2 := var2 × SVal)
        []
        (Pr (var1 × SVal))
        (Pr (var2 × SVal)) := hWf (var1 × SVal) (var2 × SVal)
  simpa [CseProg, cseProg, mkG, mkXs1, mkXs2] using
    (cseProg_wf (var1 := var1) (var2 := var2) (G := [])
      (pr1 := Pr (var1 × SVal))
      (pr2 := Pr (var2 × SVal))
      hBase
      (xs := [])
      (by
        intro x1 sv1 x2 sv2 hIn
        simpa using hIn)
      (by
        intro x1 sv1 x2 sv2 hIn
        simpa using hIn))

-- Placeholder theorem surface.
axiom CseProg_correct :
  ∀ (Pr : Closed.ProgClosed) (r : Closed.Result),
    Closed.EvalPr [] (Pr Closed.Val) r →
      Closed.EvalPr [] (CseProg Pr Closed.Val) r

end LeanCompiler.Untyped.CSE
