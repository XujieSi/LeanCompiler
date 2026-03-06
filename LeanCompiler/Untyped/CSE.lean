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
termination_by structural e => e

@[simp] theorem cseExp_halt {var : Type} (x : var × SVal) (xs : List (var × SVal)) :
    cseExp (.EHalt x) xs = .EHalt x.1 := rfl

@[simp] theorem cseExp_uncaught {var : Type} (x : var × SVal) (xs : List (var × SVal)) :
    cseExp (.EUncaught x) xs = .EUncaught x.1 := rfl

@[simp] theorem cseExp_call {var : Type} (f x : var × SVal) (xs : List (var × SVal)) :
    cseExp (.Call f x) xs = .Call f.1 x.1 := rfl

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
  | .EBody e, xs => .EBody (cseExp e xs)
termination_by structural pr => pr

@[simp] theorem cseProg_abs {var : Type}
    (e : (var × SVal) → (var × SVal) → Closed.Exp (var × SVal))
    (pr' : (var × SVal) → Closed.Prog (var × SVal))
    (xs : List (var × SVal)) :
    cseProg (.Abs e pr') xs =
      .Abs
        (fun F x =>
          let x' : var × SVal := (x, .SVar xs.length)
          let F' : var × SVal := (F, .SVar (Nat.succ xs.length))
          cseExp (e F' x') (F' :: x' :: xs))
        (fun f =>
          let f' : var × SVal := (f, .SVar xs.length)
          cseProg (pr' f') (f' :: xs)) := rfl

@[simp] theorem cseProg_body {var : Type}
    (e : Closed.Exp (var × SVal))
    (xs : List (var × SVal)) :
    cseProg (.EBody e) xs = .EBody (cseExp e xs) := rfl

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

section CorrectnessHelpers

@[simp] def seval : List Closed.Val → SVal → Option Closed.Val
  | vs, .SVar n => Closed.lookupRev? vs n
  | _vs, .SUnit => some .VUnit
  | vs, .SPair sv1 sv2 =>
      match seval vs sv1, seval vs sv2 with
      | some v1, some v2 => some (.VPair v1 v2)
      | _, _ => none
  | vs, .SInl sv =>
      match seval vs sv with
      | some v => some (.VInl v)
      | none => none
  | vs, .SInr sv =>
      match seval vs sv with
      | some v => some (.VInr v)
      | none => none
  | _vs, .SBase b => some (.VBase b)

def EnvExtends (vs vs' : List Closed.Val) : Prop :=
  ∀ n v, Closed.lookupRev? vs n = some v → Closed.lookupRev? vs' n = some v

theorem lookupRev?_cons_preserves :
    ∀ {vs : List Closed.Val} {n : Nat} {v x : Closed.Val},
      Closed.lookupRev? vs n = some v →
      Closed.lookupRev? (x :: vs) n = some v := by
  intro vs n v x hLookup
  have hLt : n < vs.length := Closed.lookupRev?_some_lt hLookup
  simpa [Closed.lookupRev?, Nat.ne_of_lt hLt] using hLookup

theorem envExtends_cons :
    ∀ (x : Closed.Val) (vs : List Closed.Val),
      EnvExtends vs (x :: vs) := by
  intro x vs n v hLookup
  exact lookupRev?_cons_preserves hLookup

theorem seval_monotone :
    ∀ {vs vs' : List Closed.Val} {sv : SVal} {v : Closed.Val},
      EnvExtends vs vs' →
      seval vs sv = some v →
      seval vs' sv = some v := by
  intro vs vs' sv
  induction sv generalizing vs vs' with
  | SVar n =>
      intro v hExt hSe
      exact hExt n v hSe
  | SUnit =>
      intro v _hExt hSe
      simpa [seval] using hSe
  | SPair sv1 sv2 ih1 ih2 =>
      intro v hExt hSe
      rcases h1 : seval vs sv1 with _ | v1 <;>
        rcases h2 : seval vs sv2 with _ | v2 <;>
        simp [seval, h1, h2] at hSe
      case some.some =>
        cases hSe
        have h1' : seval vs' sv1 = some v1 := ih1 hExt h1
        have h2' : seval vs' sv2 = some v2 := ih2 hExt h2
        simpa [seval, h1', h2']
  | SInl sv ih =>
      intro v hExt hSe
      rcases h1 : seval vs sv with _ | v1 <;> simp [seval, h1] at hSe
      case some =>
        cases hSe
        have h1' : seval vs' sv = some v1 := ih hExt h1
        simpa [seval, h1']
  | SInr sv ih =>
      intro v hExt hSe
      rcases h1 : seval vs sv with _ | v1 <;> simp [seval, h1] at hSe
      case some =>
        cases hSe
        have h1' : seval vs' sv = some v1 := ih hExt h1
        simpa [seval, h1']
  | SBase b =>
      intro v _hExt hSe
      simpa [seval] using hSe

theorem seval_cons_monotone :
    ∀ {vs : List Closed.Val} {sv : SVal} {v x : Closed.Val},
      seval vs sv = some v →
      seval (x :: vs) sv = some v := by
  intro vs sv v x hSe
  exact seval_monotone (vs := vs) (vs' := x :: vs) (sv := sv) (v := v)
    (envExtends_cons x vs) hSe

theorem seval_push :
    ∀ (x : Closed.Val) (xs : List (Closed.Val × SVal)),
      seval (x :: xs.map Prod.fst) (.SVar xs.length) = some x := by
  intro x xs
  simp [seval, Closed.lookupRev?, List.length_map]

theorem seval_push2 :
    ∀ (x y : Closed.Val) (xs : List (Closed.Val × SVal)),
      seval (x :: y :: xs.map Prod.fst) (.SVar (Nat.succ xs.length)) = some x := by
  intro x y xs
  simp [seval, Closed.lookupRev?, List.length_map]

theorem lookup_correct :
    ∀ (sv : SVal)
      (vs : List Closed.Val)
      (G : List (Closed.Val × (Closed.Val × SVal)))
      (xs : List (Closed.Val × SVal)),
      (∀ x1 sv0 x2, (x1, (x2, sv0)) ∈ G → x1 = x2) →
      (∀ x1 sv0 x2, (x1, (x2, sv0)) ∈ G → seval vs sv0 = some x1) →
      (∀ x sv0, (x, sv0) ∈ xs → (x, (x, sv0)) ∈ G) →
      match lookup sv xs with
      | some x' => seval vs sv = some x' ∧ (x', (x', sv)) ∈ G
      | none => True := by
  intro sv vs G xs hEqVal hSe hInc
  induction xs with
  | nil =>
      simp [lookup]
  | cons x xs ih =>
      rcases x with ⟨xv, sv'⟩
      by_cases hEq : sv' = sv
      · simp [lookup, hEq]
        have hInG' : (xv, (xv, sv')) ∈ G := hInc xv sv' (by simp)
        have hSe' : seval vs sv' = some xv := hSe xv sv' xv hInG'
        have hSeV : seval vs sv = some xv := by simpa [hEq] using hSe'
        have hInG : (xv, (xv, sv)) ∈ G := by simpa [hEq] using hInG'
        exact And.intro hSeV hInG
      · simp [lookup, hEq]
        apply ih
        intro x0 sv0 hIn
        exact hInc x0 sv0 (by simp [hIn])

theorem lookup_correct_some :
    ∀ {sv : SVal}
      {vs : List Closed.Val}
      {G : List (Closed.Val × (Closed.Val × SVal))}
      {xs : List (Closed.Val × SVal)}
      {x : Closed.Val},
      (∀ x1 sv0 x2, (x1, (x2, sv0)) ∈ G → x1 = x2) →
      (∀ x1 sv0 x2, (x1, (x2, sv0)) ∈ G → seval vs sv0 = some x1) →
      (∀ x0 sv0, (x0, sv0) ∈ xs → (x0, (x0, sv0)) ∈ G) →
      lookup sv xs = some x →
      seval vs sv = some x ∧ (x, (x, sv)) ∈ G := by
  intro sv vs G xs x hEq hSe hInc hLookup
  have hCorr := lookup_correct sv vs G xs hEq hSe hInc
  simpa [hLookup] using hCorr

theorem lookup_correct_none :
    ∀ {sv : SVal}
      {vs : List Closed.Val}
      {G : List (Closed.Val × (Closed.Val × SVal))}
      {xs : List (Closed.Val × SVal)},
      (∀ x1 sv0 x2, (x1, (x2, sv0)) ∈ G → x1 = x2) →
      (∀ x1 sv0 x2, (x1, (x2, sv0)) ∈ G → seval vs sv0 = some x1) →
      (∀ x0 sv0, (x0, sv0) ∈ xs → (x0, (x0, sv0)) ∈ G) →
      lookup sv xs = none →
      True := by
  intro sv vs G xs hEq hSe hInc hLookup
  have hCorr := lookup_correct sv vs G xs hEq hSe hInc
  simpa [hLookup] using hCorr

theorem lookup_some_eq_of_seval :
    ∀ {sv : SVal}
      {vs : List Closed.Val}
      {G : List (Closed.Val × (Closed.Val × SVal))}
      {xs : List (Closed.Val × SVal)}
      {x v : Closed.Val},
      (∀ x1 sv0 x2, (x1, (x2, sv0)) ∈ G → x1 = x2) →
      (∀ x1 sv0 x2, (x1, (x2, sv0)) ∈ G → seval vs sv0 = some x1) →
      (∀ x0 sv0, (x0, sv0) ∈ xs → (x0, (x0, sv0)) ∈ G) →
      lookup sv xs = some x →
      seval vs sv = some v →
      x = v := by
  intro sv vs G xs x v hEq hSe hInc hLookup hSev
  have hSome := lookup_correct_some
    (sv := sv) (vs := vs) (G := G) (xs := xs) (x := x)
    hEq hSe hInc hLookup
  rcases hSome with ⟨hSeX, _hIn⟩
  rw [hSeX] at hSev
  exact Option.some.inj hSev

theorem eq_push :
    ∀ (v0 : Closed.Val)
      (s : SVal)
      (G : List (Closed.Val × (Closed.Val × SVal))),
      (∀ x1 sv x2, (x1, (x2, sv)) ∈ G → x1 = x2) →
      (∀ x1 sv x2, (x1, (x2, sv)) ∈ ((v0, (v0, s)) :: G) → x1 = x2) := by
  intro v0 s G hEq x1 sv x2 hIn
  simp at hIn
  rcases hIn with hHead | hTail
  · rcases hHead with ⟨hx1, hRest⟩
    rcases hRest with ⟨hx2, _hsv⟩
    simpa [hx1, hx2]
  · exact hEq x1 sv x2 hTail

theorem inc_push :
    ∀ (v0 : Closed.Val)
      (s : SVal)
      (G : List (Closed.Val × (Closed.Val × SVal)))
      (xs : List (Closed.Val × SVal)),
      (∀ x sv, (x, sv) ∈ xs → (x, (x, sv)) ∈ G) →
      (∀ x sv, (x, sv) ∈ ((v0, s) :: xs) → (x, (x, sv)) ∈ ((v0, (v0, s)) :: G)) := by
  intro v0 s G xs hInc x sv hIn
  simp at hIn
  rcases hIn with hHead | hTail
  · rcases hHead with ⟨hx, hsv⟩
    simpa [hx, hsv]
  · exact List.mem_cons_of_mem _ (hInc x sv hTail)

theorem seval_push' :
    ∀ (s : SVal)
      (v0 : Closed.Val)
      (xs : List (Closed.Val × SVal))
      (G : List (Closed.Val × (Closed.Val × SVal))),
      seval (((v0, s) :: xs).map Prod.fst) s = some v0 →
      (∀ x1 sv x2, (x1, (x2, sv)) ∈ G → seval (xs.map Prod.fst) sv = some x1) →
      (∀ x1 sv x2, (x1, (x2, sv)) ∈ ((v0, (v0, s)) :: G) →
        seval (((v0, s) :: xs).map Prod.fst) sv = some x1) := by
  intro s v0 xs G hSelf hAll x1 sv x2 hIn
  simp at hIn
  rcases hIn with hHead | hTail
  · rcases hHead with ⟨hx1, hRest⟩
    rcases hRest with ⟨hx2, hsv⟩
    subst hx1
    subst hx2
    subst hsv
    simpa using hSelf
  · have hTailSe : seval (xs.map Prod.fst) sv = some x1 := hAll x1 sv x2 hTail
    have hLift : seval (v0 :: xs.map Prod.fst) sv = some x1 :=
      seval_cons_monotone (x := v0) hTailSe
    simpa using hLift

theorem seval_push'' :
    ∀ (G : List (Closed.Val × (Closed.Val × SVal)))
      (xs : List (Closed.Val × SVal))
      (s : SVal)
      (v : Closed.Val),
      (∀ x1 sv x2, (x1, (x2, sv)) ∈ G → seval (xs.map Prod.fst) sv = some x1) →
      seval (xs.map Prod.fst) s = some v →
      (∀ x1 sv x2, (x1, (x2, sv)) ∈ ((v, (v, s)) :: G) → seval (xs.map Prod.fst) sv = some x1) := by
  intro G xs s v hAll hS x1 sv x2 hIn
  simp at hIn
  rcases hIn with hHead | hTail
  · rcases hHead with ⟨hx1, hRest⟩
    rcases hRest with ⟨hx2, hsv⟩
    subst hx1
    subst hx2
    subst hsv
    simpa using hS
  · exact hAll x1 sv x2 hTail

theorem sevalA_push :
    ∀ (G : List (Closed.Val × (Closed.Val × SVal)))
      (xs : List (Closed.Val × SVal))
      (s : SVal)
      (v : Closed.Val)
      (sF : SVal)
      (F : Closed.Val),
      (∀ x1 sv x2, (x1, (x2, sv)) ∈ G → seval (xs.map Prod.fst) sv = some x1) →
      seval (xs.map Prod.fst) s = some v →
      seval (xs.map Prod.fst) sF = some F →
      (∀ x1 sv x2, (x1, (x2, sv)) ∈ ((F, (F, sF)) :: (v, (v, s)) :: G) →
        seval (xs.map Prod.fst) sv = some x1) := by
  intro G xs s v sF F hAll hS hSF x1 sv x2 hIn
  simp at hIn
  rcases hIn with hHeadF | hRest
  · rcases hHeadF with ⟨hx1, hRestF⟩
    rcases hRestF with ⟨hx2, hsv⟩
    subst hx1
    subst hx2
    subst hsv
    simpa using hSF
  · rcases hRest with hHeadV | hTail
    · rcases hHeadV with ⟨hx1, hRestV⟩
      rcases hRestV with ⟨hx2, hsv⟩
      subst hx1
      subst hx2
      subst hsv
      simpa using hS
    · exact hAll x1 sv x2 hTail

theorem inc_push' :
    ∀ (v : Closed.Val)
      (s : SVal)
      (G : List (Closed.Val × (Closed.Val × SVal)))
      (xs : List (Closed.Val × SVal)),
      (∀ x sv, (x, sv) ∈ xs → (x, (x, sv)) ∈ G) →
      (∀ x sv, (x, sv) ∈ xs → (x, (x, sv)) ∈ ((v, (v, s)) :: G)) := by
  intro v s G xs hInc x sv hIn
  exact List.mem_cons_of_mem _ (hInc x sv hIn)

def EqInv (G : List (Closed.Val × (Closed.Val × SVal))) : Prop :=
  ∀ x1 sv x2, (x1, (x2, sv)) ∈ G → x1 = x2

def SeInv (G : List (Closed.Val × (Closed.Val × SVal))) (vs : List Closed.Val) : Prop :=
  ∀ x1 sv x2, (x1, (x2, sv)) ∈ G → seval vs sv = some x1

def XsInv (G : List (Closed.Val × (Closed.Val × SVal))) (xs : List (Closed.Val × SVal)) : Prop :=
  ∀ x sv, (x, sv) ∈ xs → (x, (x, sv)) ∈ G

def ClosInv (s1 s2 : Closed.Closures) : Prop :=
  ∀ l f1, Closed.lookupRev? s1 l = some f1 →
    ∃ (f2 : (Closed.Val × SVal) → (Closed.Val × SVal) → Closed.Exp (Closed.Val × SVal))
      (G' : List (Closed.Val × (Closed.Val × SVal)))
      (xs' : List (Closed.Val × SVal)),
      (∀ F1 F2 x1 x2,
        Closed.ExpEquiv
          ((F1, F2) :: (x1, x2) :: G')
          (f1 F1 x1) (f2 F2 x2)) ∧
      Closed.lookupRev? s2 l =
        some (fun F x =>
          cseExp
            (f2 (F, .SVar (Nat.succ xs'.length)) (x, .SVar xs'.length))
            ((F, .SVar (Nat.succ xs'.length)) :: (x, .SVar xs'.length) :: xs')) ∧
      EqInv G' ∧
      SeInv G' (xs'.map Prod.fst) ∧
      XsInv G' xs'

theorem eqInv_nil : EqInv ([] : List (Closed.Val × (Closed.Val × SVal))) := by
  intro x1 sv x2 hIn
  cases hIn

theorem seInv_nil (vs : List Closed.Val) :
    SeInv ([] : List (Closed.Val × (Closed.Val × SVal))) vs := by
  intro x1 sv x2 hIn
  cases hIn

theorem xsInv_nil :
    XsInv ([] : List (Closed.Val × (Closed.Val × SVal))) ([] : List (Closed.Val × SVal)) := by
  intro x sv hIn
  cases hIn

theorem closInv_nil : ClosInv ([] : Closed.Closures) ([] : Closed.Closures) := by
  intro l f hLookup
  simp [Closed.lookupRev?] at hLookup

theorem eqInv_push :
    ∀ {G : List (Closed.Val × (Closed.Val × SVal))}
      {v : Closed.Val} {s : SVal},
      EqInv G →
      EqInv ((v, (v, s)) :: G) := by
  intro G v s hEq
  exact eq_push v s G hEq

theorem seInv_push :
    ∀ {G : List (Closed.Val × (Closed.Val × SVal))}
      {xs : List (Closed.Val × SVal)}
      {v : Closed.Val} {s : SVal},
      SeInv G (xs.map Prod.fst) →
      seval ((v, s) :: xs |>.map Prod.fst) s = some v →
      SeInv ((v, (v, s)) :: G) (((v, s) :: xs).map Prod.fst) := by
  intro G xs v s hSe hSelf
  exact seval_push' s v xs G hSelf hSe

theorem xsInv_push :
    ∀ {G : List (Closed.Val × (Closed.Val × SVal))}
      {xs : List (Closed.Val × SVal)}
      {v : Closed.Val} {s : SVal},
      XsInv G xs →
      XsInv ((v, (v, s)) :: G) ((v, s) :: xs) := by
  intro G xs v s hXs
  exact inc_push v s G xs hXs

theorem eqInv_push2 :
    ∀ {G : List (Closed.Val × (Closed.Val × SVal))}
      {v F : Closed.Val} {s sF : SVal},
      EqInv G →
      EqInv ((F, (F, sF)) :: (v, (v, s)) :: G) := by
  intro G v F s sF hEq
  exact eq_push F sF ((v, (v, s)) :: G) (eq_push v s G hEq)

theorem seInv_push2 :
    ∀ {G : List (Closed.Val × (Closed.Val × SVal))}
      {xs : List (Closed.Val × SVal)}
      {v F : Closed.Val} {s sF : SVal},
      SeInv G (xs.map Prod.fst) →
      seval (((v, s) :: xs).map Prod.fst) s = some v →
      seval (((F, sF) :: (v, s) :: xs).map Prod.fst) sF = some F →
      SeInv ((F, (F, sF)) :: (v, (v, s)) :: G) (((F, sF) :: (v, s) :: xs).map Prod.fst) := by
  intro G xs v F s sF hSe hSv hSF
  have hSe1 : SeInv ((v, (v, s)) :: G) (((v, s) :: xs).map Prod.fst) := by
    exact seval_push' s v xs G hSv hSe
  exact seval_push' sF F ((v, s) :: xs) ((v, (v, s)) :: G) hSF hSe1

theorem xsInv_push2 :
    ∀ {G : List (Closed.Val × (Closed.Val × SVal))}
      {xs : List (Closed.Val × SVal)}
      {v F : Closed.Val} {s sF : SVal},
      XsInv G xs →
      XsInv ((F, (F, sF)) :: (v, (v, s)) :: G) ((F, sF) :: (v, s) :: xs) := by
  intro G xs v F s sF hXs
  have hXs1 : XsInv ((v, (v, s)) :: G) ((v, s) :: xs) := by
    exact inc_push v s G xs hXs
  exact inc_push F sF ((v, (v, s)) :: G) ((v, s) :: xs) hXs1

theorem lookupRev?_cons_eq_length :
    ∀ {α : Type} (x : α) (xs : List α),
      Closed.lookupRev? (x :: xs) xs.length = some x := by
  intro α x xs
  simp [Closed.lookupRev?]

theorem lookupRev?_cons_ne_length :
    ∀ {α : Type} {x : α} {xs : List α} {n : Nat},
      n ≠ xs.length →
      Closed.lookupRev? (x :: xs) n = Closed.lookupRev? xs n := by
  intro α x xs n hNe
  simp [Closed.lookupRev?, hNe]

theorem closInv_cons :
    ∀ {s1 s2 : Closed.Closures}
      {f1 : Closed.Closure}
      {f2 : (Closed.Val × SVal) → (Closed.Val × SVal) → Closed.Exp (Closed.Val × SVal)}
      {G0 : List (Closed.Val × (Closed.Val × SVal))}
      {xs0 : List (Closed.Val × SVal)},
      ClosInv s1 s2 →
      s1.length = s2.length →
      (∀ F1 F2 x1 x2,
        Closed.ExpEquiv
          ((F1, F2) :: (x1, x2) :: G0)
          (f1 F1 x1) (f2 F2 x2)) →
      EqInv G0 →
      SeInv G0 (xs0.map Prod.fst) →
      XsInv G0 xs0 →
      ClosInv
        (f1 :: s1)
        ((fun F x =>
          cseExp
            (f2 (F, .SVar (Nat.succ xs0.length)) (x, .SVar xs0.length))
            ((F, .SVar (Nat.succ xs0.length)) :: (x, .SVar xs0.length) :: xs0)) :: s2) := by
  intro s1 s2 f1 f2 G0 xs0 hClos hLen hEqTop hEqInv0 hSeInv0 hXsInv0 l g1 hLookup
  by_cases hTop : l = s1.length
  · have hg1 : f1 = g1 := by
      rw [hTop] at hLookup
      simpa [lookupRev?_cons_eq_length] using hLookup
    subst hg1
    refine ⟨f2, G0, xs0, ?_, ?_, ?_, ?_, ?_⟩
    · exact hEqTop
    · rw [hTop, hLen]
      simp [Closed.lookupRev?]
    · exact hEqInv0
    · exact hSeInv0
    · exact hXsInv0
  · have hLookupOld : Closed.lookupRev? s1 l = some g1 := by
      simpa [Closed.lookupRev?, hTop] using hLookup
    rcases hClos l g1 hLookupOld with ⟨f2', G', xs', hEq', hLookup', hEqInv', hSeInv', hXsInv'⟩
    refine ⟨f2', G', xs', hEq', ?_, hEqInv', hSeInv', hXsInv'⟩
    have hTop2 : l ≠ s2.length := by
      intro hEq2
      exact hTop (hEq2.trans hLen.symm)
    calc
      Closed.lookupRev?
        ((fun F x =>
          cseExp
            (f2 (F, .SVar (Nat.succ xs0.length)) (x, .SVar xs0.length))
            ((F, .SVar (Nat.succ xs0.length)) :: (x, .SVar xs0.length) :: xs0)) :: s2)
        l
          = Closed.lookupRev? s2 l := by
            exact lookupRev?_cons_ne_length (x := (fun F x =>
              cseExp
                (f2 (F, .SVar (Nat.succ xs0.length)) (x, .SVar xs0.length))
                ((F, .SVar (Nat.succ xs0.length)) :: (x, .SVar xs0.length) :: xs0)))
              (xs := s2) (n := l) hTop2
      _ = some (fun F x =>
            cseExp
              (f2' (F, .SVar (Nat.succ xs'.length)) (x, .SVar xs'.length))
              ((F, .SVar (Nat.succ xs'.length)) :: (x, .SVar xs'.length) :: xs')) := hLookup'

theorem cseExp_eval_halt :
    ∀ {s : Closed.Closures} {h : Closed.Heap}
      {v1 : Closed.Val} {v2 : Closed.Val × SVal}
      {xs : List (Closed.Val × SVal)},
      v1 = v2.1 →
      Closed.Eval s h (cseExp (.EHalt v2) xs) (.Ans v1) := by
  intro s h v1 v2 xs hv
  subst hv
  simpa [cseExp] using (Closed.Eval.EvalHalt (s := s) (h := h) (v := v2.1))

theorem cseExp_eval_uncaught :
    ∀ {s : Closed.Closures} {h : Closed.Heap}
      {v1 : Closed.Val} {v2 : Closed.Val × SVal}
      {xs : List (Closed.Val × SVal)},
      v1 = v2.1 →
      Closed.Eval s h (cseExp (.EUncaught v2) xs) (.Ex v1) := by
  intro s h v1 v2 xs hv
  subst hv
  simpa [cseExp] using (Closed.Eval.EvalUncaught (s := s) (h := h) (v := v2.1))

theorem cseExp_eval_call_of_lookup :
    ∀ {s : Closed.Closures} {h : Closed.Heap}
      {l : Nat} {f : Closed.Closure}
      {fv xv : Closed.Val × SVal}
      {xs : List (Closed.Val × SVal)} {r : Closed.Result},
      fv.1 = .VCont l →
      Closed.lookupRev? s l = some f →
      Closed.Eval s h (f (.VCont l) xv.1) r →
      Closed.Eval s h (cseExp (.Call fv xv) xs) r := by
  intro s h l f fv xv xs r hF hLookup hBody
  rcases fv with ⟨fv1, svf⟩
  simp at hF
  subst hF
  simpa [cseExp] using
    (Closed.Eval.EvalApp (s := s) (h1 := h) (l := l) (v := xv.1) (f := f) (r := r) hLookup hBody)

theorem cseExp_correct_call :
    ∀ {s1 s2 : Closed.Closures} {h : Closed.Heap}
      {l : Nat} {v : Closed.Val} {f : Closed.Closure} {r : Closed.Result}
      {G : List (Closed.Val × (Closed.Val × SVal))}
      {e2 : Closed.Exp (Closed.Val × SVal)} {xs : List (Closed.Val × SVal)},
      Closed.lookupRev? s1 l = some f →
      Closed.Eval s1 h (f (.VCont l) v) r →
      Closed.ExpEquiv G (.Call (.VCont l) v) e2 →
      EqInv G →
      SeInv G (xs.map Prod.fst) →
      XsInv G xs →
      ClosInv s1 s2 →
      s2.length = s1.length →
      (∀ {G' : List (Closed.Val × (Closed.Val × SVal))}
         {e2' : Closed.Exp (Closed.Val × SVal)}
         {xs' : List (Closed.Val × SVal)},
         Closed.ExpEquiv G' (f (.VCont l) v) e2' →
         EqInv G' →
         SeInv G' (xs'.map Prod.fst) →
         XsInv G' xs' →
         ClosInv s1 s2 →
         s2.length = s1.length →
         Closed.Eval s2 h (cseExp e2' xs') r) →
      Closed.Eval s2 h (cseExp e2 xs) r := by
  intro s1 s2 h l v f r G e2 xs hLookup hBody hEq hEqInv hSeInv hXsInv hClos hLen hRec
  cases hEq with
  | EqApp _ _ _ f2 x2 hF hX =>
      have hFVal : (.VCont l) = f2.1 := hEqInv _ _ _ hF
      have hXVal : v = x2.1 := hEqInv _ _ _ hX
      rcases hClos l f hLookup with ⟨f2', G', xs', hEqF, hLookup2, hEqInv', hSeInv', hXsInv'⟩
      let sVal : SVal := .SVar xs'.length
      let sFVal : SVal := .SVar (Nat.succ xs'.length)
      let pairX : Closed.Val × SVal := (v, sVal)
      let pairF : Closed.Val × SVal := (.VCont l, sFVal)
      have hEqBody :
          Closed.ExpEquiv
            ((.VCont l, pairF) :: (v, pairX) :: G')
            (f (.VCont l) v)
            (f2' pairF pairX) := by
        simpa [pairF, pairX, sFVal, sVal] using
          (hEqF (.VCont l) pairF v pairX)
      have hEqInvExt : EqInv ((.VCont l, pairF) :: (v, pairX) :: G') := by
        simpa [pairF, pairX, sFVal, sVal] using
          (eqInv_push2 (G := G') (v := v) (F := .VCont l) (s := sVal) (sF := sFVal) hEqInv')
      have hSeV : seval ((pairX :: xs').map Prod.fst) sVal = some v := by
        simpa [pairX, sVal] using (seval_push v xs')
      have hSeF : seval ((pairF :: pairX :: xs').map Prod.fst) sFVal = some (.VCont l) := by
        simpa [pairF, pairX, sFVal, sVal] using
          (seval_push2 (.VCont l) v xs')
      have hSeInvExt :
          SeInv ((.VCont l, pairF) :: (v, pairX) :: G') ((pairF :: pairX :: xs').map Prod.fst) := by
        simpa [pairF, pairX, sFVal, sVal] using
          (seInv_push2 (G := G') (xs := xs') (v := v) (F := .VCont l)
            (s := sVal) (sF := sFVal) hSeInv' hSeV hSeF)
      have hXsInvExt : XsInv ((.VCont l, pairF) :: (v, pairX) :: G') (pairF :: pairX :: xs') := by
        simpa [pairF, pairX, sFVal, sVal] using
          (xsInv_push2 (G := G') (xs := xs') (v := v) (F := .VCont l)
            (s := sVal) (sF := sFVal) hXsInv')
      have hBody2 : Closed.Eval s2 h (cseExp (f2' pairF pairX) (pairF :: pairX :: xs')) r := by
        exact hRec hEqBody hEqInvExt hSeInvExt hXsInvExt hClos hLen
      let g2 : Closed.Closure := fun F x =>
        cseExp
          (f2' (F, sFVal) (x, sVal))
          ((F, sFVal) :: (x, sVal) :: xs')
      have hLookup2' : Closed.lookupRev? s2 l = some g2 := by
        simpa [g2, sFVal, sVal] using hLookup2
      have hBody2' : Closed.Eval s2 h (g2 (.VCont l) v) r := by
        simpa [g2, pairF, pairX, sFVal, sVal] using hBody2
      have hCall2 :
          Closed.Eval s2 h (.Call (.VCont l) v) r := by
        exact Closed.Eval.EvalApp
          (s := s2) (h1 := h) (l := l) (v := v) (f := g2) (r := r)
          hLookup2' hBody2'
      simpa [cseExp, hFVal, hXVal] using hCall2

theorem csePrimop_correct1 :
    ∀ {h p1 h' v},
      Closed.EvalP h p1 h' v →
      ∀ {G p2},
        Closed.PrimopEquiv (var1 := Closed.Val) (var2 := Closed.Val × SVal) G p1 p2 →
        (∀ x1 sv x2, (x1, (x2, sv)) ∈ G → x1 = x2) →
        Closed.EvalP h (csePrimop p2).1 h' v := by
  intro h p1 h' v hEval G p2 hEq hEqVal
  cases hEval with
  | EvalUnit =>
      cases hEq with
      | EqUnit =>
          simpa [csePrimop] using (Closed.EvalP.EvalUnit h)
  | EvalPair v1 v2 =>
      cases hEq with
      | EqPair =>
          rename_i x' y' hX hY
          have hx : v1 = x'.1 := hEqVal _ _ _ hX
          have hy : v2 = y'.1 := hEqVal _ _ _ hY
          subst hx
          subst hy
          simpa [csePrimop] using (Closed.EvalP.EvalPair h x'.1 y'.1)
  | EvalFst =>
      cases hEq with
      | EqFst =>
          rename_i v2 v' hX
          have hv : (.VPair v v2) = v'.1 := hEqVal _ _ _ hX
          simpa [csePrimop, hv] using (Closed.EvalP.EvalFst h v v2)
  | EvalSnd v1 =>
      cases hEq with
      | EqSnd _ v' hX =>
          have hv : (.VPair v1 v) = v'.1 := hEqVal _ _ _ hX
          simpa [csePrimop, hv] using (Closed.EvalP.EvalSnd h v1 v)
  | EvalInl v =>
      cases hEq with
      | EqInl _ v' hX =>
          have hv : v = v'.1 := hEqVal _ _ _ hX
          simpa [csePrimop, hv] using (Closed.EvalP.EvalInl h v)
  | EvalInr v =>
      cases hEq with
      | EqInr _ v' hX =>
          have hv : v = v'.1 := hEqVal _ _ _ hX
          simpa [csePrimop, hv] using (Closed.EvalP.EvalInr h v)
  | EvalNew v =>
      cases hEq with
      | EqNew _ v' hX =>
          have hv : v = v'.1 := hEqVal _ _ _ hX
          simpa [csePrimop, hv] using (Closed.EvalP.EvalNew h v)
  | EvalRead r v hLookup =>
      cases hEq with
      | EqRead _ v' hX =>
          have hv : (.VRef r) = v'.1 := hEqVal _ _ _ hX
          simpa [csePrimop, hv] using (Closed.EvalP.EvalRead h r v hLookup)
  | EvalWrite r v =>
      cases hEq with
      | EqWrite _ _ v1' v2' hX hY =>
          have hv1 : (.VRef r) = v1'.1 := hEqVal _ _ _ hX
          have hv2 : v = v2'.1 := hEqVal _ _ _ hY
          simpa [csePrimop, hv1, hv2] using (Closed.EvalP.EvalWrite h r v)
  | EvalConst b =>
      cases hEq with
      | EqConst =>
          simpa [csePrimop] using (Closed.EvalP.EvalConst h b)
  | EvalEqT b =>
      cases hEq with
      | EqEq _ _ v1' v2' hX hY =>
          have hv1 : (.VBase b) = v1'.1 := hEqVal _ _ _ hX
          have hv2 : (.VBase b) = v2'.1 := hEqVal _ _ _ hY
          simpa [csePrimop, hv1.symm, hv2.symm] using (Closed.EvalP.EvalEqT h b)
  | EvalEqF b1 b2 hNe =>
      cases hEq with
      | EqEq _ _ v1' v2' hX hY =>
          have hv1 : (.VBase b1) = v1'.1 := hEqVal _ _ _ hX
          have hv2 : (.VBase b2) = v2'.1 := hEqVal _ _ _ hY
          simpa [csePrimop, hv1, hv2] using (Closed.EvalP.EvalEqF h b1 b2 hNe)

theorem csePrimop_correct2 :
    ∀ {h p1 h' v},
      Closed.EvalP h p1 h' v →
      ∀ {G p2 vs},
        Closed.PrimopEquiv (var1 := Closed.Val) (var2 := Closed.Val × SVal) G p1 p2 →
        (∀ x1 sv x2, (x1, (x2, sv)) ∈ G → x1 = x2) →
        (∀ x1 sv x2, (x1, (x2, sv)) ∈ G → seval vs sv = some x1) →
        match (csePrimop p2).2 with
        | some sv => seval vs sv = some v ∧ h' = h
        | none => True := by
  intro h p1 h' v hEval G p2 vs hEq _hEqVal hSe
  cases hEval with
  | EvalUnit =>
      cases hEq with
      | EqUnit =>
          simp [csePrimop, seval]
  | EvalPair v1 v2 =>
      cases hEq with
      | EqPair =>
          rename_i x' y' hX hY
          have hSeX : seval vs x'.2 = some v1 := hSe _ _ _ hX
          have hSeY : seval vs y'.2 = some v2 := hSe _ _ _ hY
          simp [csePrimop, seval, hSeX, hSeY]
  | EvalFst =>
      cases hEq with
      | EqFst =>
          rename_i v2 v' hX
          have hSeV : seval vs v'.2 = some (.VPair v v2) := hSe _ _ _ hX
          cases hs : v'.2 with
          | SVar n =>
              simp [csePrimop, hs]
          | SUnit =>
              simp [csePrimop, hs]
          | SPair sv1 sv2 =>
              rcases h1 : seval vs sv1 with _ | u1 <;>
                rcases h2 : seval vs sv2 with _ | u2 <;>
                simp [seval, hs, h1, h2] at hSeV
              case some.some =>
                cases hSeV
                simp [csePrimop, hs, h1, *]
          | SInl sv =>
              simp [csePrimop, hs]
          | SInr sv =>
              simp [csePrimop, hs]
          | SBase b =>
              simp [csePrimop, hs]
  | EvalSnd =>
      cases hEq with
      | EqSnd =>
          rename_i v1 v' hX
          have hSeV : seval vs v'.2 = some (.VPair v1 v) := hSe _ _ _ hX
          cases hs : v'.2 with
          | SVar n =>
              simp [csePrimop, hs]
          | SUnit =>
              simp [csePrimop, hs]
          | SPair sv1 sv2 =>
              rcases h1 : seval vs sv1 with _ | u1 <;>
                rcases h2 : seval vs sv2 with _ | u2 <;>
                simp [seval, hs, h1, h2] at hSeV
              case some.some =>
                cases hSeV
                simp [csePrimop, hs, h2, *]
          | SInl sv =>
              simp [csePrimop, hs]
          | SInr sv =>
              simp [csePrimop, hs]
          | SBase b =>
              simp [csePrimop, hs]
  | EvalInl v =>
      cases hEq with
      | EqInl _ v' hX =>
          have hSeV : seval vs v'.2 = some v := hSe _ _ _ hX
          simp [csePrimop, seval, hSeV]
  | EvalInr v =>
      cases hEq with
      | EqInr _ v' hX =>
          have hSeV : seval vs v'.2 = some v := hSe _ _ _ hX
          simp [csePrimop, seval, hSeV]
  | EvalNew v =>
      cases hEq with
      | EqNew =>
          simp [csePrimop]
  | EvalRead r v hLookup =>
      cases hEq with
      | EqRead =>
          simp [csePrimop]
  | EvalWrite r v =>
      cases hEq with
      | EqWrite =>
          simp [csePrimop]
  | EvalConst b =>
      cases hEq with
      | EqConst =>
          simp [csePrimop, seval]
  | EvalEqT b =>
      cases hEq with
      | EqEq =>
          simp [csePrimop]
  | EvalEqF b1 b2 hNe =>
      cases hEq with
      | EqEq =>
          simp [csePrimop]

theorem cseExp_correct_bind :
    ∀ {s1 s2 : Closed.Closures}
      {h1 h2 : Closed.Heap}
      {p1 : Closed.Primop Closed.Val}
      {e1 : Closed.Val → Closed.Exp Closed.Val}
      {v1 : Closed.Val}
      {r : Closed.Result}
      {G : List (Closed.Val × (Closed.Val × SVal))}
      {e2 : Closed.Exp (Closed.Val × SVal)}
      {xs : List (Closed.Val × SVal)},
      Closed.EvalP h1 p1 h2 v1 →
      Closed.Eval s1 h2 (e1 v1) r →
      Closed.ExpEquiv G (.Bind p1 e1) e2 →
      EqInv G →
      SeInv G (xs.map Prod.fst) →
      XsInv G xs →
      ClosInv s1 s2 →
      s2.length = s1.length →
      (∀ {G' : List (Closed.Val × (Closed.Val × SVal))}
         {e2' : Closed.Exp (Closed.Val × SVal)}
         {xs' : List (Closed.Val × SVal)},
         Closed.ExpEquiv G' (e1 v1) e2' →
         EqInv G' →
         SeInv G' (xs'.map Prod.fst) →
         XsInv G' xs' →
         ClosInv s1 s2 →
         s2.length = s1.length →
         Closed.Eval s2 h2 (cseExp e2' xs') r) →
      Closed.Eval s2 h1 (cseExp e2 xs) r := by
  intro s1 s2 h1 h2 p1 e1 v1 r G e2 xs hPrim hCont hEq hEqInv hSeInv hXsInv hClos hLen hRec
  cases hEq with
  | EqBind _ _ p2 _ e2' hEqP hEqE =>
      have hPrim' : Closed.EvalP h1 (csePrimop p2).1 h2 v1 := by
        exact csePrimop_correct1 hPrim hEqP hEqInv
      have hPrim2 :
          match (csePrimop p2).2 with
          | some sv => seval (xs.map Prod.fst) sv = some v1 ∧ h2 = h1
          | none => True := by
        exact csePrimop_correct2 hPrim hEqP hEqInv hSeInv
      cases hcse : csePrimop p2 with
      | mk p' svo =>
          cases hsvo : svo with
          | none =>
              have hPrimBind : Closed.EvalP h1 p' h2 v1 := by
                simpa [hcse, hsvo] using hPrim'
              have hEqExt : EqInv ((v1, (v1, .SVar xs.length)) :: G) := by
                exact eqInv_push hEqInv
              have hSelf : seval (((v1, .SVar xs.length) :: xs).map Prod.fst) (.SVar xs.length) = some v1 := by
                simpa using (seval_push v1 xs)
              have hSeExt :
                  SeInv ((v1, (v1, .SVar xs.length)) :: G) (((v1, .SVar xs.length) :: xs).map Prod.fst) := by
                exact seInv_push hSeInv hSelf
              have hXsExt : XsInv ((v1, (v1, .SVar xs.length)) :: G) ((v1, .SVar xs.length) :: xs) := by
                exact xsInv_push hXsInv
              have hCont2 :
                  Closed.Eval s2 h2
                    (cseExp (e2' (v1, .SVar xs.length)) ((v1, .SVar xs.length) :: xs)) r := by
                exact hRec (hEqE v1 (v1, .SVar xs.length)) hEqExt hSeExt hXsExt hClos hLen
              have hBind :
                  Closed.Eval s2 h1
                    (.Bind p' (fun x => cseExp (e2' (x, .SVar xs.length)) ((x, .SVar xs.length) :: xs))) r := by
                exact Closed.Eval.EvalBind
                  (s := s2) (h1 := h1)
                  (p := p')
                  (e := fun x => cseExp (e2' (x, .SVar xs.length)) ((x, .SVar xs.length) :: xs))
                  (h2 := h2) (v1 := v1) (v2 := r)
                  hPrimBind hCont2
              simpa [cseExp, hcse, hsvo] using hBind
          | some sv =>
              have hSome :
                  seval (xs.map Prod.fst) sv = some v1 ∧ h2 = h1 := by
                simpa [hcse, hsvo] using hPrim2
              rcases hSome with ⟨hSeSv, hHeapEq⟩
              cases hLookup : lookup sv xs with
              | none =>
                  have hPrimBind : Closed.EvalP h1 p' h2 v1 := by
                    simpa [hcse, hsvo] using hPrim'
                  have hEqExt : EqInv ((v1, (v1, sv)) :: G) := by
                    exact eqInv_push hEqInv
                  have hSelf : seval (((v1, sv) :: xs).map Prod.fst) sv = some v1 := by
                    exact seval_cons_monotone hSeSv
                  have hSeExt : SeInv ((v1, (v1, sv)) :: G) (((v1, sv) :: xs).map Prod.fst) := by
                    exact seInv_push hSeInv hSelf
                  have hXsExt : XsInv ((v1, (v1, sv)) :: G) ((v1, sv) :: xs) := by
                    exact xsInv_push hXsInv
                  have hCont2 :
                      Closed.Eval s2 h2
                        (cseExp (e2' (v1, sv)) ((v1, sv) :: xs)) r := by
                    exact hRec (hEqE v1 (v1, sv)) hEqExt hSeExt hXsExt hClos hLen
                  have hBind :
                      Closed.Eval s2 h1
                        (.Bind p' (fun x => cseExp (e2' (x, sv)) ((x, sv) :: xs))) r := by
                    exact Closed.Eval.EvalBind
                      (s := s2) (h1 := h1)
                      (p := p')
                      (e := fun x => cseExp (e2' (x, sv)) ((x, sv) :: xs))
                      (h2 := h2) (v1 := v1) (v2 := r)
                      hPrimBind hCont2
                  simpa [cseExp, hcse, hsvo, hLookup] using hBind
              | some x' =>
                  have hx' : x' = v1 := by
                    exact lookup_some_eq_of_seval hEqInv hSeInv hXsInv hLookup hSeSv
                  subst x'
                  have hEqExt : EqInv ((v1, (v1, sv)) :: G) := by
                    exact eqInv_push hEqInv
                  have hSeExt : SeInv ((v1, (v1, sv)) :: G) (xs.map Prod.fst) := by
                    exact seval_push'' (G := G) (xs := xs) (s := sv) (v := v1) hSeInv hSeSv
                  have hXsExt : XsInv ((v1, (v1, sv)) :: G) xs := by
                    exact inc_push' (v := v1) (s := sv) (G := G) (xs := xs) hXsInv
                  have hCont2 : Closed.Eval s2 h2 (cseExp (e2' (v1, sv)) xs) r := by
                    exact hRec (hEqE v1 (v1, sv)) hEqExt hSeExt hXsExt hClos hLen
                  have hCont1 : Closed.Eval s2 h1 (cseExp (e2' (v1, sv)) xs) r := by
                    simpa [hHeapEq] using hCont2
                  simpa [cseExp, hcse, hsvo, hLookup] using hCont1

mutual
  theorem cseExp_correct :
      ∀ {s1 s2 : Closed.Closures}
        {h : Closed.Heap}
        {e1 : Closed.Exp Closed.Val}
        {r : Closed.Result}
        {G : List (Closed.Val × (Closed.Val × SVal))}
        {e2 : Closed.Exp (Closed.Val × SVal)}
        {xs : List (Closed.Val × SVal)},
        Closed.Eval s1 h e1 r →
        Closed.ExpEquiv G e1 e2 →
        EqInv G →
        SeInv G (xs.map Prod.fst) →
        XsInv G xs →
        ClosInv s1 s2 →
        s2.length = s1.length →
        Closed.Eval s2 h (cseExp e2 xs) r := by
    intro s1 s2 h e1 r G e2 xs hEval hEq hEqInv hSeInv hXsInv hClos hLen
    revert s2 G e2 xs hEq hEqInv hSeInv hXsInv hClos hLen
    induction hEval with
    | EvalHalt h v =>
        intro s2 G e2 xs hEq hEqInv _hSeInv _hXsInv _hClos _hLen
        cases hEq with
        | EqHalt _ _ v2 hIn =>
            have hV : v = v2.1 := hEqInv _ _ _ hIn
            exact cseExp_eval_halt (s := s2) (h := h) (v1 := v) (v2 := v2) (xs := xs) hV
    | EvalUncaught h v =>
        intro s2 G e2 xs hEq hEqInv _hSeInv _hXsInv _hClos _hLen
        cases hEq with
        | EqUncaught _ _ v2 hIn =>
            have hV : v = v2.1 := hEqInv _ _ _ hIn
            exact cseExp_eval_uncaught (s := s2) (h := h) (v1 := v) (v2 := v2) (xs := xs) hV
    | EvalApp h1 l v f r hLookup hBody ih =>
        intro s2 G e2 xs hEq hEqInv hSeInv hXsInv hClos hLen
        exact cseExp_correct_call
          (s1 := s1) (s2 := s2) (h := h1)
          (l := l) (v := v) (f := f) (r := r)
          (G := G) (e2 := e2) (xs := xs)
          hLookup hBody hEq hEqInv hSeInv hXsInv hClos hLen
          (by
            intro G' e2' xs' hEq' hEqInv' hSeInv' hXsInv' hClos' hLen'
            exact ih (s2 := s2) (G := G') (e2 := e2') (xs := xs')
              hEq' hEqInv' hSeInv' hXsInv' hClos' hLen')
    | EvalBind h1 p e h2 v1 r hPrim hCont ih =>
        intro s2 G e2 xs hEq hEqInv hSeInv hXsInv hClos hLen
        exact cseExp_correct_bind
          (s1 := s1) (s2 := s2)
          (h1 := h1) (h2 := h2)
          (p1 := p) (e1 := e) (v1 := v1) (r := r)
          (G := G) (e2 := e2) (xs := xs)
          hPrim hCont hEq hEqInv hSeInv hXsInv hClos hLen
          (by
            intro G' e2' xs' hEq' hEqInv' hSeInv' hXsInv' hClos' hLen'
            exact ih (s2 := s2) (G := G') (e2 := e2') (xs := xs')
              hEq' hEqInv' hSeInv' hXsInv' hClos' hLen')
    | EvalCaseL h1 v eL eR r hCase ih =>
        intro s2 G e2 xs hEq hEqInv hSeInv hXsInv hClos hLen
        cases hEq with
        | EqCase _ _ x2 eL1 eL2 eR1 eR2 hV hEqL hEqR =>
            have hX : (.VInl v) = x2.1 := hEqInv _ _ _ hV
            have hSeX : seval (xs.map Prod.fst) x2.2 = some (.VInl v) := by
              exact hSeInv _ _ _ hV
            cases hs : x2.2 with
            | SVar n =>
                have hEqExt : EqInv ((v, (v, .SVar xs.length)) :: G) := by
                  exact eqInv_push hEqInv
                have hSelf :
                    seval (((v, .SVar xs.length) :: xs).map Prod.fst) (.SVar xs.length) = some v := by
                  simpa using (seval_push v xs)
                have hSeExt :
                    SeInv ((v, (v, .SVar xs.length)) :: G) (((v, .SVar xs.length) :: xs).map Prod.fst) := by
                  exact seInv_push hSeInv hSelf
                have hXsExt :
                    XsInv ((v, (v, .SVar xs.length)) :: G) ((v, .SVar xs.length) :: xs) := by
                  exact xsInv_push hXsInv
                have hCase2 :
                    Closed.Eval s2 h1
                      (cseExp (eL2 (v, .SVar xs.length)) ((v, .SVar xs.length) :: xs)) r := by
                  exact ih (s2 := s2) (G := ((v, (v, .SVar xs.length)) :: G))
                    (e2 := eL2 (v, .SVar xs.length)) (xs := ((v, .SVar xs.length) :: xs))
                    (hEqL v (v, .SVar xs.length)) hEqExt hSeExt hXsExt hClos hLen
                have hDefault :
                    Closed.Eval s2 h1
                      (.ECase (.VInl v)
                        (fun y => cseExp (eL2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                        (fun y => cseExp (eR2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))) r := by
                  exact Closed.Eval.EvalCaseL
                    (s := s2) (h1 := h1) (v := v)
                    (e1 := fun y => cseExp (eL2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                    (e2 := fun y => cseExp (eR2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                    (r := r)
                    hCase2
                simpa [cseExp, hs, hX] using hDefault
            | SUnit =>
                simp [seval, hs] at hSeX
            | SPair sv1 sv2 =>
                cases h1 : seval (xs.map Prod.fst) sv1 <;>
                  cases h2 : seval (xs.map Prod.fst) sv2 <;>
                  simp [seval, hs, h1, h2] at hSeX
            | SInl sv =>
                have hSeSv : seval (xs.map Prod.fst) sv = some v := by
                  cases hsv : seval (xs.map Prod.fst) sv with
                  | none =>
                      simp [seval, hs, hsv] at hSeX
                  | some u =>
                      simp [seval, hs, hsv] at hSeX
                      cases hSeX
                      simpa [hsv]
                cases hLookup : lookup sv xs with
                | none =>
                    have hEqExt : EqInv ((v, (v, .SVar xs.length)) :: G) := by
                      exact eqInv_push hEqInv
                    have hSelf :
                        seval (((v, .SVar xs.length) :: xs).map Prod.fst) (.SVar xs.length) = some v := by
                      simpa using (seval_push v xs)
                    have hSeExt :
                        SeInv ((v, (v, .SVar xs.length)) :: G) (((v, .SVar xs.length) :: xs).map Prod.fst) := by
                      exact seInv_push hSeInv hSelf
                    have hXsExt :
                        XsInv ((v, (v, .SVar xs.length)) :: G) ((v, .SVar xs.length) :: xs) := by
                      exact xsInv_push hXsInv
                    have hCase2 :
                        Closed.Eval s2 h1
                          (cseExp (eL2 (v, .SVar xs.length)) ((v, .SVar xs.length) :: xs)) r := by
                      exact ih (s2 := s2) (G := ((v, (v, .SVar xs.length)) :: G))
                        (e2 := eL2 (v, .SVar xs.length)) (xs := ((v, .SVar xs.length) :: xs))
                        (hEqL v (v, .SVar xs.length)) hEqExt hSeExt hXsExt hClos hLen
                    have hDefault :
                        Closed.Eval s2 h1
                          (.ECase (.VInl v)
                            (fun y => cseExp (eL2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                            (fun y => cseExp (eR2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))) r := by
                      exact Closed.Eval.EvalCaseL
                        (s := s2) (h1 := h1) (v := v)
                        (e1 := fun y => cseExp (eL2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                        (e2 := fun y => cseExp (eR2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                        (r := r)
                        hCase2
                    simpa [cseExp, hs, hLookup, hX] using hDefault
                | some x' =>
                    have hx' : x' = v := by
                      exact lookup_some_eq_of_seval hEqInv hSeInv hXsInv hLookup hSeSv
                    subst x'
                    have hEqExt : EqInv ((v, (v, sv)) :: G) := by
                      exact eqInv_push hEqInv
                    have hSeExt : SeInv ((v, (v, sv)) :: G) (xs.map Prod.fst) := by
                      exact seval_push'' (G := G) (xs := xs) (s := sv) (v := v) hSeInv hSeSv
                    have hXsExt : XsInv ((v, (v, sv)) :: G) xs := by
                      exact inc_push' (v := v) (s := sv) (G := G) (xs := xs) hXsInv
                    have hCase2 : Closed.Eval s2 h1 (cseExp (eL2 (v, sv)) xs) r := by
                      exact ih (s2 := s2) (G := ((v, (v, sv)) :: G))
                        (e2 := eL2 (v, sv)) (xs := xs)
                        (hEqL v (v, sv)) hEqExt hSeExt hXsExt hClos hLen
                    simpa [cseExp, hs, hLookup, hX] using hCase2
            | SInr sv =>
                cases hsv : seval (xs.map Prod.fst) sv <;>
                  simp [seval, hs, hsv] at hSeX
            | SBase b =>
                simp [seval, hs] at hSeX
    | EvalCaseR h1 v eL eR r hCase ih =>
        intro s2 G e2 xs hEq hEqInv hSeInv hXsInv hClos hLen
        cases hEq with
        | EqCase _ _ x2 eL1 eL2 eR1 eR2 hV hEqL hEqR =>
            have hX : (.VInr v) = x2.1 := hEqInv _ _ _ hV
            have hSeX : seval (xs.map Prod.fst) x2.2 = some (.VInr v) := by
              exact hSeInv _ _ _ hV
            cases hs : x2.2 with
            | SVar n =>
                have hEqExt : EqInv ((v, (v, .SVar xs.length)) :: G) := by
                  exact eqInv_push hEqInv
                have hSelf :
                    seval (((v, .SVar xs.length) :: xs).map Prod.fst) (.SVar xs.length) = some v := by
                  simpa using (seval_push v xs)
                have hSeExt :
                    SeInv ((v, (v, .SVar xs.length)) :: G) (((v, .SVar xs.length) :: xs).map Prod.fst) := by
                  exact seInv_push hSeInv hSelf
                have hXsExt :
                    XsInv ((v, (v, .SVar xs.length)) :: G) ((v, .SVar xs.length) :: xs) := by
                  exact xsInv_push hXsInv
                have hCase2 :
                    Closed.Eval s2 h1
                      (cseExp (eR2 (v, .SVar xs.length)) ((v, .SVar xs.length) :: xs)) r := by
                  exact ih (s2 := s2) (G := ((v, (v, .SVar xs.length)) :: G))
                    (e2 := eR2 (v, .SVar xs.length)) (xs := ((v, .SVar xs.length) :: xs))
                    (hEqR v (v, .SVar xs.length)) hEqExt hSeExt hXsExt hClos hLen
                have hDefault :
                    Closed.Eval s2 h1
                      (.ECase (.VInr v)
                        (fun y => cseExp (eL2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                        (fun y => cseExp (eR2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))) r := by
                  exact Closed.Eval.EvalCaseR
                    (s := s2) (h1 := h1) (v := v)
                    (e1 := fun y => cseExp (eL2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                    (e2 := fun y => cseExp (eR2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                    (r := r)
                    hCase2
                simpa [cseExp, hs, hX] using hDefault
            | SUnit =>
                simp [seval, hs] at hSeX
            | SPair sv1 sv2 =>
                cases h1 : seval (xs.map Prod.fst) sv1 <;>
                  cases h2 : seval (xs.map Prod.fst) sv2 <;>
                  simp [seval, hs, h1, h2] at hSeX
            | SInl sv =>
                cases hsv : seval (xs.map Prod.fst) sv <;>
                  simp [seval, hs, hsv] at hSeX
            | SInr sv =>
                have hSeSv : seval (xs.map Prod.fst) sv = some v := by
                  cases hsv : seval (xs.map Prod.fst) sv with
                  | none =>
                      simp [seval, hs, hsv] at hSeX
                  | some u =>
                      simp [seval, hs, hsv] at hSeX
                      cases hSeX
                      simpa [hsv]
                cases hLookup : lookup sv xs with
                | none =>
                    have hEqExt : EqInv ((v, (v, .SVar xs.length)) :: G) := by
                      exact eqInv_push hEqInv
                    have hSelf :
                        seval (((v, .SVar xs.length) :: xs).map Prod.fst) (.SVar xs.length) = some v := by
                      simpa using (seval_push v xs)
                    have hSeExt :
                        SeInv ((v, (v, .SVar xs.length)) :: G) (((v, .SVar xs.length) :: xs).map Prod.fst) := by
                      exact seInv_push hSeInv hSelf
                    have hXsExt :
                        XsInv ((v, (v, .SVar xs.length)) :: G) ((v, .SVar xs.length) :: xs) := by
                      exact xsInv_push hXsInv
                    have hCase2 :
                        Closed.Eval s2 h1
                          (cseExp (eR2 (v, .SVar xs.length)) ((v, .SVar xs.length) :: xs)) r := by
                      exact ih (s2 := s2) (G := ((v, (v, .SVar xs.length)) :: G))
                        (e2 := eR2 (v, .SVar xs.length)) (xs := ((v, .SVar xs.length) :: xs))
                        (hEqR v (v, .SVar xs.length)) hEqExt hSeExt hXsExt hClos hLen
                    have hDefault :
                        Closed.Eval s2 h1
                          (.ECase (.VInr v)
                            (fun y => cseExp (eL2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                            (fun y => cseExp (eR2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))) r := by
                      exact Closed.Eval.EvalCaseR
                        (s := s2) (h1 := h1) (v := v)
                        (e1 := fun y => cseExp (eL2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                        (e2 := fun y => cseExp (eR2 (y, .SVar xs.length)) ((y, .SVar xs.length) :: xs))
                        (r := r)
                        hCase2
                    simpa [cseExp, hs, hLookup, hX] using hDefault
                | some x' =>
                    have hx' : x' = v := by
                      exact lookup_some_eq_of_seval hEqInv hSeInv hXsInv hLookup hSeSv
                    subst x'
                    have hEqExt : EqInv ((v, (v, sv)) :: G) := by
                      exact eqInv_push hEqInv
                    have hSeExt : SeInv ((v, (v, sv)) :: G) (xs.map Prod.fst) := by
                      exact seval_push'' (G := G) (xs := xs) (s := sv) (v := v) hSeInv hSeSv
                    have hXsExt : XsInv ((v, (v, sv)) :: G) xs := by
                      exact inc_push' (v := v) (s := sv) (G := G) (xs := xs) hXsInv
                    have hCase2 : Closed.Eval s2 h1 (cseExp (eR2 (v, sv)) xs) r := by
                      exact ih (s2 := s2) (G := ((v, (v, sv)) :: G))
                        (e2 := eR2 (v, sv)) (xs := xs)
                        (hEqR v (v, sv)) hEqExt hSeExt hXsExt hClos hLen
                    simpa [cseExp, hs, hLookup, hX] using hCase2
            | SBase b =>
                simp [seval, hs] at hSeX

  theorem cseProg_correct :
      ∀ {s1 s2 : Closed.Closures}
        {pr1 : Closed.Prog Closed.Val}
        {r : Closed.Result}
        {G : List (Closed.Val × (Closed.Val × SVal))}
        {pr2 : Closed.Prog (Closed.Val × SVal)}
        {xs : List (Closed.Val × SVal)},
        Closed.EvalPr s1 pr1 r →
        Closed.ProgEquiv G pr1 pr2 →
        EqInv G →
        SeInv G (xs.map Prod.fst) →
        XsInv G xs →
        ClosInv s1 s2 →
        s2.length = s1.length →
        Closed.EvalPr s2 (cseProg pr2 xs) r := by
    intro s1 s2 pr1 r G pr2 xs hEval hEq hEqInv hSeInv hXsInv hClos hLen
    revert s2 G pr2 xs hEq hEqInv hSeInv hXsInv hClos hLen
    induction hEval with
    | EvalBody s1 e1 r hEvalE =>
        intro s2 G pr2 xs hEq hEqInv hSeInv hXsInv hClos hLen
        cases hEq with
        | EqBody _ _ e2' hEqE =>
            have hEval2 :
                Closed.Eval s2 [] (cseExp e2' xs) r := by
              exact cseExp_correct
                (s1 := s1) (s2 := s2)
                (h := []) (e1 := e1) (r := r)
                (G := G) (e2 := e2') (xs := xs)
                hEvalE hEqE hEqInv hSeInv hXsInv hClos hLen
            simpa [cseProg] using
              (Closed.EvalPr.EvalBody (s := s2) (e := cseExp e2' xs) (r := r) hEval2)
    | EvalAbs s1 f pr r hEvalPr ih =>
        intro s2 G pr2 xs hEq hEqInv hSeInv hXsInv hClos hLen
        cases hEq with
        | EqAbs _ fSrc fTgt _ prTgt hEqF hEqPr =>
            have hLenSymm : s1.length = s2.length := hLen.symm
            have hContEq : (Closed.Val.VCont s1.length) = (Closed.Val.VCont s2.length) := by
              simpa [hLen]
            let sVarF : SVal := .SVar xs.length
            let topPair : Closed.Val × SVal := (Closed.Val.VCont s2.length, sVarF)
            have hEqExt : EqInv ((Closed.Val.VCont s2.length, (Closed.Val.VCont s2.length, sVarF)) :: G) := by
              simpa [topPair, sVarF] using
                (eqInv_push (G := G) (v := Closed.Val.VCont s2.length) (s := sVarF) hEqInv)
            have hSelf :
                seval ((topPair :: xs).map Prod.fst) sVarF = some (Closed.Val.VCont s2.length) := by
              simpa [topPair, sVarF] using (seval_push (Closed.Val.VCont s2.length) xs)
            have hSeExt :
                SeInv ((Closed.Val.VCont s2.length, (Closed.Val.VCont s2.length, sVarF)) :: G) ((topPair :: xs).map Prod.fst) := by
              simpa [topPair, sVarF] using
                (seInv_push (G := G) (xs := xs) (v := Closed.Val.VCont s2.length) (s := sVarF) hSeInv hSelf)
            have hXsExt :
                XsInv ((Closed.Val.VCont s2.length, (Closed.Val.VCont s2.length, sVarF)) :: G) (topPair :: xs) := by
              simpa [topPair, sVarF] using
                (xsInv_push (G := G) (xs := xs) (v := Closed.Val.VCont s2.length) (s := sVarF) hXsInv)
            have hClosExt :
                ClosInv (f :: s1)
                  ((fun F x =>
                    cseExp
                      (fTgt (F, .SVar (Nat.succ xs.length)) (x, .SVar xs.length))
                      ((F, .SVar (Nat.succ xs.length)) :: (x, .SVar xs.length) :: xs)) :: s2) := by
              exact closInv_cons
                (s1 := s1) (s2 := s2)
                (f1 := f) (f2 := fTgt) (G0 := G) (xs0 := xs)
                hClos hLenSymm hEqF hEqInv hSeInv hXsInv
            have hLenExt :
                (((fun F x =>
                  cseExp
                    (fTgt (F, .SVar (Nat.succ xs.length)) (x, .SVar xs.length))
                    ((F, .SVar (Nat.succ xs.length)) :: (x, .SVar xs.length) :: xs)) :: s2).length =
                  (f :: s1).length) := by
              simp [hLen]
            have hEqPr' :
                Closed.ProgEquiv
                  ((Closed.Val.VCont s2.length, (Closed.Val.VCont s2.length, sVarF)) :: G)
                  (pr (Closed.Val.VCont s2.length))
                  (prTgt (Closed.Val.VCont s2.length, sVarF)) := by
              exact hEqPr (Closed.Val.VCont s2.length) (Closed.Val.VCont s2.length, sVarF)
            have hEqPrForIh :
                Closed.ProgEquiv
                  ((Closed.Val.VCont s2.length, (Closed.Val.VCont s2.length, sVarF)) :: G)
                  (pr (Closed.Val.VCont s1.length))
                  (prTgt (Closed.Val.VCont s2.length, sVarF)) := by
              simpa [hContEq] using hEqPr'
            have hRec :
                Closed.EvalPr
                  ((fun F x =>
                    cseExp
                      (fTgt (F, .SVar (Nat.succ xs.length)) (x, .SVar xs.length))
                      ((F, .SVar (Nat.succ xs.length)) :: (x, .SVar xs.length) :: xs)) :: s2)
                  (cseProg (prTgt (Closed.Val.VCont s2.length, sVarF)) (topPair :: xs))
                  r := by
              exact ih
                (s2 := (fun F x =>
                  cseExp
                    (fTgt (F, .SVar (Nat.succ xs.length)) (x, .SVar xs.length))
                    ((F, .SVar (Nat.succ xs.length)) :: (x, .SVar xs.length) :: xs)) :: s2)
                (G := ((Closed.Val.VCont s2.length, (Closed.Val.VCont s2.length, sVarF)) :: G))
                (pr2 := prTgt (Closed.Val.VCont s2.length, sVarF))
                (xs := topPair :: xs)
                hEqPrForIh hEqExt hSeExt hXsExt hClosExt hLenExt
            have hAbs :
                Closed.EvalPr s2
                  (.Abs
                    (fun F x =>
                      cseExp
                        (fTgt (F, .SVar (Nat.succ xs.length)) (x, .SVar xs.length))
                        ((F, .SVar (Nat.succ xs.length)) :: (x, .SVar xs.length) :: xs))
                    (fun f' =>
                      cseProg (prTgt (f', .SVar xs.length)) ((f', .SVar xs.length) :: xs)))
                  r := by
              exact Closed.EvalPr.EvalAbs (s := s2)
                (f := fun F x =>
                  cseExp
                    (fTgt (F, .SVar (Nat.succ xs.length)) (x, .SVar xs.length))
                    ((F, .SVar (Nat.succ xs.length)) :: (x, .SVar xs.length) :: xs))
                (pr := fun f' =>
                  cseProg (prTgt (f', .SVar xs.length)) ((f', .SVar xs.length) :: xs))
                (r := r) hRec
            simpa [cseProg, sVarF, topPair] using hAbs
end

theorem CseProg_correct_of_wf :
    ∀ (Pr : Closed.ProgClosed) (r : Closed.Result),
      Closed.ProgWf Pr →
      Closed.EvalPr [] (Pr Closed.Val) r →
        Closed.EvalPr [] (CseProg Pr Closed.Val) r := by
  intro Pr r hWf hEval
  have hEq :
      Closed.ProgEquiv
        ([] : List (Closed.Val × (Closed.Val × SVal)))
        (Pr Closed.Val)
        (Pr (Closed.Val × SVal)) := hWf Closed.Val (Closed.Val × SVal)
  have hEval2 :
      Closed.EvalPr []
        (cseProg (Pr (Closed.Val × SVal)) ([] : List (Closed.Val × SVal))) r := by
    exact cseProg_correct
      (s1 := []) (s2 := [])
      (pr1 := Pr Closed.Val) (r := r)
      (G := []) (pr2 := Pr (Closed.Val × SVal)) (xs := [])
      hEval hEq eqInv_nil (seInv_nil []) xsInv_nil closInv_nil rfl
  simpa [CseProg, cseProg] using hEval2

end CorrectnessHelpers

theorem CseProg_correct :
    ∀ (Pr : Closed.ProgClosed) (r : Closed.Result),
      Closed.ProgWf Pr →
      Closed.EvalPr [] (Pr Closed.Val) r →
        Closed.EvalPr [] (CseProg Pr Closed.Val) r := by
  intro Pr r hWf hEval
  exact CseProg_correct_of_wf Pr r hWf hEval

end LeanCompiler.Untyped.CSE
