import LeanCompiler.STLC.CPS
import LeanCompiler.STLC.CC

namespace LeanCompiler.STLC.CCify

open LeanCompiler.STLC.CPS
open LeanCompiler.STLC.CC

inductive CPrimops (var : CType → Type) (t : PType) : Type where
  | ret : var (.data t) → CPrimops var t
  | let_ : CPrimop var ty → (var ty → CPrimops var t) → CPrimops var t

@[simp] def CPrimops.denote {t : PType} : CPrimops CType.denote t → PType.denote t
  | .ret v => v
  | .let_ p k => CPrimops.denote (k (CPrimop.denote p))

mutual
  @[simp] def splicePrim {var : CType → Type} {t t' : PType} :
      CPrimops var t → (var (.data t) → CPrimops var t') → CPrimops var t'
    | .ret v, k => k v
    | .let_ p k1, k2 => .let_ p (fun x => splicePrim (k1 x) k2)

  @[simp] def spliceTerm {var : CType → Type} {result t : PType} :
      CPrimops var t → (var (.data t) → CTerm var result) → CTerm var result
    | .ret v, k => k v
    | .let_ p k1, k2 => .bind p (fun x => spliceTerm (k1 x) k2)
end

@[simp] def spliceFuncs' {var : CType → Type} {result : PType} {α β : Type} :
    CFuncs var result α → (α → β) → CFuncs var result β
  | .main v, f => .main (f v)
  | .abs e fs, f => .abs e (fun code => spliceFuncs' (fs code) f)

@[simp] def spliceFuncs {var : CType → Type} {result : PType} {α β γ : Type} :
    CFuncs var result α → CFuncs var result β → (α → β → γ) → CFuncs var result γ
  | .main v, fs2, f => spliceFuncs' fs2 (f v)
  | .abs e fs1, fs2, f => .abs e (fun code => spliceFuncs (fs1 code) fs2 f)

@[simp] def inside {var : CType → Type} {result : PType} {α β : Type} :
    CFuncs var result α → (α → CFuncs var result β) → CFuncs var result β
  | .main v, f => f v
  | .abs e fs, f => .abs e (fun code => inside (fs code) f)

structure NatVar (_ : PType) : Type where
  idx : Nat

@[simp] def lookupType : List PType → Nat → Option PType
  | [], _ => none
  | first :: rest, n =>
      if n = rest.length then
        some first
      else
        lookupType rest n

abbrev Ok (envT : List PType) (n : Nat) (t : PType) : Prop :=
  lookupType envT n = some t

mutual
  inductive WfTerm : (envT : List PType) → {result : PType} → PTerm NatVar result → Type where
    | halt {envT result} {n : NatVar result} :
        Ok envT n.idx result →
        WfTerm envT (.halt n)
    | app {envT result t} {n1 : NatVar (.cont t)} {n2 : NatVar t} :
        Ok envT n1.idx (.cont t) →
        Ok envT n2.idx t →
        WfTerm envT (.app (result := result) (t := t) n1 n2)
    | bind {envT result t} {p : PPrimop NatVar result t} {e : NatVar t → PTerm NatVar result} :
        WfPrimop envT p →
        WfTerm (t :: envT) (e ⟨envT.length⟩) →
        WfTerm envT (.bind p e)

  inductive WfPrimop : (envT : List PType) → {result t : PType} → PPrimop NatVar result t → Type where
    | var {envT result t} {n : NatVar t} :
        Ok envT n.idx t →
        WfPrimop envT (.var (result := result) (t := t) n)
    | tru {envT result} :
        WfPrimop envT (.tru (result := result))
    | fals {envT result} :
        WfPrimop envT (.fals (result := result))
    | abs {envT result t} {e : NatVar t → PTerm NatVar result} :
        WfTerm (t :: envT) (e ⟨envT.length⟩) →
        WfPrimop envT (.abs e)
    | pair {envT result t1 t2} {n1 : NatVar t1} {n2 : NatVar t2} :
        Ok envT n1.idx t1 →
        Ok envT n2.idx t2 →
        WfPrimop envT (.pair (result := result) (t1 := t1) (t2 := t2) n1 n2)
    | fst {envT result t1 t2} {n : NatVar (.prod t1 t2)} :
        Ok envT n.idx (.prod t1 t2) →
        WfPrimop envT (.fst (result := result) (t1 := t1) (t2 := t2) n)
    | snd {envT result t1 t2} {n : NatVar (.prod t1 t2)} :
        Ok envT n.idx (.prod t1 t2) →
        WfPrimop envT (.snd (result := result) (t1 := t1) (t2 := t2) n)
end

@[simp] def envType : List PType → PType
  | [] => .unit
  | t :: envT => .prod t (envType envT)

@[simp] def envOf (var : CType → Type) : List PType → Type
  | [] => PUnit
  | t :: envT => var (.data t) × envOf var envT

@[simp] def lookup {var : CType → Type} :
    (envT : List PType) → (n : Nat) → envOf var envT →
      {t : PType} → Ok envT n t → var (.data t)
  | [], _, _, _, h => by cases h
  | first :: rest, n, env, t, h =>
      if hn : n = rest.length then
        have hSome : some first = some t := by
          have hLookup : lookupType (first :: rest) n = some t := h
          have hLookup' :
              (if n = rest.length then some first else lookupType rest n) = some t := by
            simpa [lookupType] using hLookup
          simpa [hn] using hLookup'
        match Option.some.inj hSome with
        | rfl => env.1
      else
        have hRest : lookupType rest n = some t := by
          have hLookup : lookupType (first :: rest) n = some t := h
          simpa [lookupType, hn] using hLookup
        lookup rest n env.2 (t := t) hRest

@[simp] def packTerm {var : CType → Type} :
    (envT : List PType) → envOf var envT → CPrimops var (envType envT)
  | [], _ => .let_ .unitIntro (fun u => .ret u)
  | _t :: envT, (x, env) =>
      splicePrim (packTerm envT env) (fun envx =>
        .let_ (.pair x envx) (fun p => .ret p))

@[simp] def unpackVar {var : CType → Type} {result : PType} :
    (envT : List PType) → var (.data (envType envT)) →
      (envOf var envT → CTerm var result) → CTerm var result
  | [], _envx, k => k PUnit.unit
  | _t :: envT, envx, k =>
      .bind (.fst envx) (fun x =>
        .bind (.snd envx) (fun envx' =>
          unpackVar envT envx' (fun env => k (x, env))))

@[simp] def unpackTerm {var : CType → Type} {result : PType} :
    (envT : List PType) → CPrimops var (envType envT) →
      (envOf var envT → CTerm var result) → CTerm var result
  | envT, ps, k =>
      spliceTerm ps (fun envx => unpackVar envT envx k)

abbrev EnvProg (var : CType → Type) (result : PType) (envT : List PType) : Type :=
  CFuncs var result (envOf var envT → CTerm var result)

abbrev EnvPrimops (var : CType → Type) (result : PType) (envT : List PType) (t : PType) : Type :=
  CFuncs var result (envOf var envT → CPrimops var t)

mutual
  def ccTerm (var : CType → Type) (result : PType)
      (e : PTerm NatVar result) (envT : List PType) :
      WfTerm envT e → EnvProg var result envT :=
    match e with
    | .halt n =>
        fun hWf =>
          match hWf with
          | .halt h => .main (fun env =>
              .halt (lookup envT n.idx env (t := result) h))
    | .app (t := t) n1 n2 =>
        fun hWf =>
          match hWf with
          | .app h1 h2 =>
              .main (fun env =>
                .app
                  (lookup envT n1.idx env (t := .cont t) h1)
                  (lookup envT n2.idx env (t := t) h2))
    | .bind (t := t) p e' =>
        fun hWf =>
          match hWf with
          | .bind h1 h2 =>
              spliceFuncs
                (ccPrimop var result t p envT h1)
                (ccTerm var result (e' ⟨envT.length⟩) (t :: envT) h2)
                (fun p' e'' env =>
                  spliceTerm (p' env) (fun x => e'' (x, env)))

  def ccPrimop (var : CType → Type) (result t : PType)
      (p : PPrimop NatVar result t) (envT : List PType) :
      WfPrimop envT p → EnvPrimops var result envT t :=
    match p with
    | .var (t := t) n =>
        fun hWf =>
          match hWf with
          | .var h => .main (fun env =>
              .let_ (.var (lookup envT n.idx env (t := t) h)) (fun x => .ret x))
    | .tru =>
        fun _hWf =>
          .main (fun _ =>
            .let_ .tru (fun x => .ret x))
    | .fals =>
        fun _hWf =>
          .main (fun _ =>
            .let_ .fals (fun x => .ret x))
    | .abs (t := t) body =>
        fun hWf =>
          match hWf with
          | .abs hBody =>
          inside (ccTerm var result (body ⟨envT.length⟩) (t :: envT) hBody)
            (fun body' =>
              .abs (env := envType envT)
                (fun envx arg =>
                  unpackTerm envT (.ret envx) (fun env => body' (arg, env)))
                (fun code =>
                  .main (fun env =>
                    splicePrim (packTerm envT env) (fun envx =>
                      .let_ (.pack code envx) (fun closure => .ret closure)))))
    | .pair (t1 := t1) (t2 := t2) n1 n2 =>
        fun hWf =>
          match hWf with
          | .pair h1 h2 =>
              .main (fun env =>
                .let_ (.pair
                  (lookup envT n1.idx env (t := t1) h1)
                  (lookup envT n2.idx env (t := t2) h2))
                  (fun x => .ret x))
    | .fst (t1 := t1) (t2 := t2) n =>
        fun hWf =>
          match hWf with
          | .fst h => .main (fun env =>
              .let_ (.fst (lookup envT n.idx env (t := .prod t1 t2) h)) (fun x => .ret x))
    | .snd (t1 := t1) (t2 := t2) n =>
        fun hWf =>
          match hWf with
          | .snd h => .main (fun env =>
              .let_ (.snd (lookup envT n.idx env (t := .prod t1 t2) h)) (fun x => .ret x))
end

@[simp] def mapFuncs {var : CType → Type} {result : PType} {α β : Type}
    (f : α → β) : CFuncs var result α → CFuncs var result β
  | .main v => .main (f v)
  | .abs e fs => .abs e (fun x => mapFuncs f (fs x))

axiom ptermWf :
  ∀ {result : PType} (E : PTermClosed result),
    WfTerm ([] : List PType) (E NatVar)

@[simp] noncomputable def CcTerm {result : PType} (E : PTermClosed result) : CProgClosed result :=
  fun var =>
    mapFuncs (fun f => f PUnit.unit)
      (ccTerm var result (E NatVar) [] (ptermWf E))

axiom CcTerm_correct :
  ∀ {result : PType} (E : PTermClosed result) (k : PType.denote result → Bool),
    CProgClosed.denote (CcTerm E) k = PTermClosed.denote E k

end LeanCompiler.STLC.CCify
