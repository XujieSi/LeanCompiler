namespace LeanCompiler.STLCPlus.CPS

inductive PType : Type where
  | bool : PType
  | cont : PType → PType
  | unit : PType
  | prod : PType → PType → PType
  | sum : PType → PType → PType
  | nat : PType
  | list : PType → PType
  deriving DecidableEq, Repr

@[simp] def PType.denote : PType → Type
  | .bool => Bool
  | .cont t => PType.denote t → Bool
  | .unit => PUnit
  | .prod t1 t2 => PType.denote t1 × PType.denote t2
  | .sum t1 t2 => Sum (PType.denote t1) (PType.denote t2)
  | .nat => Nat
  | .list t => List (PType.denote t)

@[simp] def foldStepType (tls tst : PType) : PType :=
  .prod (.prod tls tst) (.cont tst)

@[simp] def foldArgType (tls tst : PType) : PType :=
  .prod (.prod (.prod (.cont (foldStepType tls tst)) tst) (.list tls)) (.cont tst)

mutual
  inductive PTerm (var : PType → Type) (result : PType) : Type where
    | halt : var result → PTerm var result
    | app : var (.cont t) → var t → PTerm var result
    | bind : PPrimop var result t → (var t → PTerm var result) → PTerm var result
    | case : var (.sum t1 t2) →
        (var t1 → PTerm var result) →
        (var t2 → PTerm var result) →
        PTerm var result
    | natCase : var .nat →
        PTerm var result →
        (var .nat → PTerm var result) →
        PTerm var result

  inductive PPrimop (var : PType → Type) (result : PType) : PType → Type where
    | var : var t → PPrimop var result t
    | tru : PPrimop var result .bool
    | fals : PPrimop var result .bool
    | abs : (var t → PTerm var result) → PPrimop var result (.cont t)
    | unitIntro : PPrimop var result .unit
    | pair : var t1 → var t2 → PPrimop var result (.prod t1 t2)
    | fst : var (.prod t1 t2) → PPrimop var result t1
    | snd : var (.prod t1 t2) → PPrimop var result t2
    | inl : var t1 → PPrimop var result (.sum t1 t2)
    | inr : var t2 → PPrimop var result (.sum t1 t2)
    | zero : PPrimop var result .nat
    | succ : var .nat → PPrimop var result .nat
    | nil : PPrimop var result (.list t)
    | cons : var t → var (.list t) → PPrimop var result (.list t)
    | fold : PPrimop var result (.cont (foldArgType tls tst))
end

abbrev PTermClosed (result : PType) := (var : PType → Type) → PTerm var result
abbrev PPrimopClosed (result t : PType) := (var : PType → Type) → PPrimop var result t

@[simp] def kfoldLeft {tst tls : Type}
    (f : ((tls × tst) × (tst → Bool)) → Bool) :
    tst → List tls → (tst → Bool) → Bool
  | s, [], k => k s
  | s, h :: t, k => f ((h, s), fun s' => kfoldLeft f s' t k)

mutual
  @[simp] def PTerm.denote {result : PType} :
      PTerm PType.denote result → (PType.denote result → Bool) → Bool
    | .halt v, k => k v
    | .app f x, _ => f x
    | .bind p e, k => PTerm.denote (e (PPrimop.denote p k)) k
    | .case x e1 e2, k =>
        match x with
        | .inl y1 => PTerm.denote (e1 y1) k
        | .inr y2 => PTerm.denote (e2 y2) k
    | .natCase x e1 e2, k =>
        match x with
        | Nat.zero => PTerm.denote e1 k
        | Nat.succ n => PTerm.denote (e2 n) k

  @[simp] def PPrimop.denote {result t : PType} :
      PPrimop PType.denote result t → (PType.denote result → Bool) → PType.denote t
    | .var v, _ => v
    | .tru, _ => true
    | .fals, _ => false
    | .abs e, k => fun x => PTerm.denote (e x) k
    | .unitIntro, _ => PUnit.unit
    | .pair v1 v2, _ => (v1, v2)
    | .fst v, _ => v.1
    | .snd v, _ => v.2
    | .inl v, _ => Sum.inl v
    | .inr v, _ => Sum.inr v
    | .zero, _ => Nat.zero
    | .succ v, _ => Nat.succ v
    | .nil, _ => []
    | .cons h t, _ => h :: t
    | .fold, _ =>
        fun arg =>
          let f := arg.1.1.1
          let s := arg.1.1.2
          let l := arg.1.2
          let k := arg.2
          kfoldLeft f s l k
end

@[simp] def PTermClosed.denote {result : PType} (e : PTermClosed result) :
    (PType.denote result → Bool) → Bool :=
  PTerm.denote (e PType.denote)

@[simp] def PPrimopClosed.denote {result t : PType} (p : PPrimopClosed result t) :
    (PType.denote result → Bool) → PType.denote t :=
  PPrimop.denote (p PType.denote)

end LeanCompiler.STLCPlus.CPS
