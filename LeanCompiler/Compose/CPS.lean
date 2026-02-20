import LeanCompiler.Compose.Result

namespace LeanCompiler.Compose.CPS

open LeanCompiler.Compose.Result

mutual
  inductive Exp (var : Type) : Type where
    | EHalt : Exp var
    | Call : var → var → Exp var
    | Bind : Primop var → (var → Exp var) → Exp var
    | ECase : var → (var → Exp var) → (var → Exp var) → Exp var
    | EUncaught : Exp var

  inductive Primop (var : Type) : Type where
    | Abs : (var → var → Exp var) → Primop var
    | Unit : Primop var
    | Pair : var → var → Primop var
    | EFst : var → Primop var
    | ESnd : var → Primop var
    | EInl : var → Primop var
    | EInr : var → Primop var
    | New : var → Primop var
    | Read : var → Primop var
    | Write : var → var → Primop var
end

abbrev ExpClosed : Type 1 := (var : Type) → Exp var
abbrev PrimopClosed : Type 1 := (var : Type) → Primop var

instance {var : Type} : Inhabited (Exp var) := ⟨.EHalt⟩
instance {var : Type} : Inhabited (Primop var) := ⟨.Unit⟩

inductive Val : Type where
  | VCont : Nat → Val
  | VUnit : Val
  | VPair : Val → Val → Val
  | VInl : Val → Val
  | VInr : Val → Val
  | VRef : Nat → Val
  deriving DecidableEq, Repr

abbrev ExpV : Type := Exp Val
abbrev PrimopV : Type := Primop Val

abbrev Closure : Type := Val → Val → ExpV
abbrev Closures : Type := List Closure
abbrev Heap : Type := List Val

@[simp] def updateAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: updateAt xs n v

@[simp] def lookup? {α : Type} (xs : List α) (n : Nat) : Option α :=
  xs[n]?

inductive EvalP : Closures → Heap → PrimopV → Closures → Heap → Val → Prop where
  | EvalAbs : ∀ s h e1,
      EvalP s h (.Abs e1) (e1 :: s) h (.VCont s.length)

  | EvalUnit : ∀ s h,
      EvalP s h .Unit s h .VUnit

  | EvalPair : ∀ s h v1 v2,
      EvalP s h (.Pair v1 v2) s h (.VPair v1 v2)
  | EvalFst : ∀ s h v1 v2,
      EvalP s h (.EFst (.VPair v1 v2)) s h v1
  | EvalSnd : ∀ s h v1 v2,
      EvalP s h (.ESnd (.VPair v1 v2)) s h v2

  | EvalInl : ∀ s h v,
      EvalP s h (.EInl v) s h (.VInl v)
  | EvalInr : ∀ s h v,
      EvalP s h (.EInr v) s h (.VInr v)

  | EvalNew : ∀ s h v,
      EvalP s h (.New v) s (v :: h) (.VRef h.length)
  | EvalRead : ∀ s h r v,
      lookup? h r = some v →
      EvalP s h (.Read (.VRef r)) s h v
  | EvalWrite : ∀ s h r v,
      EvalP s h (.Write (.VRef r) v) s (updateAt h r v) .VUnit

inductive Eval : Closures → Heap → ExpV → Result → Prop where
  | EvalHalt : ∀ s h,
      Eval s h .EHalt .Ans
  | EvalApp : ∀ s1 h1 l v1 (f : Closure) v2,
      lookup? s1 l = some f →
      Eval s1 h1 (f (.VCont l) v1) v2 →
      Eval s1 h1 (.Call (.VCont l) v1) v2

  | EvalBind : ∀ s1 h1 p e s2 h2 v1 v2,
      EvalP s1 h1 p s2 h2 v1 →
      Eval s2 h2 (e v1) v2 →
      Eval s1 h1 (.Bind p e) v2
  | EvalCaseL : ∀ s1 h1 v e1 e2 r,
      Eval s1 h1 (e1 v) r →
      Eval s1 h1 (.ECase (.VInl v) e1 e2) r
  | EvalCaseR : ∀ s1 h1 v e1 e2 r,
      Eval s1 h1 (e2 v) r →
      Eval s1 h1 (.ECase (.VInr v) e1 e2) r

  | EvalUncaught : ∀ s h,
      Eval s h .EUncaught .Ex

end LeanCompiler.Compose.CPS
