import LeanCompiler.Untyped.Compiler

namespace LeanCompiler.Untyped.Examples

open LeanCompiler.Untyped.Core
open LeanCompiler.Untyped.Compiler
open LeanCompiler.Untyped.Asm
open scoped LeanCompiler.Untyped.Core.Syntax

def eunit : Core.ExpClosed :=
  fun _ => ()

def econst42 : Core.ExpClosed :=
  fun _ => ^^42

def eboolFalse : Core.ExpClosed :=
  fun _ => Inl ()

def eboolTrue : Core.ExpClosed :=
  fun _ => Inr ()

def eident : Core.ExpClosed :=
  fun _ => Fun x => #x

def eidentApp : Core.ExpClosed :=
  fun var => (eident var) @ (eboolFalse var)

def ethrow : Core.ExpClosed :=
  fun _ => Throw ()

def ecatchUnit : Core.ExpClosed :=
  fun _ => (Throw ()) Catch _ex => ()

def eboolFromEqT : Core.ExpClosed :=
  fun _ => (^^7) == (^^7)

def eboolFromEqF : Core.ExpClosed :=
  fun _ => (^^7) == (^^8)

def ecaseOnEq : Core.ExpClosed :=
  fun _ => Case ((^^7) == (^^8)) Of _l => ^^10 | _r => ^^20

def erefWriteRead : Core.ExpClosed :=
  fun _ =>
    Let r := Ref (^^10) in
    Let _u := (#r ::= (^^21)) in
    !#r

/--
Recursive parity over a Peano-like encoding:
- zero is `Inl ()`
- successor is `Inr n`

The function computes parity by recursion and toggling a boolean result.
-/
def eparityNat2 : Core.ExpClosed :=
  fun _ =>
    Let parity :=
      (Fix self, n =>
        Case #n Of _z => Inl () | s =>
          Case (#self @ #s) Of _even => Inr () | _odd => Inl ()) in
    #parity @ (Inr (Inr (Inl ())))

def eparityNat3 : Core.ExpClosed :=
  fun _ =>
    Let parity :=
      (Fix self, n =>
        Case #n Of _z => Inl () | s =>
          Case (#self @ #s) Of _even => Inr () | _odd => Inl ()) in
    #parity @ (Inr (Inr (Inr (Inl ()))))

def runCompiled (e : Core.ExpClosed) : Asm.Heap 4 × Asm.Result :=
  Asm.runPr (CompileCore 4 e)

def run_eunit : Asm.Heap 4 × Asm.Result :=
  runCompiled eunit

def run_econst42 : Asm.Heap 4 × Asm.Result :=
  runCompiled econst42

def run_eboolFalse : Asm.Heap 4 × Asm.Result :=
  runCompiled eboolFalse

def run_eboolTrue : Asm.Heap 4 × Asm.Result :=
  runCompiled eboolTrue

def run_eboolFromEqT : Asm.Heap 4 × Asm.Result :=
  runCompiled eboolFromEqT

def run_eboolFromEqF : Asm.Heap 4 × Asm.Result :=
  runCompiled eboolFromEqF

def run_ecaseOnEq : Asm.Heap 4 × Asm.Result :=
  runCompiled ecaseOnEq

def run_erefWriteRead : Asm.Heap 4 × Asm.Result :=
  runCompiled erefWriteRead

def run_eparityNat2 : Asm.Heap 4 × Asm.Result :=
  runCompiled eparityNat2

def run_eparityNat3 : Asm.Heap 4 × Asm.Result :=
  runCompiled eparityNat3

def run_ethrow : Asm.Heap 4 × Asm.Result :=
  runCompiled ethrow

def run_ecatchUnit : Asm.Heap 4 × Asm.Result :=
  runCompiled ecatchUnit

def decodeAnsNat {nRegs : Nat} : Asm.Heap nRegs × Asm.Result → Option Nat
  | (_, Asm.Result.Ans n) => some n
  | (_, Asm.Result.Ex _) => none

def decodeExNat {nRegs : Nat} : Asm.Heap nRegs × Asm.Result → Option Nat
  | (_, Asm.Result.Ans _) => none
  | (_, Asm.Result.Ex n) => some n

/--
Decode a pointer to the encoded boolean shape `[tag, unitPayload]`:
- `tag = 0` means `Inl ()` (false)
- `tag = 1` means `Inr ()` (true)
-/
def decodeBoolPtr {nRegs : Nat} (h : Asm.Heap nRegs) (p : Nat) : Option Bool :=
  match Asm.heapGet h p, Asm.heapGet h (p + 1) with
  | 0, 0 => some false
  | 1, 0 => some true
  | _, _ => none

def decodeAnsBool {nRegs : Nat} : Asm.Heap nRegs × Asm.Result → Option Bool
  | (h, Asm.Result.Ans p) => decodeBoolPtr h p
  | (_, Asm.Result.Ex _) => none

theorem run_eunit_expected :
    decodeAnsNat run_eunit = some 0 := by
  native_decide

theorem run_econst42_expected :
    decodeAnsNat run_econst42 = some 42 := by
  native_decide

theorem run_eboolFalse_expected :
    decodeAnsBool run_eboolFalse = some false := by
  native_decide

theorem run_eboolTrue_expected :
    decodeAnsBool run_eboolTrue = some true := by
  native_decide

theorem run_eboolFromEqT_expected :
    decodeAnsBool run_eboolFromEqT = some true := by
  native_decide

theorem run_eboolFromEqF_expected :
    decodeAnsBool run_eboolFromEqF = some false := by
  native_decide

theorem run_ecaseOnEq_expected :
    decodeAnsNat run_ecaseOnEq = some 10 := by
  native_decide

theorem run_erefWriteRead_expected :
    decodeAnsNat run_erefWriteRead = some 21 := by
  native_decide

theorem run_ethrow_expected :
    decodeExNat run_ethrow = some 0 := by
  native_decide

theorem run_ecatchUnit_expected :
    decodeAnsNat run_ecatchUnit = some 0 := by
  native_decide

end LeanCompiler.Untyped.Examples
