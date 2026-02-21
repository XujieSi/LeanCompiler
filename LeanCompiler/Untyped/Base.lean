namespace LeanCompiler.Untyped.Base

abbrev Base := Nat

@[simp] def encode (b : Base) : Nat := b

@[simp] theorem encode_inj {x y : Base} : encode x = encode y -> x = y := by
  intro h
  simpa [encode] using h

instance : DecidableEq Base := inferInstance

end LeanCompiler.Untyped.Base
