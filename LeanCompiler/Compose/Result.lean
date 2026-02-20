namespace LeanCompiler.Compose.Result

inductive Result : Type where
  | Ans : Result
  | Ex : Result
  deriving DecidableEq, Repr

end LeanCompiler.Compose.Result
