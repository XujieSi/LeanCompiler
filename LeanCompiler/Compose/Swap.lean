import LeanCompiler.Compose.SwapPre

namespace LeanCompiler.Compose.Swap

open LeanCompiler.Compose.CPSifySpec
open LeanCompiler.Compose.SwapPre

abbrev comp : Compilation := SwapPre.comp
abbrev self : Compilation := comp

end LeanCompiler.Compose.Swap
