import LeanCompiler.STLC.Source
import LeanCompiler.STLC.CPS
import LeanCompiler.STLC.CC
import LeanCompiler.STLC.CPSify

namespace LeanCompiler.STLC.Compile

open LeanCompiler.STLC.Source
open LeanCompiler.STLC.CPS
open LeanCompiler.STLC.CC
open LeanCompiler.STLC.CPSify

@[simp] def compileTy (t : Ty) : CType :=
  .data (cpsType t)

axiom CcTerm :
  ∀ {result : PType},
    PTermClosed result → CProgClosed result

axiom CcTerm_correct :
  ∀ {result : PType} (E : PTermClosed result) (k : PType.denote result → Bool),
    CProgClosed.denote (CcTerm E) k = PTermClosed.denote E k

@[simp] noncomputable def compile {t : Ty} (E : TermClosed t) : CProgClosed (cpsType t) :=
  CcTerm (CpsTerm E)

theorem compile_correct (E : TermClosed .bool) :
    CProgClosed.denote (compile E) (fun b => b) = TermClosed.denote E := by
  unfold compile
  simpa using Eq.trans
    (CcTerm_correct (E := CpsTerm E) (k := fun b => b))
    (CpsTerm_correct_bool (E := E) (k := fun b => b))

end LeanCompiler.STLC.Compile
