module

public import Zkvm.Cost.End.ExtractorProgram
public import Cost.SizeEval
public import Zkvm.Cost.Lang
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The extractor's program, evaluated

A firewall (`AGENTS.md`): one kernel evaluation over the program's bodies (`extractorBodies`,
`Zkvm/Cost/End/ExtractorProgram.lean`), by `Eval.evalK` (`Cost/SizeEval.lean`), in a module of its own
that imports only the program's definition and `evalK`. Its indices increase from `0`
(`extractorBodies_incr`), so its bodies in order are `densify 0 extractorBodies`; the evaluation
gives the size of its compilation, its length, the support of its literals (it holds none) and
its heap's base and largest frame (`extractorProgram_supported`, `extractorProgram_size`,
`extractorProgram_layout`).
-/

namespace LeanVM.Ram.End

open Cost.Ram

@[expose] public section

/-- **The evaluation.** -/
theorem extractorProgram_eval :
    ramSizeOf (densify 0 extractorBodies) = 288261 ∧
      ramLengthOf (densify 0 extractorBodies) = 120056 ∧
      termsMax badLiteral (densify 0 extractorBodies) = 0 ∧
      (layoutOf ⟨densify 0 extractorBodies⟩).heapBase +
        (layoutOf ⟨densify 0 extractorBodies⟩).maxFrame = 718 := by
  have h : Eval.evalK (densify 0 extractorBodies) =
      (288261, 120056, 0, 718) := by
    decide +kernel
  rw [Eval.evalK_eq] at h
  simpa only [Prod.mk.injEq] using h

theorem extractorProgram_supported_size :
    RamSupported extractorProgram = true ∧ (compile extractorProgram).size = 288261 :=
  eval_ofList extractorBodies_incr extractorBodies_ne extractorProgram_eval.1
    extractorProgram_eval.2.1 (by decide) extractorProgram_eval.2.2.1

/-- The compilation covers the extractor. -/
theorem extractorProgram_supported : RamSupported extractorProgram = true :=
  extractorProgram_supported_size.1

/-- **The size of the extractor's compilation.** -/
theorem extractorProgram_size : (compile extractorProgram).size = 288261 :=
  extractorProgram_supported_size.2

/-- The heap's base and the largest frame. -/
theorem extractorProgram_layout :
    (layoutOf extractorProgram).heapBase + (layoutOf extractorProgram).maxFrame = 718 := by
  rw [extractorProgram, layoutOf_ofList (IncrFrom.of_incrFromB extractorBodies_incr)
    extractorBodies_ne]
  exact extractorProgram_eval.2.2.2

end

end LeanVM.Ram.End
