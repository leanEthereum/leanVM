module

public import Guest.Cost.End.DecoderProgram
public import Guest.Cost.Lang
import Cost.SizeEval

/-!
# The decoder's program, evaluated

A firewall (`AGENTS.md`): one kernel evaluation over the program's bodies (`decoderBodies`,
`Guest/Cost/End/DecoderProgram.lean`), by `Eval.evalK` (`Cost/SizeEval.lean`), in a module of its own
that imports only the program's definition and `evalK`. Its indices increase from `0`
(`decoderBodies_incr`), so its bodies in order are `densify 0 decoderBodies`; the evaluation
gives the size of its compilation, its length, the support of its literals (none holds a
closure) and its heap's base and largest frame (`decoderProgram_supported`,
`decoderProgram_size`, `decoderProgram_layout`). The literals (the tables,
`Guest/Cost/Decoder/Lib.lean`) are read as the constructors their `kernel_lit` wrote.
-/

namespace LeanVM.Ram.End

open Cost.Ram

@[expose] public section

-- The kernel's evaluation walks the positions tables' literals too, past the default heartbeats.
set_option maxHeartbeats 800000 in
/-- **The evaluation.** -/
theorem decoderProgram_eval :
    ramSizeOf (densify 0 decoderBodies) = 308362 ∧
      ramLengthOf (densify 0 decoderBodies) = 139128 ∧
      termsMax badLiteral (densify 0 decoderBodies) = 0 ∧
      (layoutOf ⟨densify 0 decoderBodies⟩).heapBase +
        (layoutOf ⟨densify 0 decoderBodies⟩).maxFrame = 63931 := by
  have h : Eval.evalK (densify 0 decoderBodies) =
      (308362, 139128, 0, 63931) := by
    decide +kernel
  rw [Eval.evalK_eq] at h
  simpa only [Prod.mk.injEq] using h

theorem decoderProgram_supported_size :
    RamSupported decoderProgram = true ∧ (compile decoderProgram).size = 308362 :=
  eval_ofList decoderBodies_incr decoderBodies_ne decoderProgram_eval.1
    decoderProgram_eval.2.1 (by decide) decoderProgram_eval.2.2.1

/-- The compilation covers the decoder. -/
theorem decoderProgram_supported : RamSupported decoderProgram = true :=
  decoderProgram_supported_size.1

/-- **The size of the decoder's compilation.** -/
theorem decoderProgram_size : (compile decoderProgram).size = 308362 :=
  decoderProgram_supported_size.2

/-- The heap's base and the largest frame. -/
theorem decoderProgram_layout :
    (layoutOf decoderProgram).heapBase + (layoutOf decoderProgram).maxFrame = 63931 := by
  rw [decoderProgram, layoutOf_ofList (IncrFrom.of_incrFromB decoderBodies_incr)
    decoderBodies_ne]
  exact decoderProgram_eval.2.2.2

end

end LeanVM.Ram.End
