module

public import Guest.Cost.End.Decoder
public import Guest.Cost.End.DecoderSize
import Guest.Cost.Price.Decoder.LinkTotal

/-!
# The decoder's facts

`decoderFacts : DecoderFacts decoderProgram (decode ·.memory)`: the compilation covers it, its
size and layout (`Guest/Cost/End/DecoderSize.lean`), on a valid execution of the guest its function `0`
runs from the input array to the decoding's encoding (`decoderProgram_spec`, by
`decoderFlatD_encode`) at `decoderPrice`, within the components' prices (`decoder_price_le`, by
`Price.Dec.decoderPrice_le`).
-/

namespace LeanVM.Ram.End

open Cost.Ram

open LeanVM.Parameters LeanVM.Semantics LeanVM.Node LeanVM.Guest LeanVM.Guest.End
open LeanVM.Ram.Decoder
open Cost.Ram.Lang
open Cost.Ram.Lang (encodeValue)

@[expose] public section

/-- **Function `0`'s run on a valid execution's input**: to the decoding's encoding. -/
theorem decoderProgram_spec {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) (hl : WithinLimits t) :
    RunsBodyS decoderProgram 0 Dict.empty
      [encodeValue (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray]
      (encodeValue (Cost.Machine.encode (decode t.memory)))
      (decoderFlatD Dict.empty (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray).1
      (decoderPrice (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray) := by
  rw [← decoderFlatD_encode hv hl]
  exact decoderProgram_runs _

/-- **The decoder's price within the components'**: the input's, the core's, the output's, the
decoder's obligations holding. -/
theorem decoder_price_le (hD : DecoderObligations) (input : PublicInput)
    (t : Execution guestProgram) (hv : ValidExecution guestProgram input t) (hl : WithinLimits t) :
    decoderPrice (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray ≤
      Dec.parse * (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).length +
        Dec.core t.stepCount t.logMemorySize +
        Dec.flat * (Cost.Machine.encode (decode t.memory)).length := by
  have h := Price.Dec.decoderPrice_le hD hv hl
  unfold Price.Dec.decConst Price.Dec.readersConst Price.Dec.readersWord Price.Dec.dlB at h
  unfold Dec.core Dec.parse Dec.flat Dec.coreStep Dec.coreWord Dec.coreConst
  generalize 2 ^ t.logMemorySize = M at *
  omega

/-- **The decoder's facts**, its obligations holding. -/
noncomputable def decoderFacts (hD : DecoderObligations) :
    DecoderFacts decoderProgram fun t ↦ decode t.memory where
  supported := decoderProgram_supported
  size_le := by
    rw [decoderProgram_size]
    decide
  layout := by
    rw [decoderProgram_layout]
    decide
  price t := decoderPrice (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray
  spec _ _ hv hl := ⟨_, decoderProgram_spec hv hl⟩
  price_le := decoder_price_le hD

end

end LeanVM.Ram.End

namespace LeanVM.CostMachine

open Cost.Machine

/-- **The guest decoder's program**: the compiled decoder (`Ram.End.decoderProgram`), on the
statement's machine. -/
@[expose] public def guestWitnessDecoderProgram : Program :=
  Cost.Ram.compile Ram.End.decoderProgram

/-- **Knowledge soundness of the guest decoder's program**, its obligations holding. -/
public theorem guestWitnessDecoderProgram_sound (hD : Guest.End.DecoderObligations) :
    Node.GuestKnowledgeSoundness guestWitnessDecoderProgram :=
  Ram.End.guestKnowledge_of_decode hD (Ram.End.decoderFacts hD)

end LeanVM.CostMachine
