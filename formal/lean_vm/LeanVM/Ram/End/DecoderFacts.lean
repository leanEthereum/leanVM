module

public import LeanVM.Ram.End.Decoder
public import LeanVM.Ram.End.DecoderSize
import LeanVM.Ram.Price.Decoder.LinkTotal

/-!
# The decoder's facts

`decoderFacts : DecoderFacts decoderProgram (decode decoderPcs ·.memory ·.keccakRows)`: the
compilation covers it, its
size and layout (`Ram/End/DecoderSize.lean`), on a valid execution of the guest its function `0`
runs from the input array to the decoding's encoding (`decoderProgram_spec`, by
`decoderFlatD_encode`) at `decoderPrice`, within the components' prices (`decoder_price_le`, by
`Price.Dec.decoderPrice_le`).
-/

namespace LeanVM.Ram.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Node LeanVM.Guest LeanVM.Guest.End
open LeanVM.Ram.Decoder
open LeanVM.Ram.Lang (encodeValue)

@[expose] public section

/-- **Function `0`'s run on a valid execution's input**: to the decoding's encoding. -/
theorem decoderProgram_spec {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    RunsBodyS decoderProgram 0 Dict.empty
      [encodeValue (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray]
      (encodeValue (CostMachine.encode (decode decoderPcs t.memory t.keccakRows)))
      (decoderFlatD Dict.empty (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray).1
      (decoderPrice (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray) := by
  rw [← decoderFlatD_encode hv]
  exact decoderProgram_runs _

/-- **The decoder's price within the components'**: the input's, the core's, the output's, the
decoder's obligations holding. -/
theorem decoder_price_le (hD : DecoderObligations decoderPcs) (input : PublicInput)
    (t : Execution guestProgram) (hv : ValidExecution guestProgram input t) :
    decoderPrice (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray ≤
      Dec.parse * (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).length +
        Dec.core t.stepCount t.keccakRows.length t.logMemorySize +
        Dec.flat * (CostMachine.encode (decode decoderPcs t.memory t.keccakRows)).length := by
  have h := Price.Dec.decoderPrice_le hD hv
  unfold Price.Dec.decConst Price.Dec.readersConst Price.Dec.readersWord Price.Dec.dlB
    Price.Dec.rowsPrice at h
  unfold Dec.core Dec.parse Dec.flat Dec.coreStep Dec.coreRow Dec.coreWord Dec.coreConst
  generalize 2 ^ t.logMemorySize = M at *
  omega

/-- **The decoder's facts**, its obligations holding. -/
noncomputable def decoderFacts (hD : DecoderObligations decoderPcs) :
    DecoderFacts decoderProgram fun t ↦ decode decoderPcs t.memory t.keccakRows where
  supported := decoderProgram_supported
  size_le := by
    rw [decoderProgram_size]
    decide
  layout := by
    rw [decoderProgram_layout]
    decide
  price t := decoderPrice (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray
  spec _ _ hv := ⟨_, decoderProgram_spec hv⟩
  price_le := decoder_price_le hD

end

end LeanVM.Ram.End

namespace LeanVM.CostMachine

/-- **The guest decoder's program**: the compiled decoder (`Ram.End.decoderProgram`), on the
statement's machine. -/
@[expose] public def guestWitnessDecoderProgram : Program :=
  Ram.compile Ram.End.decoderProgram

/-- **Knowledge soundness of the guest decoder's program**, its obligations at the deployed
positions holding. -/
public theorem guestWitnessDecoderProgram_sound
    (hD : Guest.End.DecoderObligations Guest.End.decoderPcs) :
    Node.GuestKnowledgeSoundness guestWitnessDecoderProgram :=
  Ram.End.guestKnowledge_of_decode hD (Ram.End.decoderFacts hD)

end LeanVM.CostMachine
