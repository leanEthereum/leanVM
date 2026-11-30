module

public import LeanVM.Ram.End.Decoder
public import LeanVM.Ram.End.DecoderSize

/-!
# The one-machine decoder's facts

`decoderFacts`: `DecoderFacts decoderProgram (decode ·.memory)` from its price bound (`price_le`,
the one field left to the price proofs): the compilation covers it, its size and layout
(`Ram/End/DecoderSize.lean`), and on a valid execution of the guest its function `0` runs from
the input array to the decoding's encoding (`decoderProgram_spec`, by `decoderFlatD_encode`) at
`decoderPrice`.
-/

namespace LeanVM.Ram.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Node LeanVM.Guest LeanVM.Guest.End
open LeanVM.Ram.Decoder
open LeanVM.Cost (encodeValue)

@[expose] public section

/-- **Function `0`'s run on a valid execution's input**: to the decoding's encoding. -/
theorem decoderProgram_spec {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    RunsBodyS decoderProgram 0 Dict.empty
      [encodeValue (Machine.encodeGuestWitnessDecoderInput guestProgram t).toArray]
      (encodeValue (Machine.encode (decode t.memory)))
      (decoderFlatD Dict.empty (Machine.encodeGuestWitnessDecoderInput guestProgram t).toArray).1
      (decoderPrice (Machine.encodeGuestWitnessDecoderInput guestProgram t).toArray) := by
  rw [← decoderFlatD_encode hv]
  exact decoderProgram_runs _

/-- **The decoder's facts**, from its price bound. -/
noncomputable def decoderFacts
    (price_le : ∀ input t, ValidExecution guestProgram input t →
      decoderPrice (Machine.encodeGuestWitnessDecoderInput guestProgram t).toArray ≤
        Dec.parse * (Machine.encodeGuestWitnessDecoderInput guestProgram t).length +
          Dec.core t.stepCount t.logMemorySize +
          Dec.flat * (Machine.encode (decode t.memory)).length) :
    DecoderFacts decoderProgram fun t ↦ decode t.memory where
  supported := decoderProgram_supported
  size_le := by
    rw [decoderProgram_size]
    decide
  layout := by
    rw [decoderProgram_layout]
    decide
  price t := decoderPrice (Machine.encodeGuestWitnessDecoderInput guestProgram t).toArray
  spec _ _ hv := ⟨_, decoderProgram_spec hv⟩
  price_le := price_le

end

end LeanVM.Ram.End
