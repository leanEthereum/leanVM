module

public import LeanVM.Guest.EndFinal
public import Statement.Theorems
public import LeanVM.Machine.Bridge

/-!
# The guest decoder as a program: from its specification to `GuestKnowledgeSoundness`

`GuestKnowledgeSoundness D` (`Statement/LeanVmGuest.lean`) takes the decoder as a program `D` of
the statement's machine, run within `guestWitnessDecoderBudget` on the encoded execution, its
output the encoding of a decoding. The compiled decoder is a program of the compiler's machine
(`Cost/Machine.lean`), translated (`Machine.translate`), so the specification is the compiler's. The proofs read a decoding off an execution (`decoder : Execution guest → Decoding`;
`guest_knowledge` for `decode`, which reads it off the memory). Two facts relate them:

* **`DecoderProgramSpec D decoder`**: `D`'s size is within `Cost.decoderSizeBound`, and on
  every valid execution `D` outputs, within its budget, the encoding of `decoder`'s decoding;
* **`DecoderExplains decoder`**: on every valid execution, `decoder`'s decoding explains the public
  input (`ExplainsPublicInput`); for `decode` it is `guest_knowledge` (`decoderExplains_decode`).

From them, the translation covering `D` and its size within `guestWitnessDecoderSizeBound`,
**`guestKnowledge_of_spec : GuestKnowledgeSoundness (translate D)`**, the decoding `decoder t`:
the translation runs at most eight times the price (`Machine.simulate`), and
`guestWitnessDecoderBudget` is eight times `Cost.decoderBudget` (`decoderBudget_eight`).
For the compiled decoder `LeanVM.Cost.compiledGuestWitnessDecoder` and `decode`, both are proved
(`Cost/DecoderSpec.lean`'s `decoderProgram_spec` with `Cost/Bounds/Guest/Budget.lean`'s
`decoderPriceWithinBudget`; `decoderExplains_decode`), and `LeanVM.theorems_hold` takes no
hypothesis.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Node LeanVM.Cost

@[expose] public section

/-- **What the guest decoder program must satisfy**, for a decoder of executions
`decoder`: its size is within `Cost.decoderSizeBound`, and on every valid execution of the guest
it outputs, within its budget, the encoding of `decoder`'s decoding. -/
structure DecoderProgramSpec (decoderProgram : Cost.MachineProgram) (decoder : Execution guestProgram → Decoding) :
    Prop where
  /-- The size bound. -/
  size : decoderProgram.size ≤ Cost.decoderSizeBound
  /-- The program computes `decoder` within its budget on every valid execution. -/
  computes : ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    outputWithin decoderProgram Cost.decoderSizeBound (Cost.decoderBudget t)
        (encodeGuestWitnessDecoderInput guestProgram t) = some (encodeValue (decoder t))

/-- **The decoder's decodings explain the public input**: on every valid execution of the guest
on a public input, `decoder`'s decoding explains it (`ExplainsPublicInput`). -/
def DecoderExplains (decoder : Execution guestProgram → Decoding) : Prop :=
  ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t → ExplainsPublicInput input (decoder t)

/-- `decode`, read off the memory, explains the public input: `guest_knowledge`. -/
theorem decoderExplains_decode : DecoderExplains fun t ↦ decode t.memory := guest_knowledge

/-- The statement's budget is eight times the compiler's machine's. -/
theorem decoderBudget_eight (t : Execution guestProgram) :
    8 * Cost.decoderBudget t = guestWitnessDecoderBudget t := by
  unfold Cost.decoderBudget guestWitnessDecoderBudget
  ring

/-- **`GuestKnowledgeSoundness` of the translated decoder program**, from its spec, its decoder's
decodings explaining the input, the translation covering it and its size within the bound. -/
theorem guestKnowledge_of_spec {decoderProgram : Cost.MachineProgram}
    {decoder : Execution guestProgram → Decoding} (h : DecoderProgramSpec decoderProgram decoder)
    (hx : DecoderExplains decoder) (hP : Machine.Supported decoderProgram)
    (hS : (Machine.translate decoderProgram).size ≤ guestWitnessDecoderSizeBound) :
    GuestKnowledgeSoundness (Machine.translate decoderProgram) := fun input t hv ↦ by
  refine ⟨decoder t, ?_, hx input t hv⟩
  obtain ⟨c, hc, hrun⟩ := Machine.cost_runsBody_le_of_outputWithin (h.computes input t hv)
  have hin : Machine.encodeGuestWitnessDecoderInput guestProgram t =
      Machine.trValue (Machine.Layout.ofProgram decoderProgram).keys
        (Cost.encodeGuestWitnessDecoderInput guestProgram t) := by
    simp [Machine.encodeGuestWitnessDecoderInput, Cost.encodeGuestWitnessDecoderInput]
  have hb := decoderBudget_eight t
  rw [hin, Machine.outputWithin_translate hP hrun
    (by simp [Cost.encodeGuestWitnessDecoderInput]) hS (by omega)]
  simp

/-- **`GuestKnowledgeSoundness` of a program that computes `decode`**, translated: its spec. -/
theorem guestKnowledge_of_decode {decoderProgram : Cost.MachineProgram}
    (h : DecoderProgramSpec decoderProgram fun t ↦ decode t.memory)
    (hP : Machine.Supported decoderProgram)
    (hS : (Machine.translate decoderProgram).size ≤ guestWitnessDecoderSizeBound) :
    GuestKnowledgeSoundness (Machine.translate decoderProgram) :=
  guestKnowledge_of_spec h decoderExplains_decode hP hS

end

end LeanVM.Guest.End
