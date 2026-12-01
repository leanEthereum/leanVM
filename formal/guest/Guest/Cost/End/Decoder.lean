module

public import LeanVM.Ram.End.Budget
public import LeanVM.Guest.DecodeBounds
public import LeanVM.Ram.Side

/-!
# The guest decoder's end theorem on the RAM

`GuestKnowledgeSoundness (compile P)` for any program `P` with the facts its compilation must
provide (`DecoderFacts`) for a decoder of executions whose decodings explain the input and are
short (`guestKnowledge_of_facts`), and for `decode` (`guestKnowledge_of_decode`).

Its function `0` runs from the input array to the decoding's encoding at a price within the
components' bounds, so within the draft budget (`decoder_total_le`), itself within the
statement's (`decoderBudget_le_statement`).
-/

namespace LeanVM.Ram.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Node LeanVM.Guest LeanVM.Guest.End
open LeanVM.Ram.Lang (MachineProgram encodeValue)

@[expose] public section

/-- **The budget is the statement's.** -/
theorem decoderBudget_le_statement {prog : Semantics.LeanIsaProgram} (t : Execution prog) :
    decoderBudget t.stepCount t.logMemorySize ≤ Node.guestWitnessDecoderBudget t :=
  le_rfl

/-- **What the compiled decoder `P` must provide**, for a decoder of executions `decoder`: the
compilation covers it, its size within the bound, its static cells and frames below `2^24`; on
every valid execution of the guest, its function `0` runs from the input array to the encoding of
`decoder`'s decoding at `price`, within the parse's (`Dec.parse` a number), the core's
(`Dec.core`) and the flattening's (`Dec.flat` a number). -/
structure DecoderFacts (P : MachineProgram) (decoder : Execution guestProgram → Decoding) where
  supported : RamSupported P = true
  size_le : (compile P).size ≤ guestWitnessDecoderSizeBound
  layout : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24
  price : Execution guestProgram → ℕ
  spec : ∀ input t, ValidExecution guestProgram input t → ∃ d, RunsBodyS P 0 Dict.empty
    [encodeValue (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray]
    (encodeValue (CostMachine.encode (decoder t))) d (price t)
  price_le : ∀ input t, ValidExecution guestProgram input t →
    price t ≤ Dec.parse * (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).length +
      Dec.core t.stepCount t.logMemorySize + Dec.flat * (CostMachine.encode (decoder t)).length

/-- **`GuestKnowledgeSoundness` of the compiled decoder**, from its facts, its decodings
explaining the input and short (`DecodingShort`). -/
theorem guestKnowledge_of_facts {P : MachineProgram} {decoder : Execution guestProgram → Decoding}
    (F : DecoderFacts P decoder) (hx : DecoderExplains decoder)
    (ho : ∀ input t, ValidExecution guestProgram input t → DecodingShort t (decoder t)) :
    GuestKnowledgeSoundness (compile P) := by
  intro input t hv
  obtain ⟨d, hrun⟩ := F.spec input t hv
  have hn := decoderInput_length_le t
  have hc := decoder_total_le (P := P) (by have := F.layout; omega) (F.price_le input t hv)
    le_rfl le_rfl le_rfl hn (ho input t hv)
  refine ⟨decoder t, outputWithin_of_runsBody F.supported hrun F.size_le ?_
    (hc.trans (decoderBudget_le_statement t)), hx input t hv⟩
  exact decoder_heap_le F.layout hv.1.2.1 hv.stepCount_lt hn (Nat.le_of_add_right_le hc)

/-- **`GuestKnowledgeSoundness` of a compiled program computing `decode`**. -/
theorem guestKnowledge_of_decode {P : MachineProgram}
    (F : DecoderFacts P fun t ↦ decode t.memory) : GuestKnowledgeSoundness (compile P) :=
  guestKnowledge_of_facts F decoderExplains_decode decode_short

end

end LeanVM.Ram.End
