module

public import LeanVM.Cost.DecoderSize
public import LeanVM.Cost.Decoder.TopEq
public import LeanVM.Guest.DecoderProgram
public import LeanVM.Cost.Flat.Parse
public import LeanVM.Cost.Flat.Encode
public import LeanVM.Cost.Flat.DecodeLength
public import LeanVM.Cost.Flat.EncodePrice
public import LeanVM.Cost.Flat.Entry
public import LeanVM.Cost.FlatDecoderProgram
public import LeanVM.Ram.DecoderSize

/-!
# The guest decoder program and its specification

`compiledGuestWitnessDecoder` (`Cost/DecoderSize.lean`, where its size is evaluated): the entry
(`decoderEntryBody`, `Cost/DecoderProgram.lean`), then the compiled top's bodies (`decTopC`,
`Decoder/Top.lean`). On every valid execution `t` of the guest, its output is the encoding of the
deployed decoder's decoding `End.decode t.memory`: the entry runs the top on the program, `κ` and
the memory vector (`runsBody_decoderEntry`), the top's spec gives its value (`decTopC.costSpec`),
which is `End.decode` (`decTop_eq`).

Its price within the budget (`DecoderPriceWithinBudget`, `Cost.decoderBudget`) is a hypothesis
here, so that this module does not import the cost bounds; `Cost/Bounds/Guest/Budget.lean` proves
it (`LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget`).

The end theorem's decoder is the flat one (`decoderFlat`: the flat input parsed, the top, its
decoding flattened; `decoderFlatC`, the memory vector passed as the memory's array,
`cost_memory_vector`), compiled to the RAM (`Machine.guestWitnessDecoderProgram`). Its
specification, `flatDecoderProgram_spec_of`: on every valid execution its price is within
`decoderBudget'` (`flatDecoder_price_le`: the parse's `212` per input number, the top's within
`Cost.decoderBudget`, a hypothesis here, `FlatDecoderPriceWithinBudget`, the flattening's `46` per
number of at most `outBound`, `encode_decode_length_le`); `Cost/Bounds/Guest/Budget.lean` proves
the hypothesis and states `flatDecoderProgram_spec`, which `LeanVM.lean` takes.
-/

namespace LeanVM.Cost

open LeanVM.Parameters LeanVM.Semantics LeanVM.Cost.Decoder LeanVM.Node

public section

/-- The program holds the top's bodies. -/
theorem decoderProgram_includes : Includes compiledGuestWitnessDecoder decTopC.costDeps :=
  decoderProgramOf_includes decoderProgram_indices_increasing

/-- The program's function `0` is the entry. -/
theorem decoderProgram_entry : compiledGuestWitnessDecoder[0]? = some (decoderEntryBody
    decTopC.costIdx) :=
  decoderProgramOf_entry decoderProgram_indices_increasing

/-- The top's price on the program, `κ` and the memory vector, in a program `P` holding its
bodies, and `13` (the value-form entry's). -/
@[expose] noncomputable def decTopPrice (P : MachineProgram) (prog : LeanIsaProgram)
    (t : Execution prog) : ℕ :=
  machineCost P decTopC.costIdx
    [encodeValue prog, encodeValue t.logMemorySize, encodeValue (memoryVector t.memory)] + 13

/-- **The program's price** on an execution: the top's on the program, `κ` and the memory vector,
and the entry's `13`. -/
@[expose] noncomputable def decoderProgramPrice (prog : LeanIsaProgram) (t : Execution prog) : ℕ :=
  decTopPrice compiledGuestWitnessDecoder prog t

/-- **The deployed decoder, on executions**: `End.decode` of the memory. A constant, so that the
specification's field reads `memoryDecoder t` as stated here (the kernel, matching
`encodeValue ((fun t ↦ …) t)` with `encodeValue (End.decode t.memory)`, would unfold the
encoding, then the decoder, before reducing the redex). -/
noncomputable def memoryDecoder (t : Execution LeanVM.Guest.guestProgram) : Decoding :=
  LeanVM.Guest.End.decode t.memory

/-- **The program computes the deployed decoder**, at its price. -/
theorem runsBody_decoderProgram (t : Execution LeanVM.Guest.guestProgram) :
    RunsBody compiledGuestWitnessDecoder 0
      [encodeGuestWitnessDecoderInput LeanVM.Guest.guestProgram t] (encodeValue (memoryDecoder t))
      (decoderProgramPrice LeanVM.Guest.guestProgram t) := by
  have h : memoryDecoder t =
      decTop LeanVM.Guest.guestProgram t.logMemorySize (memoryVector t.memory) :=
    (decTop_eq t.memory).symm
  rw [h]
  exact runsBody_decoderEntry decoderProgram_entry LeanVM.Guest.guestProgram t
    (decTopC.costSpec compiledGuestWitnessDecoder decoderProgram_includes
      LeanVM.Guest.guestProgram t.logMemorySize (memoryVector t.memory))

/-- **The decoder program's price is within its budget** on every valid execution of the guest
(`Cost.decoderBudget`, `Cost/Machine.lean`): the fact the decoder's specification takes,
proved by `LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget` (`Cost/Bounds/Guest/Budget.lean`). -/
@[expose] def DecoderPriceWithinBudget : Prop :=
  ∀ input (t : Execution LeanVM.Guest.guestProgram),
    ValidExecution LeanVM.Guest.guestProgram input t →
    decTopPrice compiledGuestWitnessDecoder LeanVM.Guest.guestProgram t ≤ Cost.decoderBudget t

/-- What the decoder program on the value-form input satisfies (`encodeGuestWitnessDecoderInput`):
on every valid execution of the guest, its entry runs within `Cost.decoderBudget` to the encoding
of `decoder`'s decoding. -/
def DecoderProgramSpecValue (decoderProgram : MachineProgram)
    (decoder : Execution LeanVM.Guest.guestProgram → Decoding) : Prop :=
  ∀ input (t : Execution LeanVM.Guest.guestProgram),
    ValidExecution LeanVM.Guest.guestProgram input t →
    ∃ c ≤ Cost.decoderBudget t, RunsBody decoderProgram 0
      [encodeGuestWitnessDecoderInput LeanVM.Guest.guestProgram t] (encodeValue (decoder t)) c

/-- The specification for `memoryDecoder`. -/
theorem decoderProgram_spec_memoryDecoder (hprice : DecoderPriceWithinBudget) :
    DecoderProgramSpecValue compiledGuestWitnessDecoder memoryDecoder :=
  fun input t hv ↦ ⟨_, hprice input t hv, runsBody_decoderProgram t⟩

/-- **The decoder program's specification**, on the value-form input, its price within the budget
given (`DecoderPriceWithinBudget`, proved in `Cost/Bounds/Guest/Budget.lean`). -/
theorem decoderProgram_spec (hprice : DecoderPriceWithinBudget) :
    DecoderProgramSpecValue compiledGuestWitnessDecoder fun t ↦ LeanVM.Guest.End.decode t.memory :=
  (show memoryDecoder = fun t ↦ LeanVM.Guest.End.decode t.memory from rfl) ▸
    decoderProgram_spec_memoryDecoder hprice

theorem flatDecoder_includes_decTop : Includes compiledFlatDecoder decTopC.costDeps := by
  have := flatDecoder_includes
  includes

/-- On the guest's executions, the flat decoder flattens the deployed decoder's decoding. -/
theorem decoderFlat_encode (t : Execution LeanVM.Guest.guestProgram) :
    decoderFlat (Machine.encodeGuestWitnessDecoderInput LeanVM.Guest.guestProgram t).toArray =
      Machine.encode (memoryDecoder t) := by
  rw [decoderFlat, parseDecoderInput_encode]
  dsimp only
  rw [decTop_eq, Flat.flatDecoding_eq,
    show LeanVM.Guest.End.decode t.memory = memoryDecoder t from rfl]

/-- **The flat decoder's top's price is within the budget** on every valid execution of the guest
(`Cost.decoderBudget`): the fact the flat decoder's specification takes, proved by
`LeanVM.Cost.Bounds.Guest.flatDecoderPriceWithinBudget` (`Cost/Bounds/Guest/Budget.lean`). -/
@[expose] def FlatDecoderPriceWithinBudget : Prop :=
  ∀ input (t : Execution LeanVM.Guest.guestProgram),
    ValidExecution LeanVM.Guest.guestProgram input t →
    decTopPrice compiledFlatDecoder LeanVM.Guest.guestProgram t ≤ Cost.decoderBudget t

/-- **The compiled flat decoder's price within `decoderBudget'`** on a valid execution of the
guest, its top's within the budget: the parse (`parseDecoderInputC_price`), the top, the memory
vector's `1`, the flattening (`flatDecodingC_price`, at most `outBound` numbers,
`encode_decode_length_le`) and the matches and the entry. -/
theorem flatDecoder_price_le (hprice : FlatDecoderPriceWithinBudget) (input : PublicInput)
    (t : Execution LeanVM.Guest.guestProgram)
    (hv : ValidExecution LeanVM.Guest.guestProgram input t) :
    machineCost compiledFlatDecoder decoderFlatC.costIdx
        [encodeValue (Machine.encodeGuestWitnessDecoderInput LeanVM.Guest.guestProgram t).toArray] +
        2 ≤ decoderBudget' t := by
  have hP := flatDecoder_includes
  have hd := hprice input t hv
  have hκ : t.logMemorySize ≤ 30 := hv.1.2.1
  have hM : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hn := LeanVM.Guest.End.decoderInput_length_le t
  have hp := Flat.parseDecoderInputC_price compiledFlatDecoder (by includes)
    LeanVM.Guest.guestProgram t (by omega)
  have ho := Flat.encode_decode_length_le hv
  rw [← decTop_eq] at ho
  unfold Flat.outBound at ho
  have hf := Flat.flatDecodingC_price compiledFlatDecoder (by includes)
    (decTop LeanVM.Guest.guestProgram t.logMemorySize (memoryVector t.memory)) (by omega)
  rw [decoderFlatC.costEq compiledFlatDecoder hP, parseDecoderInput_encode]
  dsimp only
  unfold decoderBudget' decTopPrice at *
  omega

/-- **The flat decoder program's specification**, its top's price within the budget given
(`FlatDecoderPriceWithinBudget`, proved in `Cost/Bounds/Guest/Budget.lean`, which states
`flatDecoderProgram_spec`). -/
theorem flatDecoderProgram_spec_of (hprice : FlatDecoderPriceWithinBudget) :
    LeanVM.Guest.End.DecoderProgramSpec compiledFlatDecoder fun t ↦ LeanVM.Guest.End.decode
      t.memory := by
  have h : LeanVM.Guest.End.DecoderProgramSpec compiledFlatDecoder memoryDecoder :=
    fun input t hv ↦ by
      have hrun := compiledFlatDecoder_costSpec
        (Machine.encodeGuestWitnessDecoderInput LeanVM.Guest.guestProgram t).toArray
      rw [decoderFlat_encode] at hrun
      exact ⟨_, flatDecoder_price_le hprice input t hv, hrun⟩
  exact (show memoryDecoder = fun t ↦ LeanVM.Guest.End.decode t.memory from rfl) ▸ h

end

end LeanVM.Cost

namespace LeanVM.Machine

open LeanVM.Cost LeanVM.Ram

public section

/-- **The guest decoder's program**: the compiled flat decoder, compiled to the RAM. -/
@[expose] def guestWitnessDecoderProgram : Program := Ram.compile compiledFlatDecoder

/-- The compilation covers the flat decoder. -/
theorem flatDecoder_supported : RamSupported compiledFlatDecoder = true :=
  Ram.decoderRam_supported

/-- The flat decoder's static cells and frames. -/
theorem flatDecoder_layout :
    (layoutOf compiledFlatDecoder).heapBase + (layoutOf compiledFlatDecoder).maxFrame < 2 ^ 24 := by
  rw [Ram.decoderRam_layout]
  decide

/-- **The program's size is within `guestWitnessDecoderSizeBound`.** -/
theorem guestWitnessDecoderProgram_size_le :
    guestWitnessDecoderProgram.size ≤ LeanVM.Node.guestWitnessDecoderSizeBound := by
  rw [guestWitnessDecoderProgram, Ram.decoderRam_size]
  decide

end

end LeanVM.Machine
