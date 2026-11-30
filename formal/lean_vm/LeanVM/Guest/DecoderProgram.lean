module

public import LeanVM.Guest.EndFinal
public import Statement.Theorems
public import LeanVM.Cost.Spec
public import LeanVM.Cost.Flat.DecodeLength
public import LeanVM.Cost.Flat.Entry
public import LeanVM.Ram.Simulate
public import LeanVM.Ram.Side
import LeanVM.Facts.Encode

/-!
# The guest decoder as a program: from its specification to `GuestKnowledgeSoundness`

`GuestKnowledgeSoundness D` (`Statement/LeanVmGuest.lean`) takes the decoder as a program `D` of
the statement's machine, a RAM, run within `guestWitnessDecoderBudget` on the encoded execution,
its output the encoding of a decoding. The compiled decoder is a program of the compiler's machine
(`Cost/Machine.lean`), compiled to the RAM (`Ram.compile`), so the specification is the
compiler's, on the flat input as the prelude passes it (an array of numbers). The proofs read a
decoding off an execution (`decoder : Execution guest → Decoding`; `guest_knowledge` for `decode`,
which reads it off the memory). Two facts relate them:

* **`DecoderProgramSpec P decoder`**: on every valid execution, `P` runs within
  `Cost.decoderBudget'` from the flat input to the flat encoding of `decoder`'s decoding;
* **`DecoderExplains decoder`**: on every valid execution, `decoder`'s decoding explains the public
  input (`ExplainsPublicInput`); for `decode` it is `guest_knowledge` (`decoderExplains_decode`).

From them, the decodings' encodings at most `outBound` long (`encode_decode_length_le` for
`decode`), the compilation covering `P`, its static cells and frames below `2^24` and its size
within `guestWitnessDecoderSizeBound`, **`guestKnowledge_of_spec : GuestKnowledgeSoundness
(compile P)`**: the compiled program runs within `ramPrice` (`Ram.outputWithin_compile`), within
`guestWitnessDecoderBudget`, `2^7` times `Cost.decoderBudget` (`ramPrice_le_guestBudget`), its
addresses of three limbs (`heapBound_lt`: fewer than `2^128` steps, `ValidExecution.stepCount_lt`).
-/

namespace LeanVM.Cost

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The flat decoder's budget on this machine, on an execution: the top's (`Cost.decoderBudget`),
the parse's `212` per input number, and `2^15·2^κ + 2^27` for the flattening (`46` per number of a
decoding of at most `outBound` numbers) and the entry. -/
noncomputable def decoderBudget' {program : LeanIsaProgram} (execution : Execution program) : ℕ :=
  decoderBudget execution +
    212 * (Machine.encodeGuestWitnessDecoderInput program execution).length +
    2 ^ 15 * 2 ^ execution.logMemorySize + 2 ^ 27

end

end LeanVM.Cost

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Node LeanVM.Cost LeanVM.Ram

@[expose] public section

/-- **What the guest decoder program must satisfy**, for a decoder of executions `decoder`: on
every valid execution of the guest, its function `0` runs within `Cost.decoderBudget'` from the
flat input to the flat encoding of `decoder`'s decoding. -/
def DecoderProgramSpec (decoderProgram : Cost.MachineProgram)
    (decoder : Execution guestProgram → Decoding) : Prop :=
  ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    ∃ c ≤ Cost.decoderBudget' t, RunsBody decoderProgram 0
      [encodeValue (Machine.encodeGuestWitnessDecoderInput guestProgram t).toArray]
      (encodeValue (Machine.encode (decoder t))) c

/-- **The decoder's decodings explain the public input**: on every valid execution of the guest
on a public input, `decoder`'s decoding explains it (`ExplainsPublicInput`). -/
def DecoderExplains (decoder : Execution guestProgram → Decoding) : Prop :=
  ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    ExplainsPublicInput input (decoder t)

/-- `decode`, read off the memory, explains the public input: `guest_knowledge`. -/
theorem decoderExplains_decode : DecoderExplains fun t ↦ decode t.memory := guest_knowledge

/-- **A decoding of an execution is short**: its encoding has at most `outBound` numbers. A
definition of its own, so that the kernel matches `DecodingShort t ((fun t ↦ …) t)` with
`DecodingShort t (decode t.memory)` by reducing the redex (it would unfold the encoding first). -/
def DecodingShort (t : Execution guestProgram) (decoding : Decoding) : Prop :=
  (Machine.encode decoding).length ≤ Flat.outBound t.stepCount t.logMemorySize

/-! ## The input's length -/

theorem encode_instruction_length_le (x : LeanIsaInstruction) : (Machine.encode x).length ≤ 12 := by
  cases x <;> simp [Machine.encode_E, Machine.encode_fun, Machine.encode_derefMode,
    Machine.encode_keccakOutputCells]

theorem encode_program_length_le (p : LeanIsaProgram) :
    (Machine.encode p).length ≤ 1 + 12 * 2 ^ p.logSize := by
  change ([p.logSize] ++ (List.ofFn p.instructions).flatMap Machine.encode).length ≤ _
  rw [List.length_append, List.length_flatMap]
  have := List.sum_le_length_nsmul
    ((List.ofFn p.instructions).map fun x ↦ (Machine.encode x).length) 12 (by
      simp only [List.mem_map, List.mem_ofFn]
      rintro _ ⟨_, _, rfl⟩
      exact encode_instruction_length_le _)
  simp only [List.length_map, List.length_ofFn, smul_eq_mul] at this
  simp only [List.length_singleton]
  omega

/-- The guest's flat input: its program (`2^19` instructions) and the execution's `2 · 2^κ + 2`
numbers. -/
theorem decoderInput_length_le (t : Execution guestProgram) :
    (Machine.encodeGuestWitnessDecoderInput guestProgram t).length ≤
      6291459 + 2 * 2 ^ t.logMemorySize := by
  have hp := encode_program_length_le guestProgram
  rw [guest_logSize] at hp
  have ht : (Machine.encode t).length = 2 * 2 ^ t.logMemorySize + 2 := by
    change ((t.logMemorySize :: (List.ofFn t.memory).flatMap Machine.encode) ++
      [t.stepCount]).length = _
    simp [List.length_flatMap, Machine.encode, Function.comp_def, List.ofFn_const,
      List.sum_replicate, Nat.mul_comm]
  change (Machine.encode guestProgram ++ Machine.encode t).length ≤ _
  rw [List.length_append, ht]
  omega

/-! ## The budget -/

/-- **The compiled decoder's RAM price within the statement's budget**, at `a = 3`: `76` times
`decoderBudget'`, within `2^7` times `Cost.decoderBudget`, and the per-number prices (the input's
at most `6291459 + 2 · 2^κ`, the output's at most `outBound`), within the rest. -/
theorem ramPrice_le_guestBudget {P : Cost.MachineProgram}
    (hL : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24) (t : Execution guestProgram)
    {o c : ℕ} (ho : o ≤ Flat.outBound t.stepCount t.logMemorySize)
    (hc : c ≤ Cost.decoderBudget' t) :
    ramPrice P 3 (Machine.encodeGuestWitnessDecoderInput guestProgram t).length o c ≤
      (t.stepCount + 2 ^ t.logMemorySize + 2 ^ 22) *
        (2 ^ 31 + 2 ^ 22 * Nat.log2 (t.stepCount + 1)) := by
  have hn := decoderInput_length_le t
  unfold Cost.decoderBudget' Cost.decoderBudget at hc
  unfold Flat.outBound at ho
  unfold ramPrice priceFactor
  rw [preludePrice_layoutOf]
  generalize (Machine.encodeGuestWitnessDecoderInput guestProgram t).length = n at *
  generalize Nat.log2 (t.stepCount + 1) = lg at *
  generalize 2 ^ t.logMemorySize = M at *
  have h128 : (t.stepCount + M + 2 ^ 22) * (2 ^ 31 + 2 ^ 22 * lg) =
      128 * ((t.stepCount + M + 2 ^ 22) * (2 ^ 24 + 2 ^ 15 * lg)) := by ring
  have hD : (M + 2 ^ 22) * 2 ^ 24 ≤ (t.stepCount + M + 2 ^ 22) * (2 ^ 24 + 2 ^ 15 * lg) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [h128]
  generalize (t.stepCount + M + 2 ^ 22) * (2 ^ 24 + 2 ^ 15 * lg) = D at *
  linarith

/-- **The heap stays below `2^192`** on a run within `decoderBudget'` of an execution of at most
`2^30` words and fewer than `2^128` steps: addresses of at most three limbs. -/
theorem heapBound_lt {P : Cost.MachineProgram}
    (hL : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24) (t : Execution guestProgram)
    (hκ : t.logMemorySize ≤ 30) (hs : t.stepCount < 2 ^ 128) {c : ℕ}
    (hc : c ≤ Cost.decoderBudget' t) :
    Machine.limbs
      (heapBound P (Machine.encodeGuestWitnessDecoderInput guestProgram t).length c) ≤ 3 := by
  apply limbs_le_three
  have hn := decoderInput_length_le t
  have hM : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hlg : Nat.log2 (t.stepCount + 1) < 129 := (Nat.log2_lt (by omega)).2 (by omega)
  unfold Cost.decoderBudget' Cost.decoderBudget at hc
  have hD : (t.stepCount + 2 ^ t.logMemorySize + 2 ^ 22) *
      (2 ^ 24 + 2 ^ 15 * Nat.log2 (t.stepCount + 1)) ≤ 2 ^ 129 * 2 ^ 25 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hc' : c + 1 ≤ 2 ^ 155 := by omega
  have h3 : ((layoutOf P).maxFrame + 2) * (c + 1) ≤ 2 ^ 25 * 2 ^ 155 :=
    Nat.mul_le_mul (by omega) hc'
  unfold heapBound
  generalize ((layoutOf P).maxFrame + 2) * (c + 1) = W at *
  norm_num at h3
  omega

/-- **`GuestKnowledgeSoundness` of the compiled decoder program**, from its spec, its decoder's
decodings explaining the input and short (`DecodingShort`), the compilation covering it, its
static cells and frames below `2^24` and its size within the bound. -/
theorem guestKnowledge_of_spec {decoderProgram : Cost.MachineProgram}
    {decoder : Execution guestProgram → Decoding} (h : DecoderProgramSpec decoderProgram decoder)
    (hx : DecoderExplains decoder)
    (ho : ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
      DecodingShort t (decoder t))
    (hP : RamSupported decoderProgram = true)
    (hL : (layoutOf decoderProgram).heapBase + (layoutOf decoderProgram).maxFrame < 2 ^ 24)
    (hS : (Ram.compile decoderProgram).size ≤ guestWitnessDecoderSizeBound) :
    GuestKnowledgeSoundness (Ram.compile decoderProgram) := by
  intro input t hv
  obtain ⟨c, hc, hrun⟩ := h input t hv
  refine ⟨decoder t, outputWithin_compile hP hrun hS
    (heapBound_lt hL t hv.1.2.1 hv.stepCount_lt hc) ?_, hx input t hv⟩
  unfold guestWitnessDecoderBudget
  exact ramPrice_le_guestBudget hL t (ho input t hv) hc

/-- `decode`'s decodings are short (`encode_decode_length_le`). -/
theorem decode_short : ∀ input (t : Execution guestProgram),
    ValidExecution guestProgram input t → DecodingShort t (decode t.memory) := by
  intro _ _ hv
  exact Flat.encode_decode_length_le hv

/-- **`GuestKnowledgeSoundness` of a program that computes `decode`**, compiled: its spec, and
the decodings' length (`decode_short`). -/
theorem guestKnowledge_of_decode {decoderProgram : Cost.MachineProgram}
    (h : DecoderProgramSpec decoderProgram fun t ↦ decode t.memory)
    (hP : RamSupported decoderProgram = true)
    (hL : (layoutOf decoderProgram).heapBase + (layoutOf decoderProgram).maxFrame < 2 ^ 24)
    (hS : (Ram.compile decoderProgram).size ≤ guestWitnessDecoderSizeBound) :
    GuestKnowledgeSoundness (Ram.compile decoderProgram) :=
  guestKnowledge_of_spec h decoderExplains_decode
    decode_short hP hL hS

end

end LeanVM.Guest.End
