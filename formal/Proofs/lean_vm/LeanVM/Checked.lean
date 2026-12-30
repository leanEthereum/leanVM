/-
  LeanVM.Checked

  The guest's theorems that rest on the checks of its placed functions, with the checks proved.
-/

module

public import LeanVM.Guest.Compiled.Placed.Checks
public import LeanVM.Guest.DecodeBounds
public import LeanVM.Guest.DecodeR.Counts
public import LeanVM.Guest.EndFinal
public import LeanVM.Guest.ExecBackendGuest
public import LeanVM.Aggregate.Complete
public import LeanVM.Ram.End.Decoder
public import LeanVM.Ram.End.DecoderFacts
public import LeanVM.Ram.End.DecoderObligations
public import LeanVM.Ram.Price.Decoder.LinkTotal
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main

/-!
# The guest's theorems, without the checks as an argument

The proofs below this module take the checks of the guest's placed functions as an instance argument
(`Guest.Compiled.Cpl.GuestChecks`), so that a changed check rebuilds none of them. Here each such theorem
`axiom-pins.txt` lists is restated under its own name without that argument, and without the decoder's obligations
(`decoderObligations_hold`): the generated `Guest/Compiled/Placed/Checks.lean` gives the instance. The axiom check
(`tools/axiom-footprint.sh --closed`) refuses a pinned theorem that still takes the checks; it looks for no other
hypothesis, so read those in the statements below.
-/

namespace LeanVM.Checked

open LeanVM.Parameters LeanVM.Semantics LeanVM.Node LeanVM.Guest LeanVM.Guest.End LeanVM.Guest.B1.Main
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Completeness
open LeanVM.Ram.Lang (MachineProgram)
open LeanVM.Ram.End (decoderObligations_hold)

public section

/-- `CostMachine.guestWitnessDecoderProgram_sound`: knowledge soundness of the guest decoder's program. -/
theorem guestWitnessDecoderProgram_sound : GuestKnowledgeSoundness CostMachine.guestWitnessDecoderProgram :=
  CostMachine.guestWitnessDecoderProgram_sound decoderObligations_hold

/-- `Ram.End.guestKnowledge_of_decode`: knowledge soundness of a compiled program computing `decode`. -/
theorem guestKnowledge_of_decode {P : MachineProgram} (F : Ram.End.DecoderFacts P fun t ↦ decode t.memory) :
    GuestKnowledgeSoundness (Ram.compile P) :=
  Ram.End.guestKnowledge_of_decode decoderObligations_hold F

/-- `Guest.EndExec.guestExecution_complete_holds`: the executor runs the guest to completion. -/
theorem guestExecution_complete_holds : GuestCompleteness :=
  Guest.EndExec.guestExecution_complete_holds

/-- `Aggregate.aggregateCompleteness_holds`: the aggregate verifier accepts what `aggregate` makes. -/
theorem aggregateCompleteness_holds : Aggregate.AggregateCompleteness :=
  Aggregate.aggregateCompleteness_holds

section

variable {input : PublicInput} {t : Execution guestProgram} (hv : ValidExecution guestProgram input t)
include hv

/-- `Guest.End.encode_decode_length_le`: the decoder's output is short. -/
theorem encode_decode_length_le :
    (CostMachine.encode (decode t.memory)).length ≤ outBound t.logMemorySize :=
  Guest.End.encode_decode_length_le decoderObligations_hold hv

/-- `Guest.End.decode_binds`: the decoding is of the digested statement, or gives a Keccak-256 collision. -/
theorem decode_binds {iv : Digest256} {s₀ : NodeStatement} (hpub : publicInputDigest input = statementDigest iv s₀) :
    ((decode t.memory).iv = iv ∧ (decode t.memory).statement = s₀) ∨
      ∃ p ∈ collisionCandidates (decode t.memory).iv (decode t.memory).statement iv s₀, Collides p.1 p.2 :=
  Guest.End.decode_binds decoderObligations_hold hv hpub

/-- `Guest.End.guest_sound`: a valid execution of the guest gives a statement of the input's digest that a witness
holds. -/
theorem guest_sound :
    ∃ iv s, statementDigest iv s = publicInputDigest input ∧ s.deferredClaim.HasBytecodeShape bytecode ∧
      ∃ w, NodeRelation bytecode iv s w :=
  Guest.End.guest_sound decoderObligations_hold input t hv

/-- `Ram.Price.Dec.decoderPrice_le`: the decoder's price. -/
theorem decoderPrice_le :
    Ram.End.decoderPrice (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray ≤
      1100 * (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).length +
        600 * (CostMachine.encode (decode t.memory)).length + 217700 * t.stepCount +
        (698 + Ram.Price.Dec.readersWord) * 2 ^ t.logMemorySize + Ram.Price.Dec.decConst :=
  Ram.Price.Dec.decoderPrice_le decoderObligations_hold hv

/-- `Guest.DecodeR.counts_valid`: the counts the decoder's readers read are within the memory. -/
theorem counts_valid :
    gLog (mainValWith t.memory.read (.n 0)) + gLog (mainValWith t.memory.read (.n 3)) +
        gLog (mainValWith t.memory.read (.n 6)) < 2 ^ t.logMemorySize ∧
      gLog (mainValWith t.memory.read (.n (val% «main» "lx_slots_g"))) +
        gLog (mainValWith t.memory.read (.n (val% «main» "lean_sphincs_slots_g"))) +
        gLog (mainValWith t.memory.read (.n (val% «main» "pc_slots_g"))) < 2 ^ t.logMemorySize ∧
      gLog (mainValWith t.memory.read (.n 2)) < 2 ^ t.logMemorySize ∧
      gLog (mainValWith t.memory.read (.n 5)) < 2 ^ t.logMemorySize ∧
      gLog (mainValWith t.memory.read (.n 8)) < 2 ^ t.logMemorySize ∧
      gLog (mainValWith t.memory.read (.n 9)) ≤ 32 :=
  Guest.DecodeR.counts_valid decoderObligations_hold hv

end

end
end LeanVM.Checked
