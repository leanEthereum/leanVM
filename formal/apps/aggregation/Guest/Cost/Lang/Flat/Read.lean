module

public import Zkvm.Cost.Lang.Flat.Read
public import Guest.Statement.LeanVmGuest

/-!
# The decoder's input reader, read back

`readDecoderInput` (`Zkvm/Cost/Lang/Flat/Read.lean`) reads back the decoder's input, the guest
statement's `encodeGuestWitnessDecoderInput`: **`readDecoderInput_encode`**.
-/

namespace LeanVM.Ram.Lang.Flat

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang.Parse LeanVM.Protocol

public section

/-- **The decoder's input reads back.** -/
theorem readDecoderInput_encode (prog : LeanIsaProgram) (t : Execution prog) :
    readDecoderInput (CostMachine.encodeGuestWitnessDecoderInput prog t).toArray = some ⟨prog, t⟩ := by
  have h := at_whole (CostMachine.encodeGuestWitnessDecoderInput prog t)
  change At _ 0 (Cost.Machine.encode prog ++ Cost.Machine.encode t) at h
  rw [At.append, Nat.zero_add] at h
  simp only [readDecoderInput, readProgram_at h.1, Nat.zero_add, readExecution_at h.2]

end

end LeanVM.Ram.Lang.Flat
