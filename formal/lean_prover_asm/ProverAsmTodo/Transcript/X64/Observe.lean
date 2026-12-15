module

public import ProverAsm.Statement.Transcript.X64

/-!
# Open obligations of `transcript_observe` on x86-64

The two end lemmas of `transcript_observe` that `ProverAsm.Transcript.X64.theorems_of_open` assumes. No
proof of them exists: each is a field of `Observe`, and `NativeRustcProverX64.Transcript.Proof.Observe`
is to prove a theorem of the same name and statement. This module goes once it does.
-/

@[expose] public section

namespace ProverAsmTodo.Transcript.X64

open ProverAsm.Statement.Transcript.X64

/-- The lemmas of `transcript_observe` to prove. -/
structure Observe : Prop where
  /-- `transcript_observe` absorbs a scalar, from an entry state with every byte outside its regions unmapped. -/
  observe_confined : ObserveConfined
  /-- `transcript_observe` absorbs a scalar: `observe_confined` on the whole memory, by the frame of a restricted run. -/
  observe_correct : ObserveCorrect

end ProverAsmTodo.Transcript.X64

end
