module

public import ProverAsm.Statement.Transcript.X64

/-!
# Open obligations of `transcript_new` on x86-64

The two end lemmas of `transcript_new` that `ProverAsm.Transcript.X64.theorems_of_open` assumes. No
proof of them exists: each is a field of `New`, and `NativeRustcProverX64.Transcript.Proof.New`
is to prove a theorem of the same name and statement. This module goes once it does.
-/

@[expose] public section

namespace ProverAsmTodo.Transcript.X64

open ProverAsm.Statement.Transcript.X64

/-- The lemmas of `transcript_new` to prove. -/
structure New : Prop where
  /-- `transcript_new` seeds the state, from an entry state with every byte outside its regions unmapped. -/
  new_confined : NewConfined
  /-- `transcript_new` seeds the state: `new_confined` on the whole memory, by the frame of a restricted run. -/
  new_correct : NewCorrect

end ProverAsmTodo.Transcript.X64

end
