module

public import ProverAsm.Statement.Transcript.Arm

/-!
# Open obligations of `transcript_sample` on AArch64

The two end lemmas of `transcript_sample` that `ProverAsm.Transcript.Arm.theorems_of_open` assumes. No
proof of them exists: each is a field of `Sample`, and `NativeRustcProverArm.Transcript.Proof.Sample`
is to prove a theorem of the same name and statement. This module goes once it does.
-/

@[expose] public section

namespace ProverAsmTodo.Transcript.Arm

open ProverAsm.Statement.Transcript.Arm

/-- The lemmas of `transcript_sample` to prove. -/
structure Sample : Prop where
  /-- `transcript_sample` draws a challenge, from an entry state with every byte outside its regions unmapped. -/
  sample_confined : SampleConfined
  /-- `transcript_sample` draws a challenge: `sample_confined` on the whole memory, by the frame of a restricted run. -/
  sample_correct : SampleCorrect

end ProverAsmTodo.Transcript.Arm

end
