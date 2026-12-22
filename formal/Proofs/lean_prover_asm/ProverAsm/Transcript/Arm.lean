module

public import Bridge.ProverAsm.Statement.Transcript.Arm
public import NativeRustcProverArm.Transcript.Proof.New
public import NativeRustcProverArm.Transcript.Proof.Observe
public import NativeRustcProverArm.Transcript.Proof.Sample
public import NativeRustcProverArm.Transcript.Proof.AbsorbNonce

/-!
# Root theorem witness for the AArch64 prover transcript

Proves `ProverAsm.Statement.Transcript.Arm.Theorems` (`ProverAsm.Transcript.Arm.theorems_hold`) from
the `_correct` and `_confined` lemmas of `transcript_new`, `transcript_observe`, `transcript_sample`
and `transcript_absorb_nonce` in `NativeRustcProverArm.Transcript`, and pins its axiom footprint to
Lean's three standard axioms.
-/

public section

namespace ProverAsm.Transcript.Arm

open ProverAsm.Statement.Transcript.Arm NativeRustcProverArm.Transcript

/-- **The AArch64 machine-code end theorems of the prover's transcript hold.** -/
theorem theorems_hold : Theorems where
  newCorrect := new_correct
  newConfined := new_confined
  observeCorrect := observe_correct
  observeConfined := observe_confined
  sampleCorrect := sample_correct
  sampleConfined := sample_confined
  absorbNonceCorrect := absorb_nonce_correct
  absorbNonceConfined := absorb_nonce_confined

end ProverAsm.Transcript.Arm

/-- info: 'ProverAsm.Transcript.Arm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Transcript.Arm.theorems_hold

end
