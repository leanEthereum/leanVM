module

public import Bridge.ProverAsm.Statement.Transcript.X64
public import NativeRustcProverX64.Transcript.Proof.New
public import NativeRustcProverX64.Transcript.Proof.Observe
public import NativeRustcProverX64.Transcript.Proof.Sample
public import NativeRustcProverX64.Transcript.Proof.AbsorbNonce

/-!
# Root theorem witness for the x86-64 prover transcript

Proves `ProverAsm.Statement.Transcript.X64.Theorems` (`ProverAsm.Transcript.X64.theorems_hold`)
from the end lemmas of the four entry points in `NativeRustcProverX64.Transcript` (`new_correct`
and `new_confined`, `observe_correct` and `observe_confined`, `sample_correct` and
`sample_confined`, `absorb_nonce_correct` and `absorb_nonce_confined`), and pins its axiom
footprint to Lean's three standard axioms.
-/

public section

namespace ProverAsm.Transcript.X64

open ProverAsm.Statement.Transcript.X64 NativeRustcProverX64.Transcript

/-- **The x86-64 machine-code end theorems of the prover's transcript hold.** -/
theorem theorems_hold : Theorems where
  newCorrect := new_correct
  newConfined := new_confined
  observeCorrect := observe_correct
  observeConfined := observe_confined
  sampleCorrect := sample_correct
  sampleConfined := sample_confined
  absorbNonceCorrect := absorb_nonce_correct
  absorbNonceConfined := absorb_nonce_confined

end ProverAsm.Transcript.X64

/-- info: 'ProverAsm.Transcript.X64.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Transcript.X64.theorems_hold

end
