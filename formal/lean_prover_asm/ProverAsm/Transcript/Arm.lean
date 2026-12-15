module

public import ProverAsm.Statement.Transcript.Arm
public import ProverAsmTodo.Transcript.Arm.New
public import ProverAsmTodo.Transcript.Arm.Observe
public import ProverAsmTodo.Transcript.Arm.Sample
public import ProverAsmTodo.Transcript.Arm.AbsorbNonce

/-!
# Root theorem for the AArch64 prover transcript, from its open obligations

`theorems_of_open` gives `ProverAsm.Statement.Transcript.Arm.Theorems` from the lemmas
`ProverAsmTodo.Transcript.Arm` lists, which have no proof. It is not the end theorem: that is
`theorems_hold : Theorems`, with no hypothesis, which replaces it when the last lemma is proved.
The axiom footprint is pinned here so that it stays Lean's own as the hypotheses go.
-/

public section

namespace ProverAsm.Transcript.Arm

open ProverAsm.Statement.Transcript.Arm ProverAsmTodo.Transcript.Arm

/-- The AArch64 end theorems of the prover's transcript hold if the open lemmas do. -/
theorem theorems_of_open (hNew : New) (hObserve : Observe) (hSample : Sample) (hAbsorbNonce : AbsorbNonce) :
    Theorems where
  newCorrect := hNew.new_correct
  newConfined := hNew.new_confined
  observeCorrect := hObserve.observe_correct
  observeConfined := hObserve.observe_confined
  sampleCorrect := hSample.sample_correct
  sampleConfined := hSample.sample_confined
  absorbNonceCorrect := hAbsorbNonce.absorb_nonce_correct
  absorbNonceConfined := hAbsorbNonce.absorb_nonce_confined

end ProverAsm.Transcript.Arm

/-- info: 'ProverAsm.Transcript.Arm.theorems_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Transcript.Arm.theorems_of_open

end
