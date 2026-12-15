module

public import ProverAsm.Statement.Transcript.X64
public import ProverAsmTodo.Transcript.X64.New
public import ProverAsmTodo.Transcript.X64.Observe
public import ProverAsmTodo.Transcript.X64.Sample
public import ProverAsmTodo.Transcript.X64.AbsorbNonce

/-!
# Root theorem for the x86-64 prover transcript, from its open obligations

`theorems_of_open` gives `ProverAsm.Statement.Transcript.X64.Theorems` from the lemmas
`ProverAsmTodo.Transcript.X64` lists, which have no proof. It is not the end theorem: that is
`theorems_hold : Theorems`, with no hypothesis, which replaces it when the last lemma is proved.
The axiom footprint is pinned here so that it stays Lean's own as the hypotheses go.
-/

public section

namespace ProverAsm.Transcript.X64

open ProverAsm.Statement.Transcript.X64 ProverAsmTodo.Transcript.X64

/-- The x86-64 end theorems of the prover's transcript hold if the open lemmas do. -/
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

end ProverAsm.Transcript.X64

/-- info: 'ProverAsm.Transcript.X64.theorems_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Transcript.X64.theorems_of_open

end
