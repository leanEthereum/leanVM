module

public import Iop.Interface.WhirSound
public import Iop.Interface.ClaimReduction.Comp
public import Iop.Interface.ClaimReduction.ToReduction
public import Iop.Interface.ExtractorAgrees
public import Iop.Statement.Interface.Iop

public section

/-! # The interactive oracle proof toolkit

The verifier language and its run on a proof (`Iop/Statement/Verifier/`), its round-by-round reading (WHIR's round-by-round knowledge soundness `RbrKnowledgeSound` and a reduction's round-by-round soundness `RbrSoundRel`, `Iop/Statement/Verifier/Knowledge.lean`) and specifications, the prover's scripts, the stack claims and the sumcheck and multilinear verifier blocks (`Iop/Statement/`), and the interfaces an interactive oracle proof, a claim reduction, a polynomial IOP and a polynomial commitment scheme meet (`Iop/Statement/Interface/`: `Iop`, `FinalQuery`, `ClaimReduction` and the linear Σ-IOP `LinearSigmaIop`, `Reduction`, `PolyCommitment`, `PolyCommitment.WhirSound`, `PolyCommitment.ExtractorAgrees`, `PolyCommitment.WhirReady`). These are the first two steps of the theorem chain (`formal/README.md`): an IOP with its soundness, and the polynomial commitment interface. The proofs are the round-by-round calculus (`Iop/RoundByRound/`), the stacking identities and the bridges to CompPoly, a sound scheme as a scheme in WHIR's sense whose extractor agrees with any list decoder of its words and so is ready for WHIR's compiler with it (`Iop/Interface/WhirSound.lean`, `Iop/Interface/ExtractorAgrees.lean`), and claim reductions' rules, composition and reading as polynomial IOPs (`Iop/Interface/ClaimReduction/`). `pcs` and `snark` build on it; neither sees the other. The build fails if the axiom footprint of the theorems below ever grows beyond Lean's three standard axioms. -/

/-- info: 'Iop.rbrSound_of_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.rbrSound_of_spec

/-- info: 'Iop.PolyCommitment.whirSound_of_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.PolyCommitment.whirSound_of_sound

/-- info: 'Iop.rbrSoundRel_of_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.rbrSoundRel_of_spec

/-- info: 'Iop.rbrSoundRel_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.rbrSoundRel_iff

/-- info: 'Iop.ClaimReduction.Sound.mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.ClaimReduction.Sound.mono

/-- info: 'Iop.ClaimReduction.sound_pure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.ClaimReduction.sound_pure

/-- info: 'Iop.ClaimReduction.Sound.frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.ClaimReduction.Sound.frame

/-- info: 'Iop.ClaimReduction.Sound.comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.ClaimReduction.Sound.comp

/-- info: 'Iop.ClaimReduction.Complete.comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.ClaimReduction.Complete.comp

/-- info: 'Iop.ClaimReduction.Sound.toReduction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.ClaimReduction.Sound.toReduction

/-- info: 'Iop.ClaimReduction.Complete.toReduction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.ClaimReduction.Complete.toReduction

/-- info: 'Iop.PolyCommitment.extractorAgrees_of_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.PolyCommitment.extractorAgrees_of_sound

/-- info: 'Iop.PolyCommitment.whirReady_of_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Iop.PolyCommitment.whirReady_of_sound

end
