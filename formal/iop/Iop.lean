module

public import Iop.Interface.PaperSound

public section

/-! # The interactive oracle proof toolkit

The verifier language and its run on a proof (`Iop/Statement/Verifier/`), its round-by-round reading and specifications, the prover's scripts, the stack claims and the sumcheck and multilinear verifier blocks (`Iop/Statement/`), and the interfaces a polynomial commitment scheme and a polynomial IOP meet (`Iop/Statement/Interface/`: `PolyCommitment`, `Reduction`, `PolyCommitment.PaperSound`, `OpeningCut`). The proofs are the round-by-round calculus (`Iop/RoundByRound/`), the stacking identities and the bridges to CompPoly, and a sound scheme as a scheme in WHIR's sense (`Iop/Interface/PaperSound.lean`). `pcs` and `snark` build on it; neither sees the other. The build fails if the axiom footprint of the theorems below ever grows beyond Lean's three standard axioms. -/

/-- info: 'LeanVM.Protocol.Compile.rbrSound_of_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanVM.Protocol.Compile.rbrSound_of_spec

/-- info: 'LeanVM.Protocol.Compiler.PolyCommitment.paperSound_of_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanVM.Protocol.Compiler.PolyCommitment.paperSound_of_sound

end
