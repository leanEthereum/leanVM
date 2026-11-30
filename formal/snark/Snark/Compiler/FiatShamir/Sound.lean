/-
  Snark.Compiler.FiatShamir.Sound

  Knowledge soundness of the Fiat-Shamir SNARK of a polynomial IOP: `GenericKnowledgeSound`
  (`Snark/Statement/Compiler/Snark.lean`).
-/

module

public import Snark.Compiler.FiatShamir.Transform
public import Snark.Compiler.FiatShamir.Rom.Sound
public import Snark.Compiler.FiatShamir.Rpm

/-!
# Knowledge soundness of the Fiat-Shamir SNARK

The SNARK's program, cut before the opening's final query, satisfies the cut contract
(`SnarkPiop.cutContract`, `Transform.lean`); in the two-oracle model the cut's extractor on the
adversary's cache fails on an accepted proof with probability at most `fsRomError ε δ n Q`
(`Argument.romKnowledgeSound`, `Rom/`); the transfer to the random-permutation model, with the
extractor on the adversary's transcript, adds `(Q + V·2^30)²/2^508`
(`Argument.knowledgeSound_of_rom`, `Rpm.lean`).
-/

@[expose] public section

namespace LeanVM.Protocol.Compiler

/-- **The Fiat-Shamir SNARK of a polynomial IOP is knowledge sound**: `GenericKnowledgeSound`. -/
theorem genericKnowledgeSound_holds : GenericKnowledgeSound := by
  intro C K S ε δ height n hC hK hε hS hres
  rw [S.extractor_eq_cutExtractor K hC hK hε hS]
  exact (S.argument C).knowledgeSound_of_rom (S.cutContract K hC hK hε hS).cut
    (S.cutContract K hC hK hε hS).extract hres (fsRomError ε δ n) fun B Q hB ↦
      (S.argument C).romKnowledgeSound (S.cutContract K hC hK hε hS) hres B Q hB

end LeanVM.Protocol.Compiler

end
