module

public import LeanVM.Pcs.Sound.Verifier
public import LeanVM.Pcs.Sound.VerifierReal
public import LeanVM.Pcs.Sound.VerifierDuplex
public import LeanVM.Pcs.Sound.VerifierCost

/-!
# leanPCS's verifier, as the transfer takes it
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open Common (lazyRandomPermutationOracles)

/-- **leanPCS's verifier, as the transfer to the random-oracle model takes it.** -/
def pcsVerifier : PcsVerifier verifierCallBound := ⟨pcsV, pcsV_real, pcsV_duplex, pcsV_cost⟩


end LeanPcs

end
