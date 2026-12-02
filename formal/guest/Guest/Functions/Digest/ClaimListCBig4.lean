/-
  Guest.Functions.Digest.ClaimListCBig4

  `claim_list_digest`'s big frame loop `claim_list_chain_loop0`, evaluated: part 4 of `grpcOk`
  (kernel evaluation).
-/

module

public import Guest.Functions.Digest.ClaimListCBigDefs

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Functions.ForwardEval

@[expose] public section

set_option maxRecDepth 100000 in
theorem big_c4 : (loopAtoms bigFn).all (fun a => !needsSide a || decide (a ∈ bigS) ||
    isLoadBelow 9 13 a || isLoadBelow 20 (4 * 136) a) = true := by
  simp only [Digest.decide_mem_eq]
  decide +kernel

end
end LeanVM.Guest.Functions.Digest
