/-
  LeanVM.Guest.B1.Digest.ClaimListCBig5

  `claim_list_digest`'s big frame loop `claim_list_chain_loop0`, evaluated: part 5 of `grpcOk`
  (kernel evaluation).
-/

module

public import LeanVM.Guest.B1.Digest.ClaimListCBigDefs
import LeanVM.Guest.ValRef
public import LeanVM.Guest.B1.Fwd.Canon

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1.Fwd

@[expose] public section

theorem big_c5 : grpcLoads bigFn 136 5464 23 = true := by
  simp only [grpcLoads, bigLA, decide_not, Digest.decide_mem_eq]
  decide +kernel

end
end LeanVM.Guest.B1.Digest
