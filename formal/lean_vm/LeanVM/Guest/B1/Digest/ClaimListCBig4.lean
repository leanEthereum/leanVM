/-
  LeanVM.Guest.B1.Digest.ClaimListCBig4

  `claim_list_digest`'s big frame loop `claim_list_chain_loop0`, evaluated: part 4 of `grpcOk`
  (kernel evaluation).
-/

module

public import LeanVM.Guest.B1.Digest.ClaimListCBigDefs
public import LeanVM.Guest.B1.Digest.ClaimListCChk

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1.Fwd

@[expose] public section

theorem big_c3 : grpcTails bigFn 136 23 = true := by
  simp only [grpcTails, bigLA, Digest.decide_mem_eq, bigIdx_eq]
  decide +kernel

theorem big_c4 : grpcSides bigFn 136 23 = true := by
  simp only [grpcSides, bigLA, decide_not, Digest.decide_mem_eq]
  decide +kernel

end
end LeanVM.Guest.B1.Digest
