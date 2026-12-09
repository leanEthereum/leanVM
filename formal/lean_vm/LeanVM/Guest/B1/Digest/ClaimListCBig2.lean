/-
  LeanVM.Guest.B1.Digest.ClaimListCBig2

  `claim_list_digest`'s big frame loop `claim_list_chain_loop0`, evaluated: part 2 of `grpcOk`
  (kernel evaluation).
-/

module

public import LeanVM.Guest.B1.Digest.ClaimListCBigDefs
import LeanVM.Guest.ValRef

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1.Fwd

@[expose] public section

theorem big_c2 : grpcStores bigFn 136 4648 5464 23 = true := by
  rw [grpcStores, bigLA]
  decide +kernel

end
end LeanVM.Guest.B1.Digest
