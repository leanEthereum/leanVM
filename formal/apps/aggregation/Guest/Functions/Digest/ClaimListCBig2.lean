/-
  Guest.Functions.Digest.ClaimListCBig2

  `claim_list_digest`'s big frame loop `claim_list_chain_loop0`, evaluated: part 2 of `grpcOk`
  (kernel evaluation).
-/

module

public import Guest.Functions.Digest.ClaimListCBigDefs
import Guest.ValRef
import Guest.Data.ValNames.«claim_list_chain_loop0»

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Functions.ForwardEval

@[expose] public section

set_option maxRecDepth 100000 in
theorem big_c2 : bigS.all (fun a => (List.range 13).any fun c =>
    atomEqb a (.load (bigCSpec.outV (bigCSpec.nb - 1) c) (.n (val% «claim_list_chain_loop0» "st")) (13 + c))) = true := by
  decide +kernel

end
end LeanVM.Guest.Functions.Digest
