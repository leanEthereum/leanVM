/-
  Guest.Functions.Digest.ClaimListCBig5

  `claim_list_digest`'s big frame loop `claim_list_chain_loop0`, evaluated: part 5 of `grpcOk`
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
theorem big_c5 : (stLoadsOk bigF (.n (val% «claim_list_chain_loop0» "st")) (grpSt 565) 0 &&
    monoIs ((loopAtoms bigFn).filter pureB) (.n (val% «claim_list_chain_loop0» "st")) (.n (val% «claim_list_chain_loop0» "chain")) (.n (val% «claim_list_chain_loop0» "xq")) 13 &&
    monoIs ((loopAtoms bigFn).filter pureB) (.n (val% «claim_list_chain_loop0» "blk")) (.n (val% «claim_list_chain_loop0» "entries_ptr")) (.n (val% «claim_list_chain_loop0» "xq")) (4 * 136)) = true := by
  simp only [bigF, decide_not, Digest.decide_mem_eq]
  decide +kernel

end
end LeanVM.Guest.Functions.Digest
