/-
  Guest.Functions.Digest.ClaimListCBig1

  `claim_list_digest`'s big frame loop `claim_list_chain_loop0`, evaluated: part 1 of `grpcOk`
  (kernel evaluation).
-/

module

public import Guest.Functions.Digest.ClaimListCBigDefs
public import Guest.Data.NameStrings

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Functions.ForwardEval

@[expose] public section

set_option maxRecDepth 100000 in
theorem big_c1 : (loopShapeF bigFn fn_idx% «claim_list_chain_loop0» && (chk 4 bigFn.body).isSome &&
    (loopPre bigFn).all isAtomS && atomsEqbL (atomsIn (loopPre bigFn)) (loopAtoms bigFn)) = true := by
  decide +kernel

end
end LeanVM.Guest.Functions.Digest
