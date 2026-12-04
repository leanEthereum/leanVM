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

theorem big_c1 : (loopShapeF bigFn fn_idx% «claim_list_chain_loop0» && (chk 4 bigFn.body).isSome &&
    (loopPre bigFn).all isAtomS && atomsEqbL (atomsIn (loopPre bigFn)) (loopAtoms bigFn)) = true := by
  have hs : (splitLoop bigFn.body).isSome = true := by decide +kernel
  rw [loopHeadF_eq _ _ hs, ← loopShapeK_eq, show loopAtoms bigFn = bigAtoms from bigAtoms_eq, bigIdx_eq]
  decide +kernel

end
end LeanVM.Guest.Functions.Digest
