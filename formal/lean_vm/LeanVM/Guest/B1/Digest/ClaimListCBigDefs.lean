/-
  LeanVM.Guest.B1.Digest.ClaimListCBigDefs

  `claim_list_digest`'s big frame loop `claim_list_chain_loop0` (136 claims, 96 blocks): the parts
  of `grpcOk` that `ClaimListCBig2`-`5` and `ClaimListComplete` (the first) evaluate, each a kernel check of its own.
-/

module

public import LeanVM.Guest.B1.Fwd.Eval
public import LeanVM.Guest.B1.Digest.ClaimListDefs
public import LeanVM.Guest.B1.Digest.ClaimListCChk

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1.Fwd

@[expose] public section

/-- `claim_list_chain_loop0`. -/
noncomputable def bigFn : Fn := coreProgram.getD idx% «claim_list_chain_loop0» default

/-- `claim_list_chain_loop0`'s stores. -/
noncomputable def bigS : List Atom := storesOf 5 bigFn.body

/-- `claim_list_chain_loop0`'s atoms but its stores. -/
noncomputable def bigF : List Atom := (loopAtoms bigFn).filter fun a => decide (a ∉ bigS)

/-- `claim_list_chain_loop0`'s chain. -/
noncomputable def bigCSpec : ChainSpec := grpSpec 136 4648 5464 (loopAtoms bigFn)

/-- `claim_list_chain_loop0`'s tails' atoms. -/
def bigT : List Atom := tailsAll (.n 4) (.n 23) (23 + 1) 136

/-- `claim_list_chain_loop0`'s tails' stores. -/
def bigTS : List Atom := tailStores (.n 23) (23 + 1) 136

/-- `claim_list_chain_loop0`'s atoms are the literal (`bigAtoms_eq`). -/
theorem bigLA : loopAtoms bigFn = bigAtoms := (loopAtomsR_eq _).symm.trans bigAtoms_eq

end
end LeanVM.Guest.B1.Digest
