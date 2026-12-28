/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_digest.Data

  `child_claim_list_digest`'s own routing data (`CoreMode/FnReg.lean`): its count of slots' exponent bound.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Program.AggregationNode
public import LeanVM.Core
public meta import LeanVM.Guest.CoreRef

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_digest

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **Its count of slots' exponent bound**, carried from `main`'s product of two addresses to either walk. -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «child_claim_list_digest», param% child_claim_list_digest "limit_g", 0, 8589934592)]

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_digest
