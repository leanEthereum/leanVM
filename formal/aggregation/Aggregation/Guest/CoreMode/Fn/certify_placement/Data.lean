/-
  Aggregation.Guest.CoreMode.Fn.certify_placement.Data

  `certify_placement`'s own routing data (`CoreMode/FnReg.lean`): its nonzero divisor.
-/

module

public meta import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.Renumber
import Aggregation.Guest.ValRef
import Aggregation.Guest.Data.ValNames.«certify_placement»

namespace LeanVM.Guest.CoreMode.Own.certify_placement

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its divisor, nonzero** (`CoreMode.coreNzs`): its value `155`. -/
def nzs : List (FnId × V) := [(fn_idx% «certify_placement», .n (val% «certify_placement» "key@2"))]

end

end LeanVM.Guest.CoreMode.Own.certify_placement
