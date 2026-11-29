/-
  Aggregation.Guest.CoreMode.Fn.log2_ceil_in_the_exponent.Data

  `log2_ceil_in_the_exponent`'s own routing data (`CoreMode/FnReg.lean`): its nonzero divisors.
-/

module

public meta import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.Renumber
import Aggregation.Guest.ValRef
import Aggregation.Guest.Data.ValNames.«log2_ceil_in_the_exponent__L»

namespace LeanVM.Guest.CoreMode.Own.log2_ceil_in_the_exponent

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its divisors, nonzero** (`CoreMode.coreNzs`): two specializations' parameter `0`. -/
def nzs : List (FnId × V) :=
  [(fn_idx% «log2_ceil_in_the_exponent__L0_L34», .n (valf% «log2_ceil_in_the_exponent» "g_N")), (fn_idx% «log2_ceil_in_the_exponent__L16_L34», .n (valf% «log2_ceil_in_the_exponent» "g_N"))]

end

end LeanVM.Guest.CoreMode.Own.log2_ceil_in_the_exponent
