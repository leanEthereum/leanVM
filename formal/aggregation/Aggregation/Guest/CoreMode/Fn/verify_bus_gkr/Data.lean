/-
  Aggregation.Guest.CoreMode.Fn.verify_bus_gkr.Data

  `verify_bus_gkr`'s own routing data (`CoreMode/FnReg.lean`): its caller.
-/

module

public meta import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.Renumber

namespace LeanVM.Guest.CoreMode.Own.verify_bus_gkr

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its caller** (`Res.callersG`): `verify_sub`. -/
def stCallers : List (FnId × FnId) := [(fn_idx% «verify_bus_gkr», fn_idx% «verify_sub»)]

end

end LeanVM.Guest.CoreMode.Own.verify_bus_gkr
