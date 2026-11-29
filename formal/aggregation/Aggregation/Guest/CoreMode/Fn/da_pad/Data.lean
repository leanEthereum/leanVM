/-
  Aggregation.Guest.CoreMode.Fn.da_pad.Data

  `da_pad`'s own routing data (`CoreMode/FnReg.lean`): its caller.
-/

module

public meta import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.Renumber

namespace LeanVM.Guest.CoreMode.Own.da_pad

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its caller** (`Res.callersG`): `da_verify`. -/
def stCallers : List (FnId × FnId) := [(fn_idx% «da_pad», fn_idx% «da_verify»)]

end

end LeanVM.Guest.CoreMode.Own.da_pad
