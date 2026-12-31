/-
  LeanVM.Guest.Fast.WhirTablesCheck

  `open_stacked`'s literal tables are its template's at every size and rate (`callsOK`).
-/

module

import LeanVM.Guest.Fast.WhirCalls.R0
import LeanVM.Guest.Fast.WhirCalls.R1
import LeanVM.Guest.Fast.WhirCalls.R2
import LeanVM.Guest.Fast.WhirCalls.R3
public import LeanVM.Guest.Fast.WhirCalls
meta import LeanVM.Guest.PerIndex

namespace LeanVM.Guest.Fast

open LeanVM.Core LeanVM.Guest.B1.Whir

@[expose] public section

/-- **Every configuration's dispatches are the table's.** -/
per_index_all callsOK callsOK (j < ligNSizes * ligNRates) : CallsOK j

end
end LeanVM.Guest.Fast
