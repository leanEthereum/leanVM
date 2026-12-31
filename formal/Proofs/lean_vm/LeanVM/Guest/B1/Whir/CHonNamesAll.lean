/-
  LeanVM.Guest.B1.Whir.CHonNamesAll

  Every arm's callees' kinds at every rate.
-/

module

public import LeanVM.Guest.B1.Whir.CHonNames
meta import LeanVM.Guest.PerIndex

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core

@[expose] public section

per_index honNames (m : 0, ligNSizes) (ri : 0, ligNRates) : HonNames (osCfgR m ri) := by decide +kernel

/-- **Every arm at every rate.** -/
per_index_all honNames_all honNames (m < ligNSizes) (ri < ligNRates) : HonNames (osCfgR m ri)

end
end LeanVM.Guest.B1.Whir
