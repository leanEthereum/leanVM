/-
  LeanVM.Guest.B1.Whir.FactsAll

  Every size's facts at every rate.
-/

module

public import LeanVM.Guest.B1.Whir.Facts
meta import LeanVM.Guest.PerIndex

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core

@[expose] public section

per_index candB (m : 0, ligNSizes) (ri : 0, ligNRates) : candB m ri = true := by decide +kernel

/-- **Every size's facts at every rate.** -/
per_index_all candB_all candB (m < ligNSizes) (ri < ligNRates) : candB m ri = true

end
end LeanVM.Guest.B1.Whir
