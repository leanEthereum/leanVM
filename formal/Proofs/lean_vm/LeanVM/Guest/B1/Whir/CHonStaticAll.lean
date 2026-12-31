/-
  LeanVM.Guest.B1.Whir.CHonStaticAll

  Every arm's buffer facts at every rate.
-/

module

public import LeanVM.Guest.B1.Whir.CHonStatic
meta import LeanVM.Guest.PerIndex

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core

@[expose] public section

per_index honStatic (m : 0, ligNSizes) (ri : 0, ligNRates) : HonStatic (osCfgR m ri) := by decide +kernel

/-- **Every arm at every rate.** -/
per_index_all honStatic_all honStatic (m < ligNSizes) (ri < ligNRates) : HonStatic (osCfgR m ri)

end
end LeanVM.Guest.B1.Whir
