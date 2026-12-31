/-
  LeanVM.Guest.B1.Whir.CHonAllocAll

  Every arm's body allocations at every rate.
-/

module

public import LeanVM.Guest.B1.Whir.CHonAlloc

/-!
## The arms' buffer sizes at every rate, by kernel evaluation.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core

@[expose] public section

theorem bodySizes_all : ∀ m < ligNSizes, ∀ ri < ligNRates, BodySizes (osCfgR m ri) := by decide +kernel

end
end LeanVM.Guest.B1.Whir

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core

@[expose] public section

/-- **Every arm at every rate**: its statements (`bodyAllocs_all`), its sizes at each
(`CHonAlloc1`). -/
theorem bodyStatic_all (m ri : ℕ) (hm : m < ligNSizes) (hr : ri < ligNRates) : BodyStatic (osCfgR m ri) :=
  bodyStatic_of (bodyAllocs_all _) (bodySizes_all m hm ri hr)

end
end LeanVM.Guest.B1.Whir
