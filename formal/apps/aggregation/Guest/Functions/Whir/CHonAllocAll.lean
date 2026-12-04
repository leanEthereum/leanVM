/-
  Guest.Functions.Whir.CHonAllocAll

  Every arm's body allocations at every rate.
-/

module

public import Guest.Functions.Whir.CHonAlloc1

namespace LeanVM.Guest.Functions.Whir

@[expose] public section

/-- **Every arm at every rate**: its statements (`bodyAllocs_all`), its sizes at each
(`CHonAlloc1`). -/
theorem bodyStatic_all (m ri : ℕ) (hm : m < 11) (hr : ri < 4) : BodyStatic (osCfgR m ri) :=
  bodyStatic_of (bodyAllocs_all _) (bodySizes_all m hm ri hr)

end
end LeanVM.Guest.Functions.Whir
