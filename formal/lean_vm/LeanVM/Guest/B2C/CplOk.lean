/-
  LeanVM.Guest.B2C.CplOk

  What B2's completeness takes of each compiled function.
-/

module

public import LeanVM.Guest.B2C.CplSpec
public import LeanVM.Guest.B2C.CplSpecT
public import LeanVM.Guest.B2C.Frame

/-!
# A function's completeness

`CplOk j`: on every path, function `j` runs from its entry to its return within its counts
(`CplRun`), its body returns only at its end (`lastOkC`), and the call sites of the path are apart
(`SitesApart`). `CplAll.lean` gives it for every function from the kernel's checks; B2's
completeness (`B2.lean`), the chained `match`es' targets (`Chain.lean`) and the executor's proofs
read it alone.
-/

namespace LeanVM.Guest.B2C

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **What B2's completeness takes of compiled function `j`.** -/
structure CplOk (j : ℕ) : Prop where
  /-- Every path runs from the entry to the return, within its counts. -/
  run : CplRun j
  /-- The body returns only at its end. -/
  last : lastOkC (coreOf j).body = true
  /-- The call sites of a path are apart. -/
  sites : ∀ σ es vs, walk σ (coreOf j).body = .ret es vs → SitesApart j es
  /-- Every path's run, traced (`CplRunT`, which gives `run`). -/
  runT : CplRunT j

end
end LeanVM.Guest.B2C
