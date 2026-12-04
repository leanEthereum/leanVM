/-
  Guest.BytecodeLevel.CplOk

  What the bytecode level's completeness takes of each compiled function.
-/

module

public import Guest.BytecodeLevel.CplSpec
public import Guest.BytecodeLevel.Frame

/-!
# A function's completeness

`CplOk j`: on every path, function `j` runs from its entry to its return within its counts
(`CplRun`), its body returns only at its end (`lastOkC`), and the call sites of the path are apart
(`SitesApart`). `CplAll.lean` gives it for every function from the kernel's checks; the bytecode level's
completeness (`Complete.lean`), the chained `match`es' targets (`Chain.lean`) and the executor's proofs
read it alone.
-/

namespace LeanVM.Guest.BytecodeLevel

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **What the bytecode level's completeness takes of compiled function `j`.** -/
structure CplOk (j : ℕ) : Prop where
  /-- Every path runs from the entry to the return, within its counts. -/
  run : CplRun j
  /-- The body returns only at its end. -/
  last : lastOkC (coreOf j).body = true
  /-- The call sites of a path are apart. -/
  sites : ∀ σ es vs, walk σ (coreOf j).body = .ret es vs → SitesApart j es

end
end LeanVM.Guest.BytecodeLevel
