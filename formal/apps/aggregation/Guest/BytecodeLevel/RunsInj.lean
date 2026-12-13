/-
  Guest.BytecodeLevel.RunsInj

  The deployed certificates' frame runs hold one value a cell (`Functions.RunsInj cert`), from the
  sharing check's lists (`FnStatic.runsFun`).
-/

module

import Guest.BytecodeLevel.RunsFit
public import Guest.Functions.Opening.QueriesPlacedD1
public import Guest.BytecodeLevel.Defs

/-!
# The deployed frame runs, one value a cell

The sharing check lists every value of a frame run with its cell (`FnStatic.run`), one value per
listed cell (`FnStatic.runsFun`), so the deployed certificates meet `Functions.RunsInj`, the fact
`opening_queries`' placed form reads of a level-0 iteration's two runs. A module of its own, so
the placed proofs never import the certificates.
-/

namespace LeanVM.Guest.BytecodeLevel

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Every deployed frame run cell holds one value.** -/
theorem runsInj : Functions.RunsInj cert := by
  intro f fn hf p r rs p' r' rs' hm hm' k hk k' hk' hc
  obtain ⟨j, hj, hcj, -, hcert⟩ := idx_of_find hf
  have FS := fnStatic_of hj
  rw [← hcj, blockAtoms_eq] at hm hm'
  obtain ⟨e1, c1, m1⟩ := FS.run p r rs hm k hk
  obtain ⟨e2, c2, m2⟩ := FS.run p' r' rs' hm' k' hk'
  rw [hcert, hcert] at hc
  have hi := FS.runsFun _ m1 _ m2 hc
  rw [e1, e2]
  exact congrArg V.n hi

end
end LeanVM.Guest.BytecodeLevel
