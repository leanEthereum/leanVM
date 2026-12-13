/-
  Guest.BytecodeLevel.VtRunsApart

  The deployed certificate places `verify_tables`' three frame runs apart (`Tables.VtRunsApart cert`).
-/

module

public import Guest.BytecodeLevel.Defs
public import Guest.Functions.Tables.VerifyTablesComplete.Lift

/-!
# `verify_tables`' frame runs, apart

The certificate's cells of `.n 1576`, `.n 2330` and `.n 6261`, read off the deployed data by the kernel. A module of
its own, so the placed proofs never import the certificates.
-/

namespace LeanVM.Guest.BytecodeLevel

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **The deployed certificate places `verify_tables`' three runs of thirteen cells apart.** -/
theorem vtRunsApart : Functions.Tables.VtRunsApart cert := by
  unfold Functions.Tables.VtRunsApart
  decide +kernel

end
end LeanVM.Guest.BytecodeLevel
