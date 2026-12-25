/-
  LeanVM.Guest.B1.VerifySub.DeployedRuns

  The facts of the values' cells the deployed instance reads (`DeployedRuns`).
-/

module

public import LeanVM.Guest.Deployed
public import LeanVM.Guest.Memory.LiftPure
public import LeanVM.Guest.B1.Common.RunsInj
public import LeanVM.Guest.B1.Bits.QueryWindowsAt
public import LeanVM.Guest.B1.Main.ExpTablesAt

/-!
# The deployed instance's cells

`DeployedRuns cert`: the cells `cert` of the values hold the frame runs as the deployed instance reads
them: in their frames at `Deployed.fs`, consecutive, one value a cell. A module of its own, so that the
statements taking it (`Budget/ClosedPE`, `Budget/RunHyps`) import none of the proofs reading it
(`VerifySub/CompleteFs`, where `verify_sub`'s and `verify_tables`' runs lie apart by it).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Core LeanVM.Guest.Memory

@[expose] public section

/-- **The facts of the values' cells `cert` the deployed instance reads**: every frame run fits its frame at
`Deployed.fs` (`Lift.RunsFit`), and its cells are consecutive (`RunsConsec`) and hold one value each
(`RunsInj`); `exponent_tables`' run is where `main`'s placement reads it (`Main.EtPlaced`). -/
structure DeployedRuns (cert : FnId → V → ℕ) : Prop where
  fit : Lift.RunsFit Deployed.fs cert
  consec : RunsConsec cert
  inj : RunsInj cert
  expTab : Main.EtPlaced Deployed.fs cert

end
end LeanVM.Guest.B1.VerifySub
