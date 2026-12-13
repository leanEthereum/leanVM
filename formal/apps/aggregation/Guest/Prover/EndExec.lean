/-
  Guest.Prover.EndExec

  The guest's prover: a guest choice in scope is a completeness choice in scope.
-/

module

public import Guest.EndExecFinal
public import Guest.Statement.LeanVmGuestProver

@[expose] public section

/-!
# The guest's prover

`GuestChoice.toChoice_valid`: on a guest choice in scope, `guestExecution` returns a valid execution
within the cap (`GuestExecutionComplete`), which `guestProve` proves with the executable prover, so
`LeanVM.completeness_of_choice` gives `GuestProverComplete` (`Guest/Corollaries.lean`).
-/

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node

/-- The execution the guest's prover proves on a choice: `guestExecution`'s, or any where the
executor stops. -/
def GuestChoice.execution (c : GuestChoice) : Execution guestProgram :=
  (guestExecution guestProgram c.statement c.witness).toOption.getD ⟨0, fun _ ↦ 0, 0⟩

/-- The completeness choice of a guest choice: the guest program on the statement's digest, at
the choice's execution and rate. -/
def GuestChoice.toChoice (c : GuestChoice) : CompletenessChoice :=
  ⟨guestProgram, PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement),
    c.execution, c.ρ⟩

/-- **A guest choice in scope is a completeness choice in scope, its prover the honest one**: the
executor's run is a valid execution within the cap (`GuestExecutionComplete`), which `guestProve`
proves with the honest prover. -/
theorem GuestChoice.toChoice_valid (hE : GuestExecutionComplete) {c : GuestChoice} (hc : c.Valid) :
    c.toChoice.Valid ∧
      guestProve Rpm.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35) =
        Prover.prove Rpm.queryPermutation c.toChoice.program c.toChoice.input
          c.toChoice.execution c.toChoice.ρ (2 ^ 35) := by
  obtain ⟨hrel, hlim, hρ1, hρ4⟩ := hc
  obtain ⟨t, he, hv, -, hsz⟩ := hE c.statement c.witness hrel hlim
  have hx : c.execution = t := by
    rw [GuestChoice.execution, he]
    rfl
  rw [GuestChoice.toChoice, hx]
  exact ⟨⟨hv, hsz, hρ1, hρ4⟩, by rw [guestProve, he]⟩

end LeanVM.Guest.Completeness

end
