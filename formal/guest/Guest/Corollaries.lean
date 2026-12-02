module

public import Guest.Statement.Theorems
public import Guest.Statement.Corollaries
public import Zkvm.Statement.Theorems
public import Guest.Batch.Node
import Zkvm.EndToEnd.Complete.Fixed

public section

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
executor's run is a valid execution within the cap (`GuestExecutionComplete`, no child's openings
colliding), which `guestProve` proves with the honest prover. -/
theorem GuestChoice.toChoice_valid (hE : GuestExecutionComplete) {c : GuestChoice} (hc : c.Valid) :
    c.toChoice.Valid ∧
      guestProve Common.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35) =
        Prover.prove Common.queryPermutation c.toChoice.program c.toChoice.input
          c.toChoice.execution c.toChoice.ρ (2 ^ 35) := by
  obtain ⟨hrel, hlim, hρ1, hρ4, hnc⟩ := hc
  obtain ⟨t, he, hv, hsz⟩ := (hE c.statement c.witness hrel hlim).resolve_right
    fun ⟨child, hchild, hcol⟩ ↦ hnc child hchild hcol
  have hx : c.execution = t := by
    rw [GuestChoice.execution, he]
    rfl
  rw [GuestChoice.toChoice, hx]
  exact ⟨⟨hv, hsz, hρ1, hρ4⟩, by rw [guestProve, he]⟩

end LeanVM.Guest.Completeness

open OracleComp LeanVM.Guest LeanVM.Guest.Completeness in
/-- **The corollaries follow from leanVM's end theorems and the guest's**, field by field: `aggregateSound` from
`leanVmKnowledgeSoundness`, `guestKnowledgeSoundness` and `statementDigestBinds` (an accepted proof
whose extracted execution decodes, by `guestKnowledgeSoundness`, to a statement of the accepted
digest, which `statementDigestBinds` identifies with the accepted statement or turns into a
collision); `guestProverComplete` from `guestExecutionComplete` and `leanVmCompleteness` at the
adversary's choices mapped to completeness choices (`completeness_of_choice`: on a choice in
scope the guest's prover proves the execution the executor returns with the honest prover). -/
theorem Guest.corollaries_of_theorems
    {extractorProgram decoderProgram : LeanVM.CostMachine.Program}
    (hzkvm : Zkvm.Statement.Theorems (leanVmKnowledgeExtractor := extractorProgram))
    (hguest : Guest.Statement.Theorems (guestWitnessDecoder := decoderProgram)) :
    Guest.Statement.Corollaries (leanVmKnowledgeExtractor := extractorProgram)
      (guestWitnessDecoder := decoderProgram) where
  aggregateSound := by
    intro A Q hA
    refine le_trans (prEvent_mono _ _ _ ?_) (hzkvm.leanVmKnowledgeSoundness A Q hA)
    rintro ⟨prog, input, π, b, T⟩ ⟨s, hb, hprog, hpub, hs, hno⟩
    dsimp only at hprog
    subst hprog
    refine ⟨hb, ?_⟩
    rintro ⟨t, hx, hv⟩
    obtain ⟨d, hdec, hd, hrel⟩ := hguest.guestKnowledgeSoundness input t hv
    refine hno ⟨t, d, hx, hdec, ?_⟩
    rcases hguest.statementDigestBinds _ _ _ _
        (hrel.hasBytecodeShape.trans hs.hasBytecodeShape.symm) (hd.trans hpub) with ⟨h1, h2⟩ | hc
    · exact Or.inl ⟨h1, h2, h1 ▸ h2 ▸ hrel⟩
    · exact Or.inr hc
  guestProverComplete _ _ hB :=
    LeanVM.completeness_of_choice hzkvm.leanVmCompleteness hB GuestChoice.toChoice
      (fun c ↦ guestProve Common.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35))
      GuestChoice.Valid fun _ hc ↦ GuestChoice.toChoice_valid hguest.guestExecutionComplete hc

end
