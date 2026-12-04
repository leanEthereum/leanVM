module

public import Guest.Statement.Theorems
public import Guest.Statement.Corollaries
public import Zkvm.Statement.Theorems
public import Executable.Statement.Theorems
public import Executable.Prover.Complete.Fixed
public import Guest.Batch.Node
public import Guest.Prover.EndExec

public section

open OracleComp in
/-- **The corollaries follow from leanVM's end theorems, the executable prover's and the guest's**,
field by field: `aggregateSound` from `leanVmKnowledgeSoundness`, `guestKnowledgeSoundness` and
`statementDigestBinds` (an accepted proof whose extracted execution decodes, by
`guestKnowledgeSoundness`, to a statement of the accepted digest, which `statementDigestBinds`
identifies with the accepted statement or turns into a collision); `guestProverComplete` from
`guestExecutionComplete` and `leanVmAdaptiveCompleteness` (on a guest choice in scope the executor
returns the guest's execution, `GuestChoice.toChoice_valid`, which the guest's prover proves with
the executable prover, `LeanVM.completeness_of_choice`). -/
theorem Guest.corollaries_of_theorems
    {extractorProgram decoderProgram : Cost.Machine.Program}
    (hzkvm : Zkvm.Statement.Theorems (leanVmKnowledgeExtractor := extractorProgram))
    (hexecutable : Executable.Statement.Theorems)
    (hguest : Guest.Statement.Theorems (guestWitnessDecoder := decoderProgram)) :
    Guest.Statement.Corollaries (leanVmKnowledgeExtractor := extractorProgram)
      (guestWitnessDecoder := decoderProgram) where
  aggregateSound := by
    intro A Q hA
    refine le_trans (prEvent_mono _ _ _ ?_) (hzkvm.leanVmKnowledgeSoundness A Q hA)
    rintro ⟨⟨prog, input⟩, π, b, T⟩ ⟨s, hb, hprog, hpub, hs, hno⟩
    dsimp only at hprog
    subst hprog
    refine ⟨hb, ?_⟩
    rintro ⟨t, hx, hv, hl⟩
    obtain ⟨d, hdec, hd, hrel⟩ := hguest.guestKnowledgeSoundness input t hv hl
    refine hno ⟨t, d, hx, hdec, ?_⟩
    rcases hguest.statementDigestBinds _ _ _ _
        (hrel.hasBytecodeShape.trans hs.hasBytecodeShape.symm) (hd.trans hpub) with ⟨h1, h2⟩ | hc
    · exact Or.inl ⟨h1, h2, h1 ▸ h2 ▸ hrel⟩
    · exact Or.inr hc
  guestProverComplete _ _ hB :=
    LeanVM.completeness_of_choice hexecutable.leanVmAdaptiveCompleteness hB
      LeanVM.Guest.Completeness.GuestChoice.toChoice
      (fun c ↦ LeanVM.Guest.guestProve Common.queryPermutation LeanVM.Guest.guestProgram
        c.statement c.witness c.ρ (2 ^ 35))
      LeanVM.Guest.Completeness.GuestChoice.Valid fun _ hc ↦
        LeanVM.Guest.Completeness.GuestChoice.toChoice_valid hguest.guestExecutionComplete hc

/-- info: 'Guest.corollaries_of_theorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.corollaries_of_theorems

end
