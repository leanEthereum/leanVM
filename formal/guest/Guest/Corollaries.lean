module

public import Guest.Statement.Theorems
public import Guest.Statement.Corollaries
public import Snark.Statement.Theorems
public import Guest.Batch.Node
public import Guest.EndExecFinal

public section

open OracleComp in
/-- **The corollaries follow from leanVM's end theorems and the guest's**, field by field:
`aggregateSound` from `leanVmKnowledgeSoundness`, `guestKnowledgeSoundness` and
`statementDigestBinds` (an accepted proof whose extracted execution decodes, by
`guestKnowledgeSoundness`, to a statement of the accepted digest, which `statementDigestBinds`
identifies with the accepted statement or turns into a collision); `guestProverComplete` from
`guestExecutionComplete`, `leanVmCompleteness`, `executableProverHonest` and
`proveRunsExecutableScript` (the guest's prover proves the execution the executor returns with the
executable prover, its honest script compiled). -/
theorem Guest.corollaries_of_theorems
    {extractorProgram decoderProgram : LeanVM.CostMachine.Program}
    (hsnark : Snark.Statement.Theorems (leanVmKnowledgeExtractor := extractorProgram))
    (hguest : Guest.Statement.Theorems (guestWitnessDecoder := decoderProgram)) :
    Guest.Statement.Corollaries (leanVmKnowledgeExtractor := extractorProgram)
      (guestWitnessDecoder := decoderProgram) where
  aggregateSound := by
    intro A Q hA
    refine le_trans (prEvent_mono _ _ _ ?_) (hsnark.leanVmKnowledgeSoundness A Q hA)
    rintro ⟨prog, input, π, b, T⟩ ⟨s, hb, hprog, hpub, hs, hno⟩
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
  guestProverComplete s w hrel hlim :=
    (hguest.guestExecutionComplete s w hrel hlim).imp_left fun ⟨_, he, hv, hl, hsz⟩ _ hρ ↦
      LeanVM.Guest.EndExec.guestProve_complete he hv hl hsz hρ hsnark.leanVmCompleteness
        hsnark.executableProverHonest hsnark.proveRunsExecutableScript

/-- info: 'Guest.corollaries_of_theorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.corollaries_of_theorems

end
