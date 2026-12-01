module

public import X86.Auto.HintLeaf

/-!
# `Reader::hint`: the contract for the tags that read nothing more

`specPure`: placed anywhere, a record whose tag is not 4, 6, 7 or 15 (the arms that read the reader's bytes) gives
`Post`. The tags' walks are decided at once (`allOk`), the case the state is in continued by `At2H.jumpCase`, each
`ret` leaf by `retLeaf`.
-/

namespace X86.Auto.Hint

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Hint_ff2c07b7 X86.Pilot.IsaFrom
open X86.Auto.JumpHintDemo (jtOf)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The record's tag is one of the arms that read nothing more. -/
def Pure (m : MachineData) : Prop := caseOf m ∈ pureTags

theorem specPure {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) (fun m => Pre m ∧ Pure m) Post := by
  intro m ⟨hpre, hnc⟩
  obtain ⟨hasm, hiff⟩ := sem (k := k) hpre hnc rfl
  have hA := entry (k := k) hpre (t := caseOf m) fun h => by
    unfold caseOf at h ⊢
    by_cases hu : u32At m.dmem (wP m) 4 < 16
    · simp only [hu, ↓reduceIte]
    · simp only [hu, ↓reduceIte] at h
      omega
  exact At2H.jumpCase hp allOk (i := caseOf m) hnc hA fun lf hf st' hl =>
    leafRetOrNo hA hasm hf (fun hr st' hm hc h1 h2 h3 h4 => retLeaf hpre hnc rfl hasm hiff hr hm hc h1 h2 h3 h4) st' hl

end

end

end X86.Auto.Hint
