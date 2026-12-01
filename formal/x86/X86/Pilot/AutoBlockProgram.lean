module

public import X86.Pilot.AutoSBlockProgram
public import X86.Pilot.AutoSBlockLanesProgram
public import X86.Pilot.AutoSBlockFoldedProgram

/-!
# `Sequences::block` in the program (X86/Auto)

`Block_6b0bc3d6`, its contract as views (`Auto.SBlock.PreV`/`PostV`): the three variants' theorems by the tag word
(`blockLanesV`, `blockStackXfV`, `blockFoldedV`), each over the cases of the one precondition.
-/

namespace X86.Pilot

@[expose] public section

/-- **`Sequences::block`**: the block `h` of a lane, of `X F`, or of a folded `X F`, its contract as views. -/
theorem blockV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Block_6b0bc3d6.offset) Auto.SBlock.PreV Auto.SBlock.PostV := fun m hpre => by
  have ht := hpre.tag
  have hc : Auto.SBlock.tagN m = 0 ∨ Auto.SBlock.tagN m = 1 ∨ Auto.SBlock.tagN m = 2 := by omega
  rcases hc with h0 | h1 | h2
  · exact blockLanesV h m ⟨hpre, h0⟩
  · exact blockStackXfV h m ⟨hpre, h1⟩
  · exact blockFoldedV h m ⟨hpre, h2⟩

end

end X86.Pilot
