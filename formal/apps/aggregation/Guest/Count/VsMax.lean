/-
  Guest.Count.VsMax

  `verify_bus_gkr`'s and `verify_tables`' largest bounds at `vsWords` (`Count/VbgMax`'s `vbgMaxV`, `Count/VtMax`'s
  `vtMaxV`, tied here to their count modules' words: `vbgWordsMax_eq`, `vtWordsMax_eq`), `verify_keccak`'s and the
  terminal's bounds, written out by the kernel (`kernel_lit`) through the lookups by index (`Count.Fast`), so
  that no number here changes with the guest.
-/

module

public import Guest.CoreRef
public import Guest.Count.VsWords
public import Guest.Count.Fast
public import Guest.Count.VtMax
public import Guest.Count.VbgMax
public import Guest.Functions.KeccakGkr.VkCW
public import Guest.Functions.VerifySub.BoundsB
public import Guest.KernelLit

namespace LeanVM.Guest.Count

@[expose] public section

theorem vbgWordsMax_eq : Functions.Tables.vbgMax BytecodeLevel.fs vbgWords = vbgMaxV := by
  unfold Functions.Tables.vbgMax
  rw [← vbgMaxV_eq, fsFast_eq, wSKFast_eq]; rfl

theorem vbgMax_eq : Functions.Tables.vbgMax BytecodeLevel.fs vsWords.vbg = vbgMaxV := vbgWordsMax_eq

theorem vtWordsMax_eq : Functions.Tables.vtMax BytecodeLevel.fs vtWords = vtMaxV := by
  unfold Functions.Tables.vtMax
  rw [← vtMaxV_eq, fsFast_eq, wSBFast_eq, wSKFast_eq]; dsimp only [vtWords, kSp]

theorem vtMax_eq : Functions.Tables.vtMax BytecodeLevel.fs vsWords.vt = vtMaxV := vtWordsMax_eq

/-- `verify_keccak`'s bound. -/
kernel_lit vkBoundV : ℕ := Functions.VerifySub.vkBound

theorem vkBound_eq : Functions.VerifySub.vkBound = vkBoundV := vkBoundV_eq

/-- The terminal's bound, at the lookups by index. -/
kernel_lit termBoundV : ℕ :=
  Functions.VerifySub.termBound fsFast vsWords.Beqc vsWords.K15 vsWords.Bcs vsWords.Brs

theorem termBound_eq : Functions.VerifySub.termBound BytecodeLevel.fs vsWords.Beqc vsWords.K15 vsWords.Bcs vsWords.Brs =
    termBoundV := by
  rw [← termBoundV_eq, fsFast_eq]

end
end LeanVM.Guest.Count
