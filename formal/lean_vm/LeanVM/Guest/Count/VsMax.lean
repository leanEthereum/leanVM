/-
  LeanVM.Guest.Count.VsMax

  `verify_bus_gkr`'s and `verify_tables`' largest bounds at `vsWords` (`Count/VbgMax`'s `vbgMaxV`, `Count/VtMax`'s
  `vtMaxV`, tied here to their count modules' words: `vbgWordsMax_eq`, `vtWordsMax_eq`), `verify_keccak`'s and the
  terminal's bounds, written out by the kernel (`kernel_lit`) through the lookups by index (`Count.Fast`), so
  that no number here changes with the guest.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Count.VsWords
public import LeanVM.Guest.Count.Fast
public import LeanVM.Guest.Count.VtMax
public import LeanVM.Guest.Count.VbgMax
public import LeanVM.Guest.B1.KeccakGkr.VkCW
public import LeanVM.Guest.B1.VerifySub.BoundsB
public import LeanVM.Compiler.KernelLit

namespace LeanVM.Guest.Count

@[expose] public section

theorem vbgWordsMax_eq : B1.Tables.vbgMax Deployed.fs vbgWords = vbgMaxV := by
  unfold B1.Tables.vbgMax
  rw [← vbgMaxV_eq, fsFast_eq, wSKFast_eq]; rfl

theorem vbgMax_eq : B1.Tables.vbgMax Deployed.fs vsWords.vbg = vbgMaxV := vbgWordsMax_eq

theorem vtWordsMax_eq : B1.Tables.vtMax Deployed.fs vtWords = vtMaxV := by
  unfold B1.Tables.vtMax
  rw [← vtMaxV_eq, fsFast_eq, wSBFast_eq, wSKFast_eq]; dsimp only [vtWords, kSp]

theorem vtMax_eq : B1.Tables.vtMax Deployed.fs vsWords.vt = vtMaxV := vtWordsMax_eq

/-- `verify_keccak`'s bound. -/
kernel_lit vkBoundV : ℕ := B1.VerifySub.vkBound

theorem vkBound_eq : B1.VerifySub.vkBound = vkBoundV := vkBoundV_eq

/-- The terminal's bound, at the lookups by index. -/
kernel_lit termBoundV : ℕ :=
  B1.VerifySub.termBound fsFast vsWords.Beqc vsWords.K15 vsWords.Bcs vsWords.Brs

theorem termBound_eq : B1.VerifySub.termBound Deployed.fs vsWords.Beqc vsWords.K15 vsWords.Bcs vsWords.Brs =
    termBoundV := by
  rw [← termBoundV_eq, fsFast_eq]

end
end LeanVM.Guest.Count
