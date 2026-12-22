module

public import Bridge.NativeRustcVmArm.Code.Vm.FinalLevel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FoldRounds.Names
public import Bridge.NativeRustcVmArm.Code.Vm.NextLevel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.WhirLevels.Names
public import NativeRustcVmArm.Whir.WhirLevels.Entry

/-!
# `whir_levels` on AArch64

**`whirLevels_spec`**: X0 becomes `whirLevels logN laneFolds b 0 levels`'s `Some`/`None`, the
`TState` its next state, given `fold_rounds`', `next_level`'s and `final_level`'s contracts.
rustc unrolled the loop over the levels (a ladder has `3` to `6`): the prologue keeps the arguments
in X19 to X28 (`Regs`); each level runs its fold rounds (`fold_stage`), computes `μ` (`w_stage`),
then either calls `final_level` and returns through the common epilogue, or calls `next_level`
and advances to the next rung. The ladder determines the final residual size and every alpha
suffix passed to the callees.
-/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmArm.Vm.WhirLevels

public section

variable [Host] {k : Nat}

/-- **`whir_levels`' contract.** -/
theorem whirLevels_spec (hp : Placed code k)
    (hfr : ∀ a s w, Spec (Kraken.label! NativeRustcVmArm.Vm.FoldRounds.entryLabel) (FoldRoundsPre a s w) (FoldRoundsPost a s w))
    (hnl : ∀ a s level w, Spec (Kraken.label! NativeRustcVmArm.Vm.NextLevel.entryLabel)
      (NextLevelPre a s level w) (NextLevelPost a s level w))
    (hfl : ∀ a s level ba b w, Spec (Kraken.label! NativeRustcVmArm.Vm.FinalLevel.entryLabel)
      (FinalLevelPre a s level ba b w) (FinalLevelPost a s level b w))
    (a : NativeRustcVm.Region) (s : TState) (levels : List LeanVM.Parameters.Whir.Level) (ba : BasisAddrs)
    (b : BasisW) (claim : EW) :
    Spec (Kraken.label! NativeRustcVmArm.Vm.WhirLevels.entryLabel) (WhirLevelsPre a s levels ba b claim)
      (WhirLevelsPost a s levels b claim) := by
  intro m0 h
  obtain ⟨rate, c⟩ := Ctx.of_pre h
  rw [show Kraken.Labels.label! NativeRustcVmArm.Vm.WhirLevels.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.WhirLevels.b0Offset) from hp.label (j := NativeRustcVmArm.Vm.WhirLevels.entryOffset) NativeRustcVmArm.Vm.WhirLevels.entry_at]
  exact entry hp ⟨hfr, hnl, hfl⟩ c

end

end NativeRustcVmArm.Whir.WhirLevels
