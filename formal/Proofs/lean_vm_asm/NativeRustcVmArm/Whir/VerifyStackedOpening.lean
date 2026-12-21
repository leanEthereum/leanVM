module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Ladder.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Powers.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
public import Bridge.NativeRustcVmArm.Code.Vm.WhirLevels.Names
public import NativeRustcVmArm.Whir.VerifyStackedOpening.B35

/-!
# `verify_stacked_opening` on AArch64

**`verifyStackedOpening_spec`**: X0 becomes `verifyStackedOpening`'s `Some`/`None` over the stack
claims (the ring-switched claim, the placed column claims, the out-of-domain claim), the `TState`
its next state, memory changed in the `WhirW`, the scales, the `TState` and the stack only, given
`SpongeW::squeeze`'s, `powers`', `EW::mul`'s, `ladder`'s, `memcpy`'s and `whir_levels`' contracts.
The run: the prologue and the count of the placed claims (`entry_step`, `count_run`), the
batching challenge (`sample_b5`, `sample_b9`), the scales (`powers_b11`), the batched target term
by term (`first_b15`, `tgt_run`, `tail_b27`), the ladder (`ladder_b31`), the levels' copy
(`copy_b33`), WHIR's fresh state (`b35_step`), `whir_levels` and the return (`call_whir`).
-/

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmArm.Vm.VerifyStackedOpening

public section

variable [Host] {k : Nat}

/-- **`verify_stacked_opening`'s contract.** -/
theorem verifyStackedOpening_spec (hp : Placed code k)
    (hsq : ∀ sp, Spec (Kraken.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpow : Spec (Kraken.label! NativeRustcVmArm.Vm.Powers.entryLabel) PowersPre PowersPost)
    (hmul : Spec (Kraken.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hlad : Spec (Kraken.label! NativeRustcVmArm.Vm.Ladder.entryLabel) LadderPre LadderPost)
    (hmemcpy : Spec (Kraken.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hwl : ∀ a s levels ba b claim, Spec (Kraken.label! NativeRustcVmArm.Vm.WhirLevels.entryLabel)
      (WhirLevelsPre a s levels ba b claim) (WhirLevelsPost a s levels b claim)) :
    ∀ a s layout target coefficients point slices cs z value,
      Spec (Kraken.label! NativeRustcVmArm.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value) := by
  intro a s layout target coefficients point slices cs z value m0 hpre
  have h := parts hpre
  rw [show Kraken.Labels.label! NativeRustcVmArm.Vm.VerifyStackedOpening.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.VerifyStackedOpening.b0Offset) from hp.label (j := NativeRustcVmArm.Vm.VerifyStackedOpening.entryOffset) NativeRustcVmArm.Vm.VerifyStackedOpening.entry_at]
  have after27 : ∀ st, AtB27 a s layout target cs value m0 st →
      Eventually (step1 Host.exe) (Goal a s layout target coefficients point cs z value m0)
        ⟨st, Host.addrOf (k + b27Offset)⟩ := fun st hb ↦
    tail_b27 hp h hmul (fun st hb ↦ ladder_b31 hp h hlad (fun st _ hb ↦ copy_b33 hp h hmemcpy
      (fun st hb ↦ b35_step hp h (fun st hc hpc ↦ call_whir hp h hwl hc hpc) hb) hb) hb) hb
  have after11 : ∀ st, AtB11 a s layout cs m0 st →
      Eventually (step1 Host.exe) (Goal a s layout target coefficients point cs z value m0)
        ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.VerifyStackedOpening.b11Offset)⟩ := fun st hb ↦
    powers_b11 hp h hpow (fun st hb ↦ first_b15 hp h hmul
      (fun st ht ↦ tgt_run hp h hmul after27 _ 0 st rfl ht) after27 hb) hb
  exact entry_step hp h (fun st hb hz ↦ sample_b9 hp h hsq after11 hb hz)
    fun st hc ↦ count_run hp h (fun st' h5 ↦ sample_b5 hp h hsq after11 h5) _ 0 st rfl hc

end

end NativeRustcVmArm.Whir.VerifyStackedOpening
