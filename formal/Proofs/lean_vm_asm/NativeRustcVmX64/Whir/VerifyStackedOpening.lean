module

public import NativeRustcVmX64.Whir.VerifyStackedOpening.Final
public import NativeRustcVmX64.Whir.VerifyStackedOpening.Ood
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Ladder.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Powers.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyStackedOpening.Names
public import Bridge.NativeRustcVmX64.Code.Vm.WhirLevels.Names

/-!
# `verify_stacked_opening` on x86-64

The returned AL reports the exact verifier verdict for the ring-switched claim, the
placed column claims and the out-of-domain claim. The call updates the `TState` and
confines writes to the `WhirW`, scales, `TState` and stack.
-/

namespace NativeRustcVmX64.Whir.VerifyStackedOpening

open NativeRustcX64 NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Vm.VerifyStackedOpening

public section

variable [Host] {k : Nat}

/-- **`verify_stacked_opening`'s contract.** -/
theorem verifyStackedOpening_spec (hp : Placed code k)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpow : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Powers.entryLabel) PowersPre PowersPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hlad : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Ladder.entryLabel) LadderPre LadderPost)
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hwl : ∀ a s levels ba b claim, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.WhirLevels.entryLabel)
      (WhirLevelsPre a s levels ba b claim) (WhirLevelsPost a s levels b claim)) :
    ∀ a s layout target coefficients point slices cs z value,
      Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value) := by
  intro a s layout target coefficients point slices cs z value m0 hpre
  have h := parts hpre
  rw [show Kraken.Labels.label! NativeRustcVmX64.Vm.VerifyStackedOpening.entryLabel = Host.addrOf (k + NativeRustcVmX64.Vm.VerifyStackedOpening.b0Offset) from hp.label NativeRustcVmX64.Vm.VerifyStackedOpening.entry_at]
  have after39 : ∀ st : MachineState, st.pc = Host.addrOf (k + b39Offset) →
      Acc a s layout target cs value m0 cs.size st.data →
      Eventually (step1 Host.exe) (Goal a s layout target coefficients point cs z value m0) st :=
    fun st hpc hc ↦ ood_b39 h hp hmul hpc hc fun st hpc hA ↦
      ladder_b43 h hp hlad hpc hA fun _ st hpc hA ↦ copy_b45 h hp hmemcpy hpc hA fun st hpc hA ↦
        whir_b49 h hp hpc hA fun st hc hpc ↦ call_whir h hp hwl hc hpc
  have after23 : ∀ st : MachineState, st.pc = Host.addrOf (k + b23Offset) →
      AtB23 a s layout cs m0 st.data →
      Eventually (step1 Host.exe) (Goal a s layout target coefficients point cs z value m0) st :=
    fun st hpc hA ↦ powers_b23 h hp hpow hpc hA fun st hpc hA ↦
      first_b24 h hp hmul hpc hA (fun st hpc ht ↦ tgt_run h hp hmul after39 _ 0 st rfl hpc ht)
        after39
  exact entry_b0 h hp (fun st hpc hc hz ↦ sample_b3 h hp hsq hpc hc hz after23)
    fun st hpc hc hsi hpos ↦ entry_step h hp hpc hc hsi hpos
      (fun st hpc hA hodd ↦ tail_b16 h hp hpc hA hodd fun st hpc hA ↦
        sample_b20 h hp hsq hpc hA after23)
      fun st hpc hh ↦ count_loop h hp (fun st hpc hA ↦ tail_b15 h hp hpc hA fun st hpc hA ↦
        sample_b20 h hp hsq hpc hA after23) _ 0 st rfl hpc hh

end

/--
info: 'NativeRustcVmX64.Whir.VerifyStackedOpening.verifyStackedOpening_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyStackedOpening_spec

end NativeRustcVmX64.Whir.VerifyStackedOpening
