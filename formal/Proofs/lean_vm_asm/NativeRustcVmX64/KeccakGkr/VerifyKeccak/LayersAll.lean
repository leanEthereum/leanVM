module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Layers

/-! Compose the checked x86-64 layer calls over the model's twelve-layer fold. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeVm.Model NativeRustcVmX64.Vm.VerifyKeccak
open NativeRustcVm (Region)

public section

variable [Host] {k : Nat} {m : MachineData} {a : Region} {s : TState} {inst values : Array EW}
variable {first : KeccakClaimW} {committed : EW} {inputs : Array EW × EW}

private theorem layers_remaining (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hvl : ∀ tr c, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.VerifyLayer.entryLabel)
      (VerifyLayerPre a tr c) (VerifyLayerPost a tr c))
    (hfirst : first.point.size = inst.size - 4 + 1)
    (cont : ∀ tr c d, LayerCarry m a tr first c committed inputs 12 d →
      run s inst values m = (keccakOpen (reg m .rsi).toNat inst first c committed inputs).run tr →
      Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + b41Offset)⟩)
    (n : Nat) : ∀ j : Nat, j + n = 12 → ∀ tr c d, LayerCarry m a tr first c committed inputs j d →
    run s inst values m = (afterLayers (reg m .rsi).toNat j inst first c committed inputs).run tr →
    Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + layerOffset j)⟩ := by
  induction n with
  | zero =>
    intro j hj tr c d h hmod
    have he : j = 12 := by omega
    subst j
    exact cont tr c d h (hmod.trans (congrArg (fun x : VM Result ↦ x.run tr)
      (afterLayers_end (reg m .rsi).toNat inst first c committed inputs)))
  | succ n ih =>
    intro j hj tr c d h hmod
    refine layerStep hp hpre hvl ⟨j, by omega⟩ h hfirst hmod fun tr' c' d' h' hmod' ↦ ?_
    exact ih (j + 1) (by omega) tr' c' d' h' hmod'

/-- From the first layer setup to `keccak_open`, or the exact rejecting return. -/
theorem layersStep (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hvl : ∀ tr c, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.VerifyLayer.entryLabel)
      (VerifyLayerPre a tr c) (VerifyLayerPost a tr c))
    {tr : TState} {d : MachineData} (h : LayerCarry m a tr first first committed inputs 0 d)
    (hfirst : first.point.size = inst.size - 4 + 1)
    (hmod : run s inst values m = (afterFirst (reg m .rsi).toNat inst first committed inputs).run tr)
    (cont : ∀ tr c d, LayerCarry m a tr first c committed inputs 12 d →
      run s inst values m = (keccakOpen (reg m .rsi).toNat inst first c committed inputs).run tr →
      Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + b41Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + b17Offset)⟩ :=
  layers_remaining hp hpre hvl hfirst cont 12 0 rfl tr first d h
    (hmod.trans (by rw [afterLayers_start]))

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak
