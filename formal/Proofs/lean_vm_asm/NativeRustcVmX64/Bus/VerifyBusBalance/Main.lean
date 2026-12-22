module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Challenges
public import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimsPre
public import NativeRustcVmX64.Bus.VerifyBusBalance.Fp
public import NativeRustcVmX64.Bus.VerifyBusBalance.Push
public import Bridge.NativeRustcVmX64.Code.Vm.AccumulateSide.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW63Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW67Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BusLayout.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BytecodeShare.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Fingerprints.Names
public import Bridge.NativeRustcVmX64.Code.Vm.IndexMleFrom.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Kpow.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PushClaim.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyBusBalance.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyGkrGrandProducts.Names

/-!
# `verify_bus_balance` (x86-64)

The three layouts (`head_spec`) precede challenge sampling and the GKR walk (`challenges_spec`).
After the scalar reads, five claims and the bytecode share (`scal_spec`), the machine evaluates
the indices (`fp_spec`) and accumulates the three sides (`push_spec`). The accumulations reuse
the private scratch form in `BusW`.
-/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Bus

public section

variable [Host] {k : Nat}

/-- **`verify_bus_balance` meets its contract.** -/
theorem verifyBusBalance_spec (hp : Placed code k)
    (hbl : ∀ L bl, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BusLayout.entryLabel) (BusLayoutPre L bl) (BusLayoutPost L bl))
    (hmc : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hms : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hsc : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s)
      (SampleChallengesPost a s))
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hgkr : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.VerifyGkrGrandProducts.entryLabel) (VerifyGkrPre a s) (VerifyGkrPost a s))
    (hrss : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s)
      (ReadScalarsPost a s))
    (hrs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    (hpc : ∀ cs, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PushClaim.entryLabel) (PushClaimPre cs) (PushClaimPost cs))
    (hbs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BytecodeShare.entryLabel) (BytecodeSharePre a s)
      (BytecodeSharePost a s))
    (hext67 : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BufEW67Extend.entryLabel) (BufEWExtendPre 67)
      (BufEWExtendPost 67))
    (hkp : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Kpow.entryLabel) KpowPre KpowPost)
    (him : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    (hfp : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost)
    (hacc : ∀ L rows bl F SL, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    (hext : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63)) :
    ∀ a s L, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.VerifyBusBalance.entryLabel) (VerifyBusBalancePre a s L)
      (VerifyBusBalancePost a s L) := by
  intro a s0 L m0 h
  rw [hp.label NativeRustcVmX64.Vm.VerifyBusBalance.entry_at]
  refine head_spec hp h hbl hmc fun _ A ↦ ?_
  refine challenges_spec hp h hmc hms (hsc a) hsq (hgkr a) (fun _ _ _ _ _ _ A' ↦ ?_) A
  refine scal_spec hp h (hrss a) (hrs a) hpc (hbs a) hext67 ?_ A'
  intro _ _ _ _ _ _ _ _ _ _ _ _ A''
  exact fp_spec hp h him hkp A'' (fun _ A''' ↦ push_spec hp h hfp hacc hext A''')

end

end NativeRustcVmX64.Bus.VerifyBusBalance
