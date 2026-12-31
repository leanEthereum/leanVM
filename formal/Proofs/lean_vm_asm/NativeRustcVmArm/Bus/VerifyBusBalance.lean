module

public import Bridge.NativeRustcVmArm.Code.Vm.AccumulateSide.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BufEW63Extend.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BusLayout.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BufEW67Extend.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Kpow.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmArm.Code.Vm.IndexMleFrom.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Fingerprints.Names
public import Bridge.NativeRustcVmArm.Code.Vm.InputLimbs.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PushClaim.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateSampleChallenges.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyGkrGrandProducts.Names
public import NativeRustcVmArm.Bus.VerifyBusBalance.Challenges
public import NativeRustcVmArm.Bus.VerifyBusBalance.Value
public import NativeRustcVmArm.Bus.VerifyBusBalance.Push

/-!
# `verify_bus_balance`

The three layouts, the transcript challenges and GKR walk, the five claims and
bytecode value and point, the public input's reads and the indices, and the three side accumulations. Every failure returns false;
success takes the shared epilogue with the modeled transcript and bus result.
-/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVm.Bus

public section

variable [Host] {k : Nat}

/-- **`verify_bus_balance` meets its contract.** -/
theorem verifyBusBalance_spec (hp : Placed code k)
    (hbl : ∀ L bl, Spec (Labels.label NativeRustcVmArm.Vm.BusLayout.entryLabel) (BusLayoutPre L bl) (BusLayoutPost L bl))
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s)
      (SampleChallengesPost a s))
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hgkr : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.VerifyGkrGrandProducts.entryLabel) (VerifyGkrPre a s) (VerifyGkrPost a s))
    (hrss : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s)
      (ReadScalarsPost a s))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    (hpcl : ∀ cs, Spec (Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel) (PushClaimPre cs) (PushClaimPost cs))
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hext67 : Spec (Labels.label NativeRustcVmArm.Vm.BufEW67Extend.entryLabel) (BufEWExtendPre 67)
      (BufEWExtendPost 67))
    (hidx : Spec (Labels.label NativeRustcVmArm.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    (hkp : Spec (Labels.label NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost)
    (hil : ∀ pub, Spec (Labels.label NativeRustcVmArm.Vm.InputLimbs.entryLabel) (InputLimbsPre pub)
      (InputLimbsPost pub))
    (hfp : Spec (Labels.label NativeRustcVmArm.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63)) :
    ∀ a s L pub, Spec (Labels.label NativeRustcVmArm.Vm.VerifyBusBalance.entryLabel)
      (VerifyBusBalancePre a s L pub) (VerifyBusBalancePost a s L pub) := by
  intro a s0 L pub m0 h
  rw [show Labels.label NativeRustcVmArm.Vm.VerifyBusBalance.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.VerifyBusBalance.b0Offset) from hp.label (j := NativeRustcVmArm.Vm.VerifyBusBalance.entryOffset) NativeRustcVmArm.Vm.VerifyBusBalance.entry_at]
  refine head_spec hp h hbl hmc (fun _ A ↦ challenges_spec hp h hms hmc hsc hsq hgkr heq ?_ A)
  intro sp w pt tv beta s m A
  exact claims_spec hp h hms hrss hrs hpcl hext67 hidx hkp hil
    (fun _ _ _ _ _ _ F ↦ sides_spec hp h hkp hfp hacc hext F) A

end

end NativeRustcVmArm.Bus.VerifyBusBalance
