module

public import NativeRustcVmArm.Top.Leanvm.Call

/-! `leanvm_verify` on AArch64: read the ten-word context, reject invalid counts, addresses and
short programs, or call `verify` on the prepared program and the original proof bytes. -/

namespace NativeRustcVmArm.Top.Leanvm

open NativeRustcArm NativeRustcVmArm.Vm.LeanvmVerify NativeVm

public section

variable [Host] {k : Nat}

/-- The wrapper meets its entry contract given the contract of the call to `verify`. -/
theorem leanvmVerify_spec (hp : Placed code k)
    (hver : ∀ a bytes, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Verify.entryLabel) (VerifyPre a bytes)
      (VerifyPost bytes))
    (a : Entry.Areas) (bytes : List UInt8) (words : List UInt64) (pub : Vector UInt64 4) :
    Spec (Kraken.Labels.label! entryLabel) (LeanvmVerifyPre a bytes words pub) (LeanvmVerifyPost a bytes words pub) := by
  intro m hpre
  rw [lbl_entry hp]
  exact checks hp hpre (callVerify hp hver hpre)

end

end NativeRustcVmArm.Top.Leanvm
