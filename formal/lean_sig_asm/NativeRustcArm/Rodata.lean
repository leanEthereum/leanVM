module

public import NativeRustcArm.Rodata.Names

public import Elf.Arm.Data
public import NativeRustcArm.Code.Xmss
public import NativeRustcArm.Spec.Keccak

/-!
# The read-only data the leanXMSS verifier's end theorems assume (AArch64)
-/

namespace NativeRustcArm

set_option Elab.async false

public theorem Xmss.rc_data : dataAt NativeRustcArm.roundConstantsLabel Xmss.rodata = some rcBytes := by
  decide +kernel

end NativeRustcArm
