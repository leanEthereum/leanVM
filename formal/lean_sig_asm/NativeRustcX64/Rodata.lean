module

public import NativeRustcX64.Rodata.Names

public import Elf.X64.Data
public import NativeRustcX64.Code.Xmss
public import NativeRustcX64.Spec.Keccak

/-!
# The read-only data the leanXMSS verifier's end theorems assume (x86-64)
-/

namespace NativeRustcX64

set_option Elab.async false

public theorem Xmss.rc_data : dataAt NativeRustcX64.roundConstantsLabel Xmss.rodata = some rcBytes := by
  decide +kernel

end NativeRustcX64
