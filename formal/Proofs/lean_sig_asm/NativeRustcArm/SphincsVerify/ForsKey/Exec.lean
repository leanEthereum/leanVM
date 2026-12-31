module

public import NativeRustcArm.SphincsVerify.Step
public meta import NativeRustcArm.SphincsVerify.Step
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify

/-!
# The FORS key's blocks, run by the symbolic executor

The blocks `b65` to `b70` run in the frame from the registers each reads.
-/

namespace NativeRustcArm.SphincsVerifyProof.ForsKey

open NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b65 := exec b65 (frameS [])
sym_block run_b66 := exec b66 (frameS [])
sym_block run_b67 := exec b67 (frameS [])
sym_block run_b68 := exec b68 (frameS [])
sym_block run_b69 := exec b69 (frameS [])
sym_block run_b70 := exec b70 (frameS [])

end NativeRustcArm.SphincsVerifyProof.ForsKey
