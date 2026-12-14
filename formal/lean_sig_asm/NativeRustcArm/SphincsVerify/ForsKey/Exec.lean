module

public import NativeRustcArm.SphincsVerify.Step
public meta import NativeRustcArm.SphincsVerify.Step
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify

/-!
# The FORS key's blocks, run by the symbolic executor

The blocks `b66` to `b70` run in the frame from the registers each reads.
-/

namespace NativeRustcArm.SphincsVerifyProof.ForsKey

open NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b65 := exec b66 (frameS [(.X24, .ptr 0 16064)])
sym_block run_b66 := exec b67 (frameS [])
sym_block run_b67 := exec b68 (frameS [])
sym_block run_b68 := exec b69 (frameS [])
sym_block run_b69 := exec b70 (frameS [])

end NativeRustcArm.SphincsVerifyProof.ForsKey
