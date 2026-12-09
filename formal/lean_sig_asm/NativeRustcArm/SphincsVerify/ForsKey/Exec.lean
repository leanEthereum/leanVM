module

public import NativeRustcArm.SphincsVerify.Step
public meta import NativeRustcArm.SphincsVerify.Step
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part3

/-!
# The FORS key's blocks, run by the symbolic executor

The blocks `b78` to `b82` run in the frame from the registers each reads.
-/

namespace NativeRustcArm.SphincsVerifyProof.ForsKey

open NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b78 := exec b78 (frameS [(.X21, .ptr 0 22544)])
sym_block run_b79 := exec b79 (frameS [])
sym_block run_b80 := exec b80 (frameS [])
sym_block run_b81 := exec b81 (frameS [])
sym_block run_b82 := exec b82 (frameS [])

end NativeRustcArm.SphincsVerifyProof.ForsKey
