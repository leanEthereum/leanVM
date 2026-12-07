module

public import NativeRustcArm.XmssVerify.Blocks
public import Elf.Arm.Sym
public meta import NativeRustcArm.Code.Xmss.XmssVerify

/-!
# The digest's blocks, run by the symbolic executor

`b4` to `b10`, each ending in a call, run in the frame (`frameS`: region 0 the frame, SP its base,
X29 the saved registers) from the registers each reads (`run_b<k>`).
-/

namespace NativeRustcArm.XmssVerifyProof.Digest

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- The frame (region 0), SP its base, X29 the saved registers, the registers `k`. -/
def frameS (k : List (XReg × Sym)) : SState :=
  init [(4784, true)] (.ptr 0 0) ((.X29, .ptr 0 4688) :: k)

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b4 := exec b4 (frameS [])
sym_block run_b5 := exec b5 (frameS [(.X26, .ptr 0 16)])
sym_block run_b6 := exec b6 (frameS [])
sym_block run_b7 := exec b7 (frameS [])
sym_block run_b8 := exec b8 (frameS [])
sym_block run_b9 := exec b9 (frameS [(.X20, .ptr 0 60)])
sym_block run_b10 := exec b10 (frameS [])

end NativeRustcArm.XmssVerifyProof.Digest
