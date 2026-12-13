module

public import NativeRustcX64.WotsLeaf.Sum
public meta import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
public meta import NativeRustcX64.WotsLeaf.Sum

/-!
# `b3`, `b4` and `b38` run by the symbolic executor (x86-64)

`run_b3`, `run_b4` from `digS` (`b4` after `b3`), and `b38`, the return of 0: the frame, the
slots below it, the output (region 2), the frame's word at `184` its address.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open NativeRustcX64.Hasher.Finalize (after after_eq exec_after)

@[expose] public section

/-- The state of `b38`: the frame, the slots, the output; the output's address at `184`. -/
def noneS : SState :=
  Sym.init [frameRegion, 16, 55] [(.rsp, .ptr 0 0)] [] []
    (Run.frameAliases ++ [(.load 0 184 8, 2, 0)])

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b3 := exec b3 digS
sym_block run_b4 := exec b4 (after b3 digS)
sym_block run_b38 := exec b38 noneS

end NativeRustcX64.WotsLeafProof
