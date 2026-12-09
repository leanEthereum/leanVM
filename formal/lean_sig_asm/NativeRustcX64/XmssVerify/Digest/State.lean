module

public import NativeRustcX64.XmssVerify.Blocks

/-!
# The digest's symbolic state for `b4` (x86-64)

`b4` reads the input buffers: regions 0 to 3 are the frame's (`Run.frameRegs`), the digest adds
the read-only buffers, region 4 the public key (R12), region 5 the raw signature (RBX), region 6
the message (its address the frame's word at `8`).
-/

namespace NativeRustcX64.XmssVerifyProof.Digest

open NativeRustcX64.Sym

@[expose] public section

/-- At `b4`: the frame, RSP its base, with the input buffers; R13 `memcpy`. -/
def inS : SState :=
  ((initRo [2, 3, 4, 5, 6] [frameRegion, 16, 8, 8, 36, 1894, 36]
    [(.rsp, .ptr 0 0), (.r12, .ptr 4 0), (.rbx, .ptr 5 0), (.r13, .label "memcpy")] [] []
    (Run.frameAliases ++ [(.gotSlot "memcpy", 2, 0), (.gotSlot "memset", 3, 0),
      (.load 0 8 8, 6, 0)])).withKnownBytes 2 0 8 (.label "memcpy")).withKnownBytes 3 0 8
        (.label "memset")

end

end NativeRustcX64.XmssVerifyProof.Digest
