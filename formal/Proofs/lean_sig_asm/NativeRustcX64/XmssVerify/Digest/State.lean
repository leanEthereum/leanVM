module

public import NativeRustcX64.XmssVerify.Blocks

/-!
# The digest's symbolic state for `b4` (x86-64)

`b4` reads the input buffers: regions 0 to 3 are the frame's (`Run.frameRegs`), the digest adds
the read-only buffers, region 4 the public key (R12), region 5 the raw signature (R13), region 6
the message (RBX). The frame's word at `16` is known to be the key's byte `20` (`.ptr 4 20`), the
root's address that the parse stored there.
-/

namespace NativeRustcX64.XmssVerifyProof.Digest

open NativeRustcX64.Sym

@[expose] public section

/-- At `b4`: the frame, RSP its base, with the input buffers; R14 `memcpy`; the root's address at
`16`. -/
def inS : SState :=
  (((initRo [2, 3, 4, 5, 6] [frameRegion, 16, 8, 8, 40, 2264, 40]
    [(.rsp, .ptr 0 0), (.r12, .ptr 4 0), (.r13, .ptr 5 0), (.rbx, .ptr 6 0),
      (.r14, .label "memcpy")] [] []
    (Run.frameAliases ++ [(.label "memcpy@GOTPCREL", 2, 0), (.label "memset@GOTPCREL", 3, 0)])).withKnownBytes 2 0 8
      (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")).withKnownBytes 0 16 8 (.ptr 4 20)

end

end NativeRustcX64.XmssVerifyProof.Digest
