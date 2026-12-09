module

public import NativeRustcX64.SphincsVerify.Frame

/-!
# The digest's symbolic states (x86-64)

`s34`: the state at `b34`, which reads the raw signature (region 4: its first 18 bytes, `R`, at
`R15`) and the message (region 5: 36 bytes at the pointer in `8(%rsp)`), besides the frame (region
0, RSP its base), the slots below it (region 1) and the loader's slots (regions 2 and 3). Regions
2 to 5 are read-only.
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustcX64.Sym

@[expose] public section

/-- At `b34`: the frame, the slots below it, the loader's slots, `R` and the message. -/
def s34 : SState :=
  ((initRo [2, 3, 4, 5] [frameRegion, 16, 8, 8, 18, 36]
    [(.rsp, .ptr 0 0), (.r15, .ptr 4 0), (.r14, .label "memcpy")] [] []
    (Run.frameAliases ++ [(.gotSlot "memcpy", 2, 0), (.gotSlot "memset", 3, 0),
      (.load 0 8 8, 5, 0)])).withKnownBytes 2 0 8 (.label "memcpy")).withKnownBytes 3 0 8
    (.label "memset")

end

end NativeRustcX64.SphincsVerifyProof.Digest
