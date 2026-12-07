module

public import NativeRustcX64.XmssVerify.Blocks

/-!
# The parse's symbolic states (x86-64)

Regions 0 to 3 are the frame's (`Run.frameRegs`); the parse adds the read-only input buffers:
region 4 the 32-byte public key, region 5 the 1556-byte raw signature.

- `entryS`: at `b0`, RSP the frame's end (`4776`), RDI the key, RDX the signature.
- `sigS k`: the frame, RSP its base, with the input buffers, the registers `k` known (`b2`).
- `turnS`: a turn of the chain values' copy loop (`b1`): region 0 the 64 bytes of the signature
  at RSI, region 1 the frame's 64 bytes at `1708 + RSP + RCX`.
-/

namespace NativeRustcX64.XmssVerifyProof.Parse

open NativeRustcX64.Sym

@[expose] public section

/-- At `b0` (the entry): RSP the frame's end, RDI the key (region 4), RDX the signature
(region 5). Regions 2 to 5 are read-only. -/
def entryS : SState :=
  ((initRo [2, 3, 4, 5] [frameRegion, 16, 8, 8, 32, 1556]
    [(.rsp, .ptr 0 4776), (.rdi, .ptr 4 0), (.rdx, .ptr 5 0)] [] []
    (Run.frameAliases ++ [(.gotSlot "memcpy", 2, 0), (.gotSlot "memset", 3, 0)])).withKnownBytes
      2 0 8 (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")

/-- The frame with the input buffers, RSP the base, the registers `k` known. -/
def sigS (k : List (Reg64 × Sym)) : SState :=
  ((initRo [2, 3, 4, 5] [frameRegion, 16, 8, 8, 32, 1556] ((.rsp, .ptr 0 0) :: k) [] []
    (Run.frameAliases ++ [(.gotSlot "memcpy", 2, 0), (.gotSlot "memset", 3, 0)])).withKnownBytes
      2 0 8 (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")

/-- A turn of `b1`: 64 bytes from RSI (region 0) to `1708 + RSP + RCX` (region 1). -/
def turnS : SState :=
  init [64, 64] [(.rsi, .ptr 0 0)] [] []
    [(.bin .add .W64 (.reg .rsp) (.reg .rcx), 1, -1708)]

end

end NativeRustcX64.XmssVerifyProof.Parse
