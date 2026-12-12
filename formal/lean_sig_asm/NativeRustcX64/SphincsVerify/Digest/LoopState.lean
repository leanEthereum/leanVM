module

public import Elf.X64.Sym.Basic

/-!
# The digest's bit loop `b30`: its symbolic state (x86-64)

Turn `c` of `digest_fields`' loop (`.LSphincsVerify_3`, R12 the bit index `10 c`, R14 the leaf's
address): region 0 the digest's 32 bytes (RSP `ptr 0 (-1352)`, so `1352(%rsp,%rax)` is region 0's
byte `%rax`), region 1 the leaf's 8 bytes (R14), region 2 the spill `8(%rsp)`; each byte index
`(R12 + j) >> 3` bounded by `32` (`s30`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustcX64.Sym

@[expose] public section

/-- The byte index of bit `R12 + j` of the digest, as the loop computes it (`shr $3`). -/
def bix (j : Nat) : Sym :=
  .bin .shr .W64 (if j = 0 then .reg .r12 else .bin .add .W64 (.reg .r12) (.lit j)) (.lit 3)

/-- At `b30`: the digest (region 0), the leaf's word (region 1, `R14`), the spill (region 2); the
byte indices below `32`. -/
def s30 : SState :=
  init [32, 8, 8] [(.rsp, .ptr 0 (-1352)), (.r14, .ptr 1 0)] []
    ([0, 2, 3, 4, 5, 6, 7, 8, 9].map fun j ↦ (bix j, 32))
    [(.ptr 0 (-1344), 2, 0)]

end

end NativeRustcX64.SphincsVerifyProof.Digest
