module

public import Elf.X64.Sym.Basic

/-!
# The digest's bit loop `b41`: its symbolic state (x86-64)

Turn `c` of `.LSphincsVerify_9` (`R15` the bit index `10 c`, `RBX` the leaf's word): region 0 the
digest's 40 bytes (RSP `ptr 0 (-680)`, so `680(%rsp,%rax)` is region 0's byte `%rax`), region 1
the leaf's 8 bytes, region 2 the spill `8(%rsp)`; each byte index `(R15 + j) >> 3` bounded by `35`
(`s41`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustcX64.Sym

@[expose] public section

/-- The byte index of bit `R15 + j` of the digest, as the loop computes it (`shr $3`). -/
def bix (j : Nat) : Sym :=
  .bin .shr .W64 (if j = 0 then .reg .r15 else .bin .add .W64 (.reg .r15) (.lit j)) (.lit 3)

/-- At `b41`: the digest (region 0), the leaf's word (region 1, `RBX`), the spill (region 2); the
byte indices below `35`. -/
def s41 : SState :=
  init [40, 8, 8] [(.rsp, .ptr 0 (-680)), (.rbx, .ptr 1 0)] []
    ([0, 2, 3, 4, 5, 6, 7, 8, 9].map fun j ↦ (bix j, 35))
    [(.ptr 0 (-672), 2, 0)]

end

end NativeRustcX64.SphincsVerifyProof.Digest
