module

public import SphincsAsm.X64
public import SphincsAsm.Witness.Mem

/-!
# Non-vacuity witness for the x86-64 linked-ELF statement

`lay` is the layout that `checkLinkedElfX64` finds in an x86-64 build of
`bindings/target/release/liblean_pq_native.so` (`cargo build --release -p lean-pq-native`), and
`host` is the `Host` that `mkX64Host` builds from it, the host of `LinkedElfVerifyConfined .all`.
`hypotheses_hold_together` shows that on this one host the hypotheses of `VerifyCorrect`,
`WrapperBoolCorrect`, `WrapperCheckedInvalid` and `WrapperCheckedValidCorrect` (with their `Placed`
hypotheses) all hold for concrete entry states, so none of these theorems is vacuous there.

The layout comes from one build of `liblean_pq_native.so`. Absolute addresses (the code, the tables,
the GOT slots) vary with the build (the paths and the crate hashes it embeds); the relative layout
the proofs need is what `lay_structuralOk` checks, so another build needs another `lay` but the
same proofs.
-/

public section

namespace SphincsAsm.Witness.X64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM.Protocol.KeccakHash
open SphincsAsm.Statement SphincsAsm.Statement.X64 SphincsAsm.Statement.BinaryX64 SphincsAsm.Witness

/-- The specification with both wrappers. -/
abbrev spec : X64ElfSpec := sphincsX64ElfSpecFor .all

/-- The layout that `checkLinkedElfX64 spec` finds in an x86-64 `liblean_pq_native.so`. -/
def lay : X64ElfLayout where
  codeAddrs := [1877856, 1877664, 1877760, 1898960, 1901760, 1902224, 1901296, 1902672, 1906688, 1877504, 1877520]
  instrSizes := [[1, 2, 2, 2, 2, 1, 7, 8, 7, 8, 7, 8, 7, 8, 7, 3, 5, 3, 4, 4, 4, 5, 5, 3, 4, 5, 5, 3, 4, 8, 3, 8, 7, 5,
                  8, 3, 5, 5, 4, 3, 5, 7, 5, 5, 8, 8, 5, 4, 5, 5, 4, 4, 5, 4, 5, 5, 4, 4, 5, 4, 5, 5, 4, 4, 8, 4, 5, 8,
                  4, 4, 8, 4, 8, 8, 4, 4, 8, 4, 8, 8, 4, 4, 8, 7, 8, 8, 7, 4, 8, 7, 8, 8, 7, 7, 8, 7, 8, 8, 7, 7, 5, 8,
                  3, 3, 7, 2, 5, 3, 3, 2, 4, 7, 5, 3, 2, 7, 7, 6, 8, 3, 5, 2, 6, 8, 4, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8,
                  8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8,
                  8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8,
                  8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8,
                  7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8,
                  8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8,
                  8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8,
                  7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 5, 3, 7, 2, 8, 7, 8,
                  8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 5, 3, 3, 2, 8, 5,
                  3, 3, 2, 8, 5, 3, 3, 2, 8, 5, 3, 3, 2, 8, 5, 3, 2, 8, 4, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8,
                  8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8,
                  7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7,
                  8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8,
                  8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8,
                  8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8,
                  7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8,
                  8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 5, 8, 3, 8, 2, 8, 7, 8, 8, 8, 8, 8, 7,
                  8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 5, 3, 3, 2, 5, 8, 3, 3, 2, 5, 8, 3,
                  3, 2, 5, 3, 3, 2, 8, 5, 3, 2, 8, 4, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8,
                  8, 7, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8,
                  8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8,
                  8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8,
                  8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 7,
                  8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8,
                  8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8,
                  7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 5, 8, 8, 2, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8,
                  8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 7,
                  8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 7, 8,
                  8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 4, 2, 4, 4,
                  2, 8, 8, 8, 8, 7, 8, 4, 2, 4, 5, 8, 3, 8, 2, 5, 8, 3, 3, 2, 5, 8, 3, 3, 2, 5, 8, 3, 2, 4, 5, 8, 8, 5,
                  7, 8, 8, 5, 2, 8, 5, 8, 2, 7, 8, 5, 8, 2, 4, 7, 8, 5, 8, 2, 4, 7, 8, 8, 5, 2, 5, 7, 4, 5, 8, 8, 5, 5,
                  8, 8, 4, 7, 5, 3, 4, 8, 8, 3, 7, 10, 8, 10, 8, 11, 5, 3, 4, 8, 8, 4, 8, 4, 8, 4, 8, 8, 8, 5, 3, 3, 2,
                  8, 5, 3, 5, 15, 3, 3, 4, 4, 3, 4, 4, 3, 4, 4, 3, 4, 4, 4, 4, 3, 4, 5, 8, 3, 4, 3, 2, 3, 2, 3, 3, 4, 4,
                  4, 3, 4, 9, 4, 4, 2, 3, 3, 4, 3, 4, 3, 4, 3, 4, 2, 8, 3, 3, 3, 4, 3, 4, 9, 3, 3, 2, 3, 3, 4, 3, 4, 3,
                  4, 2, 8, 3, 3, 3, 3, 3, 2, 4, 4, 9, 4, 3, 3, 2, 3, 4, 3, 4, 8, 2, 3, 3, 3, 2, 3, 9, 3, 2, 3, 4, 2, 5,
                  8, 3, 4, 3, 2, 3, 3, 4, 3, 4, 4, 3, 7, 6, 5, 7, 8, 2, 8, 3, 2, 3, 2, 5, 8, 8, 5, 3, 6, 5, 3, 3, 4, 3,
                  4, 3, 7, 5, 7, 8, 5, 8, 7, 8, 4, 8, 3, 6, 5, 3, 3, 8, 2, 2, 8, 8, 8, 8, 11, 7, 5, 3, 2, 2, 5, 3, 3, 5,
                  5, 3, 8, 5, 5, 3, 5, 8, 5, 8, 3, 5, 5, 3, 8, 11, 4, 8, 4, 7, 7, 8, 8, 8, 8, 4, 3, 8, 4, 4, 8, 3, 7, 3,
                  4, 8, 8, 3, 8, 3, 3, 4, 3, 3, 3, 4, 3, 3, 4, 2, 8, 3, 3, 2, 2, 2, 2, 8, 8, 8, 8, 7, 7, 5, 3, 2, 2, 5,
                  5, 3, 4, 4, 3, 8, 4, 8, 7, 6, 8, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 5, 8, 5, 8, 5, 8, 5, 5, 8,
                  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 5, 8, 5, 8, 5, 8, 5, 8, 3, 5, 12, 3, 6, 8, 2, 2, 3, 3, 3, 6, 5, 3,
                  3, 4, 3, 3, 3, 6, 7, 6, 8, 3, 3, 3, 3, 3, 8, 3, 8, 7, 2, 8, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 5,
                  8, 5, 8, 5, 8, 5, 8, 5, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 3,
                  5, 12, 3, 5, 12, 6, 8, 2, 3, 3, 3, 6, 5, 3, 3, 4, 3, 3, 3, 6, 7, 6, 8, 3, 3, 3, 3, 3, 8, 3, 8, 7, 2,
                  8, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
                  7, 8, 8, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 3, 5, 12, 3, 5, 12, 5, 8, 3, 3, 3, 7, 6, 5, 8, 3, 2, 7, 2,
                  3, 8, 3, 3, 3, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
                  8, 8, 8, 8, 8, 8, 8, 3, 5, 8, 8, 8, 8, 8, 8, 8, 3, 8, 8, 7, 4, 8, 5, 8, 6, 7, 7, 8, 8, 8, 5, 8, 7, 8,
                  3, 4, 5, 6, 8, 8, 5, 3, 3, 6, 8, 8, 8, 7, 12, 8, 5, 3, 2, 6, 5, 5, 3, 3, 5, 8, 5, 3, 5, 5, 3, 3, 5, 8,
                  3, 3, 5, 12, 5, 8, 4, 7, 8, 8, 8, 3, 3, 8, 5, 8, 6, 8, 4, 7, 3, 4, 8, 8, 8, 5, 8, 8, 8, 6, 3, 3, 5, 7,
                  7, 8, 8, 8, 8, 5, 3, 3, 3, 12, 8, 7, 8, 8, 8, 3, 3, 8, 5, 8, 6, 4, 7, 3, 4, 8, 8, 8, 8, 5, 8, 8, 6, 3,
                  3, 5, 7, 7, 8, 8, 8, 8, 4, 12, 12, 8, 8, 8, 8, 3, 3, 8, 5, 8, 6, 4, 7, 3, 4, 8, 8, 8, 8, 5, 8, 8, 6,
                  5, 7, 7, 8, 8, 8, 8, 4, 6, 8, 4, 6, 8, 4, 6, 8, 4, 6, 8, 4, 6, 8, 4, 6, 8, 4, 6, 8, 4, 6, 8, 4, 6, 8,
                  4, 6, 8, 4, 6, 8, 4, 6, 8, 4, 2, 8, 4, 2, 8, 4, 2, 8, 4, 2, 8, 4, 2, 8, 4, 2, 8, 4, 2, 8, 4, 2, 5, 2,
                  3, 5, 2, 3, 5, 2, 7, 1, 2, 2, 2, 2, 1, 1],
                 [3, 2, 2, 2, 2, 4, 2, 3, 2, 2, 8, 4, 4, 3, 3, 2, 2, 3, 2, 2, 7, 4, 4, 4, 3, 2, 1],
                 [3, 2, 2, 3, 2, 3, 2, 2, 13, 4, 3, 3, 2, 2, 3, 2, 4, 10, 4, 2, 9, 4, 4, 3, 2, 1],
                 [1, 2, 2, 2, 2, 1, 4, 3, 4, 4, 4, 7, 5, 3, 5, 5, 3, 3, 4, 4, 7, 5, 3, 5, 5, 3, 3, 4, 4, 4, 5, 5, 3, 7,
                  5, 3, 3, 4, 4, 5, 3, 4, 7, 5, 5, 3, 3, 4, 4, 5, 5, 3, 4, 7, 5, 5, 3, 3, 4, 5, 3, 7, 3, 3, 7, 3, 7, 3,
                  5, 7, 3, 5, 5, 1, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 5, 3, 4, 4, 3, 4, 3, 3,
                  3, 4, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 5, 3, 4, 7, 5, 5, 3, 5, 3, 5, 5, 3, 4, 4, 5,
                  3, 5, 3, 4, 4, 5, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 5, 3, 5, 3, 3, 5, 3, 3, 5, 5, 3,
                  4, 5, 3, 3, 4, 3, 5, 3, 5, 3, 3, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 5, 3, 5, 3, 5, 3, 3,
                  3, 3, 5, 5, 3, 4, 5, 3, 5, 3, 4, 4, 5, 3, 5, 3, 4, 4, 5, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3,
                  5, 3, 5, 3, 3, 3, 3, 5, 5, 5, 5, 3, 3, 5, 5, 3, 3, 3, 5, 3, 5, 4, 5, 3, 3, 5, 5, 5, 3, 5, 5, 3, 3, 3,
                  5, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 5, 3, 5, 3, 3, 3, 3, 5,
                  5, 3, 3, 5, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 5, 4, 5, 5, 5, 3, 4,
                  3, 5, 3, 4, 4, 3, 4, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 5, 5, 7, 4, 3, 5, 5,
                  3, 4, 5, 3, 3, 4, 3, 5, 3, 4, 4, 3, 4, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 5, 3, 5, 3, 3, 5, 3,
                  3, 5, 5, 3, 5, 3, 5, 4, 5, 3, 5, 3, 3, 3, 4, 5, 5, 4, 5, 5, 3, 5, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
                  3, 3, 3, 3, 5, 3, 5, 5, 3, 4, 5, 3, 3, 4, 4, 5, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3, 3, 3,
                  3, 3, 3, 5, 3, 4, 3, 3, 3, 5, 3, 5, 5, 3, 3, 3, 5, 3, 3, 5, 5, 5, 4, 4, 4, 4, 5, 4, 3, 3, 3, 3, 3, 3,
                  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 3, 5, 3, 3, 5, 5, 3, 5, 5, 3, 5, 5, 5, 5, 3, 5, 4, 5, 5,
                  3, 3, 3, 3, 5, 5, 3, 5, 3, 5, 3, 5, 5, 3, 3, 5, 4, 5, 7, 6, 5, 3, 5, 4, 4, 5, 4, 4, 5, 4, 5, 7, 5, 4,
                  5, 4, 5, 4, 5, 7, 5, 7, 5, 4, 5, 4, 5, 4, 5, 4, 5, 7, 5, 4, 4, 5, 4, 7, 7, 5, 7, 7, 7, 4, 1, 2, 2, 2,
                  2, 1, 1],
                 [1, 2, 2, 2, 2, 1, 4, 3, 3, 3, 7, 7, 7, 2, 2, 3, 3, 3, 6, 6, 3, 3, 4, 4, 3, 6, 7, 6, 3, 3, 3, 2, 7, 3,
                  7, 7, 2, 7, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 4, 5, 3, 4, 4, 4, 4, 4,
                  4, 4, 4, 4, 7, 4, 7, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 4, 7, 3, 5, 11, 2, 5, 3, 4, 1, 2, 2, 2, 2, 1, 1,
                  5],
                 [2, 2, 2, 1, 7, 3, 3, 8, 5, 6, 7, 7, 6, 7, 6, 7, 5, 5, 3, 2, 6, 3, 3, 3, 6, 6, 8, 5, 8, 5, 8, 5, 8, 5,
                  8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 8, 8, 8, 8, 8, 5, 8, 4, 8, 4, 8,
                  8, 4, 3, 7, 1, 2, 2, 2, 1, 2, 3, 5, 5],
                 [2, 2, 1, 7, 3, 3, 3, 12, 12, 12, 12, 12, 12, 12, 12, 5, 3, 4, 2, 6, 3, 3, 3, 6, 5, 8, 4, 8, 5, 8, 5,
                  8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 8, 8, 8, 5, 8, 4, 8,
                  4, 8, 8, 4, 3, 7, 1, 2, 2, 1],
                 [1, 2, 2, 2, 2, 1, 7, 8, 8, 3, 7, 3, 8, 4, 8, 8, 3, 4, 5, 3, 3, 2, 3, 4, 8, 8, 3, 7, 3, 5, 8, 8, 8, 8,
                  7, 7, 12, 8, 8, 8, 5, 3, 5, 5, 5, 4, 2, 3, 7, 3, 7, 4, 3, 4, 2, 8, 8, 8, 8, 8, 9, 9, 9, 9, 8, 9, 9, 9,
                  5, 5, 3, 5, 5, 4, 3, 5, 5, 4, 8, 3, 3, 8, 8, 4, 8, 3, 5, 3, 3, 8, 8, 8, 4, 8, 3, 8, 8, 3, 8, 8, 3, 3,
                  8, 8, 8, 8, 8, 3, 8, 3, 8, 8, 3, 8, 8, 3, 8, 8, 3, 3, 8, 8, 8, 8, 8, 4, 8, 3, 8, 8, 3, 8, 8, 3, 8, 3,
                  8, 3, 3, 8, 8, 8, 4, 3, 8, 3, 8, 3, 9, 3, 9, 3, 9, 3, 3, 9, 9, 9, 4, 3, 3, 7, 6, 5, 5, 5, 5, 5, 5, 5,
                  5, 5, 5, 5, 5, 8, 5, 8, 5, 8, 5, 8, 5, 5, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8,
                  5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 5, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3, 7, 4, 3, 3, 8, 2,
                  7, 8, 2, 7, 7, 2, 5, 7, 7, 5, 5, 8, 8, 8, 7, 8, 5, 3, 4, 6, 6, 5, 4, 8, 4, 7, 4, 8, 5, 5, 5, 4, 6, 5,
                  2, 7, 10, 7, 7, 5, 5, 8, 8, 8, 3, 2, 8, 7, 8, 8, 8, 7, 7, 7, 7, 7, 5, 8, 2, 2, 8, 3, 4, 3, 4, 3, 4, 8,
                  4, 8, 7, 6, 8, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 5, 8, 8, 8, 5, 8, 5, 8, 5, 8, 5, 5, 8, 8, 8, 8, 8, 8,
                  8, 8, 8, 8, 8, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 8, 5, 12, 3, 3, 5, 6, 8, 2, 2, 3, 3, 3, 6, 5, 3, 3, 4,
                  4, 3, 6, 7, 6, 3, 3, 3, 3, 3, 8, 3, 8, 7, 2, 8, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 5, 8, 5, 8, 5,
                  8, 5, 8, 5, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 5, 8, 5, 8, 5, 8, 5, 8, 5, 8, 8, 5, 12, 3, 5,
                  1, 6, 8, 2, 3, 3, 3, 6, 5, 3, 3, 4, 4, 3, 6, 7, 6, 3, 3, 3, 3, 3, 8, 3, 8, 7, 2, 8, 5, 8, 8, 8, 8, 8,
                  8, 8, 8, 8, 8, 8, 8, 5, 8, 5, 8, 5, 8, 5, 8, 5, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 5, 8, 5,
                  8, 5, 8, 5, 8, 5, 8, 8, 5, 12, 3, 5, 1, 5, 8, 3, 8, 3, 7, 6, 5, 8, 3, 2, 7, 2, 3, 3, 3, 3, 9, 8, 8, 8,
                  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 3, 5,
                  8, 8, 8, 8, 8, 7, 5, 5, 7, 5, 4, 6, 5, 8, 3, 7, 1, 2, 2, 2, 2, 1, 1, 3, 5, 8, 8, 5, 3, 6, 5, 7, 8, 8,
                  8, 7, 7, 12, 8, 5, 3, 2, 6, 5, 3, 8, 5, 8, 5, 3, 5, 5, 3, 3, 5, 8, 3, 5, 5, 8, 5, 8, 5, 8, 5, 5, 8, 8,
                  8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 2, 3, 5],
                 [1, 2, 2, 2, 2, 1, 7, 5, 3, 5, 5, 3, 3, 4, 3, 4, 5, 5, 5, 4, 3, 3, 4, 3, 8, 4, 4, 7, 5, 5, 8, 5, 3, 3,
                  2, 3, 8, 4, 8, 3, 4, 3, 4, 3, 4, 5, 5, 3, 4, 3, 4, 4, 3, 3, 3, 3, 2, 3, 3, 2, 2, 5, 4, 5, 5, 8, 4, 4,
                  5, 3, 2, 6, 5, 3, 5, 5, 5, 3, 5, 5, 5, 3, 5, 5, 5, 3, 5, 5, 8, 5, 5, 7, 4, 4, 5, 6, 4, 5, 3, 5, 5, 4,
                  3, 7, 1, 2, 2, 2, 2, 1, 1],
                 [1, 6, 4, 3, 1, 1],
                 [5, 3, 2, 3, 2, 4, 2, 5, 3, 2, 3, 2, 4, 2, 5, 3, 2, 3, 2, 7, 2, 1, 3, 3, 6, 3, 2, 4, 3, 4, 1, 5, 1, 5,
                  1, 5, 1]]
  rodataAddrs := [611584]
  gotAddrs := [("memset", 10086368), ("memcpy", 10086360), ("sphincs_verify", 10076280)]
/-- The layout passes the structural checks of `verifyX64Elf`. -/
theorem lay_structuralOk : lay.structuralOk spec = true := by decide +kernel

/-- The host of `LinkedElfVerifyConfined .all` at `lay`. -/
instance host : Host := mkX64Host spec lay lay_structuralOk

private theorem rcAddr : roundConstsAddr = (0x95500 : BitVec 64) :=
  (congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 0 (by decide))).trans (by decide)

private theorem gotMemcpy : gotAddr "memcpy" = (0x99e7d8 : BitVec 64) :=
  (congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2 "memcpy")).trans (by decide)

private theorem gotMemset : gotAddr "memset" = (0x99e7e0 : BitVec 64) :=
  (congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2 "memset")).trans (by decide)

private theorem gotVerify : gotAddr "sphincs_verify" = (0x99c078 : BitVec 64) :=
  (congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2 "sphincs_verify")).trans (by decide)

private def rsp : UInt64 := 0x70000000
/-- A return address after the program's last directive, outside the code of every function. -/
private def ret : Int64 := Host.addrOf Host.prog.length
private def pk : UInt64 := 0x10000000
private def msg : UInt64 := 0x10001000
private def sig : UInt64 := 0x10002000
private def pkV : Vector UInt8 pkSize := Vector.replicate pkSize 0
private def msgV : Vector UInt8 msgSize := Vector.replicate msgSize 0
private def sigV : Vector UInt8 sigSize := Vector.replicate sigSize 0

/-- The entry memory: the wrapper stack (zero) below `rsp`, the return address at `rsp`, the two
tables and three GOT slots at their addresses in `lay`, and zero inputs. -/
private def d1 : DataMem := storeBytes {} (rsp.toBitVec - BitVec.ofNat 64 wrapperStackSize) (List.replicate wrapperStackSize 0)
private def d2 : DataMem := storeBytes d1 rsp.toBitVec (wordBytes (UInt64.ofBitVec ret.toBitVec))
private def d3 : DataMem := storeBytes d2 (0x95500 : BitVec 64) roundConstsBytes
private def d4 : DataMem := storeBytes d3 pk.toBitVec pkV.toList
private def d5 : DataMem := storeBytes d4 msg.toBitVec msgV.toList
private def d6 : DataMem := storeBytes d5 sig.toBitVec sigV.toList
private def d7 : DataMem := storeBytes d6 (0x99e7d8 : BitVec 64) (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt)
private def d8 : DataMem := storeBytes d7 (0x99e7e0 : BitVec 64) (Int.toBytes 8 (Labels.label "memset").toBitVec.toInt)
private def dm : DataMem := storeBytes d8 (0x99c078 : BitVec 64) (Int.toBytes 8 (Labels.label "sphincs_verify").toBitVec.toInt)

/-- Entry state of `sphincs_verify` and `sphincs_verify_bool`. -/
private def sv : MachineData := { regs := { rsp := rsp, rdi := pk, rsi := msg, rdx := sig }, dmem := dm }
/-- Entry state of `sphincs_verify_checked` with rejected arguments (every argument register zero). -/
private def si : MachineData := { regs := { rsp := rsp }, dmem := dm }
/-- Entry state of `sphincs_verify_checked` with valid arguments. -/
private def sc : MachineData :=
  { regs := { rsp := rsp, rdi := pk, rsi := 40, rdx := msg, rcx := 40, r8 := sig, r9 := 6772 }, dmem := dm }

private theorem rcLen : roundConstsBytes.length = 192 := by decide +kernel

private theorem bytes :
    HoldsAt dm rsp.toBitVec (wordBytes (UInt64.ofBitVec ret.toBitVec)) ∧
    HoldsAt dm (rsp.toBitVec - BitVec.ofNat 64 wrapperStackSize) (List.replicate wrapperStackSize 0) ∧
    HoldsAt dm (0x95500 : BitVec 64) roundConstsBytes ∧
    HoldsAt dm pk.toBitVec pkV.toList ∧ HoldsAt dm msg.toBitVec msgV.toList ∧ HoldsAt dm sig.toBitVec sigV.toList ∧
    HoldsAt dm (0x99e7d8 : BitVec 64) (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt) ∧
    HoldsAt dm (0x99e7e0 : BitVec 64) (Int.toBytes 8 (Labels.label "memset").toBitVec.toInt) ∧
    HoldsAt dm (0x99c078 : BitVec 64) (Int.toBytes 8 (Labels.label "sphincs_verify").toBitVec.toInt) := by
  have hrcLen := rcLen
  have g1 : (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt).length = 8 := Int.toBytes_length _ _
  have g2 : (Int.toBytes 8 (Labels.label "memset").toBitVec.toInt).length = 8 := Int.toBytes_length _ _
  have g3 : (Int.toBytes 8 (Labels.label "sphincs_verify").toBitVec.toInt).length = 8 := Int.toBytes_length _ _
  have hretLen : (wordBytes (UInt64.ofBitVec ret.toBitVec)).length = 8 := by simp [wordBytes]
  have hpkL : pkV.toList.length = 40 := by simp [pkV]
  have hmsgL : msgV.toList.length = 40 := by simp [msgV]
  have hsigL : sigV.toList.length = 6772 := by simp [sigV]
  have hz : (List.replicate wrapperStackSize (0 : UInt8)).length = 20048 := List.length_replicate
  have hstk : (rsp.toBitVec - BitVec.ofNat 64 wrapperStackSize).toNat = 0x70000000 - 20048 := by decide
  have hrsp : rsp.toBitVec.toNat = 0x70000000 := rfl
  have hpk : pk.toBitVec.toNat = 0x10000000 := rfl
  have hmsg : msg.toBitVec.toNat = 0x10001000 := rfl
  have hsig : sig.toBitVec.toNat = 0x10002000 := rfl
  have a1 : (0x95500 : BitVec 64).toNat = 0x95500 := rfl
  have a3 : (0x99e7d8 : BitVec 64).toNat = 0x99e7d8 := rfl
  have a4 : (0x99e7e0 : BitVec 64).toNat = 0x99e7e0 := rfl
  have a5 : (0x99c078 : BitVec 64).toNat = 0x99c078 := rfl
  -- Each fact: written by one store, kept by every later store to a disjoint range.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have b : HoldsAt d2 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d3 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d4 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d6 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d7 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d8 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d1 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d2 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d3 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d4 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d6 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d7 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d8 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d3 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d4 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d6 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d7 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d8 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d4 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d6 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d7 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d8 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d5 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d6 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d7 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d8 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d6 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d7 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d8 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d7 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d8 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d8 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · exact holdsAt_storeBytes _ _ _ (by omega)


private theorem hrspv : rsp.toBitVec = (0x70000000 : BitVec 64) := rfl

/-- Below and at `rsp`, `n + 8` bytes are data memory for every `n` up to the wrapper stack. -/
private theorem stackOk (s : MachineData) (hd : s.dmem = dm) (hr : rspOf s = rsp.toBitVec) (n : Nat)
    (hn : n ≤ wrapperStackSize) : StackOk s n := by
  obtain ⟨hretB, hlowB, -⟩ := bytes
  have hretLen : (wordBytes (UInt64.ofBitVec ret.toBitVec)).length = 8 := by simp [wordBytes]
  have hW : wrapperStackSize = 20048 := rfl
  refine ⟨by rw [hr, hrspv]; change n ≤ 0x70000000; omega, by rw [hr]; decide, fun i hi => ?_⟩
  rw [hr, hd]
  by_cases hlt : i < n
  · have hk : wrapperStackSize - n + i < (List.replicate wrapperStackSize (0 : UInt8)).length := by
      rw [List.length_replicate]; omega
    have hn' : n ≤ 20048 := hn
    have heq : rsp.toBitVec - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
        (rsp.toBitVec - BitVec.ofNat 64 wrapperStackSize) + BitVec.ofNat 64 (wrapperStackSize - n + i) := by
      rw [hrspv, hW]; bv_omega
    rw [heq, hlowB _ hk]; rfl
  · have hk : i - n < (wordBytes (UInt64.ofBitVec ret.toBitVec)).length := by rw [hretLen]; omega
    have heq : rsp.toBitVec - BitVec.ofNat 64 n + BitVec.ofNat 64 i = rsp.toBitVec + BitVec.ofNat 64 (i - n) := by
      have hn' : n ≤ 20048 := hn
      rw [hrspv]; bv_omega
    rw [heq, hretB _ hk]; rfl

/-- A range below the wrapper stack or above the return address is apart from the `n + 8` bytes
from `rsp - n`. -/
private theorem apart (s : MachineData) (hr : rspOf s = rsp.toBitVec) (a : BitVec 64) (len n : Nat)
    (hn : n ≤ wrapperStackSize)
    (hap : a.toNat + len ≤ 0x70000000 - 20048 ∨ 0x70000000 + 8 ≤ a.toNat) :
    Apart a len (rspOf s - BitVec.ofNat 64 n) (n + 8) := by
  have hW : wrapperStackSize = 20048 := rfl
  have h : (rsp.toBitVec - BitVec.ofNat 64 n).toNat = 0x70000000 - n := by
    have hn' : n ≤ 20048 := hn
    rw [hrspv]; bv_omega
  rw [hr]; unfold Apart; rw [h]; omega

private theorem gotFacts (s : MachineData) (hd : s.dmem = dm) (hr : rspOf s = rsp.toBitVec) (n : Nat)
    (hn : n ≤ wrapperStackSize) (l : Label) (hl : l = "memcpy" ∨ l = "memset" ∨ l = "sphincs_verify") :
    BytesAt s.dmem (gotAddr l) (Int.toBytes 8 (Labels.label l).toBitVec.toInt) ∧
    NoWrap (gotAddr l) 8 ∧ Apart (gotAddr l) 8 (rspOf s - BitVec.ofNat 64 n) (n + 8) ∧
    ∀ a ∈ ([] : List (BitVec 64 × Nat)), Apart (gotAddr l) 8 a.1 a.2 := by
  obtain ⟨-, -, -, -, -, -, g1, g2, g3⟩ := bytes
  rcases hl with rfl | rfl | rfl
  · exact ⟨by rw [hd, gotMemcpy]; exact g1, by rw [gotMemcpy]; unfold NoWrap; decide,
      by rw [gotMemcpy]; exact apart s hr _ 8 n hn (by decide), fun _ h => nomatch h⟩
  · exact ⟨by rw [hd, gotMemset]; exact g2, by rw [gotMemset]; unfold NoWrap; decide,
      by rw [gotMemset]; exact apart s hr _ 8 n hn (by decide), fun _ h => nomatch h⟩
  · exact ⟨by rw [hd, gotVerify]; exact g3, by rw [gotVerify]; unfold NoWrap; decide,
      by rw [gotVerify]; exact apart s hr _ 8 n hn (by decide), fun _ h => nomatch h⟩

private theorem gotCore (s : MachineData) (hd : s.dmem = dm) (hr : rspOf s = rsp.toBitVec) :
    GotAt s sphincsStackSize [] ["memcpy", "memset"] := by
  refine ⟨fun l hl => gotFacts s hd hr _ (by decide) l (by simp at hl; tauto), ?_⟩
  refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
  intro l' hl'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
  subst hl'
  rw [gotMemcpy, gotMemset]; unfold Apart; decide

private theorem gotWrapper (s : MachineData) (hd : s.dmem = dm) (hr : rspOf s = rsp.toBitVec) :
    GotAt s wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"] := by
  refine ⟨fun l hl => gotFacts s hd hr _ (by decide) l (by simp at hl; tauto), ?_⟩
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
  · intro l' hl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · rw [gotVerify, gotMemcpy]; unfold Apart; decide
    · rw [gotVerify, gotMemset]; unfold Apart; decide
  · intro l' hl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    subst hl'
    rw [gotMemcpy, gotMemset]; unfold Apart; decide


-- Unfolding the eleven functions' programs to their last directive needs the deeper recursion.
set_option maxRecDepth 100000 in
/-- The return address `ret` is outside the nine core functions and both wrappers, each of which
ends in an instruction. -/
private theorem retOutside :
    ¬ Inside (Wrapper.Bool.code :: Wrapper.Checked.code :: verifyCodes) ret := by
  refine not_inside_end ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **The hypotheses of the x86-64 theorems hold together on a host from a linked ELF.** On `host`,
built by `mkX64Host` from the layout of a linked `liblean_pq_native.so`, the nine core functions and
both wrappers are placed, and concrete entry states meet every hypothesis of `VerifyCorrect`, of
`WrapperBoolCorrect`, of `WrapperCheckedValidCorrect` (on valid arguments) and of
`WrapperCheckedInvalid` (on rejected arguments), with a return address outside the functions the
call runs, which the statements of calls that return take as a premise. -/
theorem hypotheses_hold_together :
    ∃ (kV kMc kMs kK kU kF kH kW kT kB kC : Nat),
      Placed Sphincs.SphincsVerify.code kV ∧ Placed Common.Memcpy.code kMc ∧
      Placed Common.Memset.code kMs ∧ Placed Common.KeccakF.code kK ∧
      Placed Common.Update.code kU ∧ Placed Common.Finalize.code kF ∧
      Placed Common.Hash.code kH ∧ Placed Sphincs.WotsLeaf.code kW ∧ Placed Sphincs.TreeFold.code kT ∧
      Placed Wrapper.Bool.code kB ∧ Placed Wrapper.Checked.code kC ∧
      (∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
          (sigBytes : Vector UInt8 sigSize) (s : MachineData) (r : Int64),
        ¬ Inside verifyCodes r ∧ StackOk s sphincsStackSize ∧
        BytesAt s.dmem (rspOf s) (wordBytes (UInt64.ofBitVec r.toBitVec)) ∧
        ReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s (sphincsStackSize + retAddrSize) ∧
        ReadOnlyBuf s.dmem (reg s .rdi) pkBytes.toList s (sphincsStackSize + retAddrSize) ∧
        ReadOnlyBuf s.dmem (reg s .rsi) msgBytes.toList s (sphincsStackSize + retAddrSize) ∧
        ReadOnlyBuf s.dmem (reg s .rdx) sigBytes.toList s (sphincsStackSize + retAddrSize) ∧
        GotAt s sphincsStackSize [] ["memcpy", "memset"]) ∧
      (∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
          (sigBytes : Vector UInt8 sigSize) (s : MachineData) (r : Int64),
        ¬ Inside (Wrapper.Bool.code :: verifyCodes) r ∧ StackOk s wrapperStackSize ∧
        BytesAt s.dmem (rspOf s) (wordBytes (UInt64.ofBitVec r.toBitVec)) ∧
        WrapperReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s ∧
        WrapperReadOnlyBuf s.dmem (reg s .rdi) pkBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem (reg s .rsi) msgBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem (reg s .rdx) sigBytes.toList s ∧
        GotAt s wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"]) ∧
      (∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
          (sigBytes : Vector UInt8 sigSize) (s : MachineData) (r : Int64),
        ¬ Inside (Wrapper.Checked.code :: verifyCodes) r ∧
        Native.SphincsVerifier.checkedErrorCode (reg s .rdi) (reg s .rsi)
          (reg s .rdx) (reg s .rcx) (reg s .r8) (reg s .r9) = none ∧
        StackOk s wrapperStackSize ∧
        BytesAt s.dmem (rspOf s) (wordBytes (UInt64.ofBitVec r.toBitVec)) ∧
        WrapperReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s ∧
        WrapperReadOnlyBuf s.dmem (reg s .rdi) pkBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem (reg s .rdx) msgBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem (reg s .r8) sigBytes.toList s ∧
        GotAt s wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"]) ∧
      (∃ (s : MachineData) (r : Int64) (errCode : Nat),
        ¬ Inside [Wrapper.Checked.code] r ∧ (rspOf s).toNat + 8 ≤ 2 ^ 64 ∧
        BytesAt s.dmem (rspOf s) (wordBytes (UInt64.ofBitVec r.toBitVec)) ∧
        Native.SphincsVerifier.checkedErrorCode (reg s .rdi) (reg s .rsi)
          (reg s .rdx) (reg s .rcx) (reg s .r8) (reg s .r9) = some errCode) := by
  obtain ⟨_, hV⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 0 (by decide)
  obtain ⟨_, hMc⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 1 (by decide)
  obtain ⟨_, hMs⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 2 (by decide)
  obtain ⟨_, hK⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 3 (by decide)
  obtain ⟨_, hU⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)
  obtain ⟨_, hF⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 5 (by decide)
  obtain ⟨_, hH⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 6 (by decide)
  obtain ⟨_, hWl⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 7 (by decide)
  obtain ⟨_, hT⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 8 (by decide)
  obtain ⟨_, hB⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 9 (by decide)
  obtain ⟨_, hC⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 10 (by decide)
  obtain ⟨hretB, -, hrc, hpkB, hmsgB, hsigB, -⟩ := bytes
  have hpkL : pkV.toList.length = 40 := by simp [pkV]
  have hmsgL : msgV.toList.length = 40 := by simp [msgV]
  have hsigL : sigV.toList.length = 6772 := by simp [sigV]
  have hW : wrapperStackSize = 20048 := rfl
  -- One read-only buffer of the entry memory, for the stack of `sphincs_verify` or of a wrapper.
  have ro : ∀ (s : MachineData), s.dmem = dm → rspOf s = rsp.toBitVec → ∀ (n : Nat), n ≤ wrapperStackSize →
      ∀ (a : BitVec 64) (bs : List UInt8), HoldsAt dm a bs → a.toNat + bs.length ≤ 2 ^ 64 →
      (a.toNat + bs.length ≤ 0x70000000 - 20048 ∨ 0x70000000 + 8 ≤ a.toNat) →
      BytesAt s.dmem a bs ∧ NoWrap a bs.length ∧ Apart a bs.length (rspOf s - BitVec.ofNat 64 n) (n + 8) :=
    fun s hd hr n hn a bs hb hno hap => ⟨by rw [hd]; exact hb, hno, apart s hr a bs.length n hn hap⟩
  have hrc' := fun s hd hr n hn => rcAddr ▸ ro s hd hr n hn _ _ hrc (by rw [rcLen]; decide) (by rw [rcLen]; decide)
  have hpk' := fun s hd hr n hn => ro s hd hr n hn _ _ hpkB (by rw [hpkL]; decide) (by rw [hpkL]; decide)
  have hmsg' := fun s hd hr n hn => ro s hd hr n hn _ _ hmsgB (by rw [hmsgL]; decide) (by rw [hmsgL]; decide)
  have hsig' := fun s hd hr n hn => ro s hd hr n hn _ _ hsigB (by rw [hsigL]; decide) (by rw [hsigL]; decide)
  -- The functions of each premise are among the eleven that `retOutside` covers.
  have hout : ∀ Fs : List (List Directive),
      (∀ F ∈ Fs, F ∈ Wrapper.Bool.code :: Wrapper.Checked.code :: verifyCodes) → ¬ Inside Fs ret :=
    fun _ hsub hin => retOutside (hin.mono hsub)
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, hV, hMc, hMs, hK, hU, hF, hH, hWl, hT, hB, hC, ?_, ?_, ?_, ?_⟩
  · exact ⟨pkV, msgV, sigV, sv, ret, hout _ (by simp), stackOk sv rfl rfl _ (by decide), hretB,
      hrc' sv rfl rfl _ (by decide),
      hpk' sv rfl rfl _ (by decide), hmsg' sv rfl rfl _ (by decide), hsig' sv rfl rfl _ (by decide),
      gotCore sv rfl rfl⟩
  · exact ⟨pkV, msgV, sigV, sv, ret, hout _ (by simp), stackOk sv rfl rfl _ le_rfl, hretB,
      hrc' sv rfl rfl _ le_rfl,
      hpk' sv rfl rfl _ le_rfl, hmsg' sv rfl rfl _ le_rfl, hsig' sv rfl rfl _ le_rfl,
      gotWrapper sv rfl rfl⟩
  · exact ⟨pkV, msgV, sigV, sc, ret, hout _ (by simp), by decide, stackOk sc rfl rfl _ le_rfl, hretB,
      hrc' sc rfl rfl _ le_rfl,
      hpk' sc rfl rfl _ le_rfl, hmsg' sc rfl rfl _ le_rfl, hsig' sc rfl rfl _ le_rfl,
      gotWrapper sc rfl rfl⟩
  · exact ⟨si, ret, 3, hout _ (by simp), by decide, hretB, by decide⟩

/-- **The theorems of `SphincsAsm.X64.theorems_hold` apply on the witness.** Every field of the end
statement is applied to the entry states of `hypotheses_hold_together`, so each hypothesis list
is the one the theorems take, and each conclusion holds there. -/
theorem theorems_apply : True := by
  obtain ⟨kV, kMc, kMs, kK, kU, kF, kH, kW, kT, kB, kC, hV, hMc, hMs, hK, hU, hF, hH, hW, hT, hB, hC,
    ⟨pk1, msg1, sig1, s1, r1, a0, a1, a2, a3, a4, a5, a6, a7⟩,
    ⟨pk2, msg2, sig2, s2, r2, b0, b1, b2, b3, b4, b5, b6, b7⟩,
    ⟨pk3, msg3, sig3, s3, r3, cr, c0, c1, c2, c3, c4, c5, c6, c7⟩,
    ⟨s4, r4, e, d0, d1, d2, d3⟩⟩ := hypotheses_hold_together
  have t := SphincsAsm.X64.theorems_hold
  have h1 : Eventually (step1 Host.exe) _ _ :=
    t.verifyCorrect hV hMc hMs hK hU hF hH hW hT pk1 msg1 sig1 s1 r1 a1 a2 a3 a4 a5 a6 a7
  have ⟨_, h2⟩ := t.verifyConfined hV hMc hMs hK hU hF hH hW hT pk1 msg1 sig1 s1 r1 a1 a2 a3 a4 a5 a6 a7
  have h3 : Eventually (step1 Host.exe) _ _ :=
    t.wrapperBoolCorrect hB hV hMc hMs hK hU hF hH hW hT pk2 msg2 sig2 s2 r2 b1 b2 b3 b4 b5 b6 b7
  have ⟨_, h4⟩ := t.wrapperBoolConfined hB hV hMc hMs hK hU hF hH hW hT pk2 msg2 sig2 s2 r2 b1 b2 b3 b4 b5 b6 b7
  have h5 : Eventually (step1 Host.exe) _ _ :=
    t.wrapperCheckedValidCorrect hC hV hMc hMs hK hU hF hH hW hT pk3 msg3 sig3 s3 r3 c0 c1 c2 c3 c4 c5 c6 c7
  have ⟨_, h6⟩ := t.wrapperCheckedValidConfined hC hV hMc hMs hK hU hF hH hW hT pk3 msg3 sig3 s3 r3 c0 c1 c2 c3 c4 c5 c6 c7
  have ⟨_, h7⟩ := t.wrapperCheckedInvalid hC s4 r4 e d1 d2 d3
  have h8 : Eventually (step1 Host.exe) _ _ := t.wrapperCheckedInvalidCorrect hC s4 r4 e d1 d2 d3
  -- The statements of calls that return, on the same entry states.
  have g1 : RunsUntilExit _ _ _ :=
    t.verifyCorrectReturns hV hMc hMs hK hU hF hH hW hT pk1 msg1 sig1 s1 r1 a1 a2 a3 a4 a5 a6 a7 a0
  have g2 := (t.verifyConfinedReturns hV hMc hMs hK hU hF hH hW hT pk1 msg1 sig1 s1 r1 a1 a2 a3 a4 a5 a6 a7).2 a0
  have g3 : RunsUntilExit _ _ _ :=
    t.wrapperBoolCorrectReturns hB hV hMc hMs hK hU hF hH hW hT pk2 msg2 sig2 s2 r2 b1 b2 b3 b4 b5 b6 b7 b0
  have g4 := (t.wrapperBoolConfinedReturns hB hV hMc hMs hK hU hF hH hW hT pk2 msg2 sig2 s2 r2 b1 b2 b3 b4 b5 b6 b7).2 b0
  have g5 : RunsUntilExit _ _ _ :=
    t.wrapperCheckedValidCorrectReturns hC hV hMc hMs hK hU hF hH hW hT pk3 msg3 sig3 s3 r3 c0 c1 c2 c3 c4 c5 c6 c7 cr
  have g6 := (t.wrapperCheckedValidConfinedReturns hC hV hMc hMs hK hU hF hH hW hT pk3 msg3 sig3 s3 r3 c0 c1 c2 c3 c4 c5 c6 c7).2 cr
  have g7 := (t.wrapperCheckedInvalidReturns hC s4 r4 e d1 d2 d3).2 d0
  have g8 : RunsUntilExit _ _ _ := t.wrapperCheckedInvalidCorrectReturns hC s4 r4 e d1 d2 d3 d0
  trivial

end SphincsAsm.Witness.X64

end

/-- info: 'SphincsAsm.Witness.X64.hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.X64.hypotheses_hold_together

/-- info: 'SphincsAsm.Witness.X64.theorems_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.X64.theorems_apply
