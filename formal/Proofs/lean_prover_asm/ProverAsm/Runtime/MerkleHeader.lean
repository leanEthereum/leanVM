module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# The Merkle builder's header in memory

The words of `MerkleBuilder`'s header that its claims read (`Runtime/MerkleSite.lean` lays out the rest): the
leaf hasher's row bytes, the claim flags' pointer, count and `Once` state, `Progress::num_leaves` and the cut.
From them, a block done (`MerkleDone`, its flag set) and a block that fits (`MerkleFits`, `absorb`'s checks
before its claim): the sink job's `Done` and `Fits`, and the part of `absorb`'s contract (`AbsorbPre`) that
makes its panics unreachable.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The offsets in `MerkleBuilder` of the leaf hasher's row bytes, the claim flags' pointer and
count, their `Once` state, `Progress::num_leaves` and the cut as a word; the builder's size. -/
def mbRowBytes : Nat := 8
def mbFlagsPtr : Nat := 288
def mbFlagsLen : Nat := 296
def mbOnce : Nat := 304
def mbProgLeaves : Nat := 312
def mbProgCut : Nat := 320
def mbBytes : Nat := 328

/-- The claim flags' address and count. -/
def flagsPtr (p : BitVec 64) (d : DataMem) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf d (p + BitVec.ofNat 64 mbFlagsPtr) 8)

def flagsLen (p : BitVec 64) (d : DataMem) : Nat := wordOf d (p + BitVec.ofNat 64 mbFlagsLen) 8

/-- The flags' `Once` is complete: the flags are allocated. -/
def OnceDone (p : BitVec 64) (d : DataMem) : Prop := wordOf d (p + BitVec.ofNat 64 mbOnce) 4 = 0

/-- `Progress::num_leaves`, the cut and the rows' bytes, as the builder holds them. -/
def mbLeaves (p : BitVec 64) (d : DataMem) : Nat := wordOf d (p + BitVec.ofNat 64 mbProgLeaves) 8
def mbCutW (p : BitVec 64) (d : DataMem) : Nat := wordOf d (p + BitVec.ofNat 64 mbProgCut) 8
def mbRows (p : BitVec 64) (d : DataMem) : Nat := wordOf d (p + BitVec.ofNat 64 mbRowBytes) 8

/-- The flag of the block from leaf `f`: `f / n`, `n` the blocks' size. -/
def flagIndex (p : BitVec 64) (d : DataMem) (f : Nat) : Nat := f / (mbLeaves p d / flagsLen p d)

/-- **Block `f` is done**: the flags are allocated and its flag is set. -/
def MerkleDone (p : BitVec 64) (d : DataMem) (f : Nat) : Prop :=
  OnceDone p d ∧ flagIndex p d f < flagsLen p d ∧
    (d.get? (flagsPtr p d + BitVec.ofNat 64 (flagIndex p d f))).getD 0 ≠ 0

/-- **A block of `2^k` rows from `f`, `words` words, fits**: the checks `absorb` makes before it
claims the block (`absorb_bytes`, `Progress::claim`): whole rows, aligned, inside the tree, of the
blocks' size once the flags are allocated, whole leaf groups of a cut tree. -/
def MerkleFits (p : BitVec 64) (k f words : Nat) (d : DataMem) : Prop :=
  8 * words = 2 ^ k * mbRows p d ∧ 2 ^ k ∣ f ∧ f + 2 ^ k ≤ mbLeaves p d ∧
    (OnceDone p d → flagsLen p d = mbLeaves p d / 2 ^ k) ∧ (mbCutW p d ≠ 0 → mbCutW p d ≤ k)

end

end ProverAsm.Runtime
