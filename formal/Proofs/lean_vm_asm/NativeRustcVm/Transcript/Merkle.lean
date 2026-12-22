module

public import NativeRustcVm.Transcript.Rep

/-!
# An opening's working words and its rows in memory

`TState::query_openings` (`Bridge/rustc_vm/vm/src/transcript.rs`) works in a `MerkleW` (`#[repr(C)]`,
19888 bytes, `MerkleAt`): the distinct positions, ascending, `ins_d` keeps in its first
`QUERY_CAP` words (`PositionsAt`), then two arrays of `QUERY_CAP` nodes, a level's and the next
level's alternately (`merkleNodesOff`). A `Node` (40 bytes, `NodeAt`) is its position then its
digest's four words; a level's nodes lie end to end (`NodesAt`).

It returns the rows it read, `Rows` (`#[repr(C)]`, 48 bytes, `RowsAt`): the rows' bytes as a slice
of the proof area, read in place; the distinct positions as a slice of the `MerkleW`'s; the words
of a row and the zero words before them in its leaf; the bytes are a row per position
(`bytes_len`). `Option<Rows>` is `0` in its first word for
`None` (`OptRowsAt`), the bytes' address never being `0`. `Rows::leaf` writes a leaf's
`zeros + row ≤ MAX_LEAF_WORDS` words into a buffer of `MAX_LEAF_WORDS` (`RowsW.leafAt`).
-/

namespace NativeRustcVm.Transcript

open NativeVm NativeVm.Model

@[expose] public section

/-- `QUERY_CAP`: the most distinct positions an opening reads. -/
def queryCap : Nat := 226

/-- `MAX_LEAF_WORDS`: the most words of a leaf. -/
def maxLeafWords : Nat := 64

/-! ## Nodes -/

/-- The `Option<Digest>` at `a` (40 bytes, `back_digest`'s result): tag word `0`, or tag word `1`
and the digest's four words. -/
def OptDigestAt (d : Mem 64) (a : BitVec 64) : Option LeanVM.Protocol.Digest256 → Prop
  | none => WordAt d a 0
  | some g => WordAt d a 1 ∧ WordsAt d (off a 8) g.toList

/-- A `Node`'s bytes. -/
def nodeBytes : Nat := 40

/-- Node `n` at `b` (`Node`, 40 bytes): its position, then its digest's four words. -/
def NodeAt (d : Mem 64) (b : BitVec 64) (n : NodeW) : Prop :=
  WordAt d b n.key ∧ WordsAt d (off b 8) n.digest.toList

/-- The nodes `ns` end to end from `b`. -/
def NodesAt (d : Mem 64) (b : BitVec 64) (ns : List NodeW) : Prop :=
  ∀ i (h : i < ns.length), NodeAt d (off b (nodeBytes * i)) ns[i]

/-! ## The `MerkleW` -/

/-- A `MerkleW`'s bytes: the positions, then two arrays of `QUERY_CAP` nodes. -/
def merkleBytes : Nat := 8 * queryCap + 2 * nodeBytes * queryCap

/-- The offset of the `MerkleW`'s node array `k` (`nodes[k]`, `k < 2`). -/
def merkleNodesOff (k : Nat) : Nat := 8 * queryCap + nodeBytes * queryCap * k

/-- The positions `ps`, at most `QUERY_CAP`, at the start of the `MerkleW` at `m`. -/
def PositionsAt (d : Mem 64) (m : BitVec 64) (ps : List UInt64) : Prop :=
  ps.length ≤ queryCap ∧ WordsAt d m ps

/-- **The `MerkleW` at `m`** holds the distinct positions `ps` and, in its node array `k`, the
nodes `ns` of a level. -/
def MerkleAt (d : Mem 64) (m : BitVec 64) (ps : List UInt64) (k : Nat) (ns : List NodeW) : Prop :=
  PositionsAt d m ps ∧ k < 2 ∧ ns.length ≤ queryCap ∧ NodesAt d (off m (merkleNodesOff k)) ns

/-! ## The rows -/

/-- A `Rows`'s bytes. -/
def rowsBytes : Nat := 48

/-- **The `Rows` at `r` represent `rows`**: the rows' bytes, a slice of the proof area `a`, a row of
`8 · row` bytes per position; the distinct positions, a slice at `m` (the `MerkleW`'s positions);
the words of a row and the zeros before them, a leaf's `zeros + row` at most `MAX_LEAF_WORDS`. -/
structure RowsAt (d : Mem 64) (r : BitVec 64) (a : Region) (m : BitVec 64) (rows : RowsW) :
    Prop where
  bytes : SliceAt d r a rows.bytes
  positions_ptr : WordAt d (off r 16) (UInt64.ofBitVec m)
  positions_len : WordAt d (off r 24) rows.positions.size.toUInt64
  positions : PositionsAt d m rows.positions.toList
  row : WordAt d (off r 32) rows.row.toUInt64
  zeros : WordAt d (off r 40) rows.zeros.toUInt64
  width_le : rows.zeros + rows.row ≤ maxLeafWords
  bytes_len : rows.bytes.length = 8 * rows.row * rows.positions.size

/-- `Option<Rows>` at `r`: `0` in the first word, or the rows. -/
def OptRowsAt (d : Mem 64) (r : BitVec 64) (a : Region) (m : BitVec 64) : Option RowsW → Prop
  | none => WordAt d r 0
  | some rows => RowsAt d r a m rows

end

end NativeRustcVm.Transcript
