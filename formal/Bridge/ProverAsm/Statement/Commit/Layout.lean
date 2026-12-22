module

public import Spec.Prover.Ntt
public import Spec.Prover.Run
public import Bridge.Elf.X64.Basic
public import Bridge.Elf.X64.Spec.Mem

/-!
# The commitment's values in memory

The byte layouts, at the pinned compiler's offsets (`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`,
the field accesses of `AdditiveNttF64::twiddle`, `MerkleBuilder::{new, finish}`, `AdditiveNttF64::{transform,
run_layers}`), of the values that `pcs::ntt` and `pcs::merkle` hand over, in the specification's terms:

- `VecAt`: a `Vec<T>`, its capacity at `0`, its buffer at `8`, its length at `16`.
- `NttAt d p dim ev tb`: the `AdditiveNttF64` of `standard(dim)` at `p`, 48 bytes: `evals`, a `Vec<F64>`, at
  `0` with its buffer at `ev`; `tables`, a `Vec<[[F64; 256]; 3]>`, at `24` with its buffer at `tb`. Row `i` of
  the evaluations holds `Ŵ_i(e_(i+k))` for `k < dim - i` (`hatAt`, `Spec/Prover/Ntt.lean`), the rows end to
  end; table `t` of row `i` holds at `x` the subset sum of the row's entries `1 + 8t ..` over `x`'s bits,
  which is `Ŵ_i` at `x`'s bits (those the row has) shifted to `e_(i+1+8t)`.
- `CutTreeAt d p height cut word`: the `CutTree` of `2^height` leaves at `p`, 40 bytes: its nodes, a
  `Vec<[u8; 32]>`, at `0`, the levels from `cut` up end to end in the flat layout of the full tree, each node
  `buildTreeM`'s (`Spec/Prover/Run.lean`) on the committed word; `cut` at `24`; the leaf count at `32`.
- `WindowAt`: a `pcs::ntt::window::Window`, 40 bytes: its words, a slice, at `0` (address) and `8` (length),
  `num_ntts` at `16`, `first_row` at `24`, `stream` at `32`.

Words are little-endian. The predicates name the buffers' addresses, which the contracts' footprints use.
-/

namespace ProverAsm.Statement.Commit

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover LeanVM.Protocol.Compile

@[expose] public section

/-! ## Words and vectors -/

/-- The address `k` bytes after `a`. -/
abbrev off (a : BitVec 64) (k : Nat) : BitVec 64 := a + BitVec.ofNat 64 k

/-- A `usize` at `a`: the 8 bytes hold `n < 2^64`. -/
def UsizeAt (d : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  n < 2 ^ 64 ∧ BytesAt d a (wordBytes n.toUInt64)

/-- The `F64` words `xs` from `a`, not wrapping around. -/
def KsAt (d : DataMem) (a : BitVec 64) (xs : List K) : Prop :=
  NoWrap a (8 * xs.length) ∧ BytesAt d a (xs.flatMap K.toBytes)

/-- The digests `hs` from `a`, 32 bytes each, not wrapping around. -/
def DigestsAt (d : DataMem) (a : BitVec 64) (hs : List Digest256) : Prop :=
  NoWrap a (32 * hs.length) ∧ BytesAt d a (hs.flatMap digestBytes)

/-- A `Vec<T>` at `a` of `len` elements in the buffer at `ptr`: the capacity at `0` (at least the length,
below `2^63`), the buffer's address at `8`, nonzero and 8-byte aligned, the length at `16`. -/
def VecAt (d : DataMem) (a ptr : BitVec 64) (len : Nat) : Prop :=
  ∃ cap, UsizeAt d a cap ∧ UsizeAt d (off a 8) ptr.toNat ∧ UsizeAt d (off a 16) len ∧ len ≤ cap ∧
    cap < 2 ^ 63 ∧ ptr ≠ 0 ∧ ptr.toNat % 8 = 0

/-- A `Vec<F64>` at `a` holding `xs` in the buffer at `ptr`. -/
def VecKAt (d : DataMem) (a ptr : BitVec 64) (xs : List K) : Prop :=
  VecAt d a ptr xs.length ∧ KsAt d ptr xs

/-! ## The NTT's table -/

/-- Row `i` of the evaluations of `standard(dim)`: `Ŵ_i(e_(i+k))` for `k < dim - i`. -/
def evalRow (dim i : Nat) : List K := (List.range (dim - i)).map fun k ↦ hatAt i (2 ^ (i + k))

/-- The evaluations of `standard(dim)`, the rows end to end. -/
def nttEvals (dim : Nat) : List K := (List.range dim).flatMap (evalRow dim)

/-- The three byte tables of row `i`, 768 words: table `t` at `x < 256` is `Ŵ_i` at the bits of `x` that
the row has past its first entry, the row's entries `1 + 8t ..` being `Ŵ_i(e_(i+1+8t)) ..`. -/
def nttTable (dim i : Nat) : List K :=
  (List.range 3).flatMap fun t ↦ (List.range 256).map fun x ↦
    hatAt i (x % 2 ^ (min 8 (dim - i - 1 - 8 * t)) * 2 ^ (i + 1 + 8 * t))

/-- The byte tables of `standard(dim)`, row by row. -/
def nttTables (dim : Nat) : List K := (List.range dim).flatMap (nttTable dim)

/-- Bytes of one row's tables, `[[F64; 256]; 3]`. -/
abbrev tableBytes : Nat := 6144

/-- Bytes of an `AdditiveNttF64`. -/
abbrev nttBytes : Nat := 48

/-- **The `AdditiveNttF64` of `standard(dim)` at `p`**, its evaluations in the buffer at `ev` and its tables
in the buffer at `tb`. -/
def NttAt (d : DataMem) (p ev tb : BitVec 64) (dim : Nat) : Prop :=
  VecKAt d p ev (nttEvals dim) ∧ VecAt d (off p 24) tb dim ∧ KsAt d tb (nttTables dim)

/-! ## The Merkle tree -/

/-- Node `i` of level `j` of the tree of the `2^height` rows of `word`: `buildTreeM`'s over Keccak-f[1600]. -/
def treeNode (height : Nat) (word : Word) (j i : Nat) : Digest256 :=
  ((Id.run (buildTreeM (m := Id) keccakF1600 height word)).levels.getD j #[]).getD i default

/-- The root of the tree of the `2^height` rows of `word`. -/
def treeRoot (height : Nat) (word : Word) : Digest256 :=
  (Id.run (buildTreeM (m := Id) keccakF1600 height word)).root

/-- The nodes a tree cut at `cut` keeps: levels `cut` to `height`, each level's nodes in order. -/
def cutNodes (height cut : Nat) (word : Word) : List Digest256 :=
  (List.range (height + 1 - cut)).flatMap fun l ↦
    (List.range (2 ^ (height - (cut + l)))).map fun i ↦ treeNode height word (cut + l) i

/-- Bytes of a `CutTree`. -/
abbrev cutTreeBytes : Nat := 40

/-- **The `CutTree` of the `2^height` rows of `word`, cut at `cut`, at `p`**, its nodes in the buffer at
`np`. -/
def CutTreeAt (d : DataMem) (p np : BitVec 64) (height cut : Nat) (word : Word) : Prop :=
  VecAt d p np (cutNodes height cut word).length ∧ DigestsAt d np (cutNodes height cut word) ∧
    UsizeAt d (off p 24) cut ∧ UsizeAt d (off p 32) (2 ^ height)

/-- The cut of a tree of `2^height` leaves: `CUT = 4` levels from `CUT_FROM = 2^12` leaves. -/
def cutOf (height : Nat) : Nat := if 12 ≤ height then 4 else 0

/-! ## The thread's scratch -/

/-- Bytes of a thread's `SCRATCH`, the thread-local `RefCell<Vec<Line>>` of `ntt::scratch::with_scratch`. -/
abbrev scratchCellBytes : Nat := 40

/-- Bytes of a `Line`, eight words, 64-byte aligned. -/
abbrev lineBytes : Nat := 64

/-- **The thread's scratch at `cell`, its lines' buffer `line`** (an address and a capacity in lines): the 40
bytes of `SCRATCH` (`.tdata`, the pinned assembly's `…with_scratch7SCRATCH…VAL`, 40 bytes, read at `@DTPOFF` and
`@DTPOFF+8`, its state byte at `@DTPOFF+32`) hold the `RefCell`'s borrow flag `0` (not borrowed: no pass holds
it between calls), its `Vec<Line>`'s capacity at `8`, buffer at `16` and length at `24`, at most the capacity,
and the thread-local's state byte at `32`, `0` (alive) or `1` (initial, as `.tdata` holds it: `with_scratch`
then registers the thread's destructor, `std::sys::thread_local::destructors::linux_like::register`, which
calls `__cxa_thread_atexit_impl`, and sets it to `0`; assembly lines 247883 to 247886 and 249572 to 249580;
the destroyed state `2` panics). The buffer is 64-byte aligned and does not wrap around; with capacity `0` it is
the dangling `0x40` and holds nothing. -/
def ScratchAt (d : DataMem) (cell : BitVec 64) (line : BitVec 64 × Nat) : Prop :=
  UsizeAt d cell 0 ∧ UsizeAt d (off cell 8) line.2 ∧ UsizeAt d (off cell 16) line.1.toNat ∧
    (∃ len, UsizeAt d (off cell 24) len ∧ len ≤ line.2) ∧
    (∃ s : UInt8, BytesAt d (off cell 32) [s] ∧ (s = 0 ∨ s = 1)) ∧
    line.1.toNat % lineBytes = 0 ∧ NoWrap line.1 (lineBytes * line.2) ∧ Mapped d line.1 (lineBytes * line.2)

/-- The bytes the scratch at `cell` with the lines `line` occupies: the cell and the lines' buffer. -/
def scratchRegions (cell : BitVec 64) (line : BitVec 64 × Nat) : List (BitVec 64 × Nat) :=
  [(cell, scratchCellBytes), (line.1, lineBytes * line.2)]

/-! ## The NTT's buffer -/

/-- Bytes of a `Window`. -/
abbrev windowBytes : Nat := 40

/-- **A `Window` at `p`** over the `len` words at `w`, rows of `numNtts` words from row `firstRow` of the
domain on. -/
def WindowAt (d : DataMem) (p w : BitVec 64) (len numNtts firstRow : Nat) : Prop :=
  UsizeAt d p w.toNat ∧ UsizeAt d (off p 8) len ∧ UsizeAt d (off p 16) numNtts ∧
    UsizeAt d (off p 24) firstRow ∧ Mapped d (off p 32) 1 ∧ NoWrap w (8 * len) ∧ w.toNat % 8 = 0 ∧
    Mapped d w (8 * len)

end

end ProverAsm.Statement.Commit
