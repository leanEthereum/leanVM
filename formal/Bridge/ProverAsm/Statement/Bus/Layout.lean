module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# The bus's values in memory

The byte layouts, at the pinned compiler's offsets (`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`,
the field accesses of `gkr::prove_products_with` and `table_sumcheck::prove`), of the values that the batched GKR
and the table sumcheck take and return:

- `EsAt`, `VecEAt`: `F192` scalars, 24 bytes each, its three limbs (`E.toBytes`); a `Vec<F192>`.
- `LeavesAt`: a `gkr::Leaves`, 96 bytes: `values` at `0`, `fours` at `24`, `sixteens` at `48` (each a
  `Vec<F192>`), `ones` at `72` (a `Vec<Range<usize>>`, 16 bytes a run, its start then its end).
- `ProductsAt`: a `gkr::Products`, 96 bytes: `point` (a `Vec<F192>`) at `0`, `values` (`[F192; 3]`) at `24`.
- `TableInputAt`: a `table_sumcheck::TableInput`, 96 bytes: `form` (a `leaf::BusForm`, 72 bytes: `coeffs` a
  `Vec<F192>` at `0`, `prods` a `Vec<(usize, usize, F192)>` at `24`, 40 bytes a product, `constant` at `48`) at
  `0`; `cols` (a `&[&[F64]]`, its address and length) at `72`; `tau` at `88`.
- `ClaimsAt`: a `table_sumcheck::Claims`, 48 bytes: `chi` at `0`, `evals` at `24`, each a `Vec<F192>`.
- `RodataAt`: the read-only constants a function loads (`.rodata.cst*`), each at its label, aligned as the
  aligned loads (`vmovdqa`, which faults on a misaligned address) need.

The `ProverState` is the transcript's (`TranscriptTier.ProverStateAt`), whose contracts the entry points call
(`add_scalar`, `FiatShamirState::duplex`).

Words are little-endian. The predicates name the buffers' addresses, which the contracts' footprints use.

**At the H2 rebase.** `EsAt`, `VecEAt`, `RangesAt`, `ProdsAt` and `ColsAt` duplicate lane B's
`Statement/Layout.lean` (`VecAt R size align elem` and its element predicates): switch to lane B's then, as
`Commit/Layout.lean` does.
-/

namespace ProverAsm.Statement.Bus

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Scalars and vectors -/

/-- The scalars `xs` from `a`, 24 bytes each, not wrapping around. -/
def EsAt (d : DataMem) (a : BitVec 64) (xs : List E) : Prop :=
  NoWrap a (24 * xs.length) ∧ BytesAt d a (xs.flatMap E.toBytes)

/-- A `Vec<F192>` at `a` holding `xs` in the buffer at `ptr`. -/
def VecEAt (d : DataMem) (a ptr : BitVec 64) (xs : List E) : Prop :=
  VecAt d a ptr xs.length ∧ EsAt d ptr xs

/-- The runs `rs` (`Range<usize>`s) from `a`, 16 bytes each, its start then its end. -/
def RangesAt (d : DataMem) (a : BitVec 64) (rs : List (Nat × Nat)) : Prop :=
  NoWrap a (16 * rs.length) ∧
    ∀ i (h : i < rs.length), UsizeAt d (off a (16 * i)) rs[i].1 ∧ UsizeAt d (off a (16 * i + 8)) rs[i].2

/-! ## The GKR's leaves and result -/

/-- A tree's leaves as `gkr::Leaves` holds them: the leaves stored (a prefix of the leaf level), the products of
four and of sixteen of them (prefixes of the levels two and four above), the runs of identity leaves. -/
structure LeafVecs where
  values : List E
  fours : List E
  sixteens : List E
  ones : List (Nat × Nat)

/-- The heap blocks of a `Leaves`: each buffer's address and capacity, in the order of the fields. -/
structure LeavesBufs where
  values : BitVec 64 × Nat
  fours : BitVec 64 × Nat
  sixteens : BitVec 64 × Nat
  ones : BitVec 64 × Nat

/-- The heap blocks (address, bytes) a `Leaves` owns, those of nonzero capacity. -/
def LeavesBufs.blocks (b : LeavesBufs) : List (BitVec 64 × Nat) :=
  [(b.values.1, 24 * b.values.2), (b.fours.1, 24 * b.fours.2), (b.sixteens.1, 24 * b.sixteens.2),
    (b.ones.1, 16 * b.ones.2)].filter fun r ↦ 0 < r.2

/-- Bytes of a `Leaves`. -/
abbrev leavesBytes : Nat := 96

/-- **The `Leaves` at `p`** holding `l` in the buffers `b`, each `Vec`'s capacity the buffer's. -/
def LeavesAt (d : DataMem) (p : BitVec 64) (b : LeavesBufs) (l : LeafVecs) : Prop :=
  (VecEAt d p b.values.1 l.values ∧ UsizeAt d p b.values.2) ∧
    (VecEAt d (off p 24) b.fours.1 l.fours ∧ UsizeAt d (off p 24) b.fours.2) ∧
    (VecEAt d (off p 48) b.sixteens.1 l.sixteens ∧ UsizeAt d (off p 48) b.sixteens.2) ∧
    (VecAt d (off p 72) b.ones.1 l.ones.length ∧ UsizeAt d (off p 72) b.ones.2 ∧ RangesAt d b.ones.1 l.ones)

/-- Bytes of a `Products`. -/
abbrev productsBytes : Nat := 96

/-- **The `Products` at `p`**: the point in the buffer at `ptr`, then the three trees' values there. -/
def ProductsAt (d : DataMem) (p ptr : BitVec 64) (point values : List E) : Prop :=
  VecEAt d p ptr point ∧ EsAt d (off p 24) values ∧ values.length = 3

/-! ## The table sumcheck's inputs and claims -/

/-- A table's input as `TableInput` holds it: its log-height, its committed columns, and its summand
`constant + Σ_c coeffs[c]·col_c + Σ_(a, b, q) q·col_a·col_b` (a `leaf::BusForm`). -/
structure TableInputData where
  tau : Nat
  cols : List (List K)
  coeffs : List E
  prods : List (Nat × Nat × E)
  constant : E
  deriving Inhabited

/-- The products `ps` from `a`, 40 bytes each: the two columns, then the coefficient. -/
def ProdsAt (d : DataMem) (a : BitVec 64) (ps : List (Nat × Nat × E)) : Prop :=
  NoWrap a (40 * ps.length) ∧ ∀ i (h : i < ps.length),
    UsizeAt d (off a (40 * i)) ps[i].1 ∧ UsizeAt d (off a (40 * i + 8)) ps[i].2.1 ∧
      BytesAt d (off a (40 * i + 16)) ps[i].2.2.toBytes

/-- The columns `cols` as a `&[&[F64]]` from `a`, the columns' words at `cs`: each column a slice, its address
and length. -/
def ColsAt (d : DataMem) (a : BitVec 64) (cs : List (BitVec 64)) (cols : List (List K)) : Prop :=
  NoWrap a (16 * cols.length) ∧ cs.length = cols.length ∧ ∀ i (h : i < cols.length),
    UsizeAt d (off a (16 * i)) (cs.getD i 0).toNat ∧ UsizeAt d (off a (16 * i + 8)) cols[i].length ∧
      cs.getD i 0 ≠ 0 ∧ (cs.getD i 0).toNat % 8 = 0 ∧ KsAt d (cs.getD i 0) cols[i]

/-- Where a `TableInput`'s data is: its coefficients' and products' buffers, its slice of columns, each
column's words. -/
structure TableInputBufs where
  coeffs : BitVec 64
  prods : BitVec 64
  slice : BitVec 64
  cols : List (BitVec 64)
  deriving Inhabited

/-- The memory a `TableInput` holding `t` in the buffers `b` reads: its buffers, its slice, its columns. -/
def TableInputBufs.regions (b : TableInputBufs) (t : TableInputData) : List (BitVec 64 × Nat) :=
  (b.coeffs, 24 * t.coeffs.length) :: (b.prods, 40 * t.prods.length) :: (b.slice, 16 * t.cols.length) ::
    (b.cols.zip t.cols).map fun c ↦ (c.1, 8 * c.2.length)

/-- Bytes of a `TableInput`. -/
abbrev tableInputBytes : Nat := 96

/-- **The `TableInput` at `p`** holding `t` in the buffers `b`. -/
def TableInputAt (d : DataMem) (p : BitVec 64) (b : TableInputBufs) (t : TableInputData) : Prop :=
  VecEAt d p b.coeffs t.coeffs ∧ (VecAt d (off p 24) b.prods t.prods.length ∧ ProdsAt d b.prods t.prods) ∧
    BytesAt d (off p 48) t.constant.toBytes ∧
    (UsizeAt d (off p 72) b.slice.toNat ∧ UsizeAt d (off p 80) t.cols.length ∧ b.slice ≠ 0 ∧
      b.slice.toNat % 8 = 0 ∧ ColsAt d b.slice b.cols t.cols) ∧
    UsizeAt d (off p 88) t.tau

/-- Bytes of a `Claims`. -/
abbrev claimsBytes : Nat := 48

/-- **The `Claims` at `p`**: the point `chi` and the evaluations `evals`, in the buffers `cp` and `ep`. -/
def ClaimsAt (d : DataMem) (p cp ep : BitVec 64) (chi evals : List E) : Prop :=
  VecEAt d p cp chi ∧ VecEAt d (off p 24) ep evals

/-! ## Read-only constants -/

/-- A read-only constant a function loads: its label, its bytes and the alignment its loads need (`1` for an
unaligned load). -/
structure Rodata where
  label : Label
  bytes : List UInt8
  align : Nat

/-- The constants `ts` hold their bytes at their labels, aligned, not wrapping around. -/
def RodataAt [Labels] (d : DataMem) (ts : List Rodata) : Prop :=
  ∀ t ∈ ts, BytesAt d (label t.label).toBitVec t.bytes ∧ NoWrap (label t.label).toBitVec t.bytes.length ∧
    (label t.label).toBitVec.toNat % t.align = 0

/-- The constants' regions. -/
def rodataRegions [Labels] (ts : List Rodata) : List (BitVec 64 × Nat) :=
  ts.map fun t ↦ ((label t.label).toBitVec, t.bytes.length)

/-- The little-endian bytes of the words `ws`. -/
def wordsLE (ws : List Nat) : List UInt8 := ws.flatMap fun w ↦ wordBytes w.toUInt64

/-- The sixteen-byte lookup table (`vpshufb`) the field library's carry-less product reduces with, as the pinned
assembly holds it. -/
def reduceNibbles : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

/-- `gkr::prove_products_with`'s constants (`.LCPI384_*`). -/
def productsRodata : List Rodata :=
  [⟨".LCPI384_0", wordsLE [0, 0, 8, 0], 32⟩, ⟨".LCPI384_1", wordsLE [8, 0, 0, 8], 32⟩,
    ⟨".LCPI384_2", wordsLE [0, 8], 16⟩, ⟨".LCPI384_3", wordsLE [0, 8, 0, 0], 32⟩,
    ⟨".LCPI384_4", wordsLE [0, 0, 1, 0], 1⟩, ⟨".LCPI384_5", reduceNibbles ++ reduceNibbles, 32⟩,
    ⟨".LCPI384_6", reduceNibbles, 16⟩, ⟨".LCPI384_7", wordsLE [0, 0, 1, 0], 32⟩,
    ⟨".LCPI384_8", wordsLE [1], 1⟩]

/-- `table_sumcheck::prove`'s constants (`.LCPI336_*`). -/
def tableRodata : List Rodata :=
  [⟨".LCPI336_0", wordsLE [1, 2, 3, 4], 32⟩, ⟨".LCPI336_1", wordsLE [4], 1⟩,
    ⟨".LCPI336_2", wordsLE [2 ^ 63], 1⟩, ⟨".LCPI336_3", wordsLE [8], 1⟩,
    ⟨".LCPI336_5", reduceNibbles, 16⟩, ⟨".LCPI336_6", reduceNibbles ++ reduceNibbles, 32⟩,
    ⟨".LCPI336_7", [1, 0, 0, 0], 1⟩]

/-- `gkr::products_into`'s constant (`.LCPI308_0`). -/
def productsIntoRodata : List Rodata := [⟨".LCPI308_0", reduceNibbles ++ reduceNibbles, 32⟩]

end

end ProverAsm.Statement.Bus
