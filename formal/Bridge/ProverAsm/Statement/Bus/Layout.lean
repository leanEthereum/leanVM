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
- `productsRodata`, `tableRodata`, `productsIntoRodata`: the read-only constants each function loads
  (`.rodata.cst*`), as `TablesAt` (`Statement/Tables.lean`) takes them, their alignments in `tableAlign`.
- `clmulRodata`, `squareRodata`, `layoutConsts`: the verifier's `field::clmul`'s and `E::square`'s constants and
  its `E::ONE`, `E::GEN`, which `verifier::layout::tables` and its callees read.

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

/-- The little-endian bytes of the words `ws`. -/
def wordsLE (ws : List Nat) : List UInt8 := ws.flatMap fun w ↦ wordBytes w.toUInt64

/-- The sixteen-byte lookup table (`vpshufb`) the field library's carry-less product reduces with, as the pinned
assembly holds it. -/
def reduceNibbles : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

/-- `F192::ONE`'s 24 bytes, which `prove_products_with` and `table_sumcheck::prove` load (unaligned moves), as the
pinned assembly places them (`.p2align 3`). -/
def oneLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"

/-- `verifier::field::E::GEN`'s 24 bytes, which `verifier::layout::col` and `prod` read, as the pinned assembly
places them. -/
def genLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.56"

/-- The verifier's `E::ONE` and `E::GEN`, at `oneLabel` and `genLabel` (the verifier's and the prover's field share
them): what `verifier::layout::col` reads (`ColPre` states them as `ConstsAt`). -/
def layoutConsts : List (Label × List UInt8) := [(oneLabel, wordsLE [1, 0, 0]), (genLabel, wordsLE [2, 0, 0])]

/-- `clmul`'s constants `.LCPI1155_*`, as the pinned assembly holds them: the byte reversal of each
word (`_0`), the low nibble mask (`_1`), the reversals of a nibble into the high and the low nibble
(`_2`, `_3`), and the bit classes mod 4 its vector products mask with (`_4` to `_12`). -/
def clmulRodata : List (Label × List UInt8) :=
  let c0 := 0x1111111111111111; let c1 := 0x2222222222222222; let c2 := 0x4444444444444444
  let c3 := 0x8888888888888888
  [(".LCPI1155_0", [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8]),
    (".LCPI1155_1", List.replicate 16 15),
    (".LCPI1155_2", [0, 128, 64, 192, 32, 160, 96, 224, 16, 144, 80, 208, 48, 176, 112, 240]),
    (".LCPI1155_3", [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]),
    (".LCPI1155_4", wordsLE [c1, c1, c1, c0]), (".LCPI1155_5", wordsLE [c0, c0, c0, c2]),
    (".LCPI1155_6", wordsLE [c1, c0, c2, c1]), (".LCPI1155_7", wordsLE [c2, c2, c0, c2]),
    (".LCPI1155_8", wordsLE [c2, c1, c3, c0]), (".LCPI1155_9", wordsLE [c0, c3, c1, c3]),
    (".LCPI1155_10", wordsLE [c3, c2, c2, c1]), (".LCPI1155_11", wordsLE [c3]),
    (".LCPI1155_12", wordsLE [c1, c0, c2, c3])]

/-- `<verifier::field::E>::square`'s constant `.LCPI1161_0`, as the pinned assembly holds it: the even bits of two
words (`.zero 16,85`), which mask the spread limbs. -/
def squareRodata : List (Label × List UInt8) := [(".LCPI1161_0", List.replicate 16 0x55)]

/-- `Flushes::state_derived`'s constant `.LCPI1181_0`, as the pinned assembly holds it: the first 32 bytes of a
`constant` leaf (`vmovaps`, `.p2align 5`), its parent `0` and its one key the empty `Vec<usize>` (capacity `0`, the
dangling pointer `8`, length `0`). -/
def stateDerivedRodata : List (Label × List UInt8) := [(".LCPI1181_0", wordsLE [0, 0, 8, 0])]

/-- The constants of `Flushes::bytecode`, `memory`, `memory_if_any` and `memory_cols`, `layout_limb`, `flushes_arith`
and `flushes_keccak`'s two closures (`limb`, `placed`), as the pinned assembly holds them: each function's first 32
bytes of a `constant` leaf (`.LCPI1182_0`, `.LCPI1184_0`, `.LCPI1187_0`, `.LCPI1188_0`, `.LCPI1191_0`, `.LCPI1194_0`,
as `stateDerivedRodata`'s); `SEP_BYTECODE`, `E::new(4, 0, 0)` (`.Lanon….57`); `limb`'s `keccak_cell_lanes(false)`,
the cells' `(Some(lo), Some(hi))` (`.LCPI1189_*`, cell 8's `(Some(16), None)` built in code); `placed`'s
`out(window_word(s))` for `s + 6` in `0..=24` (its switch table, `0` where `s` is odd). -/
def flushesRodata : List (Label × List UInt8) :=
  [(".LCPI1182_0", wordsLE [0, 0, 8, 0]), (".LCPI1184_0", wordsLE [0, 0, 8, 0]),
    (".LCPI1187_0", wordsLE [0, 0, 8, 0]), (".LCPI1188_0", wordsLE [0, 0, 8, 0]),
    (".LCPI1191_0", wordsLE [0, 0, 8, 0]), (".LCPI1194_0", wordsLE [0, 0, 8, 0]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.57", wordsLE [4, 0, 0]),
    (".LCPI1189_0", wordsLE [1, 0, 1, 1]), (".LCPI1189_1", wordsLE [1, 2, 1, 3]),
    (".LCPI1189_2", wordsLE [1, 4, 1, 5]), (".LCPI1189_3", wordsLE [1, 6, 1, 7]),
    (".LCPI1189_4", wordsLE [1, 8, 1, 9]), (".LCPI1189_5", wordsLE [1, 10, 1, 11]),
    (".LCPI1189_6", wordsLE [1, 12, 1, 13]), (".LCPI1189_7", wordsLE [1, 14, 1, 15]),
    (".LCPI1189_8", wordsLE [1, 17, 1, 18]), (".LCPI1189_9", wordsLE [1, 19, 1, 20]),
    (".LCPI1189_10", wordsLE [1, 21, 1, 22]), (".LCPI1189_11", wordsLE [1, 23, 1, 24]),
    (".Lswitch.table._RNCNvNtCs2L9M1WNSt1a_8verifier6layout14flushes_keccaks6_0B5_",
      [69, 0, 70, 0, 71, 0, 43, 0, 72, 0, 73, 0, 74, 0, 44, 0, 75, 0, 76, 0, 77, 0, 68, 0, 78])]

/-- `ARITH_COLUMNS` (`verifier::layout`), the table of 15 `&str`s at `arithColumnsLabel` (`.data.rel.ro`, 240
bytes, each name's address then its length), which `flushes_arith`'s `cols` reads: the names' labels and bytes, in
the table's order. -/
def arithColumnNames : List (Label × List UInt8) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.217", [0x70, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.218", [0x66, 0x70]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.239", [0x6f, 0x5f, 0x61]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.240", [0x6f, 0x5f, 0x62]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.225", [0x6f, 0x5f, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.243", [0x76, 0x61, 0x5f, 0x30]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.244", [0x76, 0x61, 0x5f, 0x31]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.245", [0x76, 0x61, 0x5f, 0x32]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.246", [0x76, 0x62, 0x5f, 0x30]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.247", [0x76, 0x62, 0x5f, 0x31]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.248", [0x76, 0x62, 0x5f, 0x32]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.241", [0x63, 0x6e, 0x74, 0x5f, 0x61]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.242", [0x63, 0x6e, 0x74, 0x5f, 0x62]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.232", [0x63, 0x6e, 0x74, 0x5f, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.220", [0x63, 0x6e, 0x74, 0x5f, 0x62, 0x63])]

/-- `ARITH_COLUMNS`' label: relocated data, stated as `LayoutTables.RefTableAt`, not as bytes. -/
def arithColumnsLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.249"

/-- `flushes_arith`'s `TOWER_LANES`, its three `&[(usize, usize)]`s' pairs, in the table's order. -/
def towerLanesSlices : List (Label × List UInt8) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.250", wordsLE [0, 0, 1, 2, 2, 1]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.251", wordsLE [0, 1, 1, 0, 1, 2, 2, 1, 2, 2]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.252", wordsLE [0, 2, 1, 1, 2, 0, 2, 2])]

/-- `TOWER_LANES`' label: relocated data (each slice's address, then its length in pairs), stated as
`LayoutTables.RefTableAt`, not as bytes. -/
def towerLanesLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.253"

/-- `flushes_arith`'s own read-only data: `ARITH_COLUMNS`' names and `TOWER_LANES`' slices (`pc` and `fp` are
`KECCAK_HEAD`'s too, in `tablesRodata`). -/
def flushesArithRodata : List (Label × List UInt8) := arithColumnNames ++ towerLanesSlices

/-- `KECCAK_HEAD` (`verifier::layout`), the table of 18 `&str`s at `keccakHeadLabel` (`.data.rel.ro`, 288 bytes:
each name's address, then its length): the names' labels and bytes, in the table's order. -/
def keccakHeadNames : List (Label × List UInt8) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.217", [0x70, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.218", [0x66, 0x70]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.267", [0x46]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.269", [0x70, 0x61, 0x72, 0x74, 0x5f, 0x62]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.270", [0x70, 0x61, 0x72, 0x74, 0x5f, 0x61]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.271", [0x6f, 0x5f, 0x6d, 0x30]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.272", [0x6f, 0x5f, 0x6d, 0x31]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.273", [0x6f, 0x5f, 0x6d, 0x32]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.274", [0x6f, 0x5f, 0x6d, 0x33]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.275", [0x6f, 0x5f, 0x74, 0x61, 0x69, 0x6c]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.276", [0x6f, 0x5f, 0x62, 0x38]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.277", [0x6f, 0x5f, 0x63, 0x61, 0x70]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.278", [0x6f, 0x5f, 0x6f, 0x75, 0x74]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.279", [0x6f, 0x5f, 0x78, 0x30]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.280", [0x6f, 0x5f, 0x78, 0x31]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.268", [0x66, 0x69, 0x6c, 0x6c]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.281", [0x66, 0x69, 0x6c, 0x6c, 0x5f, 0x62]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.282", [0x66, 0x69, 0x6c, 0x6c, 0x5f, 0x61])]

/-- `KECCAK_HEAD`'s label: relocated data (each pair's first word a name's address), stated as
`LayoutTables.RefTableAt`, not as bytes. -/
def keccakHeadLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.283"

/-- `JUMP_COLUMNS` (`verifier::layout`), the table of 14 `&str`s at `jumpColumnsLabel` (`.data.rel.ro`, 224 bytes,
each name's address then its length), which `tables` passes to `named` and to `flushes_jump`'s two `cols`: the
names' labels and bytes, in the table's order. -/
def jumpColumnNames : List (Label × List UInt8) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.217", [0x70, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.218", [0x66, 0x70]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.225", [0x6f, 0x5f, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.226", [0x6f, 0x5f, 0x64]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.227", [0x6f, 0x5f, 0x66]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.228", [0x76, 0x5f, 0x63, 0x6f, 0x6e, 0x64]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.229", [0x76, 0x5f, 0x70, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.230", [0x76, 0x5f, 0x66, 0x70]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.232", [0x63, 0x6e, 0x74, 0x5f, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.233", [0x63, 0x6e, 0x74, 0x5f, 0x64]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.234", [0x63, 0x6e, 0x74, 0x5f, 0x66]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.220", [0x63, 0x6e, 0x74, 0x5f, 0x62, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.235", [0x77]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.231", [0x62])]

/-- `JUMP_COLUMNS`' label: relocated data, stated as `LayoutTables.RefTableAt`, not as bytes. -/
def jumpColumnsLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.236"

/-- `DEREF_COLUMNS` (`verifier::layout`), the table of 15 `&str`s at `derefColumnsLabel` (`.data.rel.ro`, 240 bytes,
each name's address then its length), which `tables` passes to `named` and to `flushes_deref`'s two `cols`: the
names' labels and bytes, in the table's order. -/
def derefColumnNames : List (Label × List UInt8) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.217", [0x70, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.218", [0x66, 0x70]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.254", [0x6f, 0x31]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.255", [0x6f, 0x32]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.256", [0x6f, 0x33]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.257", [0x66, 0x5f, 0x70, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.258", [0x66, 0x5f, 0x66, 0x70]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.259", [0x70, 0x74, 0x72]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.260", [0x76, 0x33, 0x5f, 0x30]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.261", [0x76, 0x33, 0x5f, 0x31]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.262", [0x76, 0x33, 0x5f, 0x32]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.263", [0x63, 0x6e, 0x74, 0x5f, 0x70, 0x74, 0x72]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.264", [0x63, 0x6e, 0x74, 0x5f, 0x74, 0x61, 0x72, 0x67, 0x65, 0x74]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.265", [0x63, 0x6e, 0x74, 0x5f, 0x6c, 0x6f, 0x63, 0x61, 0x6c]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.220", [0x63, 0x6e, 0x74, 0x5f, 0x62, 0x63])]

/-- `DEREF_COLUMNS`' label: relocated data, stated as `LayoutTables.RefTableAt`, not as bytes. -/
def derefColumnsLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.266"

/-- `SET_COLUMNS` (`verifier::layout`), the table of 8 `&str`s at `setColumnsLabel` (`.data.rel.ro`, 128 bytes, each
name's address then its length; `prover-x86v3clmul.s` lines 461163 to 461180), which `tables` passes to `named`
(line 430126) and to `flushes_set`'s two `cols` (lines 430148 and 430170): the names' labels and bytes, in the
table's order. Four of its names are also other tables' (`pc`, `fp`, `o`, `cnt_bc`); `tablesRodata` holds each
label once. -/
def setColumnNames : List (Label × List UInt8) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.217", [0x70, 0x63]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.218", [0x66, 0x70]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.219", [0x6f]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.221", [0x6b, 0x5f, 0x30]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.222", [0x6b, 0x5f, 0x31]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.223", [0x6b, 0x5f, 0x32]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.43", [0x63, 0x6e, 0x74]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.220", [0x63, 0x6e, 0x74, 0x5f, 0x62, 0x63])]

/-- `SET_COLUMNS`' label: relocated data, stated as `LayoutTables.RefTableAt`, not as bytes. -/
def setColumnsLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.224"

/-- `verifier::keccak::OUTPUT_WINDOWS`' label (`.rodata`, 2592 bytes, `.p2align 3`; `prover-x86v3clmul.s` lines 461111
to 461116), which `tables` reads in the `KECCAK` padding's loop (directives 1340 to 1388: `output_words` of the zero
state permuted, word `w` its windows' `(slot, from, len, to)` at `OUTPUT_WINDOWS + 64 w`, their count at
`OUTPUT_WINDOWS + 2304 + 8 w`; a count of `3` or more panics, `cmpq $3, %rsi; jae .LBB1172_350`). -/
def outputWindowsLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak14OUTPUT_WINDOWS"

/-- `OUTPUT_WINDOWS`' words, a `WordWindows<36, 2>` (`crates/verifier/src/keccak.rs`): per output word its two windows
(`slot`, `from`, `len`, `to`, a `usize` each; an unused one zero), then the words' window counts, each `1` or `2`
(words 29 to 34 two), so that the padding loop's `cmpq $3` never panics. They are the Rust `const` block's value
and, as `outputWindowsBytes`, the assembly's bytes (`rodata.sh --check`). -/
def outputWindowsTable : List Nat :=
  [0, 0, 64, 0, 0, 0, 0, 0,
    1, 0, 64, 0, 0, 0, 0, 0,
    2, 0, 64, 0, 0, 0, 0, 0,
    3, 0, 64, 0, 0, 0, 0, 0,
    4, 0, 64, 0, 0, 0, 0, 0,
    5, 0, 64, 0, 0, 0, 0, 0,
    6, 0, 64, 0, 0, 0, 0, 0,
    7, 0, 64, 0, 0, 0, 0, 0,
    8, 0, 64, 0, 0, 0, 0, 0,
    9, 0, 64, 0, 0, 0, 0, 0,
    10, 0, 64, 0, 0, 0, 0, 0,
    11, 0, 64, 0, 0, 0, 0, 0,
    12, 0, 64, 0, 0, 0, 0, 0,
    13, 0, 64, 0, 0, 0, 0, 0,
    14, 0, 64, 0, 0, 0, 0, 0,
    15, 0, 64, 0, 0, 0, 0, 0,
    16, 0, 64, 0, 0, 0, 0, 0,
    17, 0, 64, 0, 0, 0, 0, 0,
    18, 0, 64, 0, 0, 0, 0, 0,
    19, 0, 64, 0, 0, 0, 0, 0,
    20, 0, 64, 0, 0, 0, 0, 0,
    21, 0, 64, 0, 0, 0, 0, 0,
    22, 0, 64, 0, 0, 0, 0, 0,
    23, 0, 64, 0, 0, 0, 0, 0,
    24, 0, 64, 0, 0, 0, 0, 0,
    2, 0, 32, 0, 0, 0, 0, 0,
    0, 0, 16, 48, 0, 0, 0, 0,
    0, 0, 32, 32, 0, 0, 0, 0,
    0, 0, 48, 16, 0, 0, 0, 0,
    0, 16, 48, 0, 1, 0, 16, 48,
    0, 32, 32, 0, 1, 0, 32, 32,
    0, 48, 16, 0, 1, 0, 48, 16,
    1, 16, 48, 0, 2, 0, 16, 48,
    1, 32, 32, 0, 2, 0, 32, 32,
    1, 48, 16, 0, 2, 0, 32, 16,
    2, 16, 16, 0, 0, 0, 0, 0] ++
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1]

/-- `OUTPUT_WINDOWS`' 2592 bytes, its words little-endian. -/
def outputWindowsBytes : List UInt8 := wordsLE outputWindowsTable

/-- `VALUE_AT` (`crates/verifier/src/keccak.rs`, `[42, 42 + VALUE_BYTES]`: the input bytes the value slots `o_x0`
and `o_x1` hold), at `.Lanon….287` (`.rodata.cst16`, 16 bytes, `.p2align 3`; `prover-x86v3clmul.s` line 461677):
`tables` reads `VALUE_AT[k / 2]` from it in `flushes_keccak`'s slot loop (directives 812 to 1019,
`keccak_slot_limbs`, inlined). -/
def valueAtLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.287"

/-- `verifier::layout::tables`' own constants, as the pinned assembly holds them: the forms' term words it stores
whole (`.LCPI1172_*`, 32 bytes each, moved aligned), a one-term form's value `8` (`.Lanon….106`, a key `[8]`'s
leaf), the one-letter column names it copies (`"o"`, `"b"`, `"w"`, and `"F"`, one of `KECCAK_HEAD`'s),
`KECCAK_HEAD`'s names (`keccakHeadNames`), `JUMP_COLUMNS`' others (`jumpColumnNames`), `DEREF_COLUMNS`' others
(`derefColumnNames`), `SET_COLUMNS`' others (`setColumnNames`) and `verifier::keccak::OUTPUT_WINDOWS`, which the
`KECCAK` padding's loop reads (`outputWindowsBytes`), `VALUE_AT`, which the slot loop reads (`valueAtLabel`), and
what `keccak_columns`' four `format!` loops read (directives 127 to 246): the template `"{}_{}"` (`.Lanon….39`,
`prover-x86v3clmul.s` line 460491), the prefix `"in"` (`.Lanon….284`, line 461654), and the templates `"out_{}"`,
`"inw_{}"` and `"cnt_{}"` (`.Lanon….69` to `.71`, lines 460570 to 460582), each a literal piece of 4 bytes and one
argument. -/
def tablesRodata : List (Label × List UInt8) :=
  [(".LCPI1172_0", wordsLE [1, 0, 27, 1]),
    (".LCPI1172_1", wordsLE [1, 0, 1, 6]),
    (".LCPI1172_2", wordsLE [6, 1, 0, 30]),
    (".LCPI1172_3", wordsLE [84, 85, 86, 87]),
    (".LCPI1172_4", wordsLE [88, 89, 90, 91]),
    (".LCPI1172_5", wordsLE [0, 1, 1, 0]),
    (".LCPI1172_6", wordsLE [1, 0, 1, 1]),
    (".LCPI1172_7", wordsLE [1, 2, 1, 3]),
    (".LCPI1172_8", wordsLE [1, 4, 1, 5]),
    (".LCPI1172_9", wordsLE [1, 6, 1, 7]),
    (".LCPI1172_10", wordsLE [1, 8, 1, 9]),
    (".LCPI1172_11", wordsLE [1, 10, 1, 11]),
    (".LCPI1172_12", wordsLE [1, 12, 1, 13]),
    (".LCPI1172_13", wordsLE [1, 14, 1, 15]),
    (".LCPI1172_14", wordsLE [1, 17, 1, 18]),
    (".LCPI1172_15", wordsLE [1, 19, 1, 20]),
    (".LCPI1172_16", wordsLE [1, 21, 1, 22]),
    (".LCPI1172_17", wordsLE [1, 23, 1, 24]),
    (".LCPI1172_18", wordsLE [1, 16, 1, 17]),
    (".LCPI1172_19", wordsLE [1, 18, 1, 19]),
    (".LCPI1172_20", wordsLE [1, 20, 1, 21]),
    (".LCPI1172_21", wordsLE [1, 22, 1, 23]),
    (".LCPI1172_22", wordsLE [0, 0, 8, 0]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.106", wordsLE [8, 0, 0]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.219", [0x6f]), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.231", [0x62]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.235", [0x77])] ++ keccakHeadNames ++
    [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.225", [0x6f, 0x5f, 0x63]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.226", [0x6f, 0x5f, 0x64]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.227", [0x6f, 0x5f, 0x66]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.228", [0x76, 0x5f, 0x63, 0x6f, 0x6e, 0x64]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.229", [0x76, 0x5f, 0x70, 0x63]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.230", [0x76, 0x5f, 0x66, 0x70]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.232", [0x63, 0x6e, 0x74, 0x5f, 0x63]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.233", [0x63, 0x6e, 0x74, 0x5f, 0x64]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.234", [0x63, 0x6e, 0x74, 0x5f, 0x66]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.220", [0x63, 0x6e, 0x74, 0x5f, 0x62, 0x63]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.254", [0x6f, 0x31]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.255", [0x6f, 0x32]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.256", [0x6f, 0x33]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.257", [0x66, 0x5f, 0x70, 0x63]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.258", [0x66, 0x5f, 0x66, 0x70]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.259", [0x70, 0x74, 0x72]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.260", [0x76, 0x33, 0x5f, 0x30]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.261", [0x76, 0x33, 0x5f, 0x31]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.262", [0x76, 0x33, 0x5f, 0x32]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.263", [0x63, 0x6e, 0x74, 0x5f, 0x70, 0x74, 0x72]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.264", [0x63, 0x6e, 0x74, 0x5f, 0x74, 0x61, 0x72, 0x67, 0x65, 0x74]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.265", [0x63, 0x6e, 0x74, 0x5f, 0x6c, 0x6f, 0x63, 0x61, 0x6c]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.221", [0x6b, 0x5f, 0x30]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.222", [0x6b, 0x5f, 0x31]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.223", [0x6b, 0x5f, 0x32]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.43", [0x63, 0x6e, 0x74]),
      (outputWindowsLabel, outputWindowsBytes),
      (valueAtLabel, wordsLE [42, 62]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.39", [0xc0, 0x01, 0x5f, 0xc0, 0x00]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.284", [0x69, 0x6e]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.69", [0x04, 0x6f, 0x75, 0x74, 0x5f, 0xc0, 0x00]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.70", [0x04, 0x69, 0x6e, 0x77, 0x5f, 0xc0, 0x00]),
      (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.71", [0x04, 0x63, 0x6e, 0x74, 0x5f, 0xc0, 0x00])]

/-- The field library's 64-bit carry-less product's reduction table (`vpshufb`), as the pinned assembly holds it. -/
def reduceNibbles64 : List UInt8 := [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]

/-- `gkr::products_into`'s constants: its own (`.LCPI308_0`) and its pool closure's (`.LCPI311_0`). -/
def productsIntoRodata : List (Label × List UInt8) :=
  [(".LCPI308_0", reduceNibbles ++ reduceNibbles), (".LCPI311_0", reduceNibbles ++ reduceNibbles)]

/-- The constants of the GKR's layers that `prove_products_with` runs (`QuaternaryLayerState`, `vertical`) and of
`products_into`. -/
def gkrRodata : List (Label × List UInt8) :=
  productsIntoRodata ++
    [(".LCPI394_0", reduceNibbles ++ reduceNibbles), (".LCPI396_0", reduceNibbles ++ reduceNibbles),
    (".LCPI398_0", wordsLE [0, 1, 0, 0]), (".LCPI398_1", wordsLE [0, 0, 1, 0]), (".LCPI398_2", wordsLE [1, 0, 0, 1]),
    (".LCPI398_3", reduceNibbles ++ reduceNibbles), (".LCPI400_0", wordsLE [1]),
    (".LCPI400_1", reduceNibbles ++ reduceNibbles), (".LCPI402_0", reduceNibbles ++ reduceNibbles),
    (".LCPI404_0", reduceNibbles ++ reduceNibbles)]

/-- The constants of the multilinear library's `fill_eq_doubling` and of the pool's chunked `for_each`. -/
def eqRodata : List (Label × List UInt8) :=
  [(".LCPI758_0", reduceNibbles ++ reduceNibbles), (".LCPI758_1", reduceNibbles),
    (".LCPI759_0", reduceNibbles ++ reduceNibbles)]

/-- `gkr::prove_products_with`'s constants: its own (`.LCPI384_*`), `F192::ONE`, four `F192::ONE`s that
`QuaternaryLayerState`'s fold reads as a slice (`.Lanon.fa7bb112913a791c48da4d7d7df50f96.153`), its callees'
(`gkrRodata`, `eqRodata`). -/
def productsRodata : List (Label × List UInt8) :=
  [(".LCPI384_0", wordsLE [0, 0, 8, 0]), (".LCPI384_1", wordsLE [8, 0, 0, 8]),
    (".LCPI384_2", wordsLE [0, 8]), (".LCPI384_3", wordsLE [0, 8, 0, 0]),
    (".LCPI384_4", wordsLE [0, 0, 1, 0]), (".LCPI384_5", reduceNibbles ++ reduceNibbles),
    (".LCPI384_6", reduceNibbles), (".LCPI384_7", wordsLE [0, 0, 1, 0]),
    (".LCPI384_8", wordsLE [1]), (oneLabel, wordsLE [1, 0, 0]),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.153", wordsLE [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0])] ++
    gkrRodata ++ eqRodata

/-- `table_sumcheck::prove`'s constant pools: its own (`.LCPI336_*`), `F192::ONE`, its callees' (`.LCPI355_0` to
`.LCPI358_0`, the field's, `F64::inv`'s `.LCPI747_0` and the multilinear library's, `eqRodata`). -/
def tableConsts : List (Label × List UInt8) :=
  [(".LCPI336_0", wordsLE [1, 2, 3, 4]), (".LCPI336_1", wordsLE [4]),
    (".LCPI336_2", wordsLE [2 ^ 63]), (".LCPI336_3", wordsLE [8]),
    (".LCPI336_5", reduceNibbles), (".LCPI336_6", reduceNibbles ++ reduceNibbles),
    (".LCPI336_7", [1, 0, 0, 0]), (oneLabel, wordsLE [1, 0, 0]),
    (".LCPI355_0", reduceNibbles ++ reduceNibbles), (".LCPI356_0", reduceNibbles ++ reduceNibbles),
    (".LCPI357_0", reduceNibbles ++ reduceNibbles), (".LCPI358_0", reduceNibbles ++ reduceNibbles),
    (".LCPI747_0", reduceNibbles64), (".LCPI751_0", reduceNibbles), (".LCPI761_0", reduceNibbles)] ++ eqRodata

/-- `table_sumcheck::prove`'s read-only data: its constant pools (`tableConsts`) and `FROBENIUS`, which `F64::inv`
reads (`Commit.X64.frobeniusTables`). -/
def tableRodata : List (Label × List UInt8) := tableConsts ++ frobeniusTables

/-- `leaf::prove_balance`'s constants: its own (`.LCPI332_*`), its callees' (the leaves' fill, `push_terms`,
`accumulate_form`, the multilinear library's, the verifier's `stack_offsets`) and `prove_products_with`'s. -/
def balanceRodata : List (Label × List UInt8) :=
  [(".LCPI332_0", wordsLE [2 ^ 63]), (".LCPI332_1", wordsLE [2 ^ 63, 2 ^ 63]), (".LCPI332_2", wordsLE [63]),
    (".LCPI332_3", wordsLE [1]), (".LCPI332_5", wordsLE [0, 1]), (".LCPI332_6", reduceNibbles),
    (".LCPI332_7", [1, 0, 0, 0]), (".LCPI382_0", reduceNibbles64), (".LCPI382_1", reduceNibbles ++ reduceNibbles),
    (".LCPI382_2", reduceNibbles), (".LCPI383_0", reduceNibbles), (".LCPI385_0", reduceNibbles),
    (".LCPI386_0", reduceNibbles), (".LCPI751_0", reduceNibbles), (".LCPI756_0", reduceNibbles),
    (".LCPI761_0", reduceNibbles), (".LCPI763_1", reduceNibbles), (".LCPI763_2", [1, 0, 0, 0]),
    (".LCPI1167_0", wordsLE [0, 1, 2, 3]), (".LCPI1167_1", wordsLE [4]), (".LCPI1167_2", wordsLE [8]),
    (".LCPI1167_3", wordsLE [12]), (".LCPI1167_4", wordsLE [16])] ++ productsRodata

end

end ProverAsm.Statement.Bus
