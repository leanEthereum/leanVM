module

public import LeanCircuitFormal.Xmss.Vocab
public import LeanCircuitFormal.Da.Dual
public import LeanCircuit.Circuits.FixedDa

/-!
# The fixed-key LeanDA circuit's vocabulary

Channels, requests, row predicates, and flush lists for all six tables of `buildFixedDaCircuit`:
`da cells`, `da weights`, `da merkle`, `da blobs`, `da head`, and `statement`.
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open LeanVM.Parameters LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common LeanCircuit.Circuits.FixedDa
open LeanCircuitFormal.Xmss (gp chanId kch shared16 RowOk gated ind kin kout0 kout1 kout2 oneBlockLanes)

/-! ## Channels and requests -/

abbrev weightCh : UInt64 := chanId 7
abbrev accCh : UInt64 := chanId 8
abbrev zCh : UInt64 := chanId 9
abbrev blobRootCh : UInt64 := chanId 10
abbrev activeCh : UInt64 := chanId 11
abbrev countCh : UInt64 := chanId 12
abbrev cellsHeaderCh : UInt64 := chanId 13

abbrev merkleReqBase : Nat := 1
abbrev headReqBase : Nat := 4096
abbrev cellsReqBase : Nat := 4098
abbrev stmtReq : Nat := 69634

def cellsSpongeInfo : SpongeInfo :=
  { requests := 4098, rows := 8, headerChannel := cellsHeaderCh }

def cellsSpongeShape : SpongeShape where
  name := "da cells"
  groups := LEAVES.toUInt64
  header := #[]
  items := 0
  itemChannel := 0
  itemStride := 0
  itemOffset := fun _ ↦ 0
  free := 2 * CELL_SYMBOLS
  wideDigest := true
  extend := some (daCellsExtend weightCh accCh)

/-! ## Table 0: `da cells` (32,768 rows, 8 per cell, 128 cells per blob, 32 blobs)

Columns: `0..33` message `m`, `34..58` `state`, `59..83` `middle`, `84..90` sponge structure
columns, `91..124` `weight 0..16` (2 lanes each), `125..126` `acc` (2 lanes). -/

/-- Absorb 17 message lanes starting at column `mOff` into 25 state lanes starting at `sOff`. -/
def absorbAt (r : Row) (sOff mOff : Nat) (l : Nat) : K :=
  if l < 17 then r (sOff + l) + r (mOff + l) else r (sOff + l)

/-- One `E` product `(a0, a1) * (b0, b1)` in `K × K`. -/
def mulPair0 (a0 a1 b0 b1 : K) : K := a0 * b0 + a1 * b1
def mulPair1 (a0 a1 b0 b1 : K) : K := a0 * b1 + a1 * b0 + a1 * b1 * word 2

/-- Sum of `acc` plus the 17 weighted symbol products on a `da cells` row. -/
def cellsSum0 (r : Row) : K :=
  r 125 + ((List.range 17).map fun s ↦ mulPair0 (r (91 + 2 * s)) (r (92 + 2 * s)) (r (2 * s)) (r (2 * s + 1))).sum

def cellsSum1 (r : Row) : K :=
  r 126 + ((List.range 17).map fun s ↦ mulPair1 (r (91 + 2 * s)) (r (92 + 2 * s)) (r (2 * s)) (r (2 * s + 1))).sum

def CellsRow (z : Nat) (r : Row) : Prop :=
  (z % 8 = 0 → ∀ l < 25, r (34 + l) = 0) ∧
  (z % 8 = 7 →
    r 18 = word PAD_FIRST ∧
    (∀ l, 19 ≤ l → l < 33 → r l = 0) ∧
    r 33 = word PAD_LAST ∧
    (∀ s, 9 ≤ s → s < 17 → r (91 + 2 * s) = 0 ∧ r (92 + 2 * s) = 0))

def cellsPushes (z : Nat) (r : Row) : List Tuple :=
  [tupleOf [word accCh, gp (1025 * (z / 1024) + z % 1024 + 1), cellsSum0 r, cellsSum1 r]]

def cellsWeightPulls (z : Nat) (r : Row) : List Tuple :=
  (List.range 17).flatMap fun s ↦
    let tup := tupleOf [word weightCh, gp (128 * (z / 8) + 17 * (z % 8) + s),
      r (91 + 2 * s), r (92 + 2 * s)]
    if s < 9 then [tup] else gated (ind (z % 8 ≠ 7)) [tup]

def cellsPulls (z : Nat) (r : Row) : List Tuple :=
  kin (gp (4098 + 2 * z)) (absorbAt r 34 0) ++
  [kout0 (gp (4098 + 2 * z)) (fun l ↦ r (59 + l)),
   kout1 (gp (4098 + 2 * z)) (fun l ↦ r (59 + l)),
   kout2 (gp (4098 + 2 * z)) (fun l ↦ r (59 + l))] ++
  kin (gp (4099 + 2 * z)) (absorbAt r 59 17) ++
  gated (ind (z % 8 ≠ 0))
    [kout0 (gp (4097 + 2 * z)) (fun l ↦ r (34 + l)),
     kout1 (gp (4097 + 2 * z)) (fun l ↦ r (34 + l)),
     kout2 (gp (4097 + 2 * z)) (fun l ↦ r (34 + l))] ++
  cellsWeightPulls z r ++
  [tupleOf [word accCh, gp (1025 * (z / 1024) + z % 1024), r 125, r 126]]

/-! ## Table 1: `da weights` (16,384 rows, one per codeword position)

Columns: `0` `z in id`, `1` `z out id`, `2 + 2j, 3 + 2j` `z j` (`j < 13`),
`28 + 3j` `vhat j`, `29 + 3j, 30 + 3j` `factor j` (`j < 13`),
`67 + 2k, 68 + 2k` `product (k + 1)` (`k < 12`, final weight at `89, 90`),
`91 + b` `weight id b` (`b < 32`). -/

def WeightsRow (z : Nat) (r : Row) : Prop :=
  (∀ j, 1 ≤ j → j < 13 →
    r (2 + 2 * j) = r (2 * j) * r (2 * j) + r (2 * j + 1) * r (2 * j + 1) ∧
    r (3 + 2 * j) = r (2 * j + 1) * r (2 * j + 1) * word 2) ∧
  (∀ j < 13,
    let vh := structureEval (vhatStructure (AdditiveNtt.standard POSITION_BITS) j) z
    r (29 + 3 * j) = r (2 + 2 * j) * vh + 1 ∧
    r (30 + 3 * j) = r (3 + 2 * j) * vh) ∧
  (r 67 = mulPair0 (r 29) (r 30) (r 32) (r 33) ∧
   r 68 = mulPair1 (r 29) (r 30) (r 32) (r 33)) ∧
  (∀ k, 1 ≤ k → k < 12 →
    r (67 + 2 * k) = mulPair0 (r (65 + 2 * k)) (r (66 + 2 * k)) (r (29 + 3 * (k + 1))) (r (30 + 3 * (k + 1))) ∧
    r (68 + 2 * k) = mulPair1 (r (65 + 2 * k)) (r (66 + 2 * k)) (r (29 + 3 * (k + 1))) (r (30 + 3 * (k + 1))))

def weightsPushes (z : Nat) (r : Row) : List Tuple :=
  tupleOf [word zCh, gp (z + 1), r 2, r 3] ::
  (List.range 32).map fun b ↦ tupleOf [word weightCh, gp (16384 * b + z), r 89, r 90]

def weightsPulls (z : Nat) (r : Row) : List Tuple :=
  [tupleOf [word zCh, gp z, r 2, r 3]]

/-! ## Table 2: `da merkle` (4,095 rows, one per inner node `node = z + 1`)

Columns: `0..15` `left`, `16..31` `right`, `32..37` structure columns. -/

def merkleChildReq (z side : Nat) : K :=
  if z < 2047 then gp (2 + side + 2 * z)
  else gp (4113 + 16 * (2 * z + 2 + side - 4096))

def merklePushes (z : Nat) (r : Row) : List Tuple :=
  gated (ind (15 ≤ z ∧ z < 31))
    [tupleOf [word blobRootCh, gp (2 * (z - 15)), r 0, r 1, r 2, r 3],
     tupleOf [word blobRootCh, gp (2 * (z - 15) + 1), r 16, r 17, r 18, r 19]]

def merklePulls (z : Nat) (r : Row) : List Tuple :=
  [kout0 (merkleChildReq z 0) (fun l ↦ r l),
   kout1 (merkleChildReq z 0) (fun l ↦ r l),
   kout0 (merkleChildReq z 1) (fun l ↦ r (16 + l)),
   kout1 (merkleChildReq z 1) (fun l ↦ r (16 + l))] ++
  kin (gp (1 + z)) (oneBlockLanes [r 0, r 1, r 2, r 3, r 16, r 17, r 18, r 19])

/-! ## Table 3: `da blobs` (32 rows, one per blob slot `0..31`)

Columns: `0..3` `blob root`, `4` `is active`, `5` `next active`, `6` `is last active`,
`7` `id`, `8` `next id`, `9` `count`. -/

def BlobsRow (r : Row) : Prop :=
  (r 4 = 0 ∨ r 4 = 1) ∧
  (r 5 = 0 ∨ r 5 = 1) ∧
  (r 6 = 0 ∨ r 6 = 1) ∧
  (r 4 = 0 → r 5 = 0) ∧
  (r 6 = 1 ↔ r 4 = 1 ∧ r 5 = 0) ∧
  (r 4 = 0 → ∀ l < 4, r l = word padBlobRoot[l]!)

def blobsPushes (z : Nat) (r : Row) : List Tuple :=
  [tupleOf [word activeCh, gp (z + 1), r 5]] ++
  gated (r 6) [tupleOf [word countCh, word (z + 1).toUInt64]]

def blobsPulls (z : Nat) (r : Row) : List Tuple :=
  [tupleOf [word blobRootCh, gp z, r 0, r 1, r 2, r 3],
   tupleOf [word activeCh, gp z, r 4]]

/-! ## Table 4: `da head` (1 row)

Columns: `0..15` `root`, `16` `n_blobs`, `17..32` `commitment`, `33..34` `z`. -/

def headPushes (r : Row) : List Tuple :=
  [tupleOf [word zCh, gp 0, r 33, r 34]] ++
  ((List.range 32).map fun b ↦ tupleOf [word accCh, gp (1025 * b), 0, 0]) ++
  [tupleOf [word activeCh, gp 0, 1]]

def headPulls (r : Row) : List Tuple :=
  [kout0 (gp 1) (fun l ↦ r l),
   kout1 (gp 1) (fun l ↦ r l)] ++
  kin (gp 4096) (oneBlockLanes [r 0, r 1, r 2, r 3, r 16, 0, 0, 0]) ++
  [kout0 (gp 4096) (fun l ↦ r (17 + l)),
   kout1 (gp 4096) (fun l ↦ r (17 + l))] ++
  kin (gp 4097) (oneBlockLanes [r 17, r 18, r 19, r 20, r 33, r 34, 0, 0]) ++
  [tupleOf [word zCh, gp 16384, r 33, r 34]] ++
  ((List.range 32).map fun b ↦ tupleOf [word accCh, gp (1025 * b + 1024), 0, 0]) ++
  [tupleOf [word activeCh, gp 32, 0],
   tupleOf [word countCh, r 16]]

/-! ## Table 5: `statement` (1 row)

Columns: `0..15` `statement`, `16..31` `digest 2` (DA digest). -/

def daStmtMsg (r : Row) : List K :=
  (statementSeed.toList ++ emptyListDigest.toList ++ emptyListDigest.toList).map word ++
  [r 16, r 17, r 18, r 19]

def daStmtPulls (r : Row) : List Tuple :=
  [tupleOf [word shared16.publicId, r 0, r 1, r 2, r 3],
   kout0 (gp 4097) (fun l ↦ r (16 + l)),
   kout1 (gp 4097) (fun l ↦ r (16 + l))] ++
  kin (gp stmtReq) (oneBlockLanes (daStmtMsg r)) ++
  [kout0 (gp stmtReq) (fun l ↦ r l),
   kout1 (gp stmtReq) (fun l ↦ r l)]

end LeanCircuitFormal.Da

end
