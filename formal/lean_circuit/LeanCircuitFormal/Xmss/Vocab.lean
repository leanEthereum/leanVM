module

public import LeanCircuitFormal.Spec.Circuit
public import LeanCircuit.Circuits.Xmss

/-!
# The leanXMSS leaf circuit's vocabulary

The channels and requests `buildXmssCircuit 16` allocates, and the tuples its tables flush, as
functions of a row's cells. Each table's module (`Xmss/Tables/*`) proves that its table flushes
these tuples on every active row.
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss

/-- `g^e`. -/
abbrev gp (e : Nat) : K := word 2 ^ e

/-- The identifier of the `n`-th fresh channel. -/
def chanId (n : UInt64) : UInt64 := gpowWord (((1 : UInt64) <<< 40) ||| n)

/-- The Keccak component's channels: fresh channels `2` to `6`. -/
def kch : KeccakChannels :=
  { in0 := chanId 2, in1 := chanId 3, out0 := chanId 4, out1 := chanId 5, out2 := chanId 6 }

/-- The public channel (fresh channel `1`) and the Keccak channels. -/
def shared16 : SharedChannels := { publicId := chanId 1, keccak := kch }

/-- What `buildChains` returns for the leaf's chains. -/
def chains16 : ChainsInfo := { requests := 545, wire := chanId 10, tip := chanId 11, target := 124 }

/-- What `buildSponge` returns for the leaf hashes. -/
def sponge16 : SpongeInfo := { requests := 6689, rows := 4, headerChannel := chanId 12 }

/-- The leaf hashes' sponge shape, as `buildXmssCircuit 16` passes it. -/
def leafShape : SpongeShape where
  name := "xmss leaf"
  groups := 32
  header := #[.pulled, .pulled, .pulled, .constant 0]
  items := V
  itemChannel := chanId 11
  itemStride := GROUP.toUInt64
  itemOffset := fun i => ChainsInfo.tipExponent xmssChainSpec 0 i
  free := 0
  wideDigest := false
  extend := none

/-- A row of a table holds its structure columns' values at row `z` and vanishes its constraints. -/
structure RowOk (tbl : Table) (z : Nat) (r : Row) : Prop where
  structureCols : ∀ col (hc : col < tbl.columns.size) s,
    (tbl.columns[col]).kind = .structure s → r col = structureEval s z
  constraints : ∀ e ∈ tbl.constraints, exprEval e r = 0

/-- Tuples flushed under a gate: flushed when the gate is `1`. -/
def gated (g : K) (l : List Tuple) : List Tuple := if g = 1 then l else []

/-- The indicator of a proposition. -/
def ind (p : Prop) [Decidable p] : K := if p then 1 else 0

/-- The two input tuples of a Keccak call with request `req` and input lanes `I`. -/
def kin (req : K) (I : Nat → K) : List Tuple :=
  [tupleOf (word kch.in0 :: req :: (List.range 14).map I),
    tupleOf (word kch.in1 :: req :: (List.range 11).map fun i ↦ I (14 + i))]

/-- The output tuple of lanes `0..2` of a call, `O l` lane `l`. -/
def kout0 (req : K) (O : Nat → K) : Tuple := tupleOf (word kch.out0 :: req :: (List.range 2).map O)

/-- The output tuple of lanes `2..16`. -/
def kout1 (req : K) (O : Nat → K) : Tuple :=
  tupleOf (word kch.out1 :: req :: (List.range 14).map fun i ↦ O (2 + i))

/-- The output tuple of lanes `16..25`. -/
def kout2 (req : K) (O : Nat → K) : Tuple :=
  tupleOf (word kch.out2 :: req :: (List.range 9).map fun i ↦ O (16 + i))

/-- Lane `l` of a one-block call's input on message lanes `msg` (`oneBlockExpr`): the message,
then Keccak-256's padding. -/
def oneBlockLanes (msg : List K) (l : Nat) : K :=
  if l < msg.length then msg.getD l 0
  else word ((if l = msg.length then PAD_FIRST else 0) ||| (if l = 16 then PAD_LAST else 0))

/-! ## `xmss chains`: 2048 rows, 64 per layer

Columns: `0..3` key, `3..6` code, `6 + 2s, 7 + 2s` value `s` (`s < 4`), `14` product, `15, 16`
accumulator; then the structure columns. -/

/-- Row `k = z % 64` of a layer opens chain `63 - k` when `k ≥ 6`. -/
abbrev chainActive (z : Nat) : Prop := 6 ≤ z % 64

/-- `g^digit` of a thermometer code. -/
def gDigitK (c0 c1 c2 : K) : K :=
  word (gpowWord 3) + c2 * word (gpowWord 3 ^^^ gpowWord 2) + c1 * word (gpowWord 2 ^^^ gpowWord 1) +
    c0 * word (gpowWord 1 ^^^ gpowWord 0)

/-- The digit of a thermometer code, as a word. -/
def digitK (c0 c1 c2 : K) : K := (1 + c0 + c1 + c2) + (1 + c1) * word 2

/-- The pushed high accumulator. -/
def accHighK (z : Nat) (r : Row) : K :=
  r 16 + ind (z % 64 < 32) * (r 16 * word (4 ^^^ 1)) +
    ind (z % 64 < 32 ∧ chainActive z) * digitK (r 3) (r 4) (r 5)

/-- The pushed low accumulator. -/
def accLowK (z : Nat) (r : Row) : K :=
  r 15 + (1 + ind (z % 64 < 32)) * (r 15 * word (4 ^^^ 1)) +
    ind (¬ z % 64 < 32 ∧ chainActive z) * digitK (r 3) (r 4) (r 5)

/-- The message of chain step `s` on row `z`. -/
def chainMsg (z : Nat) (r : Row) (s : Nat) : List K :=
  [r 0, r 1, r 2 + word (s.toUInt64 <<< 61), 0, r (6 + 2 * s), r (7 + 2 * s),
    word (if chainActive z then 63 - z % 64 else 0).toUInt64, 0]

/-- The tuples row `z` of `xmss chains` pushes. -/
def chainsPushes (z : Nat) (r : Row) : List Tuple :=
  [tupleOf [word (chanId 10), gp (z + z / 64 + 1), r 14 * gDigitK (r 3) (r 4) (r 5), accLowK z r,
      accHighK z r, r 0, r 1, r 2]] ++
    gated (ind (chainActive z)) [tupleOf [word (chanId 11), gp z, r 12, r 13]]

/-- The tuples row `z` of `xmss chains` pulls. -/
def chainsPulls (z : Nat) (r : Row) : List Tuple :=
  [tupleOf [word (chanId 10), gp (z + z / 64), r 14, r 15, r 16, r 0, r 1, r 2]] ++
    (List.range 3).flatMap fun s ↦
      gated (r (3 + s)) (kin (gp (545 + s + 3 * z)) (oneBlockLanes (chainMsg z r s)) ++
        [kout0 (gp (545 + s + 3 * z)) fun i ↦ r (8 + 2 * s + i)])

/-- What the constraints of `xmss chains` say on row `z`. -/
structure ChainsRow (z : Nat) (r : Row) : Prop where
  code_bool : ∀ s < 3, r (3 + s) = 0 ∨ r (3 + s) = 1
  code01 : r 3 * (r 4 + 1) = 0
  code12 : r 4 * (r 5 + 1) = 0
  idle : ∀ s < 3, (ind (chainActive z) + 1) * r (3 + s) = 0

/-! ## `xmss leaf`: 128 rows, 4 per layer

Columns: `0..34` message, `34..59` state, `59..84` middle. -/

/-- The item that cell `k` of row `b` of a layer's four rows carries, if any: cell `17b + k` of the
stream, after the header's two cells. -/
def leafItem (b k : Nat) : Option Nat :=
  if 2 ≤ 17 * b + k ∧ 17 * b + k - 2 < 58 then some (17 * b + k - 2) else none

/-- The first block's input: the state XOR the first 17 message lanes. -/
def leafInA (r : Row) (l : Nat) : K := if l < 17 then r (34 + l) + r l else r (34 + l)

/-- The second block's input: the middle state XOR the last 17 message lanes. -/
def leafInB (r : Row) (l : Nat) : K := if l < 17 then r (59 + l) + r (17 + l) else r (59 + l)

/-- The tuples row `z` of `xmss leaf` pulls. -/
def leafPulls (z : Nat) (r : Row) : List Tuple :=
  gated (ind (z % 4 = 0)) [tupleOf [word (chanId 12), gp (z / 4), r 0, r 1, r 2]] ++
    ((List.range 17).flatMap fun k ↦ match leafItem (z % 4) k with
      | some i => [tupleOf [word (chanId 11), gp (64 * (z / 4) + (63 - i)), r (2 * k), r (2 * k + 1)]]
      | none => []) ++
    kin (gp (6689 + 2 * z)) (leafInA r) ++
    [kout0 (gp (6689 + 2 * z)) (fun i ↦ r (59 + i)), kout1 (gp (6689 + 2 * z)) (fun i ↦ r (59 + i)),
      kout2 (gp (6689 + 2 * z)) (fun i ↦ r (59 + i))] ++
    kin (gp (6690 + 2 * z)) (leafInB r) ++
    gated (ind (z % 4 ≠ 0))
      [kout0 (gp (6688 + 2 * z)) (fun i ↦ r (34 + i)), kout1 (gp (6688 + 2 * z)) (fun i ↦ r (34 + i)),
        kout2 (gp (6688 + 2 * z)) (fun i ↦ r (34 + i))]

/-- What the constraints of `xmss leaf` say on row `z`. -/
structure LeafRow (z : Nat) (r : Row) : Prop where
  first_state : z % 4 = 0 → ∀ l < 25, r (34 + l) = 0
  header_zero : z % 4 = 0 → r 3 = 0
  padding : z % 4 = 3 → ∀ l, 18 ≤ l → l < 34 →
    r l = word ((if l = 18 then PAD_FIRST else 0) ||| (if l = 33 then PAD_LAST else 0))

/-! ## `xmss sig`: 16 rows, one per signature

Columns: `0..8` claim (root, parameter, message), `8, 9` key indices `e`, `10 + 2θ, 11 + 2θ`
randomizer `θ`, `14 + 2θ, 15 + 2θ` digest `θ`, `18, 19` bottom root. -/

/-- The message digest's message lanes of layer `θ`. -/
def sigMsg (θ : Nat) (r : Row) : List K :=
  [r 2, r 3, r (8 + θ) + word (address TWEAK_MSG 0 (layerHi θ) 0), 0] ++
    (if θ = 0 then [r 4, r 5, r 6, r 7] else [r 18, r 19]) ++ [r (10 + 2 * θ), r (11 + 2 * θ)]

/-- The chain key's third lane of layer `θ`. -/
def sigChainKey (θ : Nat) (r : Row) : K := r (8 + θ) + word (address TWEAK_CHAIN 0 (layerHi θ) 0)

/-- The tuples row `z` of `xmss sig` pushes. -/
def sigPushes (z : Nat) (r : Row) : List Tuple :=
  (List.range 2).flatMap fun θ ↦
    [tupleOf [word (chanId 10), gp (65 * θ + 130 * z), 1, 0, 0, r 2, r 3, sigChainKey θ r],
      tupleOf [word (chanId 12), gp (θ + 2 * z), r 2, r 3,
        r (8 + θ) + word (address TWEAK_LEAF 0 (layerHi θ) 0)],
      tupleOf [word (chanId 8), gp (θ + 2 * z), r (8 + θ), r 2, r 3]]

/-- The tuples row `z` of `xmss sig` pulls. -/
def sigPulls (z : Nat) (r : Row) : List Tuple :=
  [tupleOf (word (chanId 7) :: gp z :: (List.range 8).map r)] ++
    (List.range 2).flatMap fun θ ↦
      kin (gp (1 + θ + 2 * z)) (oneBlockLanes (sigMsg θ r)) ++
        [kout0 (gp (1 + θ + 2 * z)) (fun i ↦ r (14 + 2 * θ + i)),
          tupleOf [word (chanId 10), gp (65 * θ + 64 + 130 * z), word (gpowWord 124),
            r (14 + 2 * θ), r (15 + 2 * θ), r 2, r 3, sigChainKey θ r],
          tupleOf [word (chanId 9), gp (16 * θ + 16 + 32 * z), if θ = 0 then r 9 else 0,
            if θ = 0 then r 18 else r 0, if θ = 0 then r 19 else r 1, r 2, r 3]]

/-! ## `xmss path`: 512 rows, 16 per layer

Columns: `0` bit, `1` next index, `2, 3` current, `4, 5` sibling, `6, 7` parent, `8, 9` parameter. -/

/-- The node index of row's level: `2 next + bit`. -/
def pathIndex (r : Row) : K := r 1 * word 2 + r 0

/-- The node hash's message lanes on row `z`. -/
def pathMsg (z : Nat) (r : Row) : List K :=
  [r 8, r 9, r 1 + word (address TWEAK_NODE 0 ((z % 16 + 1).toUInt64 ||| layerHi (z % 32 / 16)) 0), 0,
    r 2 + r 0 * (r 2 + r 4), r 3 + r 0 * (r 3 + r 5), r 4 + r 0 * (r 2 + r 4), r 5 + r 0 * (r 3 + r 5)]

/-- The tuples row `z` of `xmss path` pushes. -/
def pathPushes (z : Nat) (r : Row) : List Tuple :=
  [tupleOf [word (chanId 9), gp (z + 1), r 1, r 6, r 7, r 8, r 9]]

/-- The tuples row `z` of `xmss path` pulls. -/
def pathPulls (z : Nat) (r : Row) : List Tuple :=
  kin (gp (33 + z)) (oneBlockLanes (pathMsg z r)) ++ [kout0 (gp (33 + z)) (fun i ↦ r (6 + i))] ++
    gated (ind (z % 16 = 0)) [tupleOf [word (chanId 8), gp (z / 16), pathIndex r, r 8, r 9]] ++
    gated (ind (z % 16 = 0)) [kout0 (gp (6696 + 8 * (z / 16))) (fun i ↦ r (2 + i))] ++
    gated (ind (z % 16 ≠ 0)) [tupleOf [word (chanId 9), gp z, pathIndex r, r 2, r 3, r 8, r 9]]

/-- What the constraints of `xmss path` say. -/
structure PathRow (r : Row) : Prop where
  bit : r 0 = 0 ∨ r 0 = 1

/-! ## `claim list`: 8 rows, one per block of the claims' stream

Columns: `0..17` message, `17..24` the next block's first seven lanes, `24..49` state. -/

/-- The block's input: the state XOR the message. -/
def claimsIn (r : Row) (l : Nat) : K := if l < 17 then r (24 + l) + r l else r (24 + l)

/-- The claims a block's row pushes: claim `w` starts at lane `8w` of the stream. -/
def claimsOfRow (z : Nat) : List Nat :=
  (List.range 16).filter fun w ↦ 17 * z ≤ 8 * w ∧ 8 * w ≤ 17 * z + 16

/-- The tuples row `z` of `claim list` pushes. -/
def claimsPushes (z : Nat) (r : Row) : List Tuple :=
  gated (ind (z < 7)) [tupleOf (word (chanId 13) :: gp (z + 1) :: (List.range 7).map fun i ↦ r (17 + i))] ++
    (claimsOfRow z).map fun w ↦
      tupleOf (word (chanId 7) :: gp w :: (List.range 8).map fun i ↦ r (8 * w - 17 * z + i))

/-- The tuples row `z` of `claim list` pulls. -/
def claimsPulls (z : Nat) (r : Row) : List Tuple :=
  gated (ind (z ≠ 0)) [tupleOf (word (chanId 13) :: gp z :: (List.range 7).map r)] ++
    kin (gp (6945 + z)) (claimsIn r) ++
    gated (ind (z ≠ 0))
      [kout0 (gp (6944 + z)) (fun i ↦ r (24 + i)), kout1 (gp (6944 + z)) (fun i ↦ r (24 + i)),
        kout2 (gp (6944 + z)) (fun i ↦ r (24 + i))]

/-- What the constraints of `claim list` say on row `z`. -/
structure ClaimsRow (z : Nat) (r : Row) : Prop where
  first_state : z = 0 → ∀ l < 25, r (24 + l) = 0
  padding : z = 7 → ∀ l, 9 ≤ l → l < 17 →
    r l = word ((if l = 9 then PAD_FIRST else 0) ||| (if l = 16 then PAD_LAST else 0))

/-! ## `statement`: one row

Columns: `0..16` the statement digest's call output, `16..32` the claim list digest. -/

/-- The statement's message lanes. -/
def stmtMsg (r : Row) : List K :=
  statementSeed.toList.map word ++ (List.range 4).map (fun i ↦ r (16 + i)) ++
    emptyListDigest.toList.map word ++ List.replicate 4 0

/-- The tuples the statement's row pulls. -/
def stmtPulls (r : Row) : List Tuple :=
  [tupleOf (word (chanId 1) :: (List.range 4).map r),
    kout0 (gp 6952) (fun i ↦ r (16 + i)), kout1 (gp 6952) (fun i ↦ r (16 + i))] ++
    kin (gp 6953) (oneBlockLanes (stmtMsg r)) ++ [kout0 (gp 6953) r, kout1 (gp 6953) r]

end LeanCircuitFormal.Xmss

end
