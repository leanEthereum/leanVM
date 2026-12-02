module

public import LeanCircuit.Circuits.Sphincs
public import LeanCircuitFormal.Xmss.Vocab
public import LeanCircuitFormal.Hash.Constants

/-!
# Vocabulary for `buildSphincsCircuit 4`

Row predicates, channel IDs, request ranges, and expected push/pull tuple lists for every table of
`buildSphincsCircuit 4`:

0. `sphincs chains` (`768` rows)
1. `sphincs leaf` (`48` rows)
2. `sphincs fors key` (`8` rows)
3. `sphincs sig` (`4` rows)
4. `sphincs fors` (`96` rows)
5. `sphincs layer 0` (`4` rows)
6. `sphincs layer 1` (`4` rows)
7. `sphincs layer 2` (`4` rows)
8. `claim list` (`2` rows)
9. `statement` (`1` row)
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Sphincs
open LeanCircuitFormal.Xmss
  (gp chanId kch shared16 RowOk gated ind kin kout0 kout1 kout2 oneBlockLanes gDigitK digitK)

/-! ## Channels and builder infos for `n = 4` -/

abbrev claimCh4 : UInt64 := chanId 7
abbrev forsKeyCh4 : UInt64 := chanId 8
abbrev forsBitsCh4 : UInt64 := chanId 9
abbrev rootCh4 : UInt64 := chanId 10
abbrev finalCh4 : UInt64 := chanId 11

def keyCh4 : Nat → UInt64
  | 0 => chanId 12
  | 1 => chanId 13
  | _ => chanId 14

def msgCh4 : Nat → UInt64
  | 0 => chanId 15
  | 1 => chanId 16
  | _ => chanId 17

def nextCh4 : Nat → UInt64
  | 0 => chanId 16
  | 1 => chanId 17
  | _ => chanId 11

def reqEnc4 : Nat → Nat
  | 0 => 1065
  | 1 => 1069
  | _ => 1073

def pathReq4 : Nat → Nat
  | 0 => 1077
  | 1 => 1109
  | _ => 1141

def layerH : Nat → Nat
  | 2 => 10
  | _ => 8

def layerLow : Nat → Nat
  | 0 => 0
  | 1 => 8
  | _ => 16

def layerMid : Nat → Nat
  | 0 => 8
  | 1 => 16
  | _ => 26

def chains4 : ChainsInfo :=
  { requests := 1181, wire := chanId 18, tip := chanId 19, target := TARGET_SUM }

def leaves4 : SpongeInfo :=
  { requests := 3485, rows := 4, headerChannel := chanId 20 }

def forsKey4 : SpongeInfo :=
  { requests := 3581, rows := 2, headerChannel := chanId 21 }

def claims4 : ClaimListInfo :=
  { claims := 4, blocks := 2, requests := 3597 }

def sphincsLeafShape : SpongeShape := {
  name := "sphincs leaf"
  groups := 12
  header := #[.pulled, .pulled, .pulled, .pulled, .pulled, .constant 0]
  items := V
  itemChannel := chains4.tip
  itemStride := GROUP.toUInt64
  itemOffset := fun i => ChainsInfo.tipExponent sphincsChainSpec 0 i
  free := 0
  wideDigest := false
  extend := none
}

def sphincsForsKeyShape : SpongeShape := {
  name := "sphincs fors key"
  groups := 4
  header := #[.pulled, .pulled, .constant 0, .pulled, .pulled, .constant 0]
  items := FORS_TREES
  itemChannel := rootCh4
  itemStride := FORS_TREES.toUInt64
  itemOffset := fun c => c.toUInt64
  free := 0
  wideDigest := false
  extend := none
}

def sphincsStmtParts : Array StatementPart :=
  #[.constant emptyListDigest, .list claims4.finalRequest, .constant #[0, 0, 0, 0]]

/-! ## Common helpers -/

/-- Field-level value of `spreadExpr` on `n` bits `bits 0, ..., bits (n - 1)` at bit positions `pos`. -/
def spreadK (bits : Nat → K) (pos : Nat → Nat) (n : Nat) : K :=
  ((List.range n).map fun t ↦ bits t * word ((1 : UInt64) <<< (pos t).toUInt64)).sum

/-- Absorb 17 message lanes starting at column `mOff` into 25 state lanes starting at `sOff`. -/
def absorbAt (r : Row) (sOff mOff : Nat) (l : Nat) : K :=
  if l < 17 then r (sOff + l) + r (mOff + l) else r (sOff + l)

/-- Two-lane digest output tuple (`digest16`). -/
def kout16 (req : K) (v0 v1 : K) : Tuple :=
  kout0 req fun l ↦ if l = 0 then v0 else v1

/-- Wide Keccak output (`out0`, `out1`). -/
def koutWide (req : K) (O : Nat → K) : List Tuple :=
  [kout0 req O, kout1 req O]

/-- Full Keccak output (`out0`, `out1`, `out2`). -/
def koutFull (req : K) (O : Nat → K) : List Tuple :=
  [kout0 req O, kout1 req O, kout2 req O]

/-! ## Table 0: `sphincs chains` (`768` rows) -/

/-- Row constraints of `sphincs chains`. Every row is active (`chainOfRow k = some (k ^^^ 60)`). -/
structure SphincsChainsRow (r : Row) : Prop where
  code_bool : ∀ s < 3, r (5 + s) = 0 ∨ r (5 + s) = 1
  code01 : r 5 * (r 6 + 1) = 0
  code12 : r 6 * (r 7 + 1) = 0

def sphincsAccHighK (z : Nat) (r : Row) : K :=
  r 18 + ind (z % 64 < 32) * (r 18 * word (4 ^^^ 1)) +
    ind (z % 64 < 32) * digitK (r 5) (r 6) (r 7)

def sphincsAccLowK (z : Nat) (r : Row) : K :=
  r 17 + (1 + ind (z % 64 < 32)) * (r 17 * word (4 ^^^ 1)) +
    ind (¬ z % 64 < 32) * digitK (r 5) (r 6) (r 7)

/-- Message lanes of step `s` of row `z` of `sphincs chains`. -/
def sphincsChainMsg (r : Row) (z s : Nat) : List K :=
  [r 0, r 1, r 2, r 3, r 4,
   word (((z % 64) ^^^ 60).toUInt64 <<< 24) + word (s.toUInt64 <<< 56),
   r (8 + 2 * s), r (9 + 2 * s)]

def sphincsChainsPushes (z : Nat) (r : Row) : List Tuple :=
  [tupleOf [word (chanId 18), gp (z + z / 64 + 1),
      r 16 * gDigitK (r 5) (r 6) (r 7),
      sphincsAccLowK z r, sphincsAccHighK z r,
      r 0, r 1, r 2, r 3, r 4],
   tupleOf [word (chanId 19), gp z, r 14, r 15]]

def sphincsChainsPulls (z : Nat) (r : Row) : List Tuple :=
  tupleOf [word (chanId 18), gp (z + z / 64), r 16, r 17, r 18, r 0, r 1, r 2, r 3, r 4] ::
  (List.range 3).flatMap fun s ↦
    let req := gp (1181 + s + 3 * z)
    gated (r (5 + s))
      (kin req (oneBlockLanes (sphincsChainMsg r z s)) ++
        [kout16 req (r (8 + 2 * (s + 1))) (r (9 + 2 * (s + 1)))])

/-! ## Table 1: `sphincs leaf` (`48` rows = `12` groups × `4` rows) -/

def leafItemAt (b k : Nat) : Option Nat :=
  let pos := 17 * b + k
  if 3 ≤ pos ∧ pos - 3 < 64 then some (pos - 3) else none

structure SphincsLeafRow (z : Nat) (r : Row) : Prop where
  state_zero : z % 4 = 0 → ∀ l < 25, r (34 + l) = 0
  header_const : z % 4 = 0 → r 5 = 0
  pad32 : z % 4 = 3 → r 32 = word PAD_FIRST
  pad33 : z % 4 = 3 → r 33 = word PAD_LAST

def sphincsLeafPulls (z : Nat) (r : Row) : List Tuple :=
  gated (ind (z % 4 = 0)) [tupleOf [word (chanId 20), gp (z / 4), r 0, r 1, r 2, r 3, r 4]] ++
  ((List.range 17).flatMap fun k ↦
    match leafItemAt (z % 4) k with
    | some i => [tupleOf [word (chanId 19), gp (64 * (z / 4) + (i ^^^ 60)), r (2 * k), r (2 * k + 1)]]
    | none => []) ++
  kin (gp (3485 + 2 * z)) (absorbAt r 34 0) ++
  koutFull (gp (3485 + 2 * z)) (fun l ↦ r (59 + l)) ++
  kin (gp (3486 + 2 * z)) (absorbAt r 59 17) ++
  gated (ind (z % 4 ≠ 0)) (koutFull (gp (3484 + 2 * z)) (fun l ↦ r (34 + l)))

/-! ## Table 2: `sphincs fors key` (`8` rows = `4` groups × `2` rows) -/

def forsKeyItemAt (b k : Nat) : Option Nat :=
  let pos := 17 * b + k
  if 3 ≤ pos ∧ pos - 3 < 24 then some (pos - 3) else none

structure SphincsForsKeyRow (z : Nat) (r : Row) : Prop where
  state_zero : z % 2 = 0 → ∀ l < 25, r (34 + l) = 0
  header_const2 : z % 2 = 0 → r 2 = 0
  header_const5 : z % 2 = 0 → r 5 = 0
  pad20 : z % 2 = 1 → r 20 = word PAD_FIRST
  pad_mid : z % 2 = 1 → ∀ l, 21 ≤ l → l ≤ 32 → r l = 0
  pad33 : z % 2 = 1 → r 33 = word PAD_LAST

def sphincsForsKeyPulls (z : Nat) (r : Row) : List Tuple :=
  gated (ind (z % 2 = 0)) [tupleOf [word (chanId 21), gp (z / 2), r 0, r 1, r 3, r 4]] ++
  ((List.range 17).flatMap fun k ↦
    match forsKeyItemAt (z % 2) k with
    | some i => [tupleOf [word rootCh4, gp (24 * (z / 2) + i), r (2 * k), r (2 * k + 1)]]
    | none => []) ++
  kin (gp (3581 + 2 * z)) (absorbAt r 34 0) ++
  koutFull (gp (3581 + 2 * z)) (fun l ↦ r (59 + l)) ++
  kin (gp (3582 + 2 * z)) (absorbAt r 59 17) ++
  gated (ind (z % 2 ≠ 0)) (koutFull (gp (3580 + 2 * z)) (fun l ↦ r (34 + l)))

/-! ## Table 3: `sphincs sig` (`4` rows) -/

structure SphincsSigRow (r : Row) : Prop where
  bits_bool : ∀ b < 256, r (10 + b) = 0 ∨ r (10 + b) = 1
  highBits_bool : ∀ b < 64, r (266 + b) = 0 ∨ r (266 + b) = 1

def sigDigestBit (r : Row) (p : Nat) : K :=
  if p < 256 then r (10 + (8 * (p / 8) + 7 - p % 8))
  else r (266 + (8 * (p / 8 - 32) + 7 - p % 8))

def sigIndexBit (r : Row) (t : Nat) : K :=
  if t < 8 then r (266 + (8 + t))
  else if t < 16 then r (266 + (t - 8))
  else if t < 24 then r (10 + (3 * 64 + 56 + t - 16))
  else r (10 + (3 * 64 + 48 + t - 24))

def sigDigestLane (r : Row) (l : Nat) : K :=
  spreadK (fun b ↦ r (10 + 64 * l + b)) (fun b ↦ b) 64

def sigHighLane (r : Row) : K :=
  spreadK (fun b ↦ r (266 + b)) (fun b ↦ b) 64

def sigTreeLane (r : Row) (layer : Nat) : K :=
  let tStart := layerMid layer
  spreadK (fun t ↦ sigIndexBit r (tStart + t)) be64Bit (H - tStart)

def sigKeyPairLane (r : Row) (layer : Nat) : K :=
  let lStart := layerLow layer
  let lEnd := layerMid layer
  spreadK (fun t ↦ sigIndexBit r (lStart + t)) (fun b ↦ be32Bit b 1) (lEnd - lStart)

def sigHmsgLanes (r : Row) (i : Nat) (l : Nat) : K :=
  if l < 2 then r (8 + l)
  else if l < 10 then r (l - 2)
  else if l = 10 then word ((i.toUInt64 <<< 24) ||| ((1 : UInt64) <<< 32))
  else if l = 16 then word PAD_LAST
  else 0

def sphincsSigPushes (z : Nat) (r : Row) : List Tuple :=
  let forsA1 := sigTreeLane r 0
  let forsKp := sigKeyPairLane r 0
  ((List.range FORS_TREES).flatMap fun tree ↦
    [tupleOf [word forsKeyCh4, gp (tree + 24 * z), r 0, r 1, forsA1,
        forsKp + word (typeLane FORS_TREE), word tree.toUInt64],
     tupleOf ([word forsBitsCh4, gp (tree + 24 * z)] ++
        (List.range FORS_HEIGHT).map fun j ↦ sigDigestBit r (10 * tree + 9 - j))]) ++
  [tupleOf [word (chanId 21), gp z, r 0, r 1, forsA1, forsKp + word (typeLane FORS_ROOTS)]] ++
  (List.range LAYERS).map fun layer ↦
    tupleOf ([word (keyCh4 layer), gp z, r 0, r 1, sigTreeLane r layer, sigKeyPairLane r layer] ++
      (List.range (layerH layer)).map fun j ↦ sigIndexBit r (layerLow layer + j))

def sphincsSigPulls (z : Nat) (r : Row) : List Tuple :=
  [tupleOf [word claimCh4, gp z, r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7]] ++
  kin (gp (1 + 2 * z)) (sigHmsgLanes r 0) ++
  koutWide (gp (1 + 2 * z)) (fun l ↦ if l < 4 then sigDigestLane r l else r (330 + (l - 4))) ++
  kin (gp (2 + 2 * z)) (sigHmsgLanes r 1) ++
  [kout16 (gp (2 + 2 * z)) (sigHighLane r) (r 342),
   tupleOf [word finalCh4, gp z, r 2, r 3]]

/-! ## Table 4: `sphincs fors` (`96` rows) -/

structure SphincsForsRow (r : Row) : Prop where
  treeBits_bool : ∀ b < 5, r b = 0 ∨ r b = 1
  leafBits_bool : ∀ b < 10, r (5 + b) = 0 ∨ r (5 + b) = 1

def forsTreeLane (r : Row) : K :=
  spreadK (fun b ↦ r b) (fun b ↦ b) 5

def forsNodeWord (r : Row) (j : Nat) : K :=
  let nLeaf := FORS_HEIGHT - j
  spreadK (fun t ↦ if t < nLeaf then r (5 + j + t) else r (t - nLeaf)) (fun b ↦ be32Bit b 1) (nLeaf + 5) +
    word (j.toUInt64 <<< 24)

def forsCur0 (r : Row) : Nat → K
  | 0 => r 21
  | j + 1 => r (43 + 2 * j)

def forsCur1 (r : Row) : Nat → K
  | 0 => r 22
  | j + 1 => r (44 + 2 * j)

def forsNodeMsg (r : Row) (j : Nat) : List K :=
  let b := r (5 + j)
  let c0 := forsCur0 r j
  let c1 := forsCur1 r j
  let s0 := r (23 + 2 * j)
  let s1 := r (24 + 2 * j)
  let f0 := b * (c0 + s0)
  let f1 := b * (c1 + s1)
  [r 15, r 16, 0, r 17, r 18, forsNodeWord r (j + 1), c0 + f0, c1 + f1, s0 + f0, s1 + f1]

def sphincsForsPushes (z : Nat) (r : Row) : List Tuple :=
  [tupleOf [word rootCh4, gp z, r 61, r 62]]

def sphincsForsPulls (z : Nat) (r : Row) : List Tuple :=
  let leafMsg := [r 15, r 16, 0, r 17, r 18, forsNodeWord r 0, r 19, r 20]
  [tupleOf [word forsKeyCh4, gp z, r 15, r 16, r 17, r 18, forsTreeLane r],
   tupleOf ([word forsBitsCh4, gp z] ++ (List.range 10).map fun b ↦ r (5 + b))] ++
  kin (gp (9 + 11 * z)) (oneBlockLanes leafMsg) ++
  [kout16 (gp (9 + 11 * z)) (r 21) (r 22)] ++
  (List.range 10).flatMap fun j ↦
    let req := gp (10 + j + 11 * z)
    kin req (oneBlockLanes (forsNodeMsg r j)) ++
      [kout16 req (r (43 + 2 * j)) (r (44 + 2 * j))]

/-! ## Tables 5, 6, 7: `sphincs layer l` (`l ∈ {0, 1, 2}`, `4` rows each) -/

structure SphincsLayerRow (h : Nat) (r : Row) : Prop where
  lbits_bool : ∀ b < h, r (4 + b) = 0 ∨ r (4 + b) = 1
  counter_bool : ∀ b < 32, r (6 + h + b) = 0 ∨ r (6 + h + b) = 1

def layerCounterWord (h : Nat) (r : Row) : K :=
  spreadK (fun b ↦ r (6 + h + b)) (fun b ↦ b) 32

def layerEncLanes (layer h : Nat) (r : Row) (l : Nat) : K :=
  if l = 0 then r 0
  else if l = 1 then r 1
  else if l = 2 then word (layer.toUInt64 <<< 24)
  else if l = 3 then r 2
  else if l = 4 then r 3 + word (typeLane WOTS_ENC)
  else if l = 6 then r (4 + h)
  else if l = 7 then r (5 + h)
  else if l = 8 then layerCounterWord h r + word ((1 : UInt64) <<< 32)
  else if l = 16 then word PAD_LAST
  else 0

def layerCur0 (h : Nat) (r : Row) : Nat → K
  | 0 => r (40 + h)
  | j + 1 => r (42 + 3 * h + 2 * j)

def layerCur1 (h : Nat) (r : Row) : Nat → K
  | 0 => r (41 + h)
  | j + 1 => r (43 + 3 * h + 2 * j)

def layerNodeWord (h : Nat) (r : Row) (j : Nat) : K :=
  spreadK (fun t ↦ r (4 + (j + 1) + t)) (fun b ↦ be32Bit b 1) (h - (j + 1)) +
    word ((j + 1).toUInt64 <<< 24)

def layerNodeMsg (layer h : Nat) (r : Row) (j : Nat) : List K :=
  let b := r (4 + j)
  let c0 := layerCur0 h r j
  let c1 := layerCur1 h r j
  let s0 := r (42 + h + 2 * j)
  let s1 := r (43 + h + 2 * j)
  let f0 := b * (c0 + s0)
  let f1 := b * (c1 + s1)
  [r 0, r 1, word (layer.toUInt64 <<< 24), r 2, word (typeLane TREE), layerNodeWord h r j,
   c0 + f0, c1 + f1, s0 + f0, s1 + f1]

def sphincsLayerPushes (layer h z : Nat) (r : Row) : List Tuple :=
  let a0 := word (layer.toUInt64 <<< 24)
  [tupleOf [word (chanId 18), gp (65 * layer + 195 * z), 1, 0, 0,
      r 0, r 1, a0, r 2, r 3 + word (typeLane WOTS_HASH)],
   tupleOf [word (chanId 20), gp (layer + 3 * z),
      r 0, r 1, a0, r 2, r 3 + word (typeLane WOTS_PK)],
   tupleOf [word (nextCh4 layer), gp z, layerCur0 h r h, layerCur1 h r h]]

def sphincsLayerPulls (layer h z : Nat) (r : Row) : List Tuple :=
  let a0 := word (layer.toUInt64 <<< 24)
  [tupleOf ([word (keyCh4 layer), gp z, r 0, r 1, r 2, r 3] ++
      (List.range h).map fun b ↦ r (4 + b))] ++
  (if layer = 0 then [kout16 (gp (3584 + 4 * z)) (r (4 + h)) (r (5 + h))]
   else [tupleOf [word (msgCh4 layer), gp z, r (4 + h), r (5 + h)]]) ++
  kin (gp (reqEnc4 layer + z)) (layerEncLanes layer h r) ++
  [kout16 (gp (reqEnc4 layer + z)) (r (38 + h)) (r (39 + h)),
   tupleOf [word (chanId 18), gp (65 * layer + 64 + 195 * z), word (gpowWord TARGET_SUM),
      r (38 + h), r (39 + h), r 0, r 1, a0, r 2, r 3 + word (typeLane WOTS_HASH)],
   kout16 (gp (3492 + 8 * layer + 24 * z)) (r (40 + h)) (r (41 + h))] ++
  (List.range h).flatMap fun j ↦
    let req := gp (pathReq4 layer + j + h * z)
    kin req (oneBlockLanes (layerNodeMsg layer h r j)) ++
      [kout16 req (r (42 + 3 * h + 2 * j)) (r (43 + 3 * h + 2 * j))]

/-! ## Table 8: `claim list` (`2` rows, `4` claims) -/

structure SphincsClaimsRow (z : Nat) (r : Row) : Prop where
  state_zero : z = 0 → ∀ l < 25, r (24 + l) = 0
  pad15 : z = 1 → r 15 = word PAD_FIRST
  pad16 : z = 1 → r 16 = word PAD_LAST

def sphincsClaimsPushes (z : Nat) (r : Row) : List Tuple :=
  gated (ind (z = 0)) [tupleOf [word (chanId 22), gp 1, r 17, r 18, r 19, r 20, r 21, r 22, r 23]] ++
  gated (ind (z = 0)) [tupleOf [word claimCh4, gp 0, r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7]] ++
  gated (ind (z = 0)) [tupleOf [word claimCh4, gp 1, r 8, r 9, r 10, r 11, r 12, r 13, r 14, r 15]] ++
  gated (ind (z = 0)) [tupleOf [word claimCh4, gp 2, r 16, r 17, r 18, r 19, r 20, r 21, r 22, r 23]] ++
  gated (ind (z = 1)) [tupleOf [word claimCh4, gp 3, r 7, r 8, r 9, r 10, r 11, r 12, r 13, r 14]]

def sphincsClaimsPulls (z : Nat) (r : Row) : List Tuple :=
  gated (ind (z = 1)) [tupleOf [word (chanId 22), gp 1, r 0, r 1, r 2, r 3, r 4, r 5, r 6]] ++
  kin (gp (3597 + z)) (absorbAt r 24 0) ++
  gated (ind (z = 1)) (koutFull (gp 3597) (fun l ↦ r (24 + l)))

/-! ## Table 9: `statement` (`1` row) -/

def sphincsStmtMsg (r : Row) : List K :=
  (LeanCircuit.Circuits.Common.statementSeed.toList.map word) ++
    (emptyListDigest.toList.map word) ++ [r 16, r 17, r 18, r 19, 0, 0, 0, 0]

def sphincsStmtPulls (r : Row) : List Tuple :=
  tupleOf [word shared16.publicId, r 0, r 1, r 2, r 3] ::
  koutWide (gp 3598) (fun l ↦ r (16 + l)) ++
  kin (gp 3599) (oneBlockLanes (sphincsStmtMsg r)) ++
  koutWide (gp 3599) (fun l ↦ r l)

end LeanCircuitFormal.Sphincs

end
