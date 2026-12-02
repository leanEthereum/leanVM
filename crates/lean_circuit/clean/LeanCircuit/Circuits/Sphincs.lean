/-
  LeanCircuit.Circuits.Sphincs

  Full Clean circuit for leanSPHINCS aggregation (`n` signatures), compiling directly to `LCIR1`
  (`verifier::circuit::Circuit`).
-/

module

public import LeanCircuit.Circuits.Common

@[expose] public section

namespace LeanCircuit.Circuits.Sphincs

open LeanCircuit.Compile
open LeanCircuit.Circuits.Common

def V : Nat := 64
def LAYERS : Nat := 3
def LAYER_HEIGHTS : Array Nat := #[8, 8, 10]
def H : Nat := 26
def FORS_TREES : Nat := 24
def FORS_HEIGHT : Nat := 10
def TARGET_SUM : UInt64 := 128
def CALLS_PER_SIGNATURE : UInt64 := 515

def WOTS_HASH : UInt64 := 0
def WOTS_PK : UInt64 := 1
def TREE : UInt64 := 2
def FORS_TREE : UInt64 := 3
def FORS_ROOTS : UInt64 := 4
def WOTS_ENC : UInt64 := 7

def typeLane (t : UInt64) : UInt64 := t <<< 24

def be32Bit (t atPos : Nat) : Nat :=
  32 * atPos + 8 * (3 - t / 8) + t % 8

def be64Bit (t : Nat) : Nat :=
  8 * (7 - t / 8) + t % 8

def sphincsChainSpec : ChainSchemeSpec where
  keyLanes := 5
  targetSum := TARGET_SUM
  chainOfRow k := some (k ^^^ 60)
  tag chain := chain.toUInt64 <<< 24
  message key tag step v0 v1 :=
    let words := tag + constWord (step.toUInt64 <<< 56)
    key ++ #[words, v0, v1]

def digestBit (bits highBits : Array (Expression K)) (p : Nat) : Expression K :=
  if p < 256 then
    bits[8 * (p / 8) + 7 - p % 8]!
  else
    highBits[8 * (p / 8 - 32) + 7 - p % 8]!

def indexBit (bits highBits : Array (Expression K)) (t : Nat) : Expression K :=
  if t < 8 then highBits[8 + t]!
  else if t < 16 then highBits[t - 8]!
  else if t < 24 then bits[3 * 64 + 56 + t - 16]!
  else bits[3 * 64 + 48 + t - 24]!

def layerRanges (layer : Nat) : (Nat × Nat) × (Nat × Nat) := Id.run do
  let mut low := 0
  for i in [:layer] do
    low := low + LAYER_HEIGHTS[i]!
  let mid := low + LAYER_HEIGHTS[layer]!
  return ((mid, H), (low, mid))

def sphincsSigBody (n64 : UInt64) (claimCh forsKeyCh forsBitsCh finalCh : UInt64)
    (keyCh : Array UInt64) (reqHmsg : UInt64) (forsKeyHeaderCh : UInt64) : TB Unit := do
  let bitsN := Ir.log2Ceil n64
  let claim ← TB.committedArray "claim" CLAIM_LANES
  let randomizer ← TB.committedArray "r" 2
  let mut bits : Array (Expression K) := Array.mkEmpty 256
  for b in [:256] do
    bits := bits.push (← TB.boolean s!"digest bit {b}")
  let mut highBits : Array (Expression K) := Array.mkEmpty 64
  for b in [:64] do
    highBits := highBits.push (← TB.boolean s!"tail bit {b}")
  let mut junk : Array (Expression K) := Array.mkEmpty 12
  for l in [:12] do
    junk := junk.push (← TB.committed s!"digest lane {4 + l}")
  let tail ← TB.committed "tail"

  let seed := #[claim[0]!, claim[1]!]
  let root := #[claim[2]!, claim[3]!]
  let id ← TB.structureCol "id" (rowIds 0 1 bitsN)
  TB.pull (#[constWord claimCh, id] ++ claim)

  let digestLanes := (Array.range 4).map fun l =>
    spreadExpr (bits.extract (64 * l) (64 * (l + 1))) (fun b => b)

  for i in [:2] do
    let mut input : Array (Expression K) := Array.replicate STATE_LANES (constWord 0)
    let msg := randomizer ++ seed ++ root ++ claim.extract 4 8
    for j in [:10] do
      input := input.set! j msg[j]!
    input := input.set! 10 (constWord ((i.toUInt64 <<< 24) ||| ((1 : UInt64) <<< 32)))
    input := input.set! 16 (constWord PAD_LAST)
    let reqI ← TB.structureCol s!"h_msg req {i}" (rowIds (reqHmsg + i.toUInt64) 2 bitsN)
    if i == 0 then
      let outLanes := (Array.range 16).map fun l =>
        if l < 4 then digestLanes[l]! else junk[l - 4]!
      TB.emit (keccakCall reqI input (.wide outLanes) none)
    else
      let outLanes := #[spreadExpr highBits (fun b => b), tail]
      TB.emit (keccakCall reqI input (.digest16 outLanes) none)

  let index := (Array.range H).map fun b => indexBit bits highBits b
  let treeLane (layer : Nat) : Expression K :=
    let ((tStart, tEnd), _) := layerRanges layer
    spreadExpr (index.extract tStart tEnd) be64Bit
  let keyPairLane (layer : Nat) : Expression K :=
    let (_, (lStart, lEnd)) := layerRanges layer
    spreadExpr (index.extract lStart lEnd) (fun b => be32Bit b 1)

  let forsA1 := treeLane 0
  let forsKp := keyPairLane 0
  for tree in [:FORS_TREES] do
    let fid ← TB.structureCol s!"fors id {tree}" (rowIds tree.toUInt64 FORS_TREES.toUInt64 bitsN)
    TB.push #[constWord forsKeyCh, fid, seed[0]!, seed[1]!, forsA1,
      forsKp + constWord (typeLane FORS_TREE), constWord tree.toUInt64]
    let mut lbits : Array (Expression K) := #[constWord forsBitsCh, fid]
    for z in [:FORS_HEIGHT] do
      lbits := lbits.push (digestBit bits highBits (FORS_HEIGHT * tree + FORS_HEIGHT - 1 - z))
    TB.push lbits

  TB.push #[constWord forsKeyHeaderCh, id, seed[0]!, seed[1]!, forsA1,
    forsKp + constWord (typeLane FORS_ROOTS)]

  for layer in [:LAYERS] do
    let (_, (lStart, lEnd)) := layerRanges layer
    let tuple := #[constWord keyCh[layer]!, id, seed[0]!, seed[1]!, treeLane layer, keyPairLane layer]
      ++ index.extract lStart lEnd
    TB.push tuple

  TB.pull #[constWord finalCh, id, root[0]!, root[1]!]

def sphincsForsBody (forsRows : UInt64) (forsKeyCh forsBitsCh rootCh : UInt64) (reqFors : UInt64) : TB Unit := do
  let bitsF := Ir.log2Ceil forsRows
  let mut treeBits : Array (Expression K) := Array.mkEmpty 5
  for b in [:5] do
    treeBits := treeBits.push (← TB.boolean s!"tree bit {b}")
  let mut leafBits : Array (Expression K) := Array.mkEmpty FORS_HEIGHT
  for b in [:FORS_HEIGHT] do
    leafBits := leafBits.push (← TB.boolean s!"leaf bit {b}")
  let fseed ← TB.committedArray "seed" 2
  let a1 ← TB.committed "a1"
  let a2 ← TB.committed "a2"
  let secret ← TB.committedArray "secret" 2
  let fleaf ← TB.committedArray "leaf" 2
  let mut siblings : Array (Array (Expression K)) := Array.mkEmpty FORS_HEIGHT
  for z in [:FORS_HEIGHT] do
    siblings := siblings.push (← TB.committedArray s!"sibling {z}" 2)
  let mut parents : Array (Array (Expression K)) := Array.mkEmpty FORS_HEIGHT
  for z in [:FORS_HEIGHT] do
    parents := parents.push (← TB.committedArray s!"parent {z + 1}" 2)

  let id ← TB.structureCol "id" (rowIds 0 1 bitsF)
  let treeLaneVal := spreadExpr treeBits (fun b => b)
  TB.pull #[constWord forsKeyCh, id, fseed[0]!, fseed[1]!, a1, a2, treeLaneVal]
  TB.pull (#[constWord forsBitsCh, id] ++ leafBits)

  let nodeWord (z : Nat) : Expression K :=
    let idx := leafBits.extract z FORS_HEIGHT ++ treeBits
    spreadExpr idx (fun b => be32Bit b 1) + constWord (z.toUInt64 <<< 24)

  let forsReqCol ← TB.structureCol "leaf req" (rowIds reqFors (1 + FORS_HEIGHT.toUInt64) bitsF)
  let leafInput := oneBlockExpr #[fseed[0]!, fseed[1]!, constWord 0, a1, a2, nodeWord 0, secret[0]!, secret[1]!]
  TB.emit (keccakCall forsReqCol leafInput (.digest16 fleaf) none)

  let mut current := fleaf
  for z in [:FORS_HEIGHT] do
    let b := leafBits[z]!
    let sib := siblings[z]!
    let flip0 := b * (current[0]! + sib[0]!)
    let flip1 := b * (current[1]! + sib[1]!)
    let left0 := current[0]! + flip0
    let left1 := current[1]! + flip1
    let right0 := sib[0]! + flip0
    let right1 := sib[1]! + flip1
    let nodeIn := oneBlockExpr #[fseed[0]!, fseed[1]!, constWord 0, a1, a2,
      nodeWord (z + 1), left0, left1, right0, right1]
    let reqZ ← TB.structureCol s!"node req {z}"
      (rowIds (reqFors + 1 + z.toUInt64) (1 + FORS_HEIGHT.toUInt64) bitsF)
    TB.emit (keccakCall reqZ nodeIn (.digest16 parents[z]!) none)
    current := parents[z]!

  TB.push #[constWord rootCh, id, current[0]!, current[1]!]

def sphincsLayerBody (n64 : UInt64) (layer height : Nat) (keyCh msgCh nextCh : UInt64)
    (reqEnc pathReq : UInt64) (chains : ChainsInfo) (leaves forsKey : SpongeInfo) : TB Unit := do
  let bitsL := Ir.log2Ceil n64
  let lseed ← TB.committedArray "seed" 2
  let a1 ← TB.committed "a1"
  let keyPair ← TB.committed "key pair"
  let mut lbits : Array (Expression K) := Array.mkEmpty height
  for b in [:height] do
    lbits := lbits.push (← TB.boolean s!"leaf bit {b}")
  let message ← TB.committedArray "message" 2
  let mut counter : Array (Expression K) := Array.mkEmpty 32
  for b in [:32] do
    counter := counter.push (← TB.boolean s!"counter bit {b}")
  let encoding ← TB.committedArray "encoding" 2
  let leaf ← TB.committedArray "leaf" 2
  let mut siblings : Array (Array (Expression K)) := Array.mkEmpty height
  for z in [:height] do
    siblings := siblings.push (← TB.committedArray s!"sibling {z}" 2)
  let mut parents : Array (Array (Expression K)) := Array.mkEmpty height
  for z in [:height] do
    parents := parents.push (← TB.committedArray s!"parent {z + 1}" 2)

  let id ← TB.structureCol "id" (rowIds 0 1 bitsL)
  let a0 := constWord (layer.toUInt64 <<< 24)
  TB.pull (#[constWord keyCh, id, lseed[0]!, lseed[1]!, a1, keyPair] ++ lbits)

  if layer == 0 then
    let (fkBase, fkStride) := forsKey.digestRequests
    let fk ← TB.structureCol "fors key req" (rowIds fkBase fkStride bitsL)
    TB.emit (keccakOutputs fk (.digest16 message) none)
  else
    TB.pull #[constWord msgCh, id, message[0]!, message[1]!]

  let mut encIn : Array (Expression K) := Array.replicate STATE_LANES (constWord 0)
  encIn := encIn.set! 0 lseed[0]!
  encIn := encIn.set! 1 lseed[1]!
  encIn := encIn.set! 2 a0
  encIn := encIn.set! 3 a1
  encIn := encIn.set! 4 (keyPair + constWord (typeLane WOTS_ENC))
  encIn := encIn.set! 6 message[0]!
  encIn := encIn.set! 7 message[1]!
  encIn := encIn.set! 8 (spreadExpr counter (fun b => b) + constWord ((1 : UInt64) <<< 32))
  encIn := encIn.set! 16 (constWord PAD_LAST)
  let encReq ← TB.structureCol "enc req" (rowIds reqEnc 1 bitsL)
  TB.emit (keccakCall encReq encIn (.digest16 encoding) none)

  let key := #[lseed[0]!, lseed[1]!, a0, a1, keyPair + constWord (typeLane WOTS_HASH)]
  let (cStart, cEnd) := ChainsInfo.wireExponents layer.toUInt64
  let startCol ← TB.structureCol "chain start" (rowIds cStart 195 bitsL)
  let endCol ← TB.structureCol "chain end" (rowIds cEnd 195 bitsL)
  TB.push (chains.startTuple startCol key)
  TB.pull (chains.endTuple endCol encoding[0]! encoding[1]! key)

  let groupCol ← TB.structureCol "group id" (rowIds layer.toUInt64 3 bitsL)
  TB.push #[constWord leaves.headerChannel, groupCol, lseed[0]!, lseed[1]!, a0, a1,
    keyPair + constWord (typeLane WOTS_PK)]
  let (lBase, lStride) := leaves.digestRequests
  let leafReq ← TB.structureCol "leaf req" (rowIds (lBase + lStride * layer.toUInt64) (3 * lStride) bitsL)
  TB.emit (keccakOutputs leafReq (.digest16 leaf) none)

  let mut current := leaf
  for z in [:height] do
    let b := lbits[z]!
    let sib := siblings[z]!
    let flip0 := b * (current[0]! + sib[0]!)
    let flip1 := b * (current[1]! + sib[1]!)
    let left0 := current[0]! + flip0
    let left1 := current[1]! + flip1
    let right0 := sib[0]! + flip0
    let right1 := sib[1]! + flip1
    let word := spreadExpr (lbits.extract (z + 1) height) (fun b => be32Bit b 1)
      + constWord ((z + 1).toUInt64 <<< 24)
    let nodeIn := oneBlockExpr #[lseed[0]!, lseed[1]!, a0, a1,
      constWord (typeLane TREE), word, left0, left1, right0, right1]
    let reqZ ← TB.structureCol s!"node req {z}"
      (rowIds (pathReq + z.toUInt64) height.toUInt64 bitsL)
    TB.emit (keccakCall reqZ nodeIn (.digest16 parents[z]!) none)
    current := parents[z]!

  TB.push #[constWord nextCh, id, current[0]!, current[1]!]

def buildSphincsCircuit (n : Nat) : Except String Ir.Circuit := do
  if n == 0 then throw "leanSPHINCS requires at least one signature"
  let ch0 : Ir.Channels := {}
  let (shared, ch) := SharedChannels.fresh ch0
  let (claimCh, ch) := ch.fresh
  let (forsKeyCh, ch) := ch.fresh
  let (forsBitsCh, ch) := ch.fresh
  let (rootCh, ch) := ch.fresh
  let (finalCh, ch) := ch.fresh
  let (keyCh0, ch) := ch.fresh
  let (keyCh1, ch) := ch.fresh
  let (keyCh2, ch) := ch.fresh
  let keyCh := #[keyCh0, keyCh1, keyCh2]
  let (msgCh0, ch) := ch.fresh
  let (msgCh1, ch) := ch.fresh
  let (msgCh2, ch) := ch.fresh
  let msgCh := #[msgCh0, msgCh1, msgCh2]

  let reqs0 : Requests := {}
  let n64 := n.toUInt64
  let (reqHmsg, reqs) := reqs0.take (2 * n64)
  let (reqFors, reqs) := reqs.take ((1 + FORS_HEIGHT.toUInt64) * FORS_TREES.toUInt64 * n64)
  let (reqEnc0, reqs) := reqs.take n64
  let (reqEnc1, reqs) := reqs.take n64
  let (reqEnc2, reqs) := reqs.take n64
  let reqEnc := #[reqEnc0, reqEnc1, reqEnc2]
  let (pathReq0, reqs) := reqs.take (LAYER_HEIGHTS[0]!.toUInt64 * n64)
  let (pathReq1, reqs) := reqs.take (LAYER_HEIGHTS[1]!.toUInt64 * n64)
  let (pathReq2, reqs) := reqs.take (LAYER_HEIGHTS[2]!.toUInt64 * n64)
  let pathReq := #[pathReq0, pathReq1, pathReq2]

  let mut tables : Array Ir.Table := #[]
  let layers3 := LAYERS.toUInt64 * n64

  let (chains, chainsTbl, ch, reqs) ← buildChains "sphincs chains" sphincsChainSpec shared ch reqs layers3
  tables := tables.push chainsTbl

  let (leaves, leavesTbl, ch, reqs) ← buildSponge shared ch reqs {
    name := "sphincs leaf"
    groups := layers3
    header := #[.pulled, .pulled, .pulled, .pulled, .pulled, .constant 0]
    items := V
    itemChannel := chains.tip
    itemStride := GROUP.toUInt64
    itemOffset := fun i => ChainsInfo.tipExponent sphincsChainSpec 0 i
    free := 0
    wideDigest := false
    extend := none
  }
  tables := tables.push leavesTbl

  let (forsKey, forsKeyTbl, ch, reqs) ← buildSponge shared ch reqs {
    name := "sphincs fors key"
    groups := n64
    header := #[.pulled, .pulled, .constant 0, .pulled, .pulled, .constant 0]
    items := FORS_TREES
    itemChannel := rootCh
    itemStride := FORS_TREES.toUInt64
    itemOffset := fun c => c.toUInt64
    free := 0
    wideDigest := false
    extend := none
  }
  tables := tables.push forsKeyTbl

  -- `sphincs sig`: one row per signature.
  let (_, sigTbl) ← TB.run "sphincs sig" n64 shared.cmap
    (sphincsSigBody n64 claimCh forsKeyCh forsBitsCh finalCh keyCh reqHmsg forsKey.headerChannel)
  tables := tables.push sigTbl

  -- `sphincs fors`: one row per FORS tree.
  let forsRows := FORS_TREES.toUInt64 * n64
  let (_, forsTbl) ← TB.run "sphincs fors" forsRows shared.cmap
    (sphincsForsBody forsRows forsKeyCh forsBitsCh rootCh reqFors)
  tables := tables.push forsTbl

  -- Three hypertree layers: `sphincs layer 0`, `1`, `2`.
  for layer in [:LAYERS] do
    let height := LAYER_HEIGHTS[layer]!
    let nextCh := if layer + 1 < LAYERS then msgCh[layer + 1]! else finalCh
    let (_, layerTbl) ← TB.run s!"sphincs layer {layer}" n64 shared.cmap
      (sphincsLayerBody n64 layer height keyCh[layer]! msgCh[layer]! nextCh reqEnc[layer]! pathReq[layer]!
        chains leaves forsKey)
    tables := tables.push layerTbl

  let (claimsInfo, claimsTbl, _ch, reqs) ← buildClaimList shared ch claimCh reqs n64
  tables := tables.push claimsTbl

  let parts := #[.constant emptyListDigest, .list claimsInfo.finalRequest, .constant #[0, 0, 0, 0]]
  let (_, stmtTbl, _reqs) ← buildStatement shared reqs parts
  tables := tables.push stmtTbl

  let calls := CALLS_PER_SIGNATURE * n64 + claimsInfo.blocks + 1
  return {
    name := s!"leanSPHINCS aggregation, {n} signatures"
    publicChannel := shared.publicId
    keccakChannels := shared.keccak
    keccakRows := calls
    tables := tables
  }

end LeanCircuit.Circuits.Sphincs
