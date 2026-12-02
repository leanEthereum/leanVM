/-
  LeanCircuit.Circuits.Xmss

  Full Clean circuit for leanXMSS aggregation (`n` signatures), compiling directly to `LCIR1`
  (`verifier::circuit::Circuit`) with a Lean 4 soundness proof (`xmssPathFlip_sound`).
-/

module

public import LeanCircuit.Circuits.Common

@[expose] public section

namespace LeanCircuit.Circuits.Xmss

open LeanCircuit.Compile
open LeanCircuit.Circuits.Common

def V : Nat := 58
def LEVELS : Nat := 16
def TARGET_SUM : UInt64 := 106
def CALLS_PER_SIGNATURE : UInt64 := 186

def TWEAK_CHAIN : UInt64 := 1
def TWEAK_LEAF : UInt64 := 2
def TWEAK_NODE : UInt64 := 3
def TWEAK_MSG : UInt64 := 12
def TOP : UInt64 := (1 : UInt64) <<< 23

def address (t step hi lo : UInt64) : UInt64 :=
  lo ||| (hi <<< 32) ||| ((t ||| (step <<< 5)) <<< 56)

def layerHi (theta : Nat) : UInt64 :=
  theta.toUInt64 * TOP

def xmssChainSpec : ChainSchemeSpec where
  keyLanes := 3
  targetSum := TARGET_SUM
  chainOfRow k :=
    let idx := GROUP - 1 - k
    if idx < V then some idx else none
  tag chain := chain.toUInt64
  message key tag step v0 v1 :=
    let stepAddr := key[2]! + constWord (step.toUInt64 <<< 61)
    #[key[0]!, key[1]!, stepAddr, constWord 0, v0, v1, tag, constWord 0]

/-! ## Lean 4 soundness proof for Merkle path conditional swap -/

/-- Clean subcircuit enforcing `bit ∈ {0, 1}` and `(left, right) = if bit == 0 then (cur, sib) else (sib, cur)`. -/
def xmssPathFlipBody : Circuit K Unit := do
  let bit := colVar 0
  let cur := colVar 1
  let sib := colVar 2
  let left := colVar 3
  let right := colVar 4
  assertZero (bit * (bit + constWord 1))
  let flip := bit * (cur + sib)
  assertZero (left + cur + flip)
  assertZero (right + sib + flip)

private lemma bool_zero_or_one {x : K} (h : x * (x + 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with hx | hx1
  · exact Or.inl hx
  · right
    have hadd := congrArg (fun t => t + 1) hx1
    simp only [add_assoc, zero_add] at hadd
    have h1 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero (1 : K)
    rw [h1, add_zero] at hadd
    exact hadd

/-- Any satisfying row of `xmssPathFlipBody` has `bit ∈ {0, 1}` and swaps `(cur, sib)` iff `bit = 1`. -/
theorem xmssPathFlip_sound (env : Environment K)
    (h : Operations.ConstraintsHold env (xmssPathFlipBody.operations 5)) :
    (env.get 0 = 0 ∧ env.get 3 = env.get 1 ∧ env.get 4 = env.get 2) ∨
    (env.get 0 = 1 ∧ env.get 3 = env.get 2 ∧ env.get 4 = env.get 1) := by
  simp only [xmssPathFlipBody, colVar, constWord, circuit_norm, forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨hb, hl, hr⟩
  have h1 : K.ofUInt64 1 = 1 := rfl
  rw [h1] at hb
  rcases bool_zero_or_one hb with h0 | h0
  · left
    rw [h0, zero_mul, add_zero] at hl hr
    refine ⟨h0, ?_, ?_⟩
    · have := congrArg (fun t => t + env.get 1) hl
      simp only [zero_add] at this
      calc env.get 3 = env.get 3 + (env.get 1 + env.get 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = env.get 3 + env.get 1 + env.get 1 := by ring
        _ = env.get 1 := this
    · have := congrArg (fun t => t + env.get 2) hr
      simp only [zero_add] at this
      calc env.get 4 = env.get 4 + (env.get 2 + env.get 2) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = env.get 4 + env.get 2 + env.get 2 := by ring
        _ = env.get 2 := this
  · right
    rw [h0, one_mul] at hl hr
    refine ⟨h0, ?_, ?_⟩
    · have hl' : env.get 3 + env.get 2 = 0 := by
        calc env.get 3 + env.get 2
            = env.get 3 + (env.get 1 + env.get 1) + env.get 2 := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = env.get 3 + env.get 1 + (env.get 1 + env.get 2) := by ring
          _ = 0 := hl
      have := congrArg (fun t => t + env.get 2) hl'
      simp only [zero_add] at this
      calc env.get 3 = env.get 3 + (env.get 2 + env.get 2) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = env.get 3 + env.get 2 + env.get 2 := by ring
        _ = env.get 2 := this
    · have hr' : env.get 4 + env.get 1 = 0 := by
        calc env.get 4 + env.get 1
            = env.get 4 + (env.get 2 + env.get 2) + env.get 1 := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = env.get 4 + env.get 2 + (env.get 1 + env.get 2) := by ring
          _ = 0 := hr
      have := congrArg (fun t => t + env.get 1) hr'
      simp only [zero_add] at this
      calc env.get 4 = env.get 4 + (env.get 1 + env.get 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = env.get 4 + env.get 1 + env.get 1 := by ring
        _ = env.get 1 := this

/-! ## Full leanXMSS Clean circuit (`n` signatures) -/

/-- `xmss sig`: one row per signature. -/
def xmssSigBody (n64 claimCh msgReqs pathStart pathWire : UInt64) (chains : ChainsInfo)
    (sponge : SpongeInfo) : TB Unit := do
  let bits := Ir.log2Ceil n64
  let claim ← TB.committedArray "claim" CLAIM_LANES
  let e ← TB.committedArray "e" 2
  let r0 ← TB.committedArray "r0" 2
  let r1 ← TB.committedArray "r1" 2
  let d0 ← TB.committedArray "d0" 2
  let d1 ← TB.committedArray "d1" 2
  let bottomRoot ← TB.committedArray "bottom root" 2
  let root := #[claim[0]!, claim[1]!]
  let pp := #[claim[2]!, claim[3]!]
  let claimId ← TB.structureCol "claim id" (rowIds 0 1 bits)
  TB.pull (#[constWord claimCh, claimId] ++ claim)

  for theta in [:2] do
    let hi := layerHi theta
    let eTheta := e[theta]!
    let req ← TB.structureCol s!"msg req {theta}" (rowIds (msgReqs + theta.toUInt64) 2 bits)
    let message := if theta == 0 then claim.extract 4 8 else bottomRoot
    let rand := if theta == 0 then r0 else r1
    let dig := if theta == 0 then d0 else d1
    let msgLanes := #[pp[0]!, pp[1]!, eTheta + constWord (address TWEAK_MSG 0 hi 0), constWord 0]
      ++ message ++ rand
    TB.emit (keccakCall req (oneBlockExpr msgLanes) (.digest16 dig) none)

    let key := #[pp[0]!, pp[1]!, eTheta + constWord (address TWEAK_CHAIN 0 hi 0)]
    let (cStart, cEnd) := ChainsInfo.wireExponents theta.toUInt64
    let startId ← TB.structureCol s!"chain start {theta}" (rowIds cStart 130 bits)
    let endId ← TB.structureCol s!"chain end {theta}" (rowIds cEnd 130 bits)
    TB.push (chains.startTuple startId key)
    TB.pull (chains.endTuple endId dig[0]! dig[1]! key)

    let layerId ← TB.structureCol s!"layer id {theta}" (rowIds theta.toUInt64 2 bits)
    let leafAddr := eTheta + constWord (address TWEAK_LEAF 0 hi 0)
    TB.push #[constWord sponge.headerChannel, layerId, pp[0]!, pp[1]!, leafAddr]
    TB.push #[constWord pathStart, layerId, eTheta, pp[0]!, pp[1]!]

    let pathEnd ← TB.structureCol s!"path end {theta}" (rowIds (16 * theta.toUInt64 + 16) 32 bits)
    let idx := if theta == 0 then e[1]! else constWord 0
    let rt := if theta == 0 then bottomRoot else root
    TB.pull #[constWord pathWire, pathEnd, idx, rt[0]!, rt[1]!, pp[0]!, pp[1]!]

/-- `xmss path`: 16 rows per layer. -/
def xmssPathBody (pathRows pathReqs pathStart pathWire : UInt64) (sponge : SpongeInfo) :
    TB Unit := do
  let bits := Ir.log2Ceil pathRows
  let bit ← TB.boolean "bit"
  let nextIndex ← TB.committed "next index"
  let current ← TB.committedArray "current" 2
  let sibling ← TB.committedArray "sibling" 2
  let parent ← TB.committedArray "parent" 2
  let pathPp ← TB.committedArray "pp" 2
  let classes := (Array.range 32).map fun cls =>
    let level := (cls % 16 + 1).toUInt64
    let theta := cls / 16
    address TWEAK_NODE 0 (level ||| layerHi theta) 0
  let tweakLane ← TB.structureCol "node tweak" (Ir.Structure.byLowBits classes)
  let leafLevel ← TB.structureCol "leaf level" (Ir.Structure.pattern 0 4)
  let upperLevel ← TB.structureCol "upper level"
    (Ir.Structure.add (Ir.Structure.constant 1) (Ir.Structure.pattern 0 4))
  let index := nextIndex * constWord 2 + bit
  let flip (a b : Expression K) : Expression K := bit * (a + b)
  let left0 := current[0]! + flip current[0]! sibling[0]!
  let left1 := current[1]! + flip current[1]! sibling[1]!
  let right0 := sibling[0]! + flip current[0]! sibling[0]!
  let right1 := sibling[1]! + flip current[1]! sibling[1]!
  let req ← TB.structureCol "req" (rowIds pathReqs 1 bits)
  let nodeLanes := #[pathPp[0]!, pathPp[1]!, nextIndex + tweakLane, constWord 0, left0, left1, right0, right1]
  TB.emit (keccakCall req (oneBlockExpr nodeLanes) (.digest16 parent) none)

  let startId ← TB.structureCol "layer id" (Ir.Structure.gpowAffine 0 (highSteps 4 1 bits))
  TB.flush .pull #[constWord pathStart, startId, index, pathPp[0]!, pathPp[1]!] (some leafLevel)

  let (leafBase, leafStride) := sponge.digestRequests
  let leafReq ← TB.structureCol "leaf req" (Ir.Structure.gpowAffine leafBase (highSteps 4 leafStride bits))
  TB.emit (keccakOutputs leafReq (.digest16 current) (some leafLevel))

  let id ← TB.structureCol "id" (rowIds 0 1 bits)
  let nextId ← TB.structureCol "next id" (rowIds 1 1 bits)
  TB.flush .pull #[constWord pathWire, id, index, current[0]!, current[1]!, pathPp[0]!, pathPp[1]!] (some upperLevel)
  TB.push #[constWord pathWire, nextId, nextIndex, parent[0]!, parent[1]!, pathPp[0]!, pathPp[1]!]

def buildXmssCircuit (n : Nat) : Except String Ir.Circuit := do
  if n == 0 then throw "leanXMSS requires at least one signature"
  let ch0 : Ir.Channels := {}
  let (shared, ch) := SharedChannels.fresh ch0
  let (claimCh, ch) := ch.fresh
  let (pathStart, ch) := ch.fresh
  let (pathWire, ch) := ch.fresh
  let reqs0 : Requests := {}
  let n64 := n.toUInt64
  let layers := 2 * n64
  let (msgReqs, reqs) := reqs0.take layers
  let (pathReqs, reqs) := reqs.take (LEVELS.toUInt64 * layers)
  let mut tables : Array Ir.Table := #[]

  let (chains, chainsTbl, ch, reqs) ← buildChains "xmss chains" xmssChainSpec shared ch reqs layers
  tables := tables.push chainsTbl

  let (sponge, spongeTbl, ch, reqs) ← buildSponge shared ch reqs {
    name := "xmss leaf"
    groups := layers
    header := #[.pulled, .pulled, .pulled, .constant 0]
    items := V
    itemChannel := chains.tip
    itemStride := GROUP.toUInt64
    itemOffset := fun i => ChainsInfo.tipExponent xmssChainSpec 0 i
    free := 0
    wideDigest := false
    extend := none
  }
  tables := tables.push spongeTbl

  let (_, sigTbl) ← TB.run "xmss sig" n64 shared.cmap
    (xmssSigBody n64 claimCh msgReqs pathStart pathWire chains sponge)
  tables := tables.push sigTbl

  let pathRows := LEVELS.toUInt64 * layers
  let (_, pathTbl) ← TB.run "xmss path" pathRows shared.cmap
    (xmssPathBody pathRows pathReqs pathStart pathWire sponge)
  tables := tables.push pathTbl

  let (claimsInfo, claimsTbl, _ch, reqs) ← buildClaimList shared ch claimCh reqs n64
  tables := tables.push claimsTbl

  let parts := #[.list claimsInfo.finalRequest, .constant emptyListDigest, .constant #[0, 0, 0, 0]]
  let (_, stmtTbl, _reqs) ← buildStatement shared reqs parts
  tables := tables.push stmtTbl

  let calls := CALLS_PER_SIGNATURE * n64 + claimsInfo.blocks + 1
  return {
    name := s!"leanXMSS aggregation, {n} signatures"
    publicChannel := shared.publicId
    keccakChannels := shared.keccak
    keccakRows := calls
    tables := tables
  }

end LeanCircuit.Circuits.Xmss
