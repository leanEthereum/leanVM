/-
  LeanCircuit.Circuits.Common

  Shared Clean circuit builders for leanXMSS, leanSPHINCS, and LeanDA:
  `ClaimList`, `Statement`, `Chains` (WOTS+C w = 2), and two-block `Sponge`,
  matching `crates/lean_circuit/src/programs/{common,gadgets}.rs`.
-/

module

public import LeanCircuit.Compile
public import LeanCircuit.Keccak

@[expose] public section

namespace LeanCircuit.Circuits.Common

open LeanCircuit.Compile

def CLAIM_LANES : Nat := 8
def GROUP : Nat := 64
def POSITIONS : Nat := 4
def SPONGE_LANES : Nat := 2 * RATE_LANES

/-- Disjoint ranges of Keccak request exponents, starting at 1. -/
structure Requests where
  next : UInt64 := 1
deriving Repr, Inhabited

def Requests.take (r : Requests) (count : UInt64) : UInt64 × Requests :=
  (r.next, { next := r.next + count })

def rowIds (base stride : UInt64) (bits : Nat) : Ir.Structure :=
  Ir.Structure.gpowIndex base stride bits

def highSteps (shift : Nat) (stride : UInt64) (bits : Nat) : Array UInt64 :=
  (Array.range bits).map fun i => if i < shift then 0 else stride <<< (i - shift).toUInt64

def statementSeed : Array UInt64 :=
  Keccak.keccak256Lanes "leanCircuit statement v1".toUTF8

def emptyListDigest : Array UInt64 :=
  Keccak.keccak256Lanes ByteArray.empty

structure SharedChannels where
  publicId : UInt64
  keccak : Ir.KeccakChannels
deriving Repr, Inhabited

def SharedChannels.fresh (c : Ir.Channels) : SharedChannels × Ir.Channels :=
  let (pubId, c) := c.fresh
  let (kc, c) := c.freshKeccak
  ({ publicId := pubId, keccak := kc }, c)

def SharedChannels.cmap (s : SharedChannels) : ChannelMap :=
  standardChannelMap s.publicId s.keccak

/-! ## ClaimList sponge table -/

structure ClaimListInfo where
  claims : UInt64
  blocks : UInt64
  requests : UInt64
deriving Repr, Inhabited

def ClaimListInfo.finalRequest (cl : ClaimListInfo) : UInt64 :=
  cl.requests + cl.blocks - 1

def buildClaimList
    (shared : SharedChannels)
    (ch : Ir.Channels)
    (claimChannel : UInt64)
    (reqs : Requests)
    (claims : UInt64) : Except String (ClaimListInfo × Ir.Table × Ir.Channels × Requests) := do
  let stream := CLAIM_LANES.toUInt64 * claims
  let blocks := (8 * stream) / 136 + 1
  let (base, reqs) := reqs.take blocks
  let (wire, ch) := ch.fresh
  let bits := Ir.log2Ceil blocks
  let (_, tbl) ← TB.run "claim list" blocks shared.cmap do
    let message ← TB.committedArray "m" RATE_LANES
    let next ← TB.committedArray "next" 7
    let state ← TB.committedArray "state" STATE_LANES
    let notFirst ← TB.structureCol "not first" (Ir.Structure.notFirst bits)
    let last ← TB.structureCol "last" (Ir.Structure.pattern (blocks - 1) bits)
    let first ← TB.structureCol "first" (Ir.Structure.pattern 0 bits)
    let notLast ← TB.structureCol "not last" (Ir.Structure.lessThan (blocks - 1) bits)

    for lane in state do
      TB.constrain (first * lane)

    let endIdx := (stream - 17 * (blocks - 1)).toNat
    for l in [endIdx : RATE_LANES] do
      let fPad : UInt64 := if l == endIdx then PAD_FIRST else 0
      let pad : UInt64 := fPad ||| (if l == RATE_LANES - 1 then PAD_LAST else 0)
      TB.constrain (last * (message[l]! + constWord pad))

    let ids ← TB.structureCol "id" (Ir.Structure.gpowIndex 0 1 bits)
    let nextIds ← TB.structureCol "next id" (Ir.Structure.gpowIndex 1 1 bits)
    TB.flush .push (#[constWord wire, nextIds] ++ next) (some notLast)
    TB.flush .pull (#[constWord wire, ids] ++ message.extract 0 7) (some notFirst)

    let req ← TB.structureCol "req" (rowIds base 1 bits)
    let prevReq ← TB.structureCol "previous req" (rowIds (base - 1) 1 bits)
    let input := (Array.range STATE_LANES).map fun l =>
      if l < RATE_LANES then state[l]! + message[l]! else state[l]!
    TB.emit (keccakInputs req input none)
    TB.emit (keccakOutputs prevReq (.full state) (some notFirst))

    let extended := message ++ next
    for cls in [:8] do
      if bits < 3 && cls >= (1 <<< bits) then
        continue
      let selector := Ir.Structure.pattern cls.toUInt64 (min 3 bits)
      let firstClaim := (17 * cls + 7) / 8
      let lastClaim := (17 * cls + 16) / 8
      for within in [firstClaim : lastClaim + 1] do
        let offset := 8 * within - 17 * cls
        let rem := if claims.toNat >= within then claims.toNat - within else 0
        let periods := (rem + 16) / 17
        let maxRows := min (8 * periods) (1 <<< bits)
        let gateSt := Ir.Structure.times selector (Ir.Structure.lessThan maxRows.toUInt64 bits)
        if gateSt.allZero bits then
          continue
        let gate ← TB.structureCol s!"claim gate {cls}.{within}" gateSt
        let steps := (Array.range bits).map fun i =>
          if i < 3 then (0 : UInt64) else (17 : UInt64) <<< (i - 3).toUInt64
        let id ← TB.structureCol s!"claim id {cls}.{within}" (Ir.Structure.gpowAffine within.toUInt64 steps)
        let coords := #[constWord claimChannel, id] ++ extended.extract offset (offset + CLAIM_LANES)
        TB.flush .push coords (some gate)
  return ({ claims := claims, blocks := blocks, requests := base }, tbl, ch, reqs)

/-! ## Statement table -/

inductive StatementPart where
  | constant (lanes : Array UInt64)
  | list (req : UInt64)
deriving Repr, Inhabited

def buildStatement
    (shared : SharedChannels)
    (reqs : Requests)
    (parts : Array StatementPart) : Except String (UInt64 × Ir.Table × Requests) := do
  let (request, reqs) := reqs.take 1
  let (_, tbl) ← TB.run "statement" 1 shared.cmap do
    let output ← TB.committedArray "statement" 16
    TB.emit (Channel.pull publicChan #v[output[0]!, output[1]!, output[2]!, output[3]!])
    let mut message : Array (Expression K) := statementSeed.map constWord
    for p in [:parts.size] do
      match parts[p]! with
      | .constant ls =>
        for l in ls do
          message := message.push (constWord l)
      | .list listReq =>
        let digest ← TB.committedArray s!"digest {p}" 16
        TB.emit (keccakOutputs (constWord (gpowWord listReq)) (.wide digest) none)
        for i in [:4] do
          message := message.push digest[i]!
    let reqExpr := constWord (gpowWord request)
    TB.emit (keccakCall reqExpr (oneBlockExpr message) (.wide output) none)
  return (request, tbl, reqs)

/-! ## WOTS+C Chains gadget (`w = 2`) -/

structure ChainSchemeSpec where
  keyLanes : Nat
  targetSum : UInt64
  chainOfRow : Nat → Option Nat
  tag : Nat → UInt64
  message : Array (Expression K) → Expression K → Nat → Expression K → Expression K → Array (Expression K)

structure ChainsInfo where
  requests : UInt64
  wire : UInt64
  tip : UInt64
  target : UInt64
deriving Repr, Inhabited

def ChainsInfo.wireExponents (group : UInt64) : UInt64 × UInt64 :=
  (65 * group, 65 * group + 64)

def ChainsInfo.startTuple (ci : ChainsInfo) (id : Expression K) (key : Array (Expression K)) : Array (Expression K) :=
  #[constWord ci.wire, id, constWord 1, constWord 0, constWord 0] ++ key

def ChainsInfo.endTuple (ci : ChainsInfo) (id : Expression K) (enc0 enc1 : Expression K)
    (key : Array (Expression K)) : Array (Expression K) :=
  #[constWord ci.wire, id, constWord (gpowWord ci.target), enc0, enc1] ++ key

def ChainsInfo.tipExponent (spec : ChainSchemeSpec) (group : UInt64) (chain : Nat) : UInt64 := Id.run do
  for k in [:GROUP] do
    if spec.chainOfRow k == some chain then
      return GROUP.toUInt64 * group + k.toUInt64
  return 0

def buildChains
    (name : String)
    (spec : ChainSchemeSpec)
    (shared : SharedChannels)
    (ch : Ir.Channels)
    (reqs : Requests)
    (groups : UInt64) : Except String (ChainsInfo × Ir.Table × Ir.Channels × Requests) := do
  let rows := GROUP.toUInt64 * groups
  let (base, reqs) := reqs.take (3 * rows)
  let (wire, ch) := ch.fresh
  let (tip, ch) := ch.fresh
  let bits := Ir.log2Ceil rows
  let idle : Nat := Id.run do
    let mut n := 0
    for k in [:GROUP] do
      if (spec.chainOfRow k).isNone then
        n := n + 1
    return n
  let (_, tbl) ← TB.run name rows shared.cmap do
    let mut key : Array (Expression K) := Array.mkEmpty spec.keyLanes
    for l in [:spec.keyLanes] do
      key := key.push (← TB.committed s!"key {l}")
    let mut code : Array (Expression K) := Array.mkEmpty 3
    for s in [:3] do
      code := code.push (← TB.boolean s!"code {s}")
    let mut values : Array (Array (Expression K)) := Array.mkEmpty POSITIONS
    for s in [:POSITIONS] do
      values := values.push (← TB.committedArray s!"v{s}" 2)
    let product ← TB.committed "product"
    let acc ← TB.committedArray "acc" 2

    let mkClass (f : Nat → UInt64) : Ir.Structure :=
      Ir.Structure.byLowBits ((Array.range GROUP).map f)
    let activeFn (k : Nat) : UInt64 := if (spec.chainOfRow k).isSome then 1 else 0
    let highFn (k : Nat) : UInt64 := if k < GROUP / 2 then 1 else 0
    let act ← TB.structureCol "active" (mkClass activeFn)
    let tag ← TB.structureCol "tag" (mkClass fun k =>
      match spec.chainOfRow k with | some c => spec.tag c | none => 0)
    let highS ← TB.structureCol "high" (mkClass highFn)
    let highAct ← TB.structureCol "high active" (mkClass fun k => highFn k * activeFn k)
    let lowAct ← TB.structureCol "low active" (mkClass fun k => (1 - highFn k) * activeFn k)

    -- Thermometer code monotonicity and idle zeroing.
    TB.constrain (code[0]! * (code[1]! + constWord 1))
    TB.constrain (code[1]! * (code[2]! + constWord 1))
    for g in code do
      TB.constrain ((act + constWord 1) * g)

    let low := constWord 1 + code[0]! + code[1]! + code[2]!
    let digit := low + (constWord 1 + code[1]!) * constWord 2
    let gDigit := constWord (gpowWord 3)
      + code[2]! * constWord (gpowWord 3 ^^^ gpowWord 2)
      + code[1]! * constWord (gpowWord 2 ^^^ gpowWord 1)
      + code[0]! * constWord (gpowWord 1 ^^^ gpowWord 0)
    let x2Plus1 : UInt64 := 4 ^^^ 1
    let accHigh := acc[1]! + highS * (acc[1]! * constWord x2Plus1) + highAct * digit
    let lowS := constWord 1 + highS
    let accLow := acc[0]! + lowS * (acc[0]! * constWord x2Plus1) + lowAct * digit

    let skip := (Array.range bits).map fun k =>
      ((1 : UInt64) <<< k.toUInt64) + (if k >= 6 then ((1 : UInt64) <<< (k - 6).toUInt64) else 0)
    let id ← TB.structureCol "id" (rowIds 0 1 bits)
    let wireId ← TB.structureCol "wire id" (Ir.Structure.gpowAffine 0 skip)
    let nextWireId ← TB.structureCol "next wire id" (Ir.Structure.gpowAffine 1 skip)
    TB.pull (#[constWord wire, wireId, product, acc[0]!, acc[1]!] ++ key)
    TB.push (#[constWord wire, nextWireId, product * gDigit, accLow, accHigh] ++ key)
    TB.flush .push #[constWord tip, id, (values[3]!)[0]!, (values[3]!)[1]!] (some act)

    for s in [:POSITIONS - 1] do
      let req ← TB.structureCol s!"step req {s}" (rowIds (base + s.toUInt64) 3 bits)
      let vs := values[s]!
      let msg := spec.message key tag s vs[0]! vs[1]!
      let input := oneBlockExpr msg
      TB.emit (keccakCall req input (.digest16 values[s + 1]!) (some code[s]!))

  return ({
    requests := base
    wire := wire
    tip := tip
    target := spec.targetSum + 3 * idle.toUInt64
  }, tbl, ch, reqs)

/-! ## Two-block Sponge gadget -/

inductive HeaderLane where
  | pulled
  | constant (c : UInt64)
deriving Repr, Inhabited

structure SpongeShape where
  name : String
  groups : UInt64
  header : Array HeaderLane
  items : Nat
  itemChannel : UInt64
  itemStride : UInt64
  itemOffset : Nat → UInt64
  free : Nat
  wideDigest : Bool
  extend : Option (Array (Expression K) → Nat → TB Unit) := none

structure SpongeInfo where
  requests : UInt64
  rows : Nat
  headerChannel : UInt64
deriving Repr, Inhabited

def SpongeInfo.digestRequest (sp : SpongeInfo) (group : UInt64) : UInt64 :=
  sp.requests + 2 * (sp.rows.toUInt64 * group + sp.rows.toUInt64 - 1) + 1

def SpongeInfo.digestRequests (sp : SpongeInfo) : UInt64 × UInt64 :=
  (sp.digestRequest 0, 2 * sp.rows.toUInt64)

def buildSponge
    (shared : SharedChannels)
    (ch : Ir.Channels)
    (reqs : Requests)
    (shape : SpongeShape) : Except String (SpongeInfo × Ir.Table × Ir.Channels × Requests) := do
  let stream := shape.header.size + 2 * shape.items + shape.free
  let blocks := (8 * stream + 1 + 8 * RATE_LANES - 1) / (8 * RATE_LANES)
  let rows := blocks / 2
  let rowBits := Ir.log2Ceil rows.toUInt64
  let totalRows := rows.toUInt64 * shape.groups
  let (base, reqs) := reqs.take (2 * totalRows)
  let (headerChannel, ch) := ch.fresh
  let bits := Ir.log2Ceil totalRows

  let (_, tbl) ← TB.run shape.name totalRows shared.cmap do
    let mut message : Array (Expression K) := Array.mkEmpty SPONGE_LANES
    for l in [:SPONGE_LANES] do
      message := message.push (← TB.committed s!"m{l}")
    let state ← TB.committedArray "state" STATE_LANES
    let middle ← TB.committedArray "middle" STATE_LANES
    let activeRows := Ir.Structure.lessThan totalRows bits
    let cls (b : Nat) : Ir.Structure := Ir.Structure.pattern b.toUInt64 rowBits
    let first ← TB.structureCol "first" (cls 0)
    let notFirst ← TB.structureCol "not first" (Ir.Structure.add (Ir.Structure.constant 1) (cls 0))
    for lane in state do
      TB.constrain (first * lane)

    let groupId ← TB.structureCol "group id" (Ir.Structure.gpowAffine 0 (highSteps rowBits 1 bits))
    let mut pulled : Array (Expression K) := #[constWord headerChannel, groupId]
    for l in [:shape.header.size] do
      match shape.header[l]! with
      | .pulled => pulled := pulled.push message[l]!
      | .constant c => TB.constrain (first * (message[l]! + constWord c))
    if pulled.size > 2 then
      TB.flush .pull pulled (some first)

    let total := blocks * RATE_LANES
    for b in [:rows] do
      let mut padding : Array (Nat × UInt64) := #[]
      for l in [:SPONGE_LANES] do
        let atPos := SPONGE_LANES * b + l
        if atPos >= stream then
          let fPad : UInt64 := if atPos == stream then PAD_FIRST else 0
          let lPad : UInt64 := if atPos == total - 1 then PAD_LAST else 0
          padding := padding.push (l, fPad ||| lPad)
      if !padding.isEmpty then
        let sel ← TB.structureCol s!"padding row {b}" (Ir.Structure.times (cls b) activeRows)
        for (l, pad) in padding do
          TB.constrain (sel * (message[l]! + constWord pad))

    let headerCells := shape.header.size / 2
    for k in [:RATE_LANES] do
      let itemAt (b : Nat) : Option Nat :=
        let pos := RATE_LANES * b + k
        if pos >= headerCells && pos - headerCells < shape.items then
          some (pos - headerCells)
        else
          none
      let valid := (Array.range rows).map fun b => if (itemAt b).isSome then (1 : UInt64) else 0
      if valid.all (· == 0) then
        continue
      let offsets := (Array.range rows).map fun b =>
        gpowWord (match itemAt b with | some i => shape.itemOffset i | none => 0)
      let gate ← TB.structureCol s!"item gate {k}" (Ir.Structure.byLowBits valid)
      let idSt := Ir.Structure.times
        (Ir.Structure.gpowAffine 0 (highSteps rowBits shape.itemStride bits))
        (Ir.Structure.byLowBits offsets)
      let id ← TB.structureCol s!"item id {k}" idSt
      let tuple := #[constWord shape.itemChannel, id, message[2 * k]!, message[2 * k + 1]!]
      TB.flush .pull tuple (some gate)

    let absorb (st : Array (Expression K)) (m : Array (Expression K)) : Array (Expression K) :=
      (Array.range STATE_LANES).map fun l =>
        if h : l < m.size then st[l]! + m[l] else st[l]!

    let reqA ← TB.structureCol "req a" (rowIds base 2 bits)
    let reqB ← TB.structureCol "req b" (rowIds (base + 1) 2 bits)
    let reqPrev ← TB.structureCol "req previous b" (rowIds (base - 1) 2 bits)
    TB.emit (keccakCall reqA (absorb state (message.extract 0 RATE_LANES)) (.full middle) none)
    TB.emit (keccakInputs reqB (absorb middle (message.extract RATE_LANES SPONGE_LANES)) none)
    TB.emit (keccakOutputs reqPrev (.full state) (some notFirst))

    if let some ext := shape.extend then
      ext message bits

  return ({ requests := base, rows := rows, headerChannel := headerChannel }, tbl, ch, reqs)

end LeanCircuit.Circuits.Common
