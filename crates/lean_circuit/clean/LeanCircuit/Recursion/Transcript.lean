/-
  LeanCircuit.Recursion.Transcript

  Clean/Lean recursive Fiat-Shamir duplex transcript and Merkle verifier builder,
  mirroring `crates/lean_circuit/src/recursion/transcript.rs` in shape-building mode.
-/

module

public import LeanCircuit.Recursion.Builder

@[expose] public section

namespace LeanCircuit.Recursion.Transcript

open LeanCircuit
open LeanCircuit.Recursion.Builder

def DS_OBSERVE : UInt64 := 1
def DS_POW_NONCE : UInt64 := 4
def RATE_SCALARS : Nat := 4

inductive Pending where
  | value (v : Var)
  | nonce
deriving Inhabited

structure Query where
  position : Var
  bits : Array Var
deriving Inhabited

structure TxState where
  pending : Array Pending
  prev : Call
  ground : Option Var
  active : Option Var
deriving Inhabited

/-- Start a sponge whose 32-byte IV and 32-byte public input arrive as pairs of `E` wires (`INIT_WIRE`). -/
def fromWires (iv pi : Array Var) : BuildM TxState := do
  let k ← kindIdx .initWire
  let row ← allocRow k
  let inputs : Array Var := #[iv[0]!, iv[1]!, pi[0]!, pi[1]!]
  for s in [:4] do
    let w ← wireOf inputs[s]!
    readWire w k row (IW_ID + s)
  let call ← keccakCall
  setReg k row IW_REQ (idWord call.exponent)
  return { pending := #[], prev := call, ground := none, active := none }

def resume (prev : Call) (active : Option Var) : TxState :=
  { pending := #[], prev := prev, ground := none, active := active }

def setActive (tx : TxState) (act : Var) : TxState :=
  { tx with active := some act }

def assertEqTx (tx : TxState) (a b : Var) : BuildM Unit :=
  match tx.active with
  | none => assertEq a b
  | some act => assertEqIf act a b

def assertNonzeroTx (tx : TxState) (v : Var) : BuildM Unit :=
  match tx.active with
  | none => assertNonzero v
  | some act => assertNonzeroIf act v

/-- Duplicate the nine carried capacity lanes onto four fresh request IDs via `CAP_DUP`. -/
def forkCapForRates (tx : TxState) : BuildM (Array Call) := do
  let k ← kindIdx .capDup
  let row ← allocRow k
  setReg k row CD_PREV (idWord tx.prev.exponent)
  let base ← takeRequests 4
  let mut calls : Array Call := Array.mkEmpty 4
  for r in [:4] do
    let exp := base + r.toUInt64
    setReg k row (CD_OUT + r) (idWord exp)
    calls := calls.push { exponent := exp }
  return calls

def duplex (tx : TxState) (isGrind : Bool) (bits : Nat) : BuildM (TxState × Var) := do
  let gated := isGrind && tx.active.isSome
  let kind := match isGrind, gated with
    | false, _ => Kind.sponge
    | true, false => Kind.grind
    | true, true => Kind.grindGated
  let k ← kindIdx kind
  let row ← allocRow k
  for s in [:tx.pending.size] do
    let tag ← match tx.pending[s]! with
      | .value v =>
        bindWire v k row s.toUInt64 (some (SP_PUSH + s))
        pure DS_OBSERVE
      | .nonce => pure DS_POW_NONCE
    setReg k row (SP_USED + s) 1
    setReg k row (SP_TAG + s) tag
  setReg k row SP_PREV (idWord tx.prev.exponent)
  let call ← keccakCall
  setReg k row SP_REQ (idWord call.exponent)
  if isGrind then
    for i in [:64] do
      setReg k row (GR_MASK + i) (if i < bits then 1 else 0)
    if gated then
      let act := tx.active.get!
      let w ← wireOf act
      readWire w k row GR_ACT_ID
  let challenge ← produce k row 4 (some SP_PUSH_OUT)
  return ({ tx with pending := #[], prev := call }, challenge)

def nextScalar (tx : TxState) : BuildM (TxState × Var) := do
  let mut tx := tx
  if tx.pending.size == RATE_SCALARS then
    let (tx', _) ← duplex tx false 0
    tx := tx'
  let v ← unbound
  return ({ tx with pending := tx.pending.push (.value v) }, v)

def nextScalars (tx : TxState) (count : Nat) : BuildM (TxState × Array Var) := do
  let mut tx := tx
  let mut out : Array Var := Array.mkEmpty count
  for _ in [:count] do
    let (tx', v) ← nextScalar tx
    tx := tx'
    out := out.push v
  return (tx, out)

def observeVar (tx : TxState) (v : Var) : BuildM TxState := do
  let (tx, absorbed) ← nextScalar tx
  assertEq absorbed v
  return tx

def sample (tx : TxState) : BuildM (TxState × Var) := do
  if let some v := tx.ground then
    return ({ tx with ground := none }, v)
  duplex tx false 0

def samples (tx : TxState) (count : Nat) : BuildM (TxState × Array Var) := do
  let mut tx := tx
  let mut out : Array Var := Array.mkEmpty count
  for _ in [:count] do
    let (tx', v) ← sample tx
    tx := tx'
    out := out.push v
  return (tx, out)

def grind (tx : TxState) (bits : Nat) : BuildM TxState := do
  if bits == 0 then
    return tx
  let mut tx := tx
  if tx.pending.size == RATE_SCALARS then
    let (tx', _) ← duplex tx false 0
    tx := tx'
  tx := { tx with pending := tx.pending.push .nonce }
  let (tx', ch) ← duplex tx true bits
  return { tx' with ground := some ch }

def sampleQueries (tx : TxState) (depth count : Nat) : BuildM (TxState × Array Query) := do
  let chunks := 128 / depth
  let mut tx := tx
  let mut out : Array Query := Array.mkEmpty count
  while out.size < count do
    let (tx', smp) ← sample tx
    tx := tx'
    let k ← kindIdx (.bits depth)
    let row ← allocRow k
    let w ← wireOf smp
    readWire w k row BT_ID
    let takeChunks := min chunks (count - out.size)
    for chunk in [:takeChunks] do
      let position ← produce k row chunk.toUInt64 (some (BT_CHUNK + chunk))
      let mut bits : Array Var := Array.mkEmpty depth
      for i in [:depth] do
        let j := chunk * depth + i
        let bit ← produce k row (chunks + j).toUInt64 (some (BT_CHUNK + chunks + j))
        bits := bits.push bit
      out := out.push { position := position, bits := bits }
  return (tx, out)

/-- Read the four 64-bit digest lanes of a Keccak `call` via `ROOT_GATED`. -/
def digestOfCall (call : Call) : BuildM (Array Var) := do
  let k ← kindIdx .rootGated
  let row ← allocRow k
  setReg k row MR_CHILD (idWord call.exponent)
  let mut out : Array Var := Array.mkEmpty 4
  for l in [:4] do
    let v ← produce k row l.toUInt64 (some (MR_PUSH + l))
    out := out.push v
  return out

/-- Keccak-256 of `nWords` leaf words via `LEAF` rows. -/
def hashLeaf (nWords : Nat) : BuildM (Array Var × Call) := do
  let blocks := nWords / Compile.RATE_LANES + 1
  let tail := nWords - (blocks - 1) * Compile.RATE_LANES
  let k ← kindIdx .leaf
  let mut out : Array Var := Array.mkEmpty nWords
  let mut prev : Option Call := none
  for block in [:blocks] do
    let row ← allocRow k
    for l in [:Compile.RATE_LANES] do
      let i := block * Compile.RATE_LANES + l
      if i < nWords then
        let v ← produce k row l.toUInt64 (some (LF_PUSH + l))
        out := out.push v
      else
        let pad : UInt64 :=
          (if l == tail then Compile.PAD_FIRST else 0) |||
          (if l == Compile.RATE_LANES - 1 then Compile.PAD_LAST else 0)
        setReg k row (LF_IS_PAD + l) 1
        setReg k row (LF_PAD + l) pad
    if let some c := prev then
      setReg k row LF_HAS_PREV 1
      setReg k row LF_PREV (idWord c.exponent)
    let call ← keccakCall
    setReg k row LF_REQ (idWord call.exponent)
    prev := some call
  return (out, prev.get!)

def merkleLevel (node : Call) (bit : Var) : BuildM Call := do
  let k ← kindIdx .merkle
  let row ← allocRow k
  let w ← wireOf bit
  readWire w k row MK_BIT
  let call ← keccakCall
  setReg k row MK_REQ (idWord call.exponent)
  setReg k row MK_CHILD (idWord node.exponent)
  return call

def merkle (tx : TxState) (root0 root1 : Var) (queries : Array Query) (words : Nat) : BuildM (Array (Array Var)) := do
  let r0 ← toWire root0
  let r1 ← toWire root1
  let mut out : Array (Array Var) := Array.mkEmpty queries.size
  for q in queries do
    let (leaf, node0) ← hashLeaf words
    let mut node := node0
    for level in [:q.bits.size] do
      node ← merkleLevel node q.bits[level]!
    match tx.active with
    | some act =>
      let topLanes ← digestOfCall node
      let top0 := Var.add topLanes[0]! (topLanes[1]!.scale E.y)
      let top1 := Var.add topLanes[2]! (topLanes[3]!.scale E.y)
      assertEqIf act top0 r0
      assertEqIf act top1 r1
    | none =>
      let k ← kindIdx .root
      let row ← allocRow k
      setReg k row MR_CHILD (idWord node.exponent)
      let w0 ← wireOf r0
      readWire w0 k row MR_ID
      let w1 ← wireOf r1
      readWire w1 k row (MR_ID + 1)
    out := out.push leaf
  return out

end LeanCircuit.Recursion.Transcript
