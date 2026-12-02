/-
  LeanCircuit.Compile

  Compiles Clean `Circuit K` programs (expressions, assertions, and typed channel interactions)
  directly into `LeanCircuit.Ir.Table` values targeting `verifier::circuit::Circuit`.
-/

module

public import Clean.Circuit.Basic
public import LeanCircuit.Ir

@[expose] public section

namespace LeanCircuit.Compile

/-- Compile a Clean `Expression K` into a canonical degree-at-most-two `Ir.Expr`. -/
def compileExpr : Expression K → Except String Ir.Expr
  | .const c => .ok (Ir.Expr.const c.toUInt64)
  | .var ⟨i⟩ => .ok (Ir.Expr.col i)
  | .add a b => do
    let ea ← compileExpr a
    let eb ← compileExpr b
    return Ir.Expr.add ea eb
  | .mul a b => do
    let ea ← compileExpr a
    let eb ← compileExpr b
    Ir.Expr.mul ea eb

/-- Map from Clean channel names to leanCircuit channel constants in `K`. -/
abbrev ChannelMap := List (String × UInt64)

def lookupChannel (cmap : ChannelMap) (name : String) : Except String UInt64 :=
  match cmap.find? (fun p => p.1 == name) with
  | some (_, id) => .ok id
  | none => .error s!"unmapped Clean channel '{name}'"

/-- Extract a leanCircuit flush gate from a Clean interaction's multiplicity expression. -/
def extractGate : Expression K → Except String (Option Nat)
  | .const c =>
    if c.toUInt64 == 1 then .ok none
    else .error s!"unsupported constant interaction multiplicity {c.toUInt64}"
  | .var ⟨g⟩ => .ok (some g)
  | _ => .error "interaction multiplicity must be constant 1 or a single boolean column variable"

/-- Convert a Clean channel direction to a leanCircuit flush direction. -/
def compileDirection : Channel.Direction → Ir.Direction
  | .push => .push
  | .pull => .pull

/-- Compile a Clean `AbstractInteraction K` into a leanCircuit `Ir.Flush`. -/
def compileInteraction (cmap : ChannelMap) (i : AbstractInteraction K) : Except String Ir.Flush := do
  let gate ← extractGate i.mult
  let chan ← if i.channel.name != "dynamic" then do
      let chanId ← lookupChannel cmap i.channel.name
      pure [Ir.Expr.const chanId]
    else pure []
  let msg ← i.msg.toList.mapM compileExpr
  return {
    direction := compileDirection i.direction
    gate := gate
    label := i.channel.name
    coords := (chan ++ msg).toArray
  }

/-- Map standard Clean channel names to symbolic `Ir.ChannelTag`s for parameterized table blueprints. -/
def lookupChannelTag : String → Except String Ir.ChannelTag
  | "dynamic" => .ok .raw
  | "wire" => .ok .wire
  | "keccak_in_0" => .ok .keccakIn0
  | "keccak_in_1" => .ok .keccakIn1
  | "keccak_out_0" => .ok .keccakOut0
  | "keccak_out_1" => .ok .keccakOut1
  | "keccak_out_2" => .ok .keccakOut2
  | "claim_start" => .ok .claimStart
  | "claim_carry" => .ok .claimCarry
  | "claim_done" => .ok .claimDone
  | "claim_pool" => .ok .claimPool
  | other => .error s!"unmapped Clean blueprint channel '{other}'"

/-- Compile a Clean `AbstractInteraction K` into a parameterized `Ir.BlueprintFlush`. -/
def compileBlueprintInteraction (i : AbstractInteraction K) : Except String Ir.BlueprintFlush := do
  let tag ← lookupChannelTag i.channel.name
  let gate ← extractGate i.mult
  let mut coords : Array Ir.Expr := #[]
  for expr in i.msg.toArray do
    let compiled ← compileExpr expr
    coords := coords.push compiled
  return {
    direction := compileDirection i.direction
    gate := gate
    label := i.channel.name
    channel := tag
    coords := coords
  }

/--
Compile a Clean `Circuit K Unit` row body into a parameterized `Ir.TableBlueprint`.
-/
def compileCleanBlueprint
    (name : String)
    (width : Nat)
    (body : Circuit K Unit) : Except String Ir.TableBlueprint := do
  let (_, ops) := body width
  let flat := Operations.toFlat ops
  let mut constraints : Array Ir.Expr := #[]
  let mut flushes : Array Ir.BlueprintFlush := #[]
  for op in flat do
    match op with
    | .assert e =>
      let compiled ← compileExpr e
      if !compiled.terms.isEmpty then
        constraints := constraints.push compiled
    | .interact i =>
      let fl ← compileBlueprintInteraction i
      flushes := flushes.push fl
    | .witness _ _ => pure ()
    | .lookup _ => throw "Clean lookups are not directly supported; express them as channel interactions"
  return {
    name := name
    width := width
    constraints := constraints
    flushes := flushes
  }

/-- Compile one flat operation of a row body onto the constraints and flushes so far. -/
def compileFlatOp (cmap : ChannelMap) (acc : Array Ir.Expr × Array Ir.Flush) :
    FlatOperation K → Except String (Array Ir.Expr × Array Ir.Flush)
  | .assert e => do
    let compiled ← compileExpr e
    return (if compiled.terms.isEmpty then acc.1 else acc.1.push compiled, acc.2)
  | .interact i => do
    let fl ← compileInteraction cmap i
    return (acc.1, acc.2.push fl)
  | .witness _ _ => pure acc
  | .lookup _ => throw "Clean lookups are not directly supported; express them as channel interactions"

/--
Compile a Clean `Circuit K Unit` row body into an `Ir.Table`.

Variables `0 .. columns.size - 1` correspond to `columns` in order.
Every Clean `assertZero e` becomes a degree-two constraint, and every Clean channel interaction
(`Channel.push`, `Channel.pull`, `Channel.pushIf`, `Channel.pullIf`) becomes a bus flush.
Automatically appends the padding-row indicator column and pins committed flush gates on padding rows
when `rows < 2^logHeight`, matching `verifier::circuit::TableBuilder::build`.
-/
def compileCleanTable
    (name : String)
    (rows : UInt64)
    (logHeight : Nat)
    (columns : Array Ir.Column)
    (cmap : ChannelMap)
    (body : Circuit K Unit) : Except String Ir.Table := do
  let (_, ops) := body columns.size
  let (constraints, flushes) ← (Operations.toFlat ops).foldlM (compileFlatOp cmap) (#[], #[])
  -- Match `TableBuilder::build`: pin committed flush gates to zero on padding rows.
  let mut commGates : Array Nat := #[]
  for fl in flushes do
    if let some g := fl.gate then
      if h : g < columns.size then
        match columns[g].kind with
        | .committed _ =>
          if !commGates.contains g then
            commGates := commGates.push g
        | .structure _ => pure ()
  let sortedGates := commGates.qsort (· < ·)
  let padded := !sortedGates.isEmpty && rows < ((1 : UInt64) <<< logHeight.toUInt64)
  let padCol : Ir.Column :=
    { name := "padding row", kind := .structure (Ir.Structure.paddingIndicator rows logHeight) }
  let cols := if padded then columns.push padCol else columns
  let constraints ← if padded then
      sortedGates.foldlM (fun cs g => do
        let prod ← Ir.Expr.mul (Ir.Expr.col columns.size) (Ir.Expr.col g)
        return if prod.terms.isEmpty then cs else cs.push prod) constraints
    else pure constraints
  return {
    name := name
    rows := rows
    logHeight := logHeight
    columns := cols
    constraints := constraints
    flushes := flushes
  }

/-- Clean variable expression for table column `idx`. -/
def colVar (idx : Nat) : Expression K := .var ⟨idx⟩

/-- Clean constant expression from a `UInt64` word in `K`. -/
def constWord (w : UInt64) : Expression K := .const (K.ofUInt64 w)

/-- Helper to create a typed Clean channel over `Vector · n` for bus compilation. -/
def vecChannel (name : String) (arity : Nat)
    (guarantees : Vector K arity → ProverData K → Prop := fun _ _ => True) :
    Channel K (fields arity) where
  name := name
  Guarantees := guarantees

/-- Standard Clean channels corresponding to `verifier::circuit::KeccakChannels` and recursion buses. -/
def keccakIn0Chan : Channel K (fields 15) := vecChannel "keccak_in_0" 15
def keccakIn1Chan : Channel K (fields 12) := vecChannel "keccak_in_1" 12
def keccakOut0Chan : Channel K (fields 3) := vecChannel "keccak_out_0" 3
def keccakOut1Chan : Channel K (fields 15) := vecChannel "keccak_out_1" 15
def keccakOut2Chan : Channel K (fields 10) := vecChannel "keccak_out_2" 10
def publicChan : Channel K (fields 4) := vecChannel "public" 4
def wireChan : Channel K (fields 3) := vecChannel "wire" 3
def claimStartChan : Channel K (fields 4) := vecChannel "claim_start" 4
def claimCarryChan : Channel K (fields 14) := vecChannel "claim_carry" 14
def claimDoneChan : Channel K (fields 5) := vecChannel "claim_done" 5
def claimPoolChan : Channel K (fields 9) := vecChannel "claim_pool" 9
def dynamicChan (arity : Nat) : Channel K (fields arity) := vecChannel "dynamic" arity

/-- Register the standard Keccak and public channels in a `ChannelMap`. -/
def standardChannelMap (publicId : UInt64) (kc : Ir.KeccakChannels) : ChannelMap :=
  [ ("public", publicId)
  , ("keccak_in_0", kc.in0)
  , ("keccak_in_1", kc.in1)
  , ("keccak_out_0", kc.out0)
  , ("keccak_out_1", kc.out1)
  , ("keccak_out_2", kc.out2)
  ]

/-- Push or pull a Clean channel interaction with an optional boolean gate variable. -/
def flushChan {n : Nat} (dir : Ir.Direction) (ch : Channel K (fields n))
    (msg : Vector (Expression K) n) (gate : Option (Expression K) := none) : Circuit K Unit :=
  match dir, gate with
  | .push, none => Channel.push ch msg
  | .pull, none => Channel.pull ch msg
  | .push, some g => Channel.pushIf ch g msg
  | .pull, some g => Channel.pullIf ch g msg

/-- Push or pull an arbitrary-length tuple on the `"dynamic"` channel (`coords[0]` is the channel ID). -/
def flushDynamic (dir : Ir.Direction) (coords : Array (Expression K))
    (gate : Option (Expression K) := none) : Circuit K Unit :=
  let v : Vector (Expression K) coords.size := Vector.mk coords rfl
  flushChan dir (dynamicChan coords.size) v gate

/-- Pull Keccak input lanes `0..25` for request `req`, optionally gated. -/
def keccakInputs (req : Expression K) (input : Array (Expression K))
    (gate : Option (Expression K) := none) : Circuit K Unit := do
  let in0 : Vector (Expression K) 15 := Vector.ofFn fun i =>
    if i.val = 0 then req else input[i.val - 1]!
  let in1 : Vector (Expression K) 12 := Vector.ofFn fun i =>
    if i.val = 0 then req else input[14 + (i.val - 1)]!
  flushChan .pull keccakIn0Chan in0 gate
  flushChan .pull keccakIn1Chan in1 gate

/-- Pull one Keccak output part (`0 = lanes 0..2`, `1 = lanes 2..16`, `2 = lanes 16..25`). -/
def keccakOutputPart (req : Expression K) (part : Nat) (lanes : Array (Expression K))
    (gate : Option (Expression K) := none) : Circuit K Unit :=
  match part with
  | 0 =>
    let out0 : Vector (Expression K) 3 := Vector.ofFn fun i =>
      if i.val = 0 then req else lanes[i.val - 1]!
    flushChan .pull keccakOut0Chan out0 gate
  | 1 =>
    let out1 : Vector (Expression K) 15 := Vector.ofFn fun i =>
      if i.val = 0 then req else lanes[i.val - 1]!
    flushChan .pull keccakOut1Chan out1 gate
  | _ =>
    let out2 : Vector (Expression K) 10 := Vector.ofFn fun i =>
      if i.val = 0 then req else lanes[i.val - 1]!
    flushChan .pull keccakOut2Chan out2 gate

/-- Push Keccak output part 2 (`lanes 16..25`) onto the Keccak output-2 channel (used by `CapDup`). -/
def keccakPushOut2 (req : Expression K) (lanes : Array (Expression K)) : Circuit K Unit :=
  let out2 : Vector (Expression K) 10 := Vector.ofFn fun i =>
    if i.val = 0 then req else lanes[i.val - 1]!
  Channel.push keccakOut2Chan out2

/-- Output slices read from a Keccak permutation call. -/
inductive CallOut where
  | digest16 (lanes : Array (Expression K))
  | wide (lanes : Array (Expression K))
  | full (lanes : Array (Expression K))

def keccakOutputs (req : Expression K) (out : CallOut)
    (gate : Option (Expression K) := none) : Circuit K Unit :=
  match out with
  | .digest16 ls => keccakOutputPart req 0 ls gate
  | .wide ls => do
    keccakOutputPart req 0 (ls.extract 0 2) gate
    keccakOutputPart req 1 (ls.extract 2 16) gate
  | .full ls => do
    keccakOutputPart req 0 (ls.extract 0 2) gate
    keccakOutputPart req 1 (ls.extract 2 16) gate
    keccakOutputPart req 2 (ls.extract 16 25) gate

def keccakCall (req : Expression K) (input : Array (Expression K)) (out : CallOut)
    (gate : Option (Expression K) := none) : Circuit K Unit := do
  keccakInputs req input gate
  keccakOutputs req out gate

/-- Emit a Clean Keccak-f call (wide output: lanes 0..16) pulling from the Keccak component channels. -/
def keccakCallWide (req : Expression K) (input : Vector (Expression K) 25)
    (out : Vector (Expression K) 16) : Circuit K Unit :=
  keccakCall req input.toArray (.wide out.toArray)

/-- Keccak-256 one-block padded input (`PAD_FIRST = 0x01`, `PAD_LAST = 0x80 << 56`). -/
def PAD_FIRST : UInt64 := 0x01
def PAD_LAST : UInt64 := 0x8000000000000000
def RATE_LANES : Nat := 17
def STATE_LANES : Nat := 25

def oneBlockExpr (msg : Array (Expression K)) : Array (Expression K) :=
  (Array.range STATE_LANES).map fun l =>
    if h : l < msg.size then msg[l]
    else
      let first : UInt64 := if l == msg.size then PAD_FIRST else 0
      let last : UInt64 := if l == RATE_LANES - 1 then PAD_LAST else 0
      constWord (first ||| last)

/-- `E = K[y]/(y^2 + x*y + 1)` multiplication on two-limb Clean expressions. -/
def eMulExpr (a0 a1 b0 b1 : Expression K) : Expression K × Expression K :=
  let high := a1 * b1
  (a0 * b0 + high, a0 * b1 + a1 * b0 + high * constWord 2)

/-- `E = K[y]/(y^2 + x*y + 1)` squaring on two-limb Clean expressions. -/
def eSquareExpr (a0 a1 : Expression K) : Expression K × Expression K :=
  let high := a1 * a1
  (a0 * a0 + high, high * constWord 2)

/-- `1 + x` in characteristic 2. -/
def notExpr (x : Expression K) : Expression K :=
  x + constWord 1

/-- Sum of `bits[t] * (1 << pos(t))` as a Clean linear expression. -/
def spreadExpr (bits : Array (Expression K)) (pos : Nat → Nat) : Expression K := Id.run do
  let mut acc : Expression K := constWord 0
  for t in [:bits.size] do
    let coeff : UInt64 := (1 : UInt64) <<< (pos t).toUInt64
    acc := acc + bits[t]! * constWord coeff
  return acc

/-- Clean table builder state: accumulates `Ir.Column` definitions and a Clean `Circuit K Unit`. -/
structure CleanTB where
  name : String
  rows : UInt64
  logHeight : Nat
  columns : Array Ir.Column := #[]
  body : Circuit K Unit := pure ()

abbrev TB := StateM CleanTB

def TB.committed (name : String) (pad : UInt64 := 0) : TB (Expression K) := do
  let s ← get
  let idx := s.columns.size
  set { s with columns := s.columns.push { name := name, kind := .committed pad } }
  return colVar idx

def TB.committedArray (prefixName : String) (n : Nat) : TB (Array (Expression K)) := do
  let mut out := Array.mkEmpty n
  for i in [:n] do
    let c ← TB.committed s!"{prefixName}_{i}"
    out := out.push c
  return out

def TB.emit (c : Circuit K Unit) : TB Unit := do
  let s ← get
  set { s with body := do s.body; c }

def TB.constrain (e : Expression K) : TB Unit :=
  TB.emit (assertZero e)

def TB.assertEq (a b : Expression K) : TB Unit :=
  TB.constrain (a + b)

def TB.boolean (name : String) : TB (Expression K) := do
  let b ← TB.committed name
  TB.constrain (b * b + b)
  return b

def TB.structureCol (name : String) (st : Ir.Structure) : TB (Expression K) := do
  let s ← get
  let idx := s.columns.size
  set { s with columns := s.columns.push { name := name, kind := .structure st } }
  return colVar idx

def TB.flush (dir : Ir.Direction) (coords : Array (Expression K))
    (gate : Option (Expression K) := none) : TB Unit :=
  TB.emit (flushDynamic dir coords gate)

def TB.push (coords : Array (Expression K)) : TB Unit :=
  TB.flush .push coords none

def TB.pull (coords : Array (Expression K)) : TB Unit :=
  TB.flush .pull coords none

def TB.run {α : Type} (name : String) (rows : UInt64) (cmap : ChannelMap) (m : TB α)
    (logHeight? : Option Nat := none) : Except String (α × Ir.Table) := do
  let lh := logHeight?.getD (Ir.log2Ceil rows)
  let init : CleanTB := { name := name, rows := rows, logHeight := lh }
  let (a, st) := StateT.run m init
  let tbl ← compileCleanTable st.name st.rows st.logHeight st.columns cmap st.body
  return (a, tbl)

end LeanCircuit.Compile
