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
  let chanId ← lookupChannel cmap i.channel.name
  let gate ← extractGate i.mult
  let mut coords : Array Ir.Expr := #[Ir.Expr.const chanId]
  for expr in i.msg.toArray do
    let compiled ← compileExpr expr
    coords := coords.push compiled
  return {
    direction := compileDirection i.direction
    gate := gate
    label := i.channel.name
    coords := coords
  }

/--
Compile a Clean `Circuit K Unit` row body into an `Ir.Table`.

Variables `0 .. columns.size - 1` correspond to `columns` in order.
Every Clean `assertZero e` becomes a degree-two constraint, and every Clean channel interaction
(`Channel.push`, `Channel.pull`, `Channel.pushIf`, `Channel.pullIf`) becomes a bus flush.
-/
def compileCleanTable
    (name : String)
    (rows : UInt64)
    (logHeight : Nat)
    (columns : Array Ir.Column)
    (cmap : ChannelMap)
    (body : Circuit K Unit) : Except String Ir.Table := do
  let (_, ops) := body columns.size
  let flat := Operations.toFlat ops
  let mut constraints : Array Ir.Expr := #[]
  let mut flushes : Array Ir.Flush := #[]
  for op in flat do
    match op with
    | .assert e =>
      let compiled ← compileExpr e
      if !compiled.terms.isEmpty then
        constraints := constraints.push compiled
    | .interact i =>
      let fl ← compileInteraction cmap i
      flushes := flushes.push fl
    | .witness _ _ => pure ()
    | .lookup _ => throw "Clean lookups are not directly supported; express them as channel interactions"
  return {
    name := name
    rows := rows
    logHeight := logHeight
    columns := columns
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

/-- Standard Clean channels corresponding to `verifier::circuit::KeccakChannels`. -/
def keccakIn0Chan : Channel K (fields 15) := vecChannel "keccak_in_0" 15
def keccakIn1Chan : Channel K (fields 12) := vecChannel "keccak_in_1" 12
def keccakOut0Chan : Channel K (fields 3) := vecChannel "keccak_out_0" 3
def keccakOut1Chan : Channel K (fields 15) := vecChannel "keccak_out_1" 15
def keccakOut2Chan : Channel K (fields 10) := vecChannel "keccak_out_2" 10
def publicChan : Channel K (fields 4) := vecChannel "public" 4

/-- Register the standard Keccak and public channels in a `ChannelMap`. -/
def standardChannelMap (publicId : UInt64) (kc : Ir.KeccakChannels) : ChannelMap :=
  [ ("public", publicId)
  , ("keccak_in_0", kc.in0)
  , ("keccak_in_1", kc.in1)
  , ("keccak_out_0", kc.out0)
  , ("keccak_out_1", kc.out1)
  , ("keccak_out_2", kc.out2)
  ]

/-- Emit a Clean Keccak-f call (wide output: lanes 0..16) pulling from the Keccak component channels. -/
def keccakCallWide (req : Expression K) (input : Vector (Expression K) 25)
    (out : Vector (Expression K) 16) : Circuit K Unit := do
  let in0 : Vector (Expression K) 15 := Vector.ofFn fun i =>
    if h : i.val = 0 then req else input[i.val - 1]
  let in1 : Vector (Expression K) 12 := Vector.ofFn fun i =>
    if h : i.val = 0 then req else input[14 + (i.val - 1)]
  let out0 : Vector (Expression K) 3 := Vector.ofFn fun i =>
    if h : i.val = 0 then req else out[i.val - 1]
  let out1 : Vector (Expression K) 15 := Vector.ofFn fun i =>
    if h : i.val = 0 then req else out[2 + (i.val - 1)]
  Channel.pull keccakIn0Chan in0
  Channel.pull keccakIn1Chan in1
  Channel.pull keccakOut0Chan out0
  Channel.pull keccakOut1Chan out1

end LeanCircuit.Compile
