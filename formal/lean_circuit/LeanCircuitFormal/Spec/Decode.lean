module

public import LeanCircuitFormal.Spec.Verifier

/-!
# The circuit the verifier loads

The deployed verifier checks a proof against a circuit loaded from its `LCIR1` bytes
(`decode_circuit`, `crates/lean_circuit/src/clean.rs`). That loading is two steps, each here:

* `decodeIr`: the bytes read back into the generator's `LeanCircuit.Ir.Circuit`, field by field,
  the inverse of `LeanCircuit.Ir.encodeCircuit` (rejecting what the Rust reader rejects: a wrong
  magic, a short read, invalid UTF-8, an unknown tag, trailing bytes);
* `Circuit.ofIr`: the generator's circuit as the verifier's, a straightforward map: every user
  table as it is, each polynomial's terms sorted and merged (`Expr::from_terms`, a product's
  columns ordered), a committed column's padding value kept and a structure column's zero, then
  the Keccak component (`keccakComponent`) appended as the last table from the channels and row
  count.

`decodeCircuit` is the two, then `Circuit.validate`, as `decode_circuit` validates what it
builds. The statements are about `Circuit.ofIr` of the generator's circuit, which is what the
verifier loads from the generator's bytes.
-/

@[expose] public section

namespace LeanCircuitFormal.Verifier

/-! ## `Ir.Circuit` as the verifier's circuit -/

/-- A polynomial of the generator's as the verifier's: a product's columns ordered, the terms
sorted and merged. -/
def exprOfIr (e : LeanCircuit.Ir.Expr) : Expr :=
  Expr.fromTerms (e.terms.toList.map fun (m, c) ↦
    let m : Monomial := match m with
      | .one => .one
      | .linear a => .linear a
      | .quadratic a b => .quadratic (min a b) (max a b)
    (m, c))

/-- A column of the generator's as the verifier's, with its padding value: a committed column's
own, a structure column's zero. -/
def columnOfIr : LeanCircuit.Ir.ColumnKind → Column × UInt64
  | .committed padding => (.committed, padding)
  | .structure (.separable terms) =>
    (.structure ⟨terms.toList.map fun t ↦ ⟨t.coeff, t.factors.toList⟩, none⟩, 0)
  | .structure (.registered values) => (.structure ⟨[], some values.toList⟩, 0)

/-- A table of the generator's as the verifier's. -/
def tableOfIr (t : LeanCircuit.Ir.Table) : Table where
  name := t.name
  rows := t.rows.toNat
  logHeight := t.logHeight
  columns := t.columns.toList.map fun column ↦ (columnOfIr column.kind).1
  names := t.columns.toList.map (·.name)
  padding := t.columns.toList.map fun column ↦ (columnOfIr column.kind).2
  constraints := t.constraints.toList.map exprOfIr
  flushes := t.flushes.toList.map fun f ↦
    ⟨f.direction, f.coords.toList.map exprOfIr, f.gate, f.label⟩

/-- **The verifier's circuit of the generator's**: its tables, then the Keccak component of its
channels and row count as the last table. -/
def Circuit.ofIr (c : LeanCircuit.Ir.Circuit) : Circuit where
  name := c.name
  tables := c.tables.toList.map tableOfIr ++ [keccakComponent c.keccakChannels c.keccakRows.toNat]
  keccakTable := c.tables.size
  keccakChannels := c.keccakChannels
  publicChannel := c.publicChannel

/-! ## The `LCIR1` bytes -/

/-- A reader of bytes: the position, over the bytes, failing with `none`. -/
abbrev Parser := StateT ℕ (ReaderT ByteArray Option)

namespace Parser

/-- The bytes not yet read. -/
def remaining : Parser ℕ := do return (← read).size - (← get)

/-- The next `n` bytes. -/
def take (n : ℕ) : Parser ByteArray := do
  let bytes ← read
  let pos ← get
  if pos + n ≤ bytes.size then
    set (pos + n)
    return bytes.extract pos (pos + n)
  else failure

/-- The little-endian number of a byte string. -/
def littleEndian (bytes : ByteArray) : ℕ := bytes.toList.foldr (fun b acc ↦ b.toNat + 256 * acc) 0

/-- One byte. -/
def u8 : Parser ℕ := do return littleEndian (← take 1)

/-- A little-endian `u32`. -/
def u32 : Parser ℕ := do return littleEndian (← take 4)

/-- A little-endian `u64`. -/
def u64 : Parser UInt64 := do return (littleEndian (← take 8)).toUInt64

/-- A string: its byte length as a `u32`, then its bytes, which must be UTF-8. -/
def string : Parser String := do
  match String.fromUTF8? (← take (← u32)) with
  | some s => return s
  | none => failure

/-- `count` items, `count` at most the bytes left over `size`, the least an item takes (so a
count the input cannot hold fails before anything is read, as the Rust reader's does). -/
def counted {α : Type} (size : ℕ) (item : Parser α) : Parser (Array α) := do
  let count ← u32
  guard (count ≤ (← remaining) / size)
  let mut items := #[]
  for _ in [0:count] do
    items := items.push (← item)
  return items

/-- A polynomial: its term count, then per term its tag (`0` the constant, `1` a column, `2` a
product of two), its columns as `u32`s and its coefficient. -/
def expr : Parser LeanCircuit.Ir.Expr := do
  let terms ← counted 9 do
    let monomial : LeanCircuit.Ir.Monomial ← match ← u8 with
      | 0 => pure .one
      | 1 => .linear <$> u32
      | 2 => .quadratic <$> u32 <*> u32
      | _ => failure
    let coeff ← u64
    return (monomial, coeff)
  return ⟨terms⟩

/-- A column: its name, then its kind (`0` committed, with its padding value; `1` separable
terms; `2` registered values). -/
def column : Parser LeanCircuit.Ir.Column := do
  let name ← string
  let kind : LeanCircuit.Ir.ColumnKind ← match ← u8 with
    | 0 => .committed <$> u64
    | 1 =>
      let term : Parser LeanCircuit.Ir.Separable := do
        let coeff ← u64
        let factors ← counted 16 (Prod.mk <$> u64 <*> u64)
        return { coeff, factors }
      (.structure ∘ .separable) <$> counted 12 term
    | 2 => (.structure ∘ .registered) <$> counted 8 u64
    | _ => failure
  return ⟨name, kind⟩

/-- A flush: its direction (`0` push, `1` pull), its gate (`0` none, `1` and a column), its label
and its coordinates. -/
def flush : Parser LeanCircuit.Ir.Flush := do
  let direction : LeanCircuit.Ir.Direction ← match ← u8 with
    | 0 => pure .push
    | 1 => pure .pull
    | _ => failure
  let gate : Option ℕ ← match ← u8 with
    | 0 => pure none
    | 1 => some <$> u32
    | _ => failure
  let label ← string
  let coords ← counted 4 expr
  return ⟨direction, gate, label, coords⟩

/-- A table: its name, rows, log-height, columns, constraints and flushes. -/
def table : Parser LeanCircuit.Ir.Table := do
  let name ← string
  let rows ← u64
  let logHeight ← u32
  let columns ← counted 1 column
  let constraints ← counted 4 expr
  let flushes ← counted 4 flush
  return ⟨name, rows, logHeight, columns, constraints, flushes⟩

/-- A circuit: the magic `LCIR1\0\0\0`, its name, the public channel, the Keccak component's five
channels and row count, its tables; nothing after them. -/
def circuit : Parser LeanCircuit.Ir.Circuit := do
  guard ((← take 8).toList = "LCIR1".toUTF8.toList ++ [0, 0, 0])
  let name ← string
  let publicChannel ← u64
  let keccakChannels : LeanCircuit.Ir.KeccakChannels :=
    ⟨← u64, ← u64, ← u64, ← u64, ← u64⟩
  let keccakRows ← u64
  let tables ← counted 1 table
  guard ((← remaining) = 0)
  return ⟨name, publicChannel, keccakChannels, keccakRows, tables⟩

end Parser

/-- The generator's circuit of `LCIR1` bytes, `none` if they are not one. -/
def decodeIr (bytes : ByteArray) : Option LeanCircuit.Ir.Circuit :=
  (Parser.circuit.run 0 bytes).map (·.1)

/-- **`decode_circuit`**: the verifier's circuit of `LCIR1` bytes, `none` if they are not one or
it is not well formed. -/
def decodeCircuit (bytes : ByteArray) : Option Circuit :=
  (decodeIr bytes).bind fun c ↦
    let circuit := Circuit.ofIr c
    if circuit.validate then some circuit else none

end LeanCircuitFormal.Verifier

end
