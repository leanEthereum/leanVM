/-
  LeanCircuit.Ir

  Lean AST and canonical `LCIR1` / `LCWT1` binary encoders for `verifier::circuit::Circuit`
  and `lean_circuit::CircuitWitness`.
-/

module

public import LeanCircuit.Field

@[expose] public section

namespace LeanCircuit.Ir

/-- A monomial of degree at most two in local table columns (`a <= b` for quadratic). -/
inductive Monomial where
  | one
  | linear (a : Nat)
  | quadratic (a b : Nat)
deriving Repr, DecidableEq, Inhabited

def Monomial.ord : Monomial → Monomial → Ordering
  | .one, .one => .eq
  | .one, _ => .lt
  | _, .one => .gt
  | .linear a, .linear b => compare a b
  | .linear _, .quadratic _ _ => .lt
  | .quadratic _ _, .linear _ => .gt
  | .quadratic a1 b1, .quadratic a2 b2 =>
    match compare a1 a2 with
    | .eq => compare b1 b2
    | o => o

def Monomial.times : Monomial → Monomial → Option Monomial
  | .one, m | m, .one => some m
  | .linear a, .linear b => some (.quadratic (min a b) (max a b))
  | _, _ => none

/-- Degree-at-most-two polynomial over `K` stored as sorted non-zero `(Monomial, word)` pairs. -/
structure Expr where
  terms : Array (Monomial × UInt64)
deriving Repr, DecidableEq, Inhabited

namespace Expr

def zero : Expr := ⟨#[]⟩

def const (c : UInt64) : Expr :=
  if c == 0 then zero else ⟨#[(.one, c)]⟩

def one : Expr := const 1

def col (idx : Nat) : Expr := ⟨#[(.linear idx, 1)]⟩

def canonicalize (raw : Array (Monomial × UInt64)) : Expr := Id.run do
  let sorted := raw.qsort fun a b => Monomial.ord a.1 b.1 == .lt
  let mut merged : Array (Monomial × UInt64) := #[]
  for (m, c) in sorted do
    if c == 0 then
      continue
    if h : merged.size > 0 then
      let last := merged[merged.size - 1]
      if last.1 == m then
        let sum := last.2 ^^^ c
        if sum == 0 then
          merged := merged.pop
        else
          merged := merged.set! (merged.size - 1) (m, sum)
      else
        merged := merged.push (m, c)
    else
      merged := merged.push (m, c)
  return ⟨merged⟩

def add (a b : Expr) : Expr :=
  canonicalize (a.terms ++ b.terms)

def scale (e : Expr) (k : UInt64) : Expr :=
  if k == 0 then zero
  else canonicalize (e.terms.map fun (m, c) => (m, mulKWord c k))

def mul (a b : Expr) : Except String Expr := do
  let mut acc : Array (Monomial × UInt64) := #[]
  for (m1, c1) in a.terms do
    for (m2, c2) in b.terms do
      match Monomial.times m1 m2 with
      | some m => acc := acc.push (m, mulKWord c1 c2)
      | none => throw "polynomial degree exceeds 2"
  return canonicalize acc

end Expr

/-- A separable structure term `coeff * prod_k f_k(z_k)`. -/
structure Separable where
  coeff : UInt64
  factors : Array (UInt64 × UInt64)
deriving Repr, DecidableEq, Inhabited

/-- A structure column: either separable terms or registered values. -/
inductive Structure where
  | separable (terms : Array Separable)
  | registered (values : Array UInt64)
deriving Repr, DecidableEq, Inhabited

namespace Structure

def constant (c : UInt64) : Structure :=
  .separable #[{ coeff := c, factors := #[] }]

/-- `g^(base + stride * row)` over `bits` row index bits. -/
def gpowIndex (base stride : UInt64) (bits : Nat) : Structure :=
  let factors : Array (UInt64 × UInt64) := (Array.range bits).map fun k =>
    ((1 : UInt64), gpowWord (stride * ((1 : UInt64) <<< k.toUInt64)))
  .separable #[{ coeff := gpowWord base, factors }]

/-- Indicator of `z < n` over `bits` row index bits, matching `verifier::circuit::Structure::less_than`. -/
def lessThan (n : UInt64) (bits : Nat) : Structure := Id.run do
  let mut terms : Array Separable := #[]
  for k in [:bits] do
    if (n >>> k.toUInt64) &&& 1 == 1 then
      let mut factors : Array (UInt64 × UInt64) := Array.replicate bits (1, 1)
      factors := factors.set! k (1, 0)
      for j in [k + 1 : bits] do
        let bit := (n >>> j.toUInt64) &&& 1
        factors := factors.set! j (if bit == 0 then (1, 0) else (0, 1))
      terms := terms.push { coeff := 1, factors }
  return .separable terms

/-- Indicator of padding rows `z >= rows`: `1 + lessThan rows bits`. -/
def paddingIndicator (rows : UInt64) (bits : Nat) : Structure :=
  match lessThan rows bits with
  | .separable ts => .separable (#[{ coeff := 1, factors := #[] }] ++ ts)
  | s => s

end Structure

inductive ColumnKind where
  | committed (padding : UInt64)
  | structure (s : Structure)
deriving Repr, DecidableEq, Inhabited

structure Column where
  name : String
  kind : ColumnKind
deriving Repr, DecidableEq, Inhabited

inductive Direction where
  | push
  | pull
deriving Repr, DecidableEq, Inhabited

structure Flush where
  direction : Direction
  gate : Option Nat
  label : String
  coords : Array Expr
deriving Repr, DecidableEq, Inhabited

structure Table where
  name : String
  rows : UInt64
  logHeight : Nat
  columns : Array Column
  constraints : Array Expr
  flushes : Array Flush
deriving Repr, DecidableEq, Inhabited

structure KeccakChannels where
  in0 : UInt64
  in1 : UInt64
  out0 : UInt64
  out1 : UInt64
  out2 : UInt64
deriving Repr, DecidableEq, Inhabited

/-- Channel ID allocator matching `verifier::circuit::Channels` (`g^((1 << 40) | next)`). -/
structure Channels where
  next : UInt64 := 0
deriving Repr, DecidableEq, Inhabited

def Channels.fresh (c : Channels) : UInt64 × Channels :=
  let id := gpowWord (((1 : UInt64) <<< 40) ||| c.next)
  (id, { next := c.next + 1 })

def Channels.freshKeccak (c : Channels) : KeccakChannels × Channels :=
  let (i0, c) := c.fresh
  let (i1, c) := c.fresh
  let (o0, c) := c.fresh
  let (o1, c) := c.fresh
  let (o2, c) := c.fresh
  ({ in0 := i0, in1 := i1, out0 := o0, out1 := o1, out2 := o2 }, c)

structure Circuit where
  name : String
  publicChannel : UInt64
  keccakChannels : KeccakChannels
  keccakRows : UInt64
  tables : Array Table
deriving Repr, DecidableEq, Inhabited

structure KeccakCall where
  req : UInt64
  wide : Bool
  full : Bool
  input : Array UInt64
deriving Repr, DecidableEq, Inhabited

structure Witness where
  publicInput : ByteArray
  /-- Per non-Keccak table, per committed column, its `rows` values. -/
  tables : Array (Array (Array UInt64))
  keccak : Array KeccakCall
deriving Inhabited

/-! ## Binary encoders (`LCIR1` and `LCWT1`) -/

def pushU8 (b : ByteArray) (v : UInt8) : ByteArray :=
  b.push v

def pushU32LE (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push (v &&& 0xFF).toUInt8
   |>.push ((v >>> 8) &&& 0xFF).toUInt8
   |>.push ((v >>> 16) &&& 0xFF).toUInt8
   |>.push ((v >>> 24) &&& 0xFF).toUInt8

def pushU64LE (b : ByteArray) (v : UInt64) : ByteArray :=
  Id.run do
    let mut out := b
    for i in [:8] do
      out := out.push ((v >>> (i * 8).toUInt64) &&& 0xFF).toUInt8
    return out

def pushStr (b : ByteArray) (s : String) : ByteArray :=
  let bytes := s.toUTF8
  (pushU32LE b bytes.size.toUInt32) ++ bytes

def pushExpr (b : ByteArray) (e : Expr) : ByteArray := Id.run do
  let mut out := pushU32LE b e.terms.size.toUInt32
  for (m, c) in e.terms do
    match m with
    | .one => out := pushU8 out 0
    | .linear a =>
      out := pushU8 out 1
      out := pushU32LE out a.toUInt32
    | .quadratic a x =>
      out := pushU8 out 2
      out := pushU32LE out a.toUInt32
      out := pushU32LE out x.toUInt32
    out := pushU64LE out c
  return out

/-- Encode a `Circuit` in `LCIR1` binary format. -/
def encodeCircuit (c : Circuit) : ByteArray := Id.run do
  let mut out := "LCIR1".toUTF8 ++ ByteArray.mk #[0, 0, 0]
  out := pushStr out c.name
  out := pushU64LE out c.publicChannel
  out := pushU64LE out c.keccakChannels.in0
  out := pushU64LE out c.keccakChannels.in1
  out := pushU64LE out c.keccakChannels.out0
  out := pushU64LE out c.keccakChannels.out1
  out := pushU64LE out c.keccakChannels.out2
  out := pushU64LE out c.keccakRows
  out := pushU32LE out c.tables.size.toUInt32
  for t in c.tables do
    out := pushStr out t.name
    out := pushU64LE out t.rows
    out := pushU32LE out t.logHeight.toUInt32
    out := pushU32LE out t.columns.size.toUInt32
    for col in t.columns do
      out := pushStr out col.name
      match col.kind with
      | .committed pad =>
        out := pushU8 out 0
        out := pushU64LE out pad
      | .structure (.separable terms) =>
        out := pushU8 out 1
        out := pushU32LE out terms.size.toUInt32
        for term in terms do
          out := pushU64LE out term.coeff
          out := pushU32LE out term.factors.size.toUInt32
          for (a, b) in term.factors do
            out := pushU64LE out a
            out := pushU64LE out b
      | .structure (.registered vals) =>
        out := pushU8 out 2
        out := pushU32LE out vals.size.toUInt32
        for v in vals do
          out := pushU64LE out v
    out := pushU32LE out t.constraints.size.toUInt32
    for con in t.constraints do
      out := pushExpr out con
    out := pushU32LE out t.flushes.size.toUInt32
    for fl in t.flushes do
      out := pushU8 out (match fl.direction with | .push => 0 | .pull => 1)
      match fl.gate with
      | none => out := pushU8 out 0
      | some g =>
        out := pushU8 out 1
        out := pushU32LE out g.toUInt32
      out := pushStr out fl.label
      out := pushU32LE out fl.coords.size.toUInt32
      for coord in fl.coords do
        out := pushExpr out coord
  return out

/-- Encode a `Witness` in `LCWT1` binary format. -/
def encodeWitness (w : Witness) : ByteArray := Id.run do
  let mut out := "LCWT1".toUTF8 ++ ByteArray.mk #[0, 0, 0]
  out := out ++ w.publicInput
  out := pushU32LE out w.tables.size.toUInt32
  for cols in w.tables do
    out := pushU32LE out cols.size.toUInt32
    for colVals in cols do
      out := pushU32LE out colVals.size.toUInt32
      for v in colVals do
        out := pushU64LE out v
  out := pushU32LE out w.keccak.size.toUInt32
  for call in w.keccak do
    out := pushU64LE out call.req
    let flags : UInt8 := (if call.wide then 1 else 0) ||| (if call.full then 2 else 0)
    out := pushU8 out flags
    for lane in call.input do
      out := pushU64LE out lane
  return out

end LeanCircuit.Ir
