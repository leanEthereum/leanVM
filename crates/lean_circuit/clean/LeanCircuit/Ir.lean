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
deriving Repr, DecidableEq, Inhabited, Hashable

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

def Separable.at (s : Separable) (z : UInt64) : UInt64 := Id.run do
  let mut acc := s.coeff
  for k in [:s.factors.size] do
    let (a, b) := s.factors[k]!
    acc := mulKWord acc (if (z >>> k.toUInt64) &&& 1 == 0 then a else b)
  return acc

def Separable.times (a b : Separable) : Separable := Id.run do
  let n := max a.factors.size b.factors.size
  let mut factors : Array (UInt64 × UInt64) := Array.mkEmpty n
  for k in [:n] do
    let (a0, a1) := if k < a.factors.size then a.factors[k]! else (1, 1)
    let (b0, b1) := if k < b.factors.size then b.factors[k]! else (1, 1)
    factors := factors.push (mulKWord a0 b0, mulKWord a1 b1)
  return { coeff := mulKWord a.coeff b.coeff, factors }

/-- Smallest `k` such that `2^k >= n` (matching `verifier::multilinear::log2_ceil`). -/
def log2Ceil (n : UInt64) : Nat := Id.run do
  if n <= 1 then return 0
  let mut k := 0
  let mut p : UInt64 := 1
  while p < n do
    p := p <<< 1
    k := k + 1
  return k

/-- A structure column: either separable terms or registered values. -/
inductive Structure where
  | separable (terms : Array Separable)
  | registered (values : Array UInt64)
deriving Repr, DecidableEq, Inhabited

namespace Structure

def empty : Structure := .separable #[]

def constant (c : UInt64) : Structure :=
  if c == 0 then .separable #[] else .separable #[{ coeff := c, factors := #[] }]

def add (a b : Structure) : Structure :=
  match a, b with
  | .separable ta, .separable tb => .separable (ta ++ tb)
  | _, _ => panic! "Structure.add does not support registered columns"

def scaled (s : Structure) (c : UInt64) : Structure :=
  match s with
  | .separable ts =>
    if c == 0 then .separable #[]
    else
      let mapped := ts.filterMap fun t =>
        let nc := mulKWord t.coeff c
        if nc == 0 then none else some { t with coeff := nc }
      .separable mapped
  | .registered _ => panic! "Structure.scaled does not support registered columns"

def times (a b : Structure) : Structure :=
  match a, b with
  | .separable ta, .separable tb => Id.run do
    let mut out : Array Separable := #[]
    for x in ta do
      for y in tb do
        let prod := Separable.times x y
        if prod.coeff != 0 then
          out := out.push prod
    return .separable out
  | _, _ => panic! "Structure.times does not support registered columns"

/-- `g^(base + sum_k steps[k] * z_k)`. -/
def gpowAffine (base : UInt64) (steps : Array UInt64) : Structure :=
  let factors := steps.map fun s => ((1 : UInt64), gpowWord s)
  .separable #[{ coeff := gpowWord base, factors }]

/-- `g^(base + stride * row)` over `bits` row index bits. -/
def gpowIndex (base stride : UInt64) (bits : Nat) : Structure :=
  let steps : Array UInt64 := (Array.range bits).map fun k => stride * ((1 : UInt64) <<< k.toUInt64)
  gpowAffine base steps

/-- Indicator of the rows whose low `bits` bits equal `pat`. -/
def pattern (pat : UInt64) (bits : Nat) : Structure :=
  let factors : Array (UInt64 × UInt64) := (Array.range bits).map fun k =>
    if (pat >>> k.toUInt64) &&& 1 == 0 then (1, 0) else (0, 1)
  .separable #[{ coeff := 1, factors }]

/-- Indicator of bit `bit` being 1 in the row index. -/
def bitIndicator (bit : Nat) : Structure :=
  let factors := (Array.replicate (bit + 1) ((1 : UInt64), (1 : UInt64))).set! bit (0, 1)
  .separable #[{ coeff := 1, factors }]

/-- `sum_v values[v] * [low bits of z == v]` (`values.size` a power of two). -/
def byLowBits (values : Array UInt64) : Structure := Id.run do
  let bits := log2Ceil values.size.toUInt64
  let mut out := empty
  for v in [:values.size] do
    let val := values[v]!
    if val != 0 then
      out := add out (scaled (pattern v.toUInt64 bits) val)
  return out

/-- Indicator of `z < n` over `bits` row index bits, matching `verifier::circuit::Structure::less_than`. -/
def lessThan (n : UInt64) (bits : Nat) : Structure := Id.run do
  if n == ((1 : UInt64) <<< bits.toUInt64) then
    return constant 1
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

/-- Indicator of rows other than row 0. -/
def notFirst (bits : Nat) : Structure :=
  add (constant 1) (pattern 0 bits)

/-- Indicator of padding rows `z >= rows`: `1 + lessThan rows bits`. -/
def paddingIndicator (rows : UInt64) (bits : Nat) : Structure :=
  add (constant 1) (lessThan rows bits)

/-- Evaluate `s` on every row `0 .. 2^logHeight - 1`. -/
def values (s : Structure) (logHeight : Nat) : Array UInt64 := Id.run do
  let n := 1 <<< logHeight
  match s with
  | .registered vs =>
    let mut out := Array.replicate n 0
    for i in [:min n vs.size] do
      out := out.set! i vs[i]!
    return out
  | .separable ts =>
    let mut out := Array.replicate n 0
    for z in [:n] do
      let mut acc : UInt64 := 0
      for t in ts do
        acc := acc ^^^ t.at z.toUInt64
      out := out.set! z acc
    return out

def allZero (s : Structure) (logHeight : Nat) : Bool :=
  (s.values logHeight).all (· == 0)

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
  let n := c.next + 1
  let id := gpowWord (((1 : UInt64) <<< 40) ||| n)
  (id, { next := n })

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

/-! ## Table Blueprint IR (`LCTB1`) for parameterized recursion tables -/

inductive ChannelTag where
  | raw
  | wire
  | keccakIn0
  | keccakIn1
  | keccakOut0
  | keccakOut1
  | keccakOut2
  | claimStart
  | claimCarry
  | claimDone
  | claimPool
deriving Repr, DecidableEq, Inhabited

def ChannelTag.toU8 : ChannelTag → UInt8
  | .raw => 0
  | .wire => 1
  | .keccakIn0 => 2
  | .keccakIn1 => 3
  | .keccakOut0 => 4
  | .keccakOut1 => 5
  | .keccakOut2 => 6
  | .claimStart => 7
  | .claimCarry => 8
  | .claimDone => 9
  | .claimPool => 10

structure BlueprintFlush where
  direction : Direction
  gate : Option Nat
  label : String
  channel : ChannelTag
  coords : Array Expr
deriving Repr, DecidableEq, Inhabited

structure TableBlueprint where
  name : String
  width : Nat
  constraints : Array Expr
  flushes : Array BlueprintFlush
deriving Repr, DecidableEq, Inhabited

structure BlueprintBundle where
  tables : Array TableBlueprint
deriving Repr, DecidableEq, Inhabited

/-- Encode a `BlueprintBundle` in `LCTB1` binary format. -/
def encodeBlueprints (bundle : BlueprintBundle) : ByteArray := Id.run do
  let mut out := "LCTB1".toUTF8 ++ ByteArray.mk #[0, 0, 0]
  out := pushU32LE out bundle.tables.size.toUInt32
  for bp in bundle.tables do
    out := pushStr out bp.name
    out := pushU32LE out bp.width.toUInt32
    out := pushU32LE out bp.constraints.size.toUInt32
    for con in bp.constraints do
      out := pushExpr out con
    out := pushU32LE out bp.flushes.size.toUInt32
    for fl in bp.flushes do
      out := pushU8 out (match fl.direction with | .push => 0 | .pull => 1)
      match fl.gate with
      | none => out := pushU8 out 0
      | some g =>
        out := pushU8 out 1
        out := pushU32LE out g.toUInt32
      out := pushStr out fl.label
      out := pushU8 out fl.channel.toU8
      out := pushU32LE out fl.coords.size.toUInt32
      for coord in fl.coords do
        out := pushExpr out coord
  return out

end LeanCircuit.Ir
