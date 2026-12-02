module

public import LeanCircuitFormal.Spec.Circuit
public import Statement.Verifier.Lib

/-!
# The verifier's circuit

The circuit the deployed verifier checks a proof against (`verifier::circuit::Circuit`,
`crates/verifier/src/circuit/mod.rs`): its tables, each with its columns (committed, structure,
or a lane of the Keccak component), the values its padding rows hold, its constraints and its
flushes; which table is the Keccak component and the channels it answers on; the public
tuple's channel. `Spec/Decode.lean` builds it from the generator's `LeanCircuit.Ir.Circuit`, as
`crates/lean_circuit/src/clean.rs` does.

Words of `K` are kept as `UInt64`, as Rust's `K(u64)`, so that equality is the Rust's derived
one; `word` reads them as field elements.

* `Expr`: `expr.rs`, a polynomial of degree at most two, its terms sorted, merged and nonzero
  (`Expr.fromTerms`).
* `Structure`: `structure.rs`, separable terms and an optional registered column, with the
  constructors the verifier itself uses (`Structure.constant`, `Structure.lessThan`,
  `paddingIndicator`).
* `keccakComponent`: `keccak.rs`'s `keccak_component`, the table the Keccak table must be,
  written out as `TableBuilder` builds it.
* `Circuit.validate`: `Circuit::validate`, every rule, as one Boolean.
* `fiatShamirIvWith`: `Circuit::fiat_shamir_iv`, the hash of `CIRCUIT_TAG` and every part of the
  circuit, over a permutation `π`.
* `publicTuple`: `Circuit::public_tuple`.
-/

@[expose] public section

namespace LeanCircuitFormal.Verifier

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

/-! ## Polynomials of degree at most two (`expr.rs`) -/

/-- A monomial of degree at most two: `1`, a column, or the product of two columns `a ≤ b`. -/
inductive Monomial where
  | one
  | linear (a : ℕ)
  | quadratic (a b : ℕ)
  deriving DecidableEq, Inhabited

/-- Rust's derived order on monomials: by variant, then by the columns. -/
def Monomial.le : Monomial → Monomial → Bool
  | .one, _ => true
  | .linear _, .one => false
  | .linear a, .linear b => a ≤ b
  | .linear _, .quadratic _ _ => true
  | .quadratic _ _, .one => false
  | .quadratic _ _, .linear _ => false
  | .quadratic a b, .quadratic c d => a < c || (a == c && b ≤ d)

/-- Zero, one or two. -/
def Monomial.degree : Monomial → ℕ
  | .one => 0
  | .linear _ => 1
  | .quadratic _ _ => 2

/-- The columns it reads. -/
def Monomial.columns : Monomial → List ℕ
  | .one => []
  | .linear a => [a]
  | .quadratic a b => [a, b]

/-- The product of two monomials, `none` past degree two. -/
def Monomial.times : Monomial → Monomial → Option Monomial
  | .one, m => some m
  | m, .one => some m
  | .linear a, .linear b => some (.quadratic (min a b) (max a b))
  | _, _ => none

/-- `Σ c_i · m_i`, degree at most two, the coefficients words of `K`. -/
structure Expr where
  /-- The terms, sorted by monomial, merged, with no zero coefficient. -/
  terms : List (Monomial × UInt64)
  deriving DecidableEq, Inhabited

/-- Adjacent terms of the same monomial merged, their coefficients added (`K`'s sum is the
words' XOR). -/
def mergeTerms (terms : List (Monomial × UInt64)) : List (Monomial × UInt64) :=
  terms.foldr (fun (m, c) merged ↦ match merged with
    | (m', c') :: rest => if m = m' then (m, c ^^^ c') :: rest else (m, c) :: merged
    | [] => [(m, c)]) []

/-- `Expr::from_terms`: the terms sorted, merged, and the zero coefficients dropped. -/
def Expr.fromTerms (terms : List (Monomial × UInt64)) : Expr :=
  ⟨(mergeTerms (terms.mergeSort fun a b ↦ a.1.le b.1)).filter fun t ↦ t.2 ≠ 0⟩

/-- A constant. -/
def Expr.const (value : UInt64) : Expr := Expr.fromTerms [(.one, value)]

/-- Column `index`. -/
def Expr.col (index : ℕ) : Expr := Expr.fromTerms [(.linear index, 1)]

/-- `x_a · x_b`. -/
def Expr.product (a b : ℕ) : Expr := Expr.fromTerms [(.quadratic (min a b) (max a b), 1)]

/-- `x_g · x_g + x_g`, which vanishes exactly when `x_g` is a bit. -/
def Expr.boolean (g : ℕ) : Expr := Expr.fromTerms [(.quadratic g g, 1), (.linear g, 1)]

/-- Its highest monomial degree, zero for a constant. -/
def Expr.degree (e : Expr) : ℕ := (e.terms.map (·.1.degree)).foldl max 0

/-- The columns it reads. -/
def Expr.columns (e : Expr) : List ℕ := e.terms.flatMap (·.1.columns)

/-! ## Structure columns (`structure.rs`) -/

/-- `c · Π_k f_k(z_k)`, `factors[k] = (f_k(0), f_k(1))`, `f_k = 1` past the factors given. -/
structure Separable where
  /-- The constant `c`. -/
  coeff : UInt64
  /-- `(f_k(0), f_k(1))` for each low bit `k` of the row index. -/
  factors : List (UInt64 × UInt64)
  deriving DecidableEq, Inhabited

/-- A structure column: the sum of its separable terms, plus its registered values on the first
rows (zero past them) if it has some. -/
structure Structure where
  /-- The separable terms. -/
  terms : List Separable
  /-- The registered values, one per row from row `0`. -/
  registered : Option (List UInt64)
  deriving DecidableEq, Inhabited

/-- The constant column `c` (one term, even for `c = 0`, as Rust's). -/
def Structure.constant (c : UInt64) : Structure := ⟨[⟨c, []⟩], none⟩

/-- The sum of two columns: their terms, and the registered part of either. -/
def Structure.add (s t : Structure) : Structure :=
  ⟨s.terms ++ t.terms, s.registered.or t.registered⟩

/-- The indicator of the rows below `t` over `bits` bits of the row index: the constant `1` at
`t = 2^bits`, otherwise a term per set bit `k` of `t`, that bit `0` in the row, every higher bit
equal to `t`'s, the lower bits free. -/
def Structure.lessThan (t bits : ℕ) : Structure :=
  if t = 2 ^ bits then Structure.constant 1
  else
    let factor (k i : ℕ) : UInt64 × UInt64 :=
      if i < k then (1, 1) else if i = k then (1, 0)
      else if t.testBit i then (0, 1) else (1, 0)
    ⟨((List.range bits).filter t.testBit).map fun k ↦ ⟨1, (List.range bits).map (factor k)⟩, none⟩

/-- The number of row bits its terms or its registered values read. -/
def Structure.bits (s : Structure) : ℕ :=
  let registered := (s.registered.map fun values ↦ log2Ceil values.length).getD 0
  max ((s.terms.map (·.factors.length)).foldl max 0) registered

/-- `padding_indicator`: the indicator of a table's padding rows, the rows from `rows` on. -/
def paddingIndicator (rows logHeight : ℕ) : Structure :=
  (Structure.constant 1).add (Structure.lessThan rows logHeight)

/-! ## Tables and circuits (`mod.rs`) -/

/-- What a column of a table is. -/
inductive Column where
  /-- A column the prover commits. -/
  | committed
  /-- A public function of the row index, which the verifier evaluates itself. -/
  | structure (s : Structure)
  /-- Input lane `l` of the Keccak component's permutation. -/
  | keccakIn (lane : ℕ)
  /-- Output lane `l` of the Keccak component's permutation, which the Keccak reduction proves. -/
  | keccakOut (lane : ℕ)
  deriving DecidableEq, Inhabited

/-- One tuple a table flushes on each of its active rows. -/
structure Flush where
  /-- Pushed or pulled. -/
  direction : LeanCircuit.Ir.Direction
  /-- The tuple's coordinates, the first a constant that names the channel. -/
  coords : List Expr
  /-- A boolean column: the row flushes where it is `1`. -/
  gate : Option ℕ
  /-- What the flush is, for diagnostics. -/
  label : String
  deriving DecidableEq, Inhabited

/-- One table of a circuit. -/
structure Table where
  /-- Its name. -/
  name : String
  /-- The rows that flush: the first `rows` of its `2^logHeight`. -/
  rows : ℕ
  /-- The log of its height. -/
  logHeight : ℕ
  /-- Its columns. -/
  columns : List Column
  /-- Each column's name. -/
  names : List String
  /-- The values a padding row holds in its committed columns (and Keccak lanes), zero
  elsewhere. -/
  padding : List UInt64
  /-- Polynomials that vanish on every row. -/
  constraints : List Expr
  /-- The tuples each active row flushes. -/
  flushes : List Flush
  deriving DecidableEq, Inhabited

/-- Its number of columns. -/
def Table.width (t : Table) : ℕ := t.columns.length

/-- A circuit. -/
structure Circuit where
  /-- Its name. -/
  name : String
  /-- The tables. -/
  tables : List Table
  /-- The Keccak component's table. -/
  keccakTable : ℕ
  /-- The Keccak component's channels. -/
  keccakChannels : LeanCircuit.Ir.KeccakChannels
  /-- The channel of the public tuple. -/
  publicChannel : UInt64
  deriving Inhabited

/-! ## The Keccak component (`keccak.rs`) -/

/-- The component's request column, after its `25` input and `25` output lanes. -/
def keccakReq : ℕ := 50

/-- The gate of its second output tuple. -/
def keccakWide : ℕ := 51

/-- The gate of its third output tuple. -/
def keccakFull : ℕ := 52

/-- `keccak_component`: the Keccak component over `rows` permutations, as `TableBuilder` builds
it. The input lanes, the output lanes (a padding row's the permutation of the zero state), then
`req` and the two gates `wide` and `full`, each boolean; it pushes the input lanes `0..14` and
`14..25`, the output lanes `0..2`, and, gated, `2..16` and `16..25`, each tuple led by its channel
and `req`. When it has padding rows, `build` adds their indicator as a structure column and pins
each gate to zero on them. -/
def keccakComponent (ch : LeanCircuit.Ir.KeccakChannels) (rows : ℕ) : Table :=
  let logHeight := max (log2Ceil rows) keccakMinStepsLog
  let zeroOutput := keccakF1600 (Vector.replicate 25 0)
  let padded := decide (rows < 2 ^ logHeight)
  let paddingColumn := 2 * 25 + 3
  let tuple (channel : UInt64) (columns : List ℕ) : List Expr :=
    Expr.const channel :: Expr.col keccakReq :: columns.map Expr.col
  let push (label : String) (channel : UInt64) (columns : List ℕ) (gate : Option ℕ) : Flush :=
    ⟨.push, tuple channel columns, gate, label⟩
  { name := "keccak"
    rows := rows
    logHeight := logHeight
    columns := (List.range 25).map .keccakIn ++ (List.range 25).map .keccakOut ++
      [.committed, .committed, .committed] ++
      (if padded then [.structure (paddingIndicator rows logHeight)] else [])
    names := (List.range 25).map (fun l ↦ s!"KeccakIn({l})") ++
      (List.range 25).map (fun l ↦ s!"KeccakOut({l})") ++ ["req", "wide", "full"] ++
      (if padded then ["padding row"] else [])
    padding := List.replicate 25 0 ++ (List.range 25).map (Keccak.lane zeroOutput) ++ [0, 0, 0] ++
      (if padded then [0] else [])
    constraints := [Expr.boolean keccakWide, Expr.boolean keccakFull] ++
      (if padded then [Expr.product paddingColumn keccakWide, Expr.product paddingColumn keccakFull]
        else [])
    flushes := [
      push "keccak in 0" ch.in0 (List.range' 0 14) none,
      push "keccak in 1" ch.in1 (List.range' 14 11) none,
      push "keccak out 0" ch.out0 (List.range' 25 2) none,
      push "keccak out 1" ch.out1 (List.range' 27 14) (some keccakWide),
      push "keccak out 2" ch.out2 (List.range' 41 9) (some keccakFull)] }

/-! ## Well-formedness (`Circuit::validate`) -/

/-- The most row bits a table has (`MAX_TABLE_LOG`). -/
def maxTableLog : ℕ := 30

/-- A word that is `0` or `1`. -/
def isBit (w : UInt64) : Bool := w == 0 || w == 1

/-- The column `c` of a table, if it has one. -/
def Table.column? (t : Table) (c : ℕ) : Option Column := t.columns[c]?

/-- A committed gate is zero on the padding rows: the table has none, or a structure column is
their indicator and the gate times it is a constraint. -/
def Table.gatePinned (t : Table) (gate : ℕ) : Bool :=
  t.rows == 2 ^ t.logHeight ||
    (List.range t.width).any fun c ↦
      t.column? c == some (.structure (paddingIndicator t.rows t.logHeight)) &&
        t.constraints.contains (Expr.product c gate)

/-- A flush's gate is boolean: a committed column zero on padding with its booleanity a
constraint, or a structure column whose terms' constants and factors are bits and whose registered
values are bits. -/
def Table.gateBoolean (t : Table) (gate : ℕ) : Bool :=
  match t.column? gate with
  | some .committed =>
    t.padding.getD gate 0 == 0 && t.constraints.contains (Expr.boolean gate) && t.gatePinned gate
  | some (.structure s) =>
    s.terms.all (fun term ↦ isBit term.coeff && term.factors.all fun (a, b) ↦ isBit a && isBit b) &&
      (s.registered.getD []).all (· ≤ 1)
  | _ => false

/-- A structure column of a table is well formed: it reads no bits past the height, has padding
value `0`, and a registered one runs no further than the active rows and has no separable
terms. -/
def Table.structureOk (t : Table) (c : ℕ) (s : Structure) : Bool :=
  s.bits ≤ t.logHeight && t.padding.getD c 0 == 0 &&
    (s.registered.getD []).length ≤ t.rows && !(s.registered.isSome && !s.terms.isEmpty)

/-- The lanes of one side's Keccak columns, input (`out = false`) or output, in column order. -/
def Table.keccakLanes (t : Table) (out : Bool) : List ℕ :=
  t.columns.filterMap fun
    | .keccakIn l => if out then none else some l
    | .keccakOut l => if out then some l else none
    | _ => none

/-- The Keccak lanes: none outside the Keccak table; in it, every input and output lane exactly
once. -/
def Table.keccakLanesOk (t : Table) (isKeccak : Bool) : Bool :=
  [false, true].all fun out ↦
    let lanes := t.keccakLanes out
    if isKeccak then lanes.all (· < 25) && decide lanes.Nodup && (List.range 25).all lanes.contains
    else lanes.isEmpty

/-- A polynomial reads only the table's columns. -/
def Table.inRange (t : Table) (e : Expr) : Bool := e.columns.all (· < t.width)

/-- A flush is at most `2^busBits` wide, reads only the table's columns, and, gated, has a
boolean gate and linear coordinates. -/
def Table.flushOk (t : Table) (f : Flush) : Bool :=
  f.coords.length ≤ 2 ^ busBits && f.coords.all t.inRange &&
    f.gate.all fun gate ↦ t.gateBoolean gate && f.coords.all (·.degree ≤ 1)

/-- The rules of one table, the `t`-th, `isKeccak` if it is the Keccak table. -/
def Table.wellFormed (t : Table) (isKeccak : Bool) : Bool :=
  t.names.length == t.width && t.padding.length == t.width &&
    t.logHeight ≤ maxTableLog && t.rows ≤ 2 ^ t.logHeight &&
    t.columns.zipIdx.all (fun (column, c) ↦ match column with
      | .structure s => t.structureOk c s
      | _ => true) &&
    t.keccakLanesOk isKeccak &&
    t.constraints.all (fun e ↦ e.degree ≤ 2 && t.inRange e) &&
    t.flushes.all t.flushOk

/-- **`Circuit::validate`**: every table well formed and flushing something, and the Keccak table
exactly the component its channels and row count give. -/
def Circuit.validate (c : Circuit) : Bool :=
  c.tables.zipIdx.all (fun (t, i) ↦ t.wellFormed (i == c.keccakTable)) &&
    c.tables.all (fun t ↦ !t.flushes.isEmpty) &&
    match c.tables[c.keccakTable]? with
    | some t => t == keccakComponent c.keccakChannels t.rows
    | none => false

/-! ## The Fiat-Shamir IV (`Circuit::fiat_shamir_iv`) -/

/-- The protocol version a circuit's IV leads with (`CIRCUIT_TAG`). -/
def circuitTag : Bytes := "leancircuit-v1".toUTF8.toList

/-- A number as its eight little-endian bytes (`u64::to_le_bytes`). -/
def putNat (n : ℕ) : Bytes := wordBytes n.toUInt64

/-- A string: its byte length, then its UTF-8 bytes. -/
def putString (s : String) : Bytes := putNat s.toUTF8.size ++ s.toUTF8.toList

/-- A polynomial: its term count, then per term its kind (`0` the constant, `1` a column, `2` a
product), its two columns (`0` where it has none) and its coefficient. -/
def putExpr (e : Expr) : Bytes :=
  putNat e.terms.length ++ e.terms.flatMap fun (m, c) ↦
    let (kind, a, b) : ℕ × ℕ × ℕ := match m with
      | .one => (0, 0, 0)
      | .linear a => (1, a, 0)
      | .quadratic a b => (2, a, b)
    putNat kind ++ putNat a ++ putNat b ++ wordBytes c

section Hash

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- A column and its padding value: its kind, `0` committed, `1` structure, `2 + 2l` and
`3 + 2l` the Keccak lanes; a structure column's registered part (`0`, or `1` plus its length and
the Keccak-256 of its values' bytes, over `π`) and its terms; then the padding value. -/
def putColumnWith (column : Column) (padding : UInt64) : m Bytes := do
  let kind ← match column with
    | .committed => pure (putNat 0)
    | .structure s => do
      let registered ← match s.registered with
        | none => pure (putNat 0)
        | some values => do
          let digest ← keccak256With π (values.flatMap wordBytes)
          pure (putNat (1 + values.length) ++ digestBytes digest)
      let terms := putNat s.terms.length ++ s.terms.flatMap fun term ↦
        wordBytes term.coeff ++ putNat term.factors.length ++
          term.factors.flatMap fun (a, b) ↦ wordBytes a ++ wordBytes b
      pure (putNat 1 ++ registered ++ terms)
    | .keccakIn l => pure (putNat (2 + 2 * l))
    | .keccakOut l => pure (putNat (3 + 2 * l))
  pure (kind ++ wordBytes padding)

/-- A table: its name, rows, log-height and width, each column with its padding value, its
constraints, then its flushes, each its direction (`1` a push), its gate (`u64::MAX` for none) and
its coordinates. -/
def putTableWith (t : Table) : m Bytes := do
  let columns ← (t.columns.zip t.padding).mapM fun (column, padding) ↦
    putColumnWith π column padding
  pure (putString t.name ++ putNat t.rows ++ putNat t.logHeight ++ putNat t.columns.length ++
    columns.flatten ++
    putNat t.constraints.length ++ t.constraints.flatMap putExpr ++
    putNat t.flushes.length ++ t.flushes.flatMap fun f ↦
      putNat (if f.direction = .push then 1 else 0) ++
        wordBytes ((f.gate.map Nat.toUInt64).getD 0xFFFFFFFFFFFFFFFF) ++
        putNat f.coords.length ++ f.coords.flatMap putExpr)

/-- What the IV hashes: the tag, the name, the Keccak table, the public channel, then every
table. -/
def ivPreimageWith (c : Circuit) : m Bytes := do
  let tables ← c.tables.mapM (putTableWith π)
  pure (circuitTag ++ putString c.name ++ putNat c.keccakTable ++ wordBytes c.publicChannel ++
    putNat c.tables.length ++ tables.flatten)

/-- **The Fiat-Shamir IV** over the permutation `π`: Keccak-256 of `ivPreimageWith`, so a proof
of one circuit verifies for no other. -/
def fiatShamirIvWith (c : Circuit) : m Digest256 := do
  keccak256With π (← ivPreimageWith π c)

end Hash

/-- The deployed IV, over Keccak-f[1600]. -/
def fiatShamirIv (c : Circuit) : Digest256 := Id.run (fiatShamirIvWith (m := Id) keccakF1600 c)

/-! ## The public tuple -/

/-- `Circuit::public_tuple`: the public channel, then the public input's four words. -/
def publicTupleWords (c : Circuit) (publicInput : Digest256) : List UInt64 :=
  c.publicChannel :: publicInput.toList

end LeanCircuitFormal.Verifier

end
