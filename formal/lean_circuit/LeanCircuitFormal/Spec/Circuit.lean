module

public import LeanCircuit.Ir
public import Statement.Keccak
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Multiset.Basic

/-!
# The relation a leanCircuit proof shows

A circuit (`LeanCircuit.Ir.Circuit`, the generator's output, which the deployed verifier decodes
from its `LCIR1` bytes and completes with the Keccak component) is a list of tables. A witness
assigns every column of every table a value of `K` on every row, and every row of the Keccak
component an input state. It satisfies the circuit on a public input when

* every structure column holds its public values (`structureEval`);
* every constraint of every table vanishes on every row of the table's `2^logHeight`;
* the component's two gates are bits on its active rows;
* the bus balances: the tuples pushed on the active rows (a table's first `rows`), with the
  public tuple the verifier pushes, are the tuples pulled, as multisets. A gated flush flushes on
  the rows where its gate is `1`. A tuple has `16` coordinates, missing ones `0`.

The Keccak component's rows are permutations: a row's output is Keccak-f[1600] of its input,
which the Keccak reduction proves. It pushes, keyed by its committed request `req`, its input
lanes `0..14` and `14..25`, its output lanes `0..2`, and, gated by `wide` and `full`, its output
lanes `2..16` and `16..25`.

This is the relation the protocol's verifier checks (`verifier::circuit`, the leanVM protocol over
these tables): constraints by the table sumcheck, the bus by the grand products, structure
columns by their closed forms, the component by the Keccak reduction.
-/

@[expose] public section

namespace LeanCircuitFormal

open LeanCircuit LeanCircuit.Ir
open LeanVM.Semantics (KeccakState keccakF1600)

/-- The coordinates of a bus tuple, `2^BUS_BITS`. -/
abbrev busWidth : Nat := 16

/-- A bus tuple. -/
abbrev Tuple := Fin busWidth → K

/-- A word of the circuit as an element of `K`, bit `i` the coefficient of `x^i`. -/
def word (w : UInt64) : K := K.ofUInt64 w

/-- The tuple of a list of coordinates: missing coordinates are `0`, as the fingerprint reads
them. -/
def tupleOf (coords : List K) : Tuple := fun i ↦ coords.getD i.val 0

/-- A row of a table: its columns' values. -/
abbrev Row := Nat → K

/-- A monomial's value on a row. -/
def monomialEval (row : Row) : Monomial → K
  | .one => 1
  | .linear a => row a
  | .quadratic a b => row a * row b

/-- A polynomial's value on a row. -/
def exprEval (e : Ir.Expr) (row : Row) : K :=
  (e.terms.toList.map fun t ↦ word t.2 * monomialEval row t.1).sum

/-- A separable term's value on row `z`: its constant times, for each factor `k`, its value at
bit `k` of `z`. -/
def separableEval (s : Separable) (z : Nat) : K :=
  word s.coeff *
    (s.factors.toList.zipIdx.map fun f ↦ if z.testBit f.2 then word f.1.2 else word f.1.1).prod

/-- A structure column's value on row `z`: the sum of its terms, or its registered value, `0`
past them. -/
def structureEval : Ir.Structure → Nat → K
  | .separable terms, z => (terms.toList.map fun t ↦ separableEval t z).sum
  | .registered values, z => word (values.getD z 0)

/-- The tuples a table's flushes in direction `dir` flush on one row. -/
def rowFlushes (dir : Direction) (t : Table) (row : Row) : List Tuple :=
  (t.flushes.toList.filter fun f ↦ f.direction = dir).filterMap fun f ↦
    if f.gate.all (fun g ↦ row g = 1) then
      some (tupleOf (f.coords.toList.map fun e ↦ exprEval e row))
    else none

/-- A row of the Keccak component: its request, its input state, and the gates of its second
and third output tuples. Its output is Keccak-f[1600] of its input. -/
structure KeccakRow where
  req : K
  input : KeccakState
  wide : K
  full : K

/-- The lanes `lo` to `hi - 1` of a state, as elements of `K`. -/
def lanes (s : KeccakState) (lo hi : Nat) : List K :=
  (List.range' lo (hi - lo)).map fun l ↦ word (LeanVM.Semantics.Keccak.lane s l)

/-- The tuples a row of the Keccak component pushes. -/
def keccakRowFlushes (ch : KeccakChannels) (r : KeccakRow) : List Tuple :=
  let out := keccakF1600 r.input
  [tupleOf (word ch.in0 :: r.req :: lanes r.input 0 14),
    tupleOf (word ch.in1 :: r.req :: lanes r.input 14 25),
    tupleOf (word ch.out0 :: r.req :: lanes out 0 2)] ++
  (if r.wide = 1 then [tupleOf (word ch.out1 :: r.req :: lanes out 2 16)] else []) ++
  (if r.full = 1 then [tupleOf (word ch.out2 :: r.req :: lanes out 16 25)] else [])

/-- A witness: every column of every table on every row (`cell t z c`), and the Keccak
component's rows. -/
structure Witness where
  cell : Nat → Nat → Nat → K
  keccak : Nat → KeccakRow

/-- The public tuple the verifier pushes: the public channel, then the public input's four
words. -/
def publicTuple (c : Circuit) (publicInput : LeanVM.Protocol.Digest256) : Tuple :=
  tupleOf (word c.publicChannel :: publicInput.toList.map word)

/-- The tuples the tables' active rows flush in direction `dir`. -/
def tableFlushes (dir : Direction) (c : Circuit) (w : Witness) : List Tuple :=
  (List.range c.tables.size).flatMap fun t ↦
    (List.range (c.tables[t]!).rows.toNat).flatMap fun z ↦ rowFlushes dir c.tables[t]! (w.cell t z)

/-- The tuples the Keccak component's active rows push. -/
def keccakFlushes (c : Circuit) (w : Witness) : List Tuple :=
  (List.range c.keccakRows.toNat).flatMap fun z ↦ keccakRowFlushes c.keccakChannels (w.keccak z)

/-- Every tuple pushed: the public tuple, the tables' pushes, the Keccak component's. -/
def pushes (c : Circuit) (publicInput : LeanVM.Protocol.Digest256) (w : Witness) :
    Multiset Tuple :=
  ((publicTuple c publicInput :: tableFlushes .push c w) ++ keccakFlushes c w : List Tuple)

/-- Every tuple pulled. -/
def pulls (c : Circuit) (w : Witness) : Multiset Tuple :=
  (tableFlushes .pull c w : List Tuple)

/-- **A witness satisfies a circuit on a public input.** -/
structure Satisfied (c : Circuit) (publicInput : LeanVM.Protocol.Digest256) (w : Witness) :
    Prop where
  /-- Every structure column holds its values. -/
  structureCols : ∀ t (ht : t < c.tables.size), ∀ z < 2 ^ (c.tables[t]).logHeight,
    ∀ col (hc : col < (c.tables[t]).columns.size), ∀ s,
      ((c.tables[t]).columns[col]).kind = .structure s → w.cell t z col = structureEval s z
  /-- Every constraint vanishes on every row. -/
  constraints : ∀ t (ht : t < c.tables.size), ∀ z < 2 ^ (c.tables[t]).logHeight,
    ∀ e ∈ (c.tables[t]).constraints, exprEval e (w.cell t z) = 0
  /-- The Keccak component's gates are bits on its active rows. -/
  keccakGates : ∀ z < c.keccakRows.toNat,
    ((w.keccak z).wide = 0 ∨ (w.keccak z).wide = 1) ∧ ((w.keccak z).full = 0 ∨ (w.keccak z).full = 1)
  /-- The bus balances. -/
  balanced : pushes c publicInput w = pulls c w

end LeanCircuitFormal

end
