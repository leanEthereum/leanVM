module

public import Spec.Prover.Bus

/-!
# The bus blocks and their leaf formulas, as the Rust keeps them

`crates/prover/lean_vm_core/src/leaf.rs`: a flushing rule (`Block`) is `2^kappa` rows of a tuple of
coordinates (`Coord`), the first `rows` of which flush. `layout` places a side's blocks with the
verifier's `stack_offsets` (the specification's `stackOffsets`). `build_leaves` flattens each
block once into its leaf formula (`LeafBlock`): the constant part `β + Σ w_i·c_i` of its constant
coordinates, and a list of terms `(source, coefficient)`, one per source read (`push_terms`,
`add_term`); the leaf of real row `z` is the constant part plus `Σ coefficient·source(z)`.

Field arithmetic is the specification's: the mixed product `mul_base` of an `E` by a `K` is
`w * ofK v`, and the unreduced accumulation of a leaf's terms (`mul_base_unreduced`, one
`reduce` per row) is the sum of the reduced products, which the field library proves.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `Coord`: one tuple coordinate as a function of the block's row `z`. -/
inductive Coord where
  /-- `Const(v)`: a public constant. -/
  | const (v : K)
  /-- `Col(i)`: committed column `i`, value `col[z]`. -/
  | col (i : Nat)
  /-- `Scaled(i, c)`: `c · col_i[z]`. -/
  | scaled (i : Nat) (c : K)
  /-- `Prod(i, j, c)`: `c · col_i[z] · col_j[z]`. -/
  | prod (i j : Nat) (c : K)
  /-- `Index`: the index column `g^z`. -/
  | index
  /-- `Public(s)`: column `s` of the stacked bytecode. -/
  | publicCol (s : Nat)
  /-- `Sum(cs)`: the sum of the children, one coordinate. -/
  | sum (cs : List Coord)
  deriving Inhabited

/-- `Block`: `2^kappa` rows, of which the first `rows` flush, each the tuple `coords`. -/
structure Block where
  kappa : Nat
  rows : Nat
  coords : List Coord
  deriving Inhabited

/-- `Layout` (of `leaf.rs`): the stack's log-size `mu` and each block's offset, in input order. -/
structure StackLayout where
  mu : Nat
  offsets : List Nat
  deriving Inhabited

/-- `layout(blocks)`: the blocks placed by `verifier::stack_offsets`. -/
def layout (blocks : List Block) : StackLayout :=
  let r := stackOffsets (blocks.map (·.kappa))
  ⟨r.2, r.1⟩

/-- `Source`: what a leaf term reads at row `z`: a column (the stacked bytecode's numbered after
the committed ones), the product of two, or the index column. -/
inductive Source where
  | col (i : Nat)
  | prod (i j : Nat)
  | index
  deriving DecidableEq, Inhabited

/-- `Term`: a source and its coefficient. -/
abbrev Term := Source × E

/-- `Vec::swap_remove(i)`: the last entry moved into slot `i`, the length one less. -/
def swapRemove {α : Type} [Inhabited α] (a : Array α) (i : Nat) : Array α :=
  if i + 1 < a.size then (a.set! i a.back!).pop else a.pop

/-- `add_term`: summed into the term of the same source, which a zero sum drops; else appended. -/
def addTerm (terms : Array Term) (t : Term) : Array Term :=
  match terms.findIdx? (fun u ↦ decide (u.1 = t.1)) with
  | some i =>
    let c := terms[i]!.2 + t.2
    let terms := terms.set! i (t.1, c)
    if c = 0 then swapRemove terms i else terms
  | none => terms.push t

/-- One arm of `push_terms` that does not recurse: a constant `v` (into the constant part), or a
term of `source` at the weight times `c` (`none`: the weight itself). -/
inductive Piece where
  | const (v : K)
  | term (s : Source) (c : Option K)

mutual
/-- The arms `push_terms` reaches from coordinate `c`, in order: a `Sum`'s children's at the same
weight, the stacked bytecode's columns numbered from `pub`. -/
def Coord.pieces (pub : Nat) : Coord → List Piece
  | .const v => [.const v]
  | .col i => [.term (.col i) none]
  | .scaled i c => [.term (.col i) (some c)]
  | .prod i j c => [.term (.prod i j) (some c)]
  | .index => [.term .index none]
  | .publicCol s => [.term (.col (pub + s)) none]
  | .sum cs => Coord.piecesList pub cs

/-- The pieces of `for c in cs`. -/
def Coord.piecesList (pub : Nat) : List Coord → List Piece
  | [] => []
  | c :: cs => Coord.pieces pub c ++ Coord.piecesList pub cs
end

/-- One arm of `push_terms` at weight `w`: `*constant += w.mul_base(v)`, or
`add_term(terms, (source, w.mul_base(c)))` (`w` itself for `Col`, `Index`, `Public`). -/
def pushPiece (w : E) (st : Array Term × E) : Piece → Array Term × E
  | .const v => (st.1, st.2 + w * ofK v)
  | .term s none => (addTerm st.1 (s, w), st.2)
  | .term s (some c) => (addTerm st.1 (s, w * ofK c), st.2)

/-- `push_terms(c, w, public, terms, constant)`: the arms it reaches from `c`, in order. -/
def pushTerms (pub : Nat) (w : E) (c : Coord) (st : Array Term × E) : Array Term × E :=
  (c.pieces pub).foldl (pushPiece w) st

/-- `LeafBlock`: a block's leaf formula, its side and offset; `onto` when `fill` adds its
leaves onto the previous block's (the formula then being their `delta`). -/
structure LeafBlock where
  side : Nat
  offset : Nat
  kappa : Nat
  rows : Nat
  constPart : E
  terms : Array Term
  onto : Bool
  deriving Inhabited

/-- Column `i`'s entry `z`, `0` past either end (the Rust indexes in bounds). -/
def colAt (cols : Array (Array K)) (i z : Nat) : K := (cols.getD i #[]).getD z 0

/-- A source's value at row `z`, the index column's being `index`. -/
def srcVal (cols : Array (Array K)) (z : Nat) (index : K) : Source → K
  | .col i => colAt cols i z
  | .prod i j => colAt cols i z * colAt cols j z
  | .index => index

/-- `Σ c·source(z)` over the terms, in order. -/
def termsSum (terms : Array Term) (cols : Array (Array K)) (z : Nat) (index : K) : E :=
  terms.foldl (fun acc t ↦ acc + t.2 * ofK (srcVal cols z index t.1)) 0

namespace LeafBlock

/-- `delta(self, other)`: `other`'s formula plus this one's, shared terms cancelling, with
`other`'s place and `onto`. -/
def delta (self other : LeafBlock) : LeafBlock :=
  { other with
    constPart := self.constPart + other.constPart
    terms := other.terms.foldl addTerm self.terms
    onto := true }

/-- `leaf(z, cols, index)`: the leaf of real row `z`, `index` being `g^z`. -/
def leaf (lb : LeafBlock) (z : Nat) (cols : Array (Array K)) (index : K) : E :=
  lb.constPart + termsSum lb.terms cols z index

end LeafBlock

end ProverAsm.Model.Bus.Leaves

end
