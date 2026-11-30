module

public import X86.Pilot.MlFoldDefs
public import X86.Pilot.StackOpenModel

/-!
# `sumcheck::product_sumcheck`: the model

`product_sumcheck(ps, a, b, width, scale)` (`crates/stable_prover/pcs/src/sumcheck.rs`), elements as word pairs
(low, high): while `a` has more than `width` elements, the round's sums `zero = Σ a0 b0` and
`infinity = Σ (a0 + a1)(b0 + b1)` over the pairs of rows both tables have (`sums`), `add_round_poly` of
`[mul(scale, zero), 0, mul(scale, infinity)]` with `eq` false (it sends the first and the last, grinds zero bits), the
challenge sampled and pushed on `point`, both tables folded at it (`MlFold.interp`, `foldL`). The result
`(a, b, point)`. A round's products are `LayerMulAdd.mulP`, the product `multilinear::fold` and `field::mul` compute.
-/

namespace X86.Pilot.PSum

open X86.Model
open X86.Pilot.LayerMulAdd (mulP pxor)
open X86.Pilot.StackOpenModel (Mv)

@[expose] public section

/-- An element: its low and high words. -/
abbrev P := BitVec 64 × BitVec 64

/-- The zero element. -/
def z0 : P := (0, 0)

/-- An element as a vector, as the transcript sends it. -/
def toV (x : P) : V := pair x.2 x.1
/-- A challenge as an element. -/
def ofV (c : V) : P := (FieldPowers.lo c, FieldPowers.hi c)

/-- `x * y`. -/
def mulX (x y : P) : P := mulP x.1 x.2 y.1 y.2

/-- `fold(t, width, c)`: output `q` is `interp(t[i], t[i + width], c)`, `i` its row's low index, a row per pair of
rows. -/
def foldL (t : List P) (w : Nat) (c : P) : List P :=
  (List.range (t.length / (2 * w) * w)).map fun q =>
    let i := 2 * w * (q / w) + q % w
    MlFold.interp c.1 c.2 (t.getD i z0).1 (t.getD i z0).2 (t.getD (i + w) z0).1 (t.getD (i + w) z0).2

/-- The low indices of the pairs of rows both tables have, chunk by chunk. -/
def lows (na nb w : Nat) : List Nat :=
  (List.range (min (na / (2 * w)) (nb / (2 * w)))).flatMap fun c => (List.range w).map fun j => 2 * w * c + j

/-- One term's contribution to `(zero, infinity)`. -/
def term (a b : List P) (w : Nat) (s : P × P) (i : Nat) : P × P :=
  let a0 := a.getD i z0
  let a1 := a.getD (i + w) z0
  let b0 := b.getD i z0
  let b1 := b.getD (i + w) z0
  (pxor s.1 (mulX a0 b0), pxor s.2 (mulX (pxor a0 a1) (pxor b0 b1)))

/-- The round's sums `(zero, infinity)`. -/
def sums (a b : List P) (w : Nat) : P × P :=
  (lows a.length b.length w).foldl (term a b w) (z0, z0)

/-- The rounds, with fuel: `a`, `b` and `point` so far. -/
def roundsM (scale : P) (w : Nat) : Nat → List P → List P → List P → Mv (List P × List P × List P)
  | 0, a, b, pt => .ret (a, b, pt)
  | f + 1, a, b, pt =>
    if a.length ≤ w then .ret (a, b, pt) else
      let s := sums a b w
      .send (toV (mulX scale s.1)) (.send (toV (mulX scale s.2)) (.sample fun c =>
        roundsM scale w f (foldL a w (ofV c)) (foldL b w (ofV c)) (pt ++ [ofV c])))

/-- **`product_sumcheck(ps, a, b, width, scale)`'s moves and result.** A round at least halves `a` (`width` at least
one), so `a`'s length is enough fuel. -/
def prodSumM (a b : List P) (w : Nat) (scale : P) : Mv (List P × List P × List P) :=
  roundsM scale w a.length a b []

end

end X86.Pilot.PSum
