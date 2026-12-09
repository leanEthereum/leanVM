module

public import Statement.LeanIsa

/-!
# Verifier arithmetic

Products and sums are taken left to right (`foldl` from `1` or `0`), although `E` is a field and
neither the order nor the grouping changes a value. An integer `n < 2^64` as an element of `E`
is `eOfNat n`, and a `K` value lifted into `E` is `ofK`.

**Preconditions the verifier always meets.** `multilinearEval` expects a table of `2^|point|`
entries, and `eqEval` and `dot` lists of equal lengths; the deployed verifier rejects other
lengths. At every call site of the verifier the lengths agree by construction (the table sizes
are `2^k` for the `k` coordinates the caller passes), so these functions are total here: an
excess entry is ignored, as `zip` ignores it.
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics

def kToNat (a : K) : Nat := a.lane.toNat

/-- The two limbs of `e` as one 128-bit integer, limb `0` lowest: the bits `sampleQueries`
reads. -/
def eToNat (e : E) : Nat :=
  kToNat (e.limb 0) + 2 ^ 64 * kToNat (e.limb 1)

/-- `g^index`: `Parameters.addressOfIndex index`, the same power in `K`, in limb `0`. -/
def gpow (index : Nat) : E := gen ^ index

def sumE (values : List E) : E := values.foldl (· + ·) 0

/-- The product from `1`, left to right, as the GKR step takes a child's. -/
def prodE (values : List E) : E := values.foldl (· * ·) 1

def powersFrom (acc base : E) : Nat → List E
  | 0 => []
  | count + 1 => acc :: powersFrom (acc * base) base count

def powers (base : E) (count : Nat) : List E := powersFrom 1 base count

/-- The `2^|point|` equality weights at `point`, the first coordinate the lowest bit. -/
def eqKernel (point : List E) : List E :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) [1]

def foldPairs (r : E) : List E → List E
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairs r rest
  | _ => []

/-- The multilinear extension of the table `mle` at `point`, the first coordinate folding
adjacent entries. A table of the wrong size never reaches it (see the section note); `0` for an
empty result. -/
def multilinearEval (mle point : List E) : E :=
  (point.foldl (fun cur r ↦ foldPairs r cur) mle).headD 0

/-- The exponent of a power of two, `none` otherwise. -/
def log2Strict (value : Nat) : Option Nat :=
  if 0 < value ∧ value &&& (value - 1) = 0 then some (bitLength value - 1) else none

/-- The multilinear equality polynomial `eq(left, right) = Π (x·y + (1 + x)(1 + y))`, which is
`Π (1 + x + y)` in characteristic two. -/
def eqEval (left right : List E) : E :=
  (List.zipWith (fun x z ↦ 1 + x + z) left right).foldl (· * ·) 1

def dot (left right : List E) : E :=
  (List.zipWith (· * ·) left right).foldl (· + ·) 0

/-- `pad_n(point)`, the multilinear extension of `[z ≥ n]` for `n ≤ 2^|point|`, unrolled from
the low bit (`doc/leanvm`, Lemma `lem:suffix`). -/
def paddingWeight (point : List E) (n : Nat) : E :=
  (1 + eOfNat ((n >>> point.length) % 2)) *
    point.zipIdx.foldl (fun pad (r, k) ↦
      let b := eOfNat ((n >>> k) % 2)
      (1 + b) * r + (1 + b + r) * pad) 1

/-- `acc · Π (1 + r_i·(1 + generatorPower^(2^i)))` over the coordinates `r_i` of an LSB-first
point: `indexMle` from the coordinate where the power has reached `generatorPower`. -/
def indexMleFrom (generatorPower : E) : List E → E → E
  | [], acc => acc
  | r :: rs, acc => indexMleFrom (generatorPower ^ 2) rs (acc * (1 + r * (1 + generatorPower)))

/-- The multilinear extension of `[1, g, g², …]` at an LSB-first point,
`Π (1 + r_i·(1 + g^(2^i)))`. -/
def indexMle (point : List E) : E := indexMleFrom gen point 1

/-- The successor multilinear at `(x, t)`, both low bit first: `1` on the cube where `t = x + 1`,
`0` elsewhere (`x + 1` past the cube is no point of it): for some `k`, `x`'s bits below `k` are `1`
and `t`'s `0`, `x_k = 0`, `t_k = 1`, and the bits above agree. -/
def nextEval (x t : List E) : E :=
  sumE ((List.range x.length).map fun k ↦
    (List.zipWith (fun a b ↦ a * (1 + b)) (x.take k) (t.take k)).foldl (· * ·) 1 *
      ((1 + x.getD k 0) * t.getD k 0) * eqEval (x.drop (k + 1)) (t.drop (k + 1)))

/-- The polynomial with these coefficients, constant first, at `point`, by Horner's rule. -/
def polyEval (coefficients : List E) (point : E) : E :=
  coefficients.foldr (fun c acc ↦ acc * point + c) 0

def selectorPoint (selector length : Nat) : List E :=
  (List.range length).map fun bit ↦ eOfNat ((selector >>> bit) % 2)

end LeanVM.Protocol.Verifier

end
