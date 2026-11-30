module

public import Common.Statement.Field

/-!
# Verifier arithmetic

Products and sums are taken left to right (`foldl` from `1` or `0`), although `E` is a field and
neither the order nor the grouping changes a value. An integer `n < 2^64` as an element of `E`
is `eOfNat n`: the natural-number cast of `E` is the characteristic-two one (`(2 : E) = 0`) and
is never used for a wire integer. A `K` value lifted into `E` is `ofK`.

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

/-- The integer value of a `K` word: its bits as a natural number. -/
def kToNat (a : K) : ℕ := a.toBitVec.toNat

/-- The two limbs of `e` as one 128-bit integer, limb `0` lowest: the bits `sampleQueries`
reads. -/
def eToNat (e : E) : ℕ :=
  kToNat (e.limb 0) + 2 ^ 64 * kToNat (e.limb 1)

/-- `g^index`: `Parameters.addressOfIndex index`, the same power in `K`, in limb `0`. -/
def gpow (index : ℕ) : E := gen ^ index

/-- The sum from `0`, left to right. -/
def sumE (values : List E) : E := values.foldl (· + ·) 0

/-- The product from `1`, left to right, as the GKR step takes a child's. -/
def prodE (values : List E) : E := values.foldl (· * ·) 1

/-- `acc, acc·base, acc·base², …`, `count` terms. -/
def powersFrom (acc base : E) : ℕ → List E
  | 0 => []
  | count + 1 => acc :: powersFrom (acc * base) base count

/-- `1, base, base², …`, `count` terms. -/
def powers (base : E) (count : ℕ) : List E := powersFrom 1 base count

/-- The `2^|point|` equality weights at `point`, the first coordinate the lowest bit. -/
def eqKernel (point : List E) : List E :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) [1]

/-- One fold of `multilinearEval`: adjacent pairs `(a, b)` become `a·(1 + r) + b·r`. -/
def foldPairs (r : E) : List E → List E
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairs r rest
  | _ => []

/-- The multilinear extension of the table `mle` at `point`, the first coordinate folding
adjacent entries. A table of the wrong size never reaches it (see the section note); `0` for an
empty result. -/
def multilinearEval (mle point : List E) : E :=
  (point.foldl (fun cur r ↦ foldPairs r cur) mle).headD 0

/-- The bit length of a natural number, `0` at `0`. -/
def bitLength (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log2 n + 1

/-- The bit length of `value - 1`, saturating: the least `h` with `value ≤ 2^h`, and `0` at
`value = 0`, the height of a table with no row. -/
def log2Ceil (value : ℕ) : ℕ := bitLength (value - 1)

/-- The exponent of a power of two, `none` otherwise. -/
def log2Strict (value : ℕ) : Option ℕ :=
  if 0 < value ∧ value &&& (value - 1) = 0 then some (bitLength value - 1) else none

/-- `Π (1 + x + y)` over the pairs `(x, y)` of `left` and `right`. -/
def eqEval (left right : List E) : E :=
  (List.zipWith (fun x z ↦ 1 + x + z) left right).foldl (· * ·) 1

/-- `Σ x·y` over the pairs `(x, y)` of `left` and `right`. -/
def dot (left right : List E) : E :=
  (List.zipWith (· * ·) left right).foldl (· + ·) 0

/-- `pad_n(point)`, the multilinear extension of `[z ≥ n]` for `n ≤ 2^|point|`, unrolled from
the low bit (`doc/leanvm`, Lemma `lem:suffix`). -/
def paddingWeight (point : List E) (n : ℕ) : E :=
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

/-- The polynomial with these coefficients, constant first, at `point`, by Horner's rule. -/
def polyEval (coefficients : List E) (point : E) : E :=
  coefficients.foldr (fun c acc ↦ acc * point + c) 0

/-- The low `length` bits of `selector` as `0/1` elements, lowest first. -/
def selectorPoint (selector length : ℕ) : List E :=
  (List.range length).map fun bit ↦ eOfNat ((selector >>> bit) % 2)

end LeanVM.Protocol.Verifier

end
