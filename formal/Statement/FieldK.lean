module

/-!
# `K` and its product

`K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)` on a 64-bit lane, bit `i` the coefficient of `x^i`, and
its product: the carry-less product of the lanes reduced by `x^64 = x^4 + x^3 + x + 1`. The rest
of the fields is `Field.lean`'s.
-/

@[expose] public section

namespace LeanVM.Parameters

/-- `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`: a 64-bit lane, bit `i` the coefficient of
`x^i`. -/
structure K where
  /-- The `K` word of a 64-bit lane. -/
  ofLane ::
  /-- The 64-bit lane of a `K` word: bit `i` is the coefficient of `x^i`. -/
  lane : UInt64
  deriving DecidableEq, Inhabited

/-- The low word of `h · (x^4 + x^3 + x + 1)`. -/
def K.tailLow (h : UInt64) : UInt64 := h ^^^ (h <<< 1) ^^^ (h <<< 3) ^^^ (h <<< 4)

/-- The high word of `h · (x^4 + x^3 + x + 1)`, below `x^4`. -/
def K.tailHigh (h : UInt64) : UInt64 := (h >>> 63) ^^^ (h >>> 61) ^^^ (h >>> 60)

/-- The 128-bit word `hi·x^64 + lo` modulo `x^64 + x^4 + x^3 + x + 1`: `x^64` folded twice into
`x^4 + x^3 + x + 1`; the first fold leaves at most four high bits, `tailHigh hi`, the second
none. -/
def K.reduce (hi lo : UInt64) : UInt64 := lo ^^^ K.tailLow hi ^^^ K.tailLow (K.tailHigh hi)

/-- The carry-less product: `(hi, lo)` plus `a`'s low `n` bits times the 128-bit word
`(bhi, blo)`. Bit `0` of `a` adds `(bhi, blo)`, masked rather than branched on, then `a` moves
right and `(bhi, blo)` left. -/
def K.clmul : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, _, _, _, hi, lo => (hi, lo)
  | n + 1, a, bhi, blo, hi, lo =>
    let mask := 0 - (a &&& 1)
    K.clmul n (a >>> 1) ((bhi <<< 1) ||| (blo >>> 63)) (blo <<< 1) (hi ^^^ (bhi &&& mask))
      (lo ^^^ (blo &&& mask))

/-- The product: the carry-less product of the lanes, reduced. -/
def K.mul (a b : K) : K :=
  let p := K.clmul 64 a.lane 0 b.lane 0 0
  ⟨K.reduce p.1 p.2⟩

end LeanVM.Parameters

end
