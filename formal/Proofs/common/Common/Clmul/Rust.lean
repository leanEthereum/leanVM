module

/-!
# The carry-less product by integer multiplication, transcribed

`clmul_low` and `clmul` of `crates/verifier/src/field.rs` (and, line for line the same, `clmul_low`
and the portable `clmul_words` of `Bridge/rustc_vm/vm/src/field.rs`) on `BitVec 64`, as the symbolic
executor meets them (`&&&`, `*`, `^^^`, `|||`, shifts, `BitVec.reverse` for `reverse_bits`): the
low word of the carry-less product by integer multiplication of the four classes of bit positions
mod 4 (`clmulLow`), and the high word by bit reversal (`clmul`). `Common.Clmul` proves them the
carry-less product. Over it, the reduction by `x^64 = x^4 + x^3 + x + 1` (`reduce`), the product
in `K` (`kmul`), and the square by spreading the bits to the even positions (`spread`, `ksquare`), which
`Common.Clmul.Square` proves `kmul a a`.
-/

namespace NativeRustcVm.Field

@[expose] public section

/-- `clmul_low`: the low 64 bits of the carry-less product of `a` and `b`. -/
def clmulLow (a b : BitVec 64) : BitVec 64 :=
  let x0 := a &&& 0x1111111111111111#64
  let x1 := a &&& 0x2222222222222222#64
  let x2 := a &&& 0x4444444444444444#64
  let x3 := a &&& 0x8888888888888888#64
  let y0 := b &&& 0x1111111111111111#64
  let y1 := b &&& 0x2222222222222222#64
  let y2 := b &&& 0x4444444444444444#64
  let y3 := b &&& 0x8888888888888888#64
  let z0 := x0 * y0 ^^^ x1 * y3 ^^^ x2 * y2 ^^^ x3 * y1
  let z1 := x0 * y1 ^^^ x1 * y0 ^^^ x2 * y3 ^^^ x3 * y2
  let z2 := x0 * y2 ^^^ x1 * y1 ^^^ x2 * y0 ^^^ x3 * y3
  let z3 := x0 * y3 ^^^ x1 * y2 ^^^ x2 * y1 ^^^ x3 * y0
  z0 &&& 0x1111111111111111#64 ||| z1 &&& 0x2222222222222222#64 |||
    z2 &&& 0x4444444444444444#64 ||| z3 &&& 0x8888888888888888#64

/-- `clmul`: the carry-less product's low and high words. -/
def clmul (a b : BitVec 64) : BitVec 64 × BitVec 64 :=
  let low := clmulLow a b
  let high := (clmulLow a.reverse b.reverse).reverse >>> 1
  (low, high)

/-- `reduce`: the 128-bit `hi·x^64 + lo` modulo `x^64 + x^4 + x^3 + x + 1`. -/
def reduce (lo hi : BitVec 64) : BitVec 64 :=
  let spill := (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)
  let v := hi ^^^ spill
  lo ^^^ v ^^^ (v <<< 1) ^^^ (v <<< 3) ^^^ (v <<< 4)

/-- `kmul`: the product in `K`. -/
def kmul (a b : BitVec 64) : BitVec 64 :=
  let p := clmul a b
  reduce p.1 p.2

/-- One step of `spread`: `x = (x | x << s) & m`. -/
def spreadStep (s : Nat) (m x : BitVec 64) : BitVec 64 := (x ||| x <<< s) &&& m

/-- `spread`: the low 32 bits of `a` at the even positions of a word, the odd ones `0`. -/
def spread (a : BitVec 64) : BitVec 64 :=
  spreadStep 1 0x5555555555555555#64 <| spreadStep 2 0x3333333333333333#64 <|
    spreadStep 4 0x0F0F0F0F0F0F0F0F#64 <| spreadStep 8 0x00FF00FF00FF00FF#64 <|
    spreadStep 16 0x0000FFFF0000FFFF#64 <| a &&& 0x00000000FFFFFFFF#64

/-- `ksquare`: the carry-less square, the low half spread from the low 32 bits and the high half
from the high ones, reduced. -/
def ksquare (a : BitVec 64) : BitVec 64 := reduce (spread a) (spread (a >>> 32))

end

end NativeRustcVm.Field
