module

public import Elf.X64.Sym.LinSound

/-!
# Reference values for `Lin.check`

`clmul_low` (`crates/verifier/src/field.rs`, and the same in `Bridge/rustc_vm/vm/src/field.rs`) built as a
symbolic value of its arguments (`clmulLowS`), and a bit reversal as x86 code computes one (`revS`): what
`Lin.check` compares rustc's values with; and the reduction (`reduceS`, `reduceShortS` for a high word with
its top bit clear) and `spread` (`spreadS`) of the same files. `eval_clmulLowS`, `eval_reduceS` and `eval_spreadS`
give the transcription's formulas (`Common.Clmul.Rust`'s `clmulLow`, `reduce`, `spread`), `eval_revS` the
reversal.
-/

namespace NativeRustcX64.Sym.Lin

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `clmul_low(a, b)`: the four classes of bit positions mod 4 of each operand, their products
xored by the class of the sum, each masked to its class. -/
def clmulLowS (a b : Sym) : Sym :=
  let msk (s : Sym) (n : Nat) : Sym := .bin .and .W64 s (.lit n)
  let xr (s t : Sym) : Sym := .bin .xor .W64 s t
  let orr (s t : Sym) : Sym := .bin .or .W64 s t
  let mulr (s t : Sym) : Sym := .bin .mul .W64 s t
  let x0 := msk a 0x1111111111111111
  let x1 := msk a 0x2222222222222222
  let x2 := msk a 0x4444444444444444
  let x3 := msk a 0x8888888888888888
  let y0 := msk b 0x1111111111111111
  let y1 := msk b 0x2222222222222222
  let y2 := msk b 0x4444444444444444
  let y3 := msk b 0x8888888888888888
  let z0 := xr (xr (xr (mulr x0 y0) (mulr x1 y3)) (mulr x2 y2)) (mulr x3 y1)
  let z1 := xr (xr (xr (mulr x0 y1) (mulr x1 y0)) (mulr x2 y3)) (mulr x3 y2)
  let z2 := xr (xr (xr (mulr x0 y2) (mulr x1 y1)) (mulr x2 y0)) (mulr x3 y3)
  let z3 := xr (xr (xr (mulr x0 y3) (mulr x1 y2)) (mulr x2 y1)) (mulr x3 y0)
  orr (orr (orr (msk z0 0x1111111111111111) (msk z1 0x2222222222222222))
    (msk z2 0x4444444444444444)) (msk z3 0x8888888888888888)

/-- A bit reversal, as x86 code computes one: `bswap`, then the nibbles, pairs and bits of each
byte swapped. -/
def revS (a : Sym) : Sym :=
  let msk (s : Sym) (n : Nat) : Sym := .bin .and .W64 s (.lit n)
  let orr (s t : Sym) : Sym := .bin .or .W64 s t
  let shl (s : Sym) (k : Nat) : Sym := .bin .shl .W64 s (.lit k)
  let shr (s : Sym) (k : Nat) : Sym := .bin .shr .W64 s (.lit k)
  let x := Sym.un .bswap .W64 a
  let y := orr (shl (msk x 0x0F0F0F0F0F0F0F0F) 4) (msk (shr x 4) 0x0F0F0F0F0F0F0F0F)
  let z := orr (shl (msk y 0x3333333333333333) 2) (msk (shr y 2) 0x3333333333333333)
  orr (shl (msk z 0x5555555555555555) 1) (msk (shr z 1) 0x5555555555555555)

/-- `reduce lo hi` (`crates/verifier/src/field.rs`, `Bridge/rustc_vm/vm/src/field.rs`): the 128-bit
`hi·x^64 + lo` modulo `x^64 + x^4 + x^3 + x + 1`, `v = hi + spill`, then `lo + v + (v << 1) + (v << 3) +
(v << 4)`. -/
def reduceS (lo hi : Sym) : Sym :=
  let xr (s t : Sym) : Sym := .bin .xor .W64 s t
  let shl (s : Sym) (k : Nat) : Sym := .bin .shl .W64 s (.lit k)
  let shr (s : Sym) (k : Nat) : Sym := .bin .shr .W64 s (.lit k)
  let spill := xr (xr (shr hi 63) (shr hi 61)) (shr hi 60)
  let v := xr hi spill
  xr (xr (xr (xr lo v) (shl v 1)) (shl v 3)) (shl v 4)

/-- `reduce lo hi` for `hi` with its top bit clear, as a carry-less product of words leaves it: the spill
without `hi >> 63`. -/
def reduceShortS (lo hi : Sym) : Sym :=
  let xr (s t : Sym) : Sym := .bin .xor .W64 s t
  let shl (s : Sym) (k : Nat) : Sym := .bin .shl .W64 s (.lit k)
  let shr (s : Sym) (k : Nat) : Sym := .bin .shr .W64 s (.lit k)
  let v := xr hi (xr (shr hi 61) (shr hi 60))
  xr (xr (xr (xr lo v) (shl v 1)) (shl v 3)) (shl v 4)

/-- A step of `spread`: `(x | x << s) & m`. -/
def spreadStepS (s m : Nat) (x : Sym) : Sym :=
  .bin .and .W64 (.bin .or .W64 x (.bin .shl .W64 x (.lit s))) (.lit m)

/-- `spread a`: the low 32 bits of `a` at the even positions of a word. -/
def spreadS (a : Sym) : Sym :=
  spreadStepS 1 0x5555555555555555 <| spreadStepS 2 0x3333333333333333 <|
    spreadStepS 4 0x0F0F0F0F0F0F0F0F <| spreadStepS 8 0x00FF00FF00FF00FF <|
    spreadStepS 16 0x0000FFFF0000FFFF <| .bin .and .W64 a (.lit 0x00000000FFFFFFFF)

end

public section

/-- `revS` reverses: checked on a variable. -/
theorem checkRev_revS : checkRev 64 (revS (.var 0)) (.var 0) = true := by decide +kernel

variable [Kraken.Labels] (env : Env)

theorem eval_revS (a : Sym) : (revS a).eval env = (a.eval env).reverse :=
  eval_eq_of_checkRev checkRev_revS { env with vars := fun _ ↦ a.eval env }

/-- `clmulLowS`'s value: `clmul_low`'s formula on the arguments' values. -/
theorem eval_clmulLowS (a b : Sym) :
    (clmulLowS a b).eval env =
      let x := a.eval env
      let y := b.eval env
      let x0 := x &&& 0x1111111111111111#64
      let x1 := x &&& 0x2222222222222222#64
      let x2 := x &&& 0x4444444444444444#64
      let x3 := x &&& 0x8888888888888888#64
      let y0 := y &&& 0x1111111111111111#64
      let y1 := y &&& 0x2222222222222222#64
      let y2 := y &&& 0x4444444444444444#64
      let y3 := y &&& 0x8888888888888888#64
      let z0 := x0 * y0 ^^^ x1 * y3 ^^^ x2 * y2 ^^^ x3 * y1
      let z1 := x0 * y1 ^^^ x1 * y0 ^^^ x2 * y3 ^^^ x3 * y2
      let z2 := x0 * y2 ^^^ x1 * y1 ^^^ x2 * y0 ^^^ x3 * y3
      let z3 := x0 * y3 ^^^ x1 * y2 ^^^ x2 * y1 ^^^ x3 * y0
      z0 &&& 0x1111111111111111#64 ||| z1 &&& 0x2222222222222222#64 |||
        z2 &&& 0x4444444444444444#64 ||| z3 &&& 0x8888888888888888#64 := by
  simp only [clmulLowS, Sym.eval, and_apply, xor_apply, or_apply, mul_apply]

/-- `reduceS`'s value: `reduce`'s formula on the arguments' values. -/
theorem eval_reduceS (lo hi : Sym) :
    (reduceS lo hi).eval env =
      let spill := (hi.eval env >>> 63) ^^^ (hi.eval env >>> 61) ^^^ (hi.eval env >>> 60)
      let v := hi.eval env ^^^ spill
      lo.eval env ^^^ v ^^^ (v <<< 1) ^^^ (v <<< 3) ^^^ (v <<< 4) := by
  simp only [reduceS, Sym.eval, xor_apply, shl_apply _ (show 1 < 64 by decide),
    shl_apply _ (show 3 < 64 by decide), shl_apply _ (show 4 < 64 by decide),
    shr_apply _ (show 63 < 64 by decide), shr_apply _ (show 61 < 64 by decide),
    shr_apply _ (show 60 < 64 by decide)]

/-- `reduceShortS`'s value, the high word's top bit clear: `reduce`'s formula, as `reduceS`'s. -/
theorem eval_reduceShortS (lo hi : Sym) (h : hi.eval env >>> 63 = 0#64) :
    (reduceShortS lo hi).eval env = (reduceS lo hi).eval env := by
  simp only [reduceShortS, reduceS, Sym.eval, xor_apply, shr_apply _ (show 63 < 64 by decide), h,
    BitVec.zero_xor]

/-- `spreadS`'s value: `spread`'s steps on the argument's value. -/
theorem eval_spreadS (a : Sym) :
    (spreadS a).eval env =
      let st (s : Nat) (m x : BitVec 64) : BitVec 64 := (x ||| x <<< s) &&& m
      st 1 0x5555555555555555#64 <| st 2 0x3333333333333333#64 <| st 4 0x0F0F0F0F0F0F0F0F#64 <|
        st 8 0x00FF00FF00FF00FF#64 <| st 16 0x0000FFFF0000FFFF#64 <| a.eval env &&& 0x00000000FFFFFFFF#64 := by
  simp only [spreadS, spreadStepS, Sym.eval, and_apply, or_apply, shl_apply _ (show 1 < 64 by decide),
    shl_apply _ (show 2 < 64 by decide), shl_apply _ (show 4 < 64 by decide),
    shl_apply _ (show 8 < 64 by decide), shl_apply _ (show 16 < 64 by decide)]

end

end NativeRustcX64.Sym.Lin
