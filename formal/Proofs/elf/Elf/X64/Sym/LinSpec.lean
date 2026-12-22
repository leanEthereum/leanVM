module

public import Elf.X64.Sym.LinSound

/-!
# Reference values for `Lin.check`

`clmul_low` (`crates/verifier/src/field.rs`, and the same in `Bridge/rustc_vm/vm/src/field.rs`) built as a
symbolic value of its arguments (`clmulLowS`), and a bit reversal as x86 code computes one (`revS`): what
`Lin.check` compares rustc's values with. `eval_clmulLowS` gives the transcription's formula
(`Common.Clmul.Rust`'s `clmulLow`), `eval_revS` the reversal.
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

end

end NativeRustcX64.Sym.Lin
