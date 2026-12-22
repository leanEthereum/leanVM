module

public import ProverAsm.FieldE.Lanes
public import ProverAsm.Field.Reduce

/-!
# `gf2_64x3.rs`'s scalar `F192` kernels on the pinned tier

The prover's `F192` (`crates/prover/primitives/src/field/gf2_64x3.rs`) is
`K[y]/(y^3 + y + 1)` over `K = GF(2^64)`: three `u64` limbs, the coefficients of `y^0`, `y^1`,
`y^2`. This module writes, as Lean functions, the code that the x86 tier with `pclmulqdq`,
`ssse3` and `bmi2` (`x86v3clmul`) compiles for each scalar operation, step by step as the Rust
writes it, with the intrinsics as Kraken's instruction semantics (`Kraken.X64.SIMD`):

- the product `F192 * F192` (`impl Mul`): `x86_64::mul_unreduced`, the six products of
  `x86_64::karatsuba` folded by `x86_64::fold`, then `x86_64::reduce`, the three 128-bit
  coefficients reduced in two registers by `x86_64::reduce_lanes128`;
- `F192::mul_base`: `x86_64::mul_base_unreduced`, three products, then `x86_64::reduce`;
- `F192::square`: each limb spread by `gf2_64::x86_64::spread` (`pdep`), the `y`-fold, and
  `gf2_64::reduce` on each coefficient;
- `F192::frobenius`, a shuffle of the limbs and one `xor`;
- `F192::inv`: the norm to `K`, with `F64::inv` a parameter (`gf2_64.rs`, its own model).

`ProverAsm.FieldE.Equiv` proves each equal to the statement's operation on `E`.
-/

namespace ProverAsm.FieldE

@[expose] public section

/-! ## The types -/

/-- `F192`: the coefficients of `y^0`, `y^1`, `y^2`, bit `i` of each the coefficient of
`x^i`. -/
structure F192 where
  /-- The coefficient of `y^0`. -/
  c0 : BitVec 64
  /-- The coefficient of `y^1`. -/
  c1 : BitVec 64
  /-- The coefficient of `y^2`. -/
  c2 : BitVec 64

/-- `F192Unreduced`: the 128-bit coefficients of `y^0`, `y^1`, `y^2`, each the value of its
`[low, high]` words, the low word in bits `0` to `63`, as the x86 kernels move them to and from an
`xmm` register. -/
structure F192Unreduced where
  /-- The coefficient of `y^0`. -/
  d0 : BitVec 128
  /-- The coefficient of `y^1`. -/
  d1 : BitVec 128
  /-- The coefficient of `y^2`. -/
  d2 : BitVec 128

namespace F192

/-- `impl Add`: the limbs' `xor`. -/
def add (a b : F192) : F192 := ⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1, a.c2 ^^^ b.c2⟩

/-- `F192::frobenius`: `c0 + c1·y + c2·y^2 ↦ c0 + c2·y + (c1 + c2)·y^2`. -/
def frobenius (a : F192) : F192 := ⟨a.c0, a.c2, a.c1 ^^^ a.c2⟩

end F192

/-- `impl BitXor for F192Unreduced`: the coefficients' `xor`. -/
def F192Unreduced.xor (u v : F192Unreduced) : F192Unreduced :=
  ⟨u.d0 ^^^ v.d0, u.d1 ^^^ v.d1, u.d2 ^^^ v.d2⟩

/-! ## The product -/

/-- `x86_64::fold`: Karatsuba's recombination and the `y`-fold in one `xor` network. -/
def fold {V : Type} (p0 p1 p2 p01 p02 p12 : V) (xor : V → V → V) : V × V × V :=
  let q := xor p0 p12
  (xor (xor q p1) p2, xor q p01, xor (xor p0 p1) p02)

/-- `x86_64::karatsuba`: the operand registers `[c0, c1]`, `[c2, c0 ^ c1]` and
`[c0 ^ c2, c1 ^ c2]`, six `pclmulqdq`, then `fold`. -/
def karatsuba (a b : F192) : BitVec 128 × BitVec 128 × BitVec 128 :=
  let a01 := pair a.c0 a.c1
  let b01 := pair b.c0 b.c1
  let aT := pair a.c2 (a.c0 ^^^ a.c1)
  let bT := pair b.c2 (b.c0 ^^^ b.c1)
  let aS := a01 ^^^ BitVec.unpack (w := .W128) .W64 false aT aT
  let bS := b01 ^^^ BitVec.unpack (w := .W128) .W64 false bT bT
  let p0 := BitVec.clmulQwords (w := .W128) a01 b01 0x00#8
  let p1 := BitVec.clmulQwords (w := .W128) a01 b01 0x11#8
  let p02 := BitVec.clmulQwords (w := .W128) aS bS 0x00#8
  let p12 := BitVec.clmulQwords (w := .W128) aS bS 0x11#8
  let p2 := BitVec.clmulQwords (w := .W128) aT bT 0x00#8
  let p01 := BitVec.clmulQwords (w := .W128) aT bT 0x11#8
  fold p0 p1 p2 p01 p02 p12 (· ^^^ ·)

/-- `x86_64::mul_unreduced`: the three registers of `karatsuba`. -/
def mulUnreduced (a b : F192) : F192Unreduced :=
  let (d0, d1, d2) := karatsuba a b
  ⟨d0, d1, d2⟩

/-- `x86_64::mul_base_unreduced`: `[c0, c1]` and `[c2, 0]` against `[k, 0]`, three
`pclmulqdq`. -/
def mulBaseUnreduced (a : F192) (k : BitVec 64) : F192Unreduced :=
  let a01 := pair a.c0 a.c1
  let a2 := a.c2.setWidth 128
  let kk := k.setWidth 128
  ⟨BitVec.clmulQwords (w := .W128) a01 kk 0x00#8, BitVec.clmulQwords (w := .W128) a01 kk 0x01#8,
    BitVec.clmulQwords (w := .W128) a2 kk 0x00#8⟩

/-! ## The reduction -/

/-- The value `G_SPILL_256`'s byte `n` holds for a top nibble `n` of a high word: the bits
`spill = n ^ n >> 1 ^ n >> 3` that `hi · (x^4 + x^3 + x + 1)` pushes past `x^63`, times
`x^4 + x^3 + x + 1`. -/
def gSpillOf (n : BitVec 64) : BitVec 64 :=
  let spill := n ^^^ (n >>> 1) ^^^ (n >>> 3)
  spill ^^^ (spill <<< 1) ^^^ (spill <<< 3) ^^^ (spill <<< 4)

/-- The 16 bytes of `G_SPILL_256` that `x86_64::reduce_lanes128` loads: byte `n` is
`gSpillOf n` (`shuffleBytes_gSpill` checks the bytes that a lookup reads). -/
def gSpill : BitVec 128 := 0xc3d8eef59982b4af6c77415a362d1b00#128

/-- `x86_64::reduce_lanes128`: qword `i` is `lo_i ^ g(hi_i) ^ g(spill_i)`, with
`g(y) = z ^ z << 3` for `z = y ^ y << 1` and `g(spill_i)` a `pshufb` lookup on the top nibble of
`hi_i`. -/
def reduceLanes128 (lo hi : BitVec 128) : BitVec 128 :=
  let gs := BitVec.shuffleBytes (w := .W128) gSpill
    (BitVec.mapLanes (simdW := .W128) .W64 (· >>> 60) hi)
  let z := hi ^^^ BitVec.mapLanes (simdW := .W128) .W64 (· <<< 1) hi
  (lo ^^^ z) ^^^ (gs ^^^ BitVec.mapLanes (simdW := .W128) .W64 (· <<< 3) z)

/-- `x86_64::reduce`: the coefficients of `y^0` and `y^1` reduced in one register, that of `y^2`
in another. -/
def F192Unreduced.reduce (u : F192Unreduced) : F192 :=
  let c01 := reduceLanes128 (BitVec.unpack (w := .W128) .W64 false u.d0 u.d1)
    (BitVec.unpack (w := .W128) .W64 true u.d0 u.d1)
  let c2 := reduceLanes128 u.d2 (BitVec.unpack (w := .W128) .W64 true u.d2 u.d2)
  ⟨c01.lane 64 0, c01.lane 64 1, c2.lane 64 0⟩

/-- `impl Mul for F192`: `mul_unreduced`, then `reduce`. -/
def mul (a b : F192) : F192 := (mulUnreduced a b).reduce

/-- `F192::mul_base`: `mul_base_unreduced`, then `reduce`. -/
def mulBase (a : F192) (k : BitVec 64) : F192 := (mulBaseUnreduced a k).reduce

/-! ## The square -/

/-- One step of `pdep`'s loop (Intel SDM): at a set bit `m` of the mask, bit `m` of the result is
the source's next bit `k`, and `k` advances. -/
def pdepStep (src mask : BitVec 64) (st : BitVec 64 × ℕ) (m : ℕ) : BitVec 64 × ℕ :=
  if mask.getLsbD m then
    (if src.getLsbD st.2 then st.1 ||| (1#64 <<< m) else st.1, st.2 + 1)
  else st

/-- `pdep` (`_pdep_u64`): the source's low bits deposited at the mask's set bits, from the
lowest. -/
def pdep (src mask : BitVec 64) : BitVec 64 :=
  ((List.range 64).foldl (pdepStep src mask) (0#64, 0)).1

/-- `EVEN` of `gf2_64::x86_64::spread`: bits `0, 2, 4, …`. -/
def evenBits : BitVec 64 := 0x5555555555555555#64

/-- `gf2_64::x86_64::spread`, the carry-less square: each 32-bit half of `a` deposited on the
even bits of one word. -/
def spread (a : BitVec 64) : BitVec 128 :=
  let lo := pdep a evenBits
  let hi := pdep (a >>> 32) evenBits
  lo.setWidth 128 ||| (hi.setWidth 128 <<< 64)

/-- `F192::square`: each limb squared as a 128-bit polynomial, `y^4 = y^2 + y` folded, and each
coefficient reduced by `gf2_64::reduce`. -/
def square (a : F192) : F192 :=
  let s0 := spread a.c0
  let s1 := spread a.c1
  let s2 := spread a.c2
  ⟨ProverAsm.Field.reduce s0, ProverAsm.Field.reduce s2, ProverAsm.Field.reduce (s1 ^^^ s2)⟩

/-! ## The inverse -/

/-- `F192::inv`: `m = φ(a)·φ²(a)` for the Frobenius `φ`, the norm `a·m`, and `m` scaled by the
norm's inverse in `K`, which `invF64` (`F64::inv`) computes. -/
def inv (invF64 : BitVec 64 → BitVec 64) (a : F192) : F192 :=
  let m := mul a.frobenius a.frobenius.frobenius
  let norm := mul a m
  mulBase m (invF64 norm.c0)

end

end ProverAsm.FieldE
