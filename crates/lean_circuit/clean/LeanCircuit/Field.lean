/-
  LeanCircuit.Field

  The base field `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)` via CompPoly's `BF64`,
  equipped with Clean's `FiniteField K` instance and generator `G = x`.
-/

module

public import CompPoly.Fields.Binary.BF64
public import Clean.Utils.FiniteField

@[expose] public section

namespace LeanCircuit

/-- `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`. -/
abbrev K : Type := BF64

/-- Construct a `K` element from its 64-bit polynomial-basis word. -/
def K.ofBits (n : ℕ) : K := BF64.ofBitVec (BitVec.ofNat 64 n)

/-- Construct a `K` element from a `UInt64`. -/
def K.ofUInt64 (n : UInt64) : K := BF64.ofBitVec n.toBitVec

/-- Extract the 64-bit polynomial-basis word of a `K` element. -/
def K.toUInt64 (x : K) : UInt64 := UInt64.ofBitVec x.toBitVec

/-- Generator `g = x` (word `0x2`) of `K^*`. -/
def G : K := K.ofUInt64 2

/-- Fast carry-less multiplication in `K` on `UInt64`, matching `verifier::K`. -/
def clmulLow (a b : UInt64) : UInt64 :=
  let m0 : UInt64 := 0x1111111111111111
  let m1 : UInt64 := m0 <<< 1
  let m2 : UInt64 := m0 <<< 2
  let m3 : UInt64 := m0 <<< 3
  let x0 := a &&& m0; let x1 := a &&& m1; let x2 := a &&& m2; let x3 := a &&& m3
  let y0 := b &&& m0; let y1 := b &&& m1; let y2 := b &&& m2; let y3 := b &&& m3
  let z0 := (x0 * y0) ^^^ (x1 * y3) ^^^ (x2 * y2) ^^^ (x3 * y1)
  let z1 := (x0 * y1) ^^^ (x1 * y0) ^^^ (x2 * y3) ^^^ (x3 * y2)
  let z2 := (x0 * y2) ^^^ (x1 * y1) ^^^ (x2 * y0) ^^^ (x3 * y3)
  let z3 := (x0 * y3) ^^^ (x1 * y2) ^^^ (x2 * y1) ^^^ (x3 * y0)
  (z0 &&& m0) ||| (z1 &&& m1) ||| (z2 &&& m2) ||| (z3 &&& m3)

/-- Bit-reverse a `UInt64`. -/
def reverseBits64 (x : UInt64) : UInt64 := Id.run do
  let mut r : UInt64 := 0
  for i in [:64] do
    if (x >>> i.toUInt64) &&& 1 != 0 then
      r := r ||| (1 <<< (63 - i).toUInt64)
  return r

/-- Multiply two `K` words modulo `x^64 + x^4 + x^3 + x + 1`, matching `verifier::K`. -/
def mulKWord (a b : UInt64) : UInt64 :=
  let lo := clmulLow a b
  let hi := reverseBits64 (clmulLow (reverseBits64 a) (reverseBits64 b)) >>> 1
  let spill := (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)
  let v := hi ^^^ spill
  lo ^^^ v ^^^ (v <<< 1) ^^^ (v <<< 3) ^^^ (v <<< 4)

/-- Compute `g^e` as a `UInt64` word, matching `verifier::circuit::gpow`. -/
def gpowWord (e : UInt64) : UInt64 := Id.run do
  let mut result : UInt64 := 1
  let mut base : UInt64 := 2
  let mut exp := e % 0xFFFFFFFFFFFFFFFF
  while exp > 0 do
    if exp &&& 1 == 1 then
      result := mulKWord result base
    base := mulKWord base base
    exp := exp >>> 1
  return result

/-- `a^e` in `K` on `UInt64`. -/
def powKWord (a e : UInt64) : UInt64 := Id.run do
  let mut result : UInt64 := 1
  let mut base := a
  let mut exp := e
  while exp > 0 do
    if exp &&& 1 == 1 then
      result := mulKWord result base
    base := mulKWord base base
    exp := exp >>> 1
  return result

/-- Multiplicative inverse `a^(2^64 - 2)` in `K` (`0` maps to `0`). -/
def invKWord (a : UInt64) : UInt64 :=
  powKWord a 0xFFFFFFFFFFFFFFFE

/-- `g^e` as a `K` element. -/
def gpow (e : UInt64) : K := K.ofUInt64 (gpowWord e)

/-- Decidable equality on `K` via bit representation. -/
instance instDecidableEqK : DecidableEq K := fun a b ↦
  decidable_of_iff (a.toBitVec = b.toBitVec) BF64.toBitVec_injective.eq_iff

/-- Clean's `FiniteField K` instance over `GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`. -/
instance instFiniteFieldK : FiniteField K where
  val x := x.toBitVec.toNat
  fromNat := K.ofBits
  size := 2 ^ 64
  val_lt x := x.toBitVec.isLt
  val_injective := fun _ _ h ↦ BF64.toBitVec_injective (BitVec.eq_of_toNat_eq h)
  val_fromNat n hn := by simp [K.ofBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  val_zero := rfl
  val_one := rfl

/-- `x * value` in `K` (reduction polynomial `x^64 + x^4 + x^3 + x + 1`, low bits `0x1B`). -/
def timesXWord (v : UInt64) : UInt64 :=
  (v <<< 1) ^^^ (if (v >>> 63) != 0 then 0x1B else 0)

/-- The challenge extension field `E = K[y]/(y^2 + x * y + 1)`, matching `verifier::E`. -/
structure E where
  c0 : UInt64
  c1 : UInt64
deriving Repr, DecidableEq, Inhabited

namespace E

def zero : E := ⟨0, 0⟩
def one : E := ⟨1, 0⟩
def gen : E := ⟨2, 0⟩
def y : E := ⟨0, 1⟩

def ofK (k : UInt64) : E := ⟨k, 0⟩

def add (a b : E) : E := ⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1⟩

def mulK (a : E) (k : UInt64) : E := ⟨mulKWord a.c0 k, mulKWord a.c1 k⟩

/-- Multiplication in `E = K[y]/(y^2 + x*y + 1)` via Karatsuba. -/
def mul (a b : E) : E :=
  let p0 := mulKWord a.c0 b.c0
  let p1 := mulKWord a.c1 b.c1
  let mid := mulKWord (a.c0 ^^^ a.c1) (b.c0 ^^^ b.c1) ^^^ p0 ^^^ p1
  ⟨p0 ^^^ p1, mid ^^^ timesXWord p1⟩

def square (a : E) : E :=
  let s0 := mulKWord a.c0 a.c0
  let s1 := mulKWord a.c1 a.c1
  ⟨s0 ^^^ s1, timesXWord s1⟩

/-- Frobenius `a^(2^64)`: fixes `K`, sends `y` to `y + x`. -/
def frobenius (a : E) : E := ⟨a.c0 ^^^ timesXWord a.c1, a.c1⟩

def pow (a : E) (exponent : UInt64) : E := Id.run do
  let mut base := a
  let mut out := E.one
  let mut n := exponent
  while n != 0 do
    if n &&& 1 == 1 then
      out := E.mul out base
    base := E.square base
    n := n >>> 1
  return out

def inv (a : E) : E :=
  let m := a.frobenius
  let norm := E.mul a m
  E.mulK m (invKWord norm.c0)

def sum (xs : Array E) : E := xs.foldl E.add E.zero

/-- Packing two `K` lanes `(lo, hi)` into a degree-2 extension pair `(lo, hi)` (representing `lo + y * hi`)
is injective. -/
theorem pack_injective {lo1 hi1 lo2 hi2 : K}
    (h : (lo1, hi1) = (lo2, hi2)) : lo1 = lo2 ∧ hi1 = hi2 :=
  Prod.mk.inj h

/-- Adding `E.ofK lo` and `⟨0, hi⟩` equals `⟨lo, hi⟩` (bit-exact `lo + y * hi` packing in `E`). -/
theorem add_ofK_y (lo hi : UInt64) : E.add (E.ofK lo) ⟨0, hi⟩ = ⟨lo, hi⟩ := by
  simp [E.add, E.ofK]

/-- Bit-exact `lo + y * hi` packing in `E` is injective on `(lo, hi)`. -/
theorem packE_injective {lo1 hi1 lo2 hi2 : UInt64}
    (h : E.add (E.ofK lo1) ⟨0, hi1⟩ = E.add (E.ofK lo2) ⟨0, hi2⟩) :
    lo1 = lo2 ∧ hi1 = hi2 := by
  rw [add_ofK_y, add_ofK_y] at h
  exact ⟨congrArg E.c0 h, congrArg E.c1 h⟩

end E

instance : Add E := ⟨E.add⟩
instance : Mul E := ⟨E.mul⟩
instance : Zero E := ⟨E.zero⟩
instance : One E := ⟨E.one⟩

#guard mulKWord 3 5 == 15
#guard mulKWord 7 11 == 49
#guard gpowWord 0 == 1
#guard gpowWord 1 == 2
#guard gpowWord 64 == 0x1B
#guard mulKWord 0x123456789abcdef1 (invKWord 0x123456789abcdef1) == 1
#guard E.mul E.y E.y == ⟨1, 2⟩
#guard E.mul ⟨0x123456789abcdef1, 0xfedcba9876543210⟩ (E.inv ⟨0x123456789abcdef1, 0xfedcba9876543210⟩) == E.one

end LeanCircuit
