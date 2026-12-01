/-
  LeanVM.Frontend.Lower.Field

  The field the back end folds constants in (`crates/zkdsl_compiler/src/field.rs` at leanVM
  `bf12670566`): a machine word as its two limbs, with the few operations the lowering needs.
-/

module

public import Statement.Field

/-!
# Words

A word of `E` is kept as its two 64-bit limbs (`W`, the Rust compiler's `F128 { c0, c1 }`), which
is what the lowering compares, hashes and writes into a `SET`. Sums are limbwise `XOR`; products,
powers and `g`'s inverse go through the Spec's fields (`Statement/Field.lean`). `g = x`, so the
literal `2` is `g`.
-/

namespace LeanVM.Frontend.Lower

open LeanVM.Parameters

@[expose] public section

/-- A word of `E` by its limbs, `c0` the `y^0` coefficient (`F128`). -/
structure W where
  c0 : UInt64
  c1 : UInt64
  deriving BEq, Hashable, Inhabited, Repr

namespace W

/-- `0`. -/
def zero : W := ⟨0, 0⟩

/-- `1`. -/
def one : W := ⟨1, 0⟩

/-- The word whose bits are `n`'s, `c0` its low 64 bits (`word`). -/
def ofNat (n : Nat) : W := ⟨(n % 2 ^ 64).toUInt64, (n / 2 ^ 64 % 2 ^ 64).toUInt64⟩

/-- The integer whose bits spell the word, `c0` low (`int`). -/
def toNat (w : W) : Nat := w.c0.toNat + w.c1.toNat * 2 ^ 64

/-- As an element of `E`. -/
def toE (w : W) : E := E.ofLimbs (K.ofBits w.c0.toNat) (K.ofBits w.c1.toNat)

/-- An element of `E` by its limbs. -/
def ofE (x : E) : W := ⟨(x.limb 0).toBitVec.toNat.toUInt64, (x.limb 1).toBitVec.toNat.toUInt64⟩

/-- An element of `K` as a word, in the `y^0` limb (`F128::from(F64)`). -/
def ofK (x : K) : W := ⟨x.toBitVec.toNat.toUInt64, 0⟩

/-- The sum: limbwise `XOR`. -/
def add (a b : W) : W := ⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1⟩

/-- The product in `E`. -/
def mul (a b : W) : W := ofE (a.toE * b.toE)

instance : Add W := ⟨add⟩
instance : Mul W := ⟨mul⟩

/-- The base-field element a word is, or `none` when its `y` coefficient is nonzero (`as_base`). -/
def asBase (w : W) : Option UInt64 := if w.c1 == 0 then some w.c0 else none

end W

/-- `b^e` in `K` by square-and-multiply over the bits of `e` (`Base::pow`). -/
def kPow (b : K) (e : Nat) : K := Id.run do
  let mut (base, out, e) := (b, (1 : K), e)
  while e != 0 do
    if e % 2 == 1 then out := out * base
    base := base * base
    e := e / 2
  return out

/-- `g^e`, as a word (`F64::G.pow(e).into()`, `g_pow`). -/
def gPow (e : Nat) : W := W.ofK (kPow g e)

/-- `g⁻¹ = g^(2^64 - 2)`, as a word (`F64::G.inv()`). -/
def gInv : W := gPow (2 ^ 64 - 2)

/-- `g^(-start)` as an element of `K` (`F64::G.pow(start).inv()`). -/
def gPowInv (start : Nat) : UInt64 := (W.ofK (kPow (kPow g start) (2 ^ 64 - 2))).c0

/-- `b^k` by square-and-multiply, `k < 2^32` (`field_pow`). -/
def fieldPow (b : W) (k : Nat) : W := Id.run do
  let mut (acc, sq, k) := (W.one, b, k)
  while k > 0 do
    if k % 2 == 1 then acc := acc * sq
    k := k / 2
    if k > 0 then sq := sq * sq
  return acc

end
end LeanVM.Frontend.Lower
