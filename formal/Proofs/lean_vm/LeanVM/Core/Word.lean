/-
  LeanVM.Core.Word

  The compile-time words of the zkDSL: literal embeddings, g-powers by square-and-multiply, field
  powers, limbs and bits, and the Keccak padding's words.
-/

module

public import Spec.Field
import Common.FieldLaws
public import Mathlib.Algebra.Group.Monoid

/-!
# Compile-time words

What the compiler computes in `F192` while folding (`crates/zkdsl_compiler/src/lib.rs` at leanVM `029b584a0d`,
`lower/eval.rs`), on the Spec's fields:

* `word c0 c1 c2`, the element `c0 + c1·y + c2·y²` from three 64-bit limbs; `litField n`, the word
  whose low two limbs a 128-bit source literal's bits spell (the compiler's `field::word`);
* `powBin`, square-and-multiply over the bits of the exponent, and `gpowK e = g^e` by it
  (`g_pow_u128`, proved equal to `gpow e` by `gpowK_eq`); `fieldPow` (`field_pow`);
* `limbsOf` and `wordBit`, a word's limbs and bits as the hints read them;
* the shape of a `KECCAK` state in cells (`stateCells`, `blockCells`) and the padding's words:
  `byteWord pos v`, the byte `v` at byte `pos` of a message cell (`xor_byte`), and
  `keccakPadValue`, the padding's first byte at the start of a cell (`keccak_pad_value`,
  `crates/zkdsl_compiler/src/lower/builtins.rs` at leanVM `029b584a0d`); the bytes themselves are the Spec's
  (`Protocol.KeccakHash.padFirst`, `padLast`, `rate`).
-/

namespace LeanVM.Core

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- `2^128`, the bound of a source literal and of the compiler's integer arithmetic (`u128`). -/
def u128Bound : Nat := 2 ^ 128

/-- `2^64`. -/
def u64Bound : Nat := 2 ^ 64

/-- `2^32`, the bound of a compile-time index (`u32`). -/
def u32Bound : Nat := 2 ^ 32

/-- The word with these three 64-bit limbs (`F192::new`), the top one `0` unless given. -/
def word (c0 c1 : Nat) (c2 : Nat := 0) : E := E.ofLimbs (K.ofBits c0) (K.ofBits c1) (K.ofBits c2)

/-- A source literal, the word whose low two limbs its 128 bits spell (the compiler's `field::word`). -/
def litField (n : Nat) : E := word (n % u64Bound) (n / u64Bound % u64Bound) 0

/-- `acc · b^e`, by square-and-multiply over at most `fuel` bits of `e`. -/
def powBin {M : Type} [Mul M] : Nat → M → M → Nat → M
  | 0, _, acc, _ => acc
  | f + 1, b, acc, e =>
      if e = 0 then acc else powBin f (b * b) (if e % 2 = 1 then acc * b else acc) (e / 2)

theorem powBin_eq {M : Type} [Monoid M] :
    ∀ (f : Nat) (b acc : M) (e : Nat), e < 2 ^ f → powBin f b acc e = acc * b ^ e
  | 0, b, acc, e, h => by
      have : e = 0 := by simpa using h
      simp [powBin, this]
  | f + 1, b, acc, e, h => by
      unfold powBin
      by_cases he : e = 0
      · simp [he]
      · simp only [he, ↓reduceIte]
        rw [powBin_eq f _ _ _ (by rw [pow_succ] at h; omega)]
        have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
          rw [pow_mul, sq]
        rw [hsq]
        rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
        · simp only [h2, zero_ne_one, ↓reduceIte]
          congr 2
          omega
        · simp only [h2, ↓reduceIte]
          rw [mul_assoc, ← pow_succ']
          congr 2
          omega

/-- `g^e` for `e < 2^128` (`g_pow_u128`), by square-and-multiply. -/
def gpowK (e : Nat) : K := powBin 128 g 1 e

theorem gpowK_eq {e : Nat} (h : e < u128Bound) : gpowK e = addressOfIndex e := by
  rw [gpowK, powBin_eq 128 g 1 e h, one_mul]

/-- `g^e` as a word. -/
def gpowE (e : Nat) : E := ofK (gpowK e)

/-- `b^k` for `k < 2^32` (`field_pow`). -/
def fieldPow (b : E) (k : Nat) : E := powBin 32 b 1 k

/-- `g⁻¹`, as `g^(2^64 - 2)` (`G.inv()`): the range check's runtime bound multiplies by it. -/
def gInv : K := gpowK (2 ^ 64 - 2)

/-- The three limbs of a word as natural numbers. -/
def limbsOf (x : E) : Nat × Nat × Nat :=
  ((x.limb 0).lane.toNat, (x.limb 1).lane.toNat, (x.limb 2).lane.toNat)

/-- Bit `i < 192` of a word, limb `i / 64` first; `false` past it. -/
def wordBit (x : E) (i : Nat) : Bool :=
  let (c0, c1, c2) := limbsOf x
  let l := if i / 64 = 0 then c0 else if i / 64 = 1 then c1 else if i / 64 = 2 then c2 else 0
  (l / 2 ^ (i % 64)) % 2 = 1

/-- The cells a state takes: its nine rate cells, then its four capacity cells (`STATE_CELLS`,
`crates/isa/src/lib.rs`). -/
def stateCells : Nat := 13

/-- A state's capacity cells, lanes `17` to `24` (`CAP_CELLS`, `crates/isa/src/lib.rs`). -/
def capCells : Nat := 4

/-- The message cells a block of `136` bytes covers (`RATE_CELLS`, `crates/isa/src/lib.rs`). -/
def blockCells : Nat := 9

/-- The byte `v < 256` at byte `pos % 16` of a message cell, little-endian in limb `0` then limb
`1`, as the word XORed into the cell (`xor_byte`). -/
def byteWord (pos v : Nat) : E :=
  let byte := pos % 16
  let w := v * 2 ^ (8 * (byte % 8))
  if byte < 8 then word w 0 0 else word 0 w 0

/-- A cell holding the padding's first byte at its start (`keccak_pad_value`). -/
def keccakPadValue : E := word Protocol.KeccakHash.padFirst.toNat 0 0

end
end LeanVM.Core
