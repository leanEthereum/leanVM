module

public import Kraken.X64.SIMD
public import Common.FieldBridgeK

/-!
# Kraken's carry-less product is the product in `GF(2)[x]`

A word of `w` bits is the polynomial over `GF(2)` whose coefficient of `x^i` is bit `i`: CompPoly's
`toPoly`, which carries `xor` to the sum (`toPoly_xor`) and is injective
(`BF64.bitVec_toPoly_injective`). Kraken's `BitVec.clmul`, the semantics of `pclmulqdq` and
`vpclmulqdq` on one pair of qwords, is CompPoly's `carryLessMul` with the factors swapped
(`clmul_eq_carryLessMul`), so it is the product of the polynomials (`toPoly_clmul`). Its laws follow
from the ring's, with no evaluation of a product: commutativity (`clmul_comm`), associativity on the
widened words (`clmul_assoc`), distributivity over `xor` (`clmul_xor`, `xor_clmul`), and its zeros
(`clmul_zero`, `zero_clmul`).
-/

namespace ProverAsm.Field

open Polynomial BinaryField

@[expose] public section

/-- A loop over `List.range n` is `Fin.foldl n` over the same indices. -/
theorem foldl_range_eq_foldl {α : Type} (g : α → ℕ → α) (x : α) (n : ℕ) :
    (List.range n).foldl g x = Fin.foldl n (fun acc (i : Fin n) ↦ g acc i) x := by
  induction n with
  | zero => rw [List.range_zero, List.foldl_nil, Fin.foldl_zero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Fin.foldl_succ_last, List.foldl_cons,
      List.foldl_nil]
    simp only [Fin.val_castSucc, Fin.val_last]

/-- **Kraken's carry-less product is CompPoly's**, the factors swapped: Kraken adds `a·x^i` for
each set bit `i` of `b`, CompPoly `b·x^i` for each set bit `i` of `a`. -/
theorem clmul_eq_carryLessMul {w : ℕ} (a b : BitVec w) :
    BitVec.clmul a b = carryLessMul (w := 2 * w) b a := by
  rw [BitVec.clmul, carryLessMul, foldl_range_eq_foldl]
  rfl

/-- A word widened is the same polynomial. -/
theorem toPoly_setWidth {v : ℕ} (w : ℕ) (a : BitVec v) (h : v ≤ w) :
    toPoly (a.setWidth w) = toPoly a :=
  toPoly_zeroExtendTo a h

/-- **The carry-less product is the product of the polynomials.** -/
theorem toPoly_clmul {w : ℕ} (a b : BitVec w) :
    toPoly (BitVec.clmul a b) = toPoly a * toPoly b := by
  rw [clmul_eq_carryLessMul, toPoly_carryLessMul _ _ (by omega), mul_comm]

/-- Two words of a width are equal when their polynomials are. -/
theorem eq_of_toPoly_eq {w : ℕ} {a b : BitVec w} (h : toPoly a = toPoly b) : a = b :=
  BF64.bitVec_toPoly_injective h

theorem clmul_comm {w : ℕ} (a b : BitVec w) : BitVec.clmul a b = BitVec.clmul b a :=
  eq_of_toPoly_eq (by rw [toPoly_clmul, toPoly_clmul, mul_comm])

/-- Associativity, the single factor widened to the product's width. -/
theorem clmul_assoc {w : ℕ} (a b c : BitVec w) :
    BitVec.clmul (BitVec.clmul a b) (c.setWidth (2 * w)) =
      BitVec.clmul (a.setWidth (2 * w)) (BitVec.clmul b c) :=
  eq_of_toPoly_eq (by
    rw [toPoly_clmul, toPoly_clmul, toPoly_clmul, toPoly_clmul, toPoly_setWidth _ _ (by omega),
      toPoly_setWidth _ _ (by omega), mul_assoc])

theorem clmul_xor {w : ℕ} (a b c : BitVec w) :
    BitVec.clmul a (b ^^^ c) = BitVec.clmul a b ^^^ BitVec.clmul a c :=
  eq_of_toPoly_eq (by rw [toPoly_xor, toPoly_clmul, toPoly_clmul, toPoly_clmul, toPoly_xor, mul_add])

theorem xor_clmul {w : ℕ} (a b c : BitVec w) :
    BitVec.clmul (a ^^^ b) c = BitVec.clmul a c ^^^ BitVec.clmul b c := by
  rw [clmul_comm, clmul_xor, clmul_comm c, clmul_comm c]

theorem clmul_zero {w : ℕ} (a : BitVec w) : BitVec.clmul a 0#w = 0#(2 * w) :=
  eq_of_toPoly_eq (by rw [toPoly_clmul, toPoly_zero_eq_zero, toPoly_zero_eq_zero, mul_zero])

theorem zero_clmul {w : ℕ} (b : BitVec w) : BitVec.clmul 0#w b = 0#(2 * w) := by
  rw [clmul_comm, clmul_zero]

end

end ProverAsm.Field
