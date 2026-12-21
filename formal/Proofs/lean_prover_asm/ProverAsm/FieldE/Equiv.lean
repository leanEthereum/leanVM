module

public import ProverAsm.FieldE.Model
public import Common.FieldLaws
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import ProverAsm.Heavy
public meta import Kraken.X64.SIMD
public meta import Spec.Field
public meta import ProverAsm.FieldE.Model

/-!
# `gf2_64x3.rs`'s scalar kernels compute the statement's `E`

`F192.toE` reads the model's three limbs as the statement's word `c0 + c1·y + c2·y^2` of
`E = K[y]/(y^3 + y + 1)`, the limbs and `E`'s coefficients in the same order, so the Rust's
`F192` is the statement's `E` and not another extension. Through it, each kernel of
`ProverAsm.FieldE.Model` is the statement's operation:

- `toE_mul`: the Karatsuba product, folded and reduced, is `E`'s product;
- `toE_mulBase`, `toE_mulBase_eq_mul`: `mul_base` scales each limb by `k` in `K`, which is
  `E`'s product by `ofK k`;
- `toE_square`: the square by spreads is `x * x`;
- `toE_frobenius`: the Frobenius is `E.frobenius`;
- `toE_inv`: the inverse is `E`'s, given that `F64::inv` is `K`'s.

The x86 reduction is `gf2_64::reduce` on each coefficient (`F192Unreduced.reduce_eq`), which is
`xor`-linear (`reduce_xor`) and gives `K`'s product on a carry-less product
(`ProverAsm.Field.reduce_clmul`); the rest is algebra in `K`, a field of characteristic two
(`Common.FieldLaws`). No product is evaluated.
-/

namespace ProverAsm.FieldE

open Polynomial BinaryField LeanVM.Parameters
open ProverAsm.Field (reduceHalves reduce_clmul eq_of_toPoly_eq toPoly_clmul)

@[expose] public section

/-! ## Words as `K` and `E` -/

/-- A 64-bit word as a `K` element: bit `i` the coefficient of `x^i`. -/
def kOf (w : BitVec 64) : K := K.ofLane (UInt64.ofBitVec w)

/-- The model's element as the statement's word, limb `i` the coefficient of `y^i`. -/
def F192.toE (a : F192) : E := E.ofLimbs (kOf a.c0) (kOf a.c1) (kOf a.c2)

/-- `xor` is `K`'s sum. -/
theorem kOf_xor (x y : BitVec 64) : kOf (x ^^^ y) = kOf x + kOf y := rfl

/-- A `K` element's lane read back. -/
theorem kOf_lane (a : K) : kOf a.lane.toBitVec = a := rfl

/-! ## `gf2_64::reduce` -/

/-- `gf2_64::reduce` is `xor`-linear. -/
theorem reduce_xor (p q : BitVec 128) :
    ProverAsm.Field.reduce (p ^^^ q) = ProverAsm.Field.reduce p ^^^ ProverAsm.Field.reduce q := by
  simp only [ProverAsm.Field.reduce, reduceHalves, BitVec.setWidth_xor,
    BitVec.ushiftRight_xor_distrib, BitVec.shiftLeft_xor_distrib]
  ac_rfl

/-- The reduction of an `xor` is the sum in `K` of the reductions. -/
theorem kOf_reduce_xor (p q : BitVec 128) :
    kOf (ProverAsm.Field.reduce (p ^^^ q)) =
      kOf (ProverAsm.Field.reduce p) + kOf (ProverAsm.Field.reduce q) := by
  rw [reduce_xor, kOf_xor]

/-- The reduced carry-less product of two words is their product in `K`. -/
theorem kOf_reduce_clmul (x y : BitVec 64) :
    kOf (ProverAsm.Field.reduce (BitVec.clmul x y)) = kOf x * kOf y := by
  have h := reduce_clmul (kOf x) (kOf y)
  exact (congrArg kOf h).trans (kOf_lane _)

/-- `gf2_64::reduce` reads a 128-bit value by its qwords. -/
theorem reduce_eq_lanes (p : BitVec 128) :
    ProverAsm.Field.reduce p = reduceHalves (p.lane 64 0) (p.lane 64 1) := by
  rw [ProverAsm.Field.lane_zero, ProverAsm.Field.lane_one]
  rfl

/-! ## `x86_64::reduce` is `gf2_64::reduce` on each coefficient -/

/-- Shifts compose. -/
private theorem ushiftRight_ushiftRight (x : BitVec 64) (a b : ℕ) :
    x >>> a >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_add]

/-- The top nibble of a word is below `16`. -/
private theorem toNat_ushiftRight_60 (h : BitVec 64) : (h >>> 60).toNat < 16 := by
  have := h.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- **The `pshufb` lookup**: on top nibbles `n0`, `n1`, the qwords are `gSpillOf n0` and
`gSpillOf n1`. The check reads every byte of `gSpill` that a nibble can index. -/
theorem shuffleBytes_gSpill (n0 n1 : BitVec 64) (h0 : n0.toNat < 16) (h1 : n1.toNat < 16) :
    BitVec.shuffleBytes (w := .W128) gSpill (pair n0 n1) = pair (gSpillOf n0) (gSpillOf n1) := by
  have hall : ∀ a b : Fin 16,
      BitVec.shuffleBytes (w := .W128) gSpill (pair (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) =
        pair (gSpillOf (BitVec.ofNat 64 a)) (gSpillOf (BitVec.ofNat 64 b)) := by
    heavy_decide
  have := hall ⟨n0.toNat, h0⟩ ⟨n1.toNat, h1⟩
  rwa [show BitVec.ofNat 64 n0.toNat = n0 from BitVec.ofNat_toNat 64 n0,
    show BitVec.ofNat 64 n1.toNat = n1 from BitVec.ofNat_toNat 64 n1] at this

/-- One qword of `reduce_lanes128` is `gf2_64::reduce`'s body. -/
private theorem lane_reduce (l h : BitVec 64) :
    l ^^^ (h ^^^ h <<< 1) ^^^ (gSpillOf (h >>> 60) ^^^ (h ^^^ h <<< 1) <<< 3) =
      reduceHalves l h := by
  simp only [gSpillOf, reduceHalves, ushiftRight_ushiftRight, BitVec.shiftLeft_xor_distrib,
    ← BitVec.shiftLeft_add]
  ac_rfl

/-- `reduce_lanes128` reduces each qword pair as `gf2_64::reduce`. -/
theorem reduceLanes128_pair (l0 l1 h0 h1 : BitVec 64) :
    reduceLanes128 (pair l0 l1) (pair h0 h1) = pair (reduceHalves l0 h0) (reduceHalves l1 h1) := by
  simp only [reduceLanes128, mapLanes_pair, xor_pair,
    shuffleBytes_gSpill _ _ (toNat_ushiftRight_60 h0) (toNat_ushiftRight_60 h1), lane_reduce]

/-- **`x86_64::reduce` is `gf2_64::reduce` on each coefficient.** -/
theorem F192Unreduced.reduce_eq (u : F192Unreduced) :
    u.reduce = ⟨ProverAsm.Field.reduce u.d0, ProverAsm.Field.reduce u.d1,
      ProverAsm.Field.reduce u.d2⟩ := by
  obtain ⟨d0, d1, d2⟩ := u
  simp only [F192Unreduced.reduce, reduce_eq_lanes]
  rw [← pair_lanes d0, ← pair_lanes d1, ← pair_lanes d2]
  simp only [unpack_lo_pair, unpack_hi_pair, lane_pair_zero, lane_pair_one, reduceLanes128_pair]

/-- The reduction of an `xor` of unreduced elements is the sum of the reductions: products
accumulate unreduced. -/
theorem toE_reduce_xor (u v : F192Unreduced) :
    (u.xor v).reduce.toE = u.reduce.toE + v.reduce.toE := by
  simp only [F192Unreduced.reduce_eq, F192Unreduced.xor, F192.toE, kOf_reduce_xor, E.add_def]

/-! ## The product -/

/-- `pclmulqdq` with immediate `0x00`: the low qwords. -/
theorem clmulQwords_00 (x0 x1 y0 y1 : BitVec 64) :
    BitVec.clmulQwords (w := .W128) (pair x0 x1) (pair y0 y1) 0x00#8 = BitVec.clmul x0 y0 := by
  rw [clmulQwords_pair]; rfl

/-- `pclmulqdq` with immediate `0x11`: the high qwords. -/
theorem clmulQwords_11 (x0 x1 y0 y1 : BitVec 64) :
    BitVec.clmulQwords (w := .W128) (pair x0 x1) (pair y0 y1) 0x11#8 = BitVec.clmul x1 y1 := by
  rw [clmulQwords_pair]; rfl

/-- `pclmulqdq` with immediate `0x01`: the high qword of the first operand, the low of the
second. -/
theorem clmulQwords_01 (x0 x1 y0 y1 : BitVec 64) :
    BitVec.clmulQwords (w := .W128) (pair x0 x1) (pair y0 y1) 0x01#8 = BitVec.clmul x1 y0 := by
  rw [clmulQwords_pair]; rfl

/-- `x86_64::mul_unreduced`'s coefficients as carry-less products of the limbs. -/
theorem mulUnreduced_eq (a b : F192) :
    mulUnreduced a b =
      let p0 : BitVec 128 := BitVec.clmul a.c0 b.c0
      let p1 : BitVec 128 := BitVec.clmul a.c1 b.c1
      let p2 : BitVec 128 := BitVec.clmul a.c2 b.c2
      let p01 : BitVec 128 := BitVec.clmul (a.c0 ^^^ a.c1) (b.c0 ^^^ b.c1)
      let p02 : BitVec 128 := BitVec.clmul (a.c0 ^^^ a.c2) (b.c0 ^^^ b.c2)
      let p12 : BitVec 128 := BitVec.clmul (a.c1 ^^^ a.c2) (b.c1 ^^^ b.c2)
      ⟨p0 ^^^ p12 ^^^ p1 ^^^ p2, p0 ^^^ p12 ^^^ p01, p0 ^^^ p1 ^^^ p02⟩ := by
  simp only [mulUnreduced, karatsuba, fold, unpack_lo_pair, lane_pair_zero, xor_pair,
    clmulQwords_00, clmulQwords_11]

/-- `(2 : K) = 0`. -/
private theorem K.two_eq_zero : (2 : K) = 0 := CharTwo.two_eq_zero

/-- **The product is `E`'s product.** -/
theorem toE_mul (a b : F192) : (mul a b).toE = a.toE * b.toE := by
  simp only [mul, F192Unreduced.reduce_eq, mulUnreduced_eq, F192.toE, kOf_reduce_xor,
    kOf_reduce_clmul, kOf_xor, E.mul_def]
  refine E.ext_c ?_ ?_ ?_
  · linear_combination (kOf a.c1 * kOf b.c1 + kOf a.c2 * kOf b.c2) * K.two_eq_zero
  · linear_combination (kOf a.c0 * kOf b.c0 + kOf a.c1 * kOf b.c1) * K.two_eq_zero
  · linear_combination (kOf a.c0 * kOf b.c0) * K.two_eq_zero

/-! ## The product by a base-field element -/

/-- `x86_64::mul_base_unreduced`'s coefficients as carry-less products of the limbs by `k`. -/
theorem mulBaseUnreduced_eq (a : F192) (k : BitVec 64) :
    mulBaseUnreduced a k = ⟨BitVec.clmul a.c0 k, BitVec.clmul a.c1 k, BitVec.clmul a.c2 k⟩ := by
  simp only [mulBaseUnreduced, setWidth_eq_pair, clmulQwords_00, clmulQwords_01]

/-- **`mul_base` scales each limb by `k` in `K`.** -/
theorem toE_mulBase (a : F192) (k : BitVec 64) :
    (mulBase a k).toE = E.ofLimbs (kOf a.c0 * kOf k) (kOf a.c1 * kOf k) (kOf a.c2 * kOf k) := by
  simp only [mulBase, F192Unreduced.reduce_eq, mulBaseUnreduced_eq, F192.toE, kOf_reduce_clmul]

/-- **`mul_base` is `E`'s product by `ofK k`.** -/
theorem toE_mulBase_eq_mul (a : F192) (k : BitVec 64) :
    (mulBase a k).toE = a.toE * ofK (kOf k) := by
  rw [toE_mulBase, E.mul_def, ofK_def]
  simp only [F192.toE, mul_zero, add_zero, zero_add]

/-! ## The square -/

/-- The bits of `evenBits`. -/
private theorem getLsbD_evenBits : ∀ m : Fin 64, evenBits.getLsbD m = (m.val % 2 == 0) := by
  heavy_decide

/-- `pdep`'s loop on `evenBits` after `n` steps: `k` has passed `⌈n / 2⌉` source bits, and the
result holds source bit `j / 2` at each even `j < n`. -/
private theorem pdep_evenBits_foldl (src : BitVec 64) (n : ℕ) (hn : n ≤ 64) :
    ((List.range n).foldl (pdepStep src evenBits) (0#64, 0)).2 = (n + 1) / 2 ∧
      ∀ j, ((List.range n).foldl (pdepStep src evenBits) (0#64, 0)).1.getLsbD j =
        (decide (j < n) && j % 2 == 0 && src.getLsbD (j / 2)) := by
  induction n with
  | zero => exact ⟨rfl, fun j ↦ by simp⟩
  | succ n ih =>
    obtain ⟨hk, hb⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (pdepStep src evenBits) (0#64, 0) = st at hk hb ⊢
    obtain ⟨acc, k⟩ := st
    simp only at hk hb
    have he : evenBits.getLsbD n = (n % 2 == 0) := getLsbD_evenBits ⟨n, by omega⟩
    by_cases hev : n % 2 = 0
    · have hm : evenBits.getLsbD n = true := by rw [he, hev]; rfl
      have hk' : k = n / 2 := by omega
      refine ⟨by simp only [pdepStep, hm, ite_true]; omega, fun j ↦ ?_⟩
      have hbit : (if src.getLsbD k then acc ||| 1#64 <<< n else acc).getLsbD j =
          (acc.getLsbD j || (decide (j = n) && src.getLsbD k)) := by
        by_cases hs : src.getLsbD k
        · simp only [hs, ite_true, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
            Bool.and_true]
          by_cases hj : j = n
          · subst hj; simp [show j < 64 by omega]
          · have : ¬ j - n = 0 ∨ j < n := by omega
            rcases this with h | h <;> simp [hj, h]
        · simp [hs]
      simp only [pdepStep, hm, ite_true, hbit, hb]
      rcases Nat.lt_trichotomy j n with h | h | h
      · simp [h, show j < n + 1 by omega, show j ≠ n by omega]
      · subst h; simp [hev, hk']
      · simp [show ¬ j < n by omega, show ¬ j < n + 1 by omega, show j ≠ n by omega]
    · have hm : evenBits.getLsbD n = false := by rw [he]; simp [hev]
      refine ⟨by simp only [pdepStep, hm, Bool.false_eq_true, ite_false]; omega, fun j ↦ ?_⟩
      simp only [pdepStep, hm, Bool.false_eq_true, ite_false, hb]
      rcases Nat.lt_trichotomy j n with h | h | h
      · simp [h, show j < n + 1 by omega]
      · subst h; simp [hev]
      · simp [show ¬ j < n by omega, show ¬ j < n + 1 by omega]

/-- `pdep` on `evenBits` puts source bit `j / 2` at each even `j`. -/
theorem getLsbD_pdep_evenBits (src : BitVec 64) (j : ℕ) :
    (pdep src evenBits).getLsbD j = (decide (j < 64) && j % 2 == 0 && src.getLsbD (j / 2)) :=
  (pdep_evenBits_foldl src 64 le_rfl).2 j

/-- `spread` moves bit `i` to bit `2i`. -/
theorem getLsbD_spread (a : BitVec 64) (j : ℕ) :
    (spread a).getLsbD j = (decide (j < 128) && j % 2 == 0 && a.getLsbD (j / 2)) := by
  simp only [spread, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    getLsbD_pdep_evenBits, BitVec.getLsbD_ushiftRight]
  rcases Nat.lt_or_ge j 64 with h | h
  · simp [h, show j < 128 by omega]
  · by_cases h' : j < 128
    · simp [h', show ¬ j < 64 by omega, show j - 64 < 64 by omega,
        show j - 64 < 128 by omega, show (j - 64) % 2 = j % 2 by omega,
        show 32 + (j - 64) / 2 = j / 2 by omega]
    · simp [h', show ¬ j < 64 by omega, show ¬ j - 64 < 64 by omega]

/-- **`spread` is the carry-less square**: in characteristic two, `f^2` is `f` with each `x^i`
moved to `x^(2i)`. -/
theorem spread_eq_clmul (a : BitVec 64) : spread a = BitVec.clmul a a := by
  apply eq_of_toPoly_eq
  rw [toPoly_clmul, ← pow_two, ← ZMod.expand_card]
  ext n
  rw [Polynomial.coeff_expand (by norm_num), toPoly_coeff, toPoly_coeff]
  have hb := getLsbD_spread a n
  by_cases h : n < 128
  · simp only [h, ↓reduceDIte]
    by_cases h2 : 2 ∣ n
    · have h64 : n / 2 < 64 := by omega
      simp only [h2, h64, ↓reduceIte, ↓reduceDIte]
      have e : (spread a).getLsb ⟨n, h⟩ = a.getLsb ⟨n / 2, h64⟩ := by
        show (spread a).getLsbD n = a.getLsbD (n / 2)
        rw [hb]; simp [h, show n % 2 = 0 by omega]
      rw [e]
    · simp only [h2, ↓reduceIte]
      have e : (spread a).getLsb ⟨n, h⟩ = false := by
        show (spread a).getLsbD n = false
        rw [hb]; simp [show n % 2 = 1 by omega]
      rw [e]; rfl
  · simp only [h, ↓reduceDIte]
    split_ifs <;> first | rfl | omega

/-- **The square is `x * x`.** -/
theorem toE_square (a : F192) : (square a).toE = a.toE * a.toE := by
  simp only [square, spread_eq_clmul, F192.toE, kOf_reduce_xor, kOf_reduce_clmul, E.mul_def]
  refine E.ext_c ?_ ?_ ?_
  · linear_combination (-(kOf a.c1 * kOf a.c2)) * K.two_eq_zero
  · linear_combination (-(kOf a.c0 * kOf a.c1 + kOf a.c1 * kOf a.c2)) * K.two_eq_zero
  · linear_combination (-(kOf a.c0 * kOf a.c2)) * K.two_eq_zero

/-! ## The Frobenius and the inverse -/

/-- **The Frobenius is `E.frobenius`.** -/
theorem toE_frobenius (a : F192) : a.frobenius.toE = E.frobenius a.toE := rfl

/-- **The sum is `E`'s sum.** -/
theorem toE_add (a b : F192) : (a.add b).toE = a.toE + b.toE := by
  rw [E.add_def]; rfl

/-- **The inverse is `E`'s inverse**, given an `F64::inv` that computes `K`'s inverse (`0` at
`0`). -/
theorem toE_inv (invF64 : BitVec 64 → BitVec 64) (hinv : ∀ w, kOf (invF64 w) = (kOf w)⁻¹)
    (a : F192) : (inv invF64 a).toE = a.toE⁻¹ := by
  have hm : (mul a.frobenius a.frobenius.frobenius).toE =
      E.frobenius a.toE * E.frobenius (E.frobenius a.toE) := by
    rw [toE_mul, toE_frobenius, toE_frobenius, toE_frobenius]
  simp only [inv]
  rw [toE_mulBase_eq_mul, hinv, E.inv_def, ← hm, ← toE_mul]
  rfl

end

end ProverAsm.FieldE
