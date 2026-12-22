module

public import Fast.Field
public import Kraken.X64.SIMD

/-!
# `F192`'s product as the clmul kernels compute it

A copy of `prover-fv/a-foldrows`' `ProverAsm/Whir/X64/FoldRows/Field.lean`, for the closure of
`vertical::products_into`, until a shared module holds it for both.

`fold_rows`' inner loop (`interp(lo, hi, r) = lo + r·(lo + hi)`, `primitives::field::gf2_64x3`'s
x86 kernels inlined) multiplies two elements of `E = K[y]/(y^3 + y + 1)` by six carry-less products
of 64-bit limbs (`VPCLMULQDQ`, Kraken's `BitVec.clmul`), Karatsuba with the fold of `y^3` and `y^4`
in one XOR network, then reduces each 128-bit coefficient modulo `x^64 + x^4 + x^3 + x + 1`.

- `lane_mul`: the statement's product of two `K` lanes is the reduction `red` of their carry-less
  product, low word `pl` and high word `ph`;
- `red_xor`, `pl_xor_left`, …: the reduction and the product are linear over XOR;
- `mul_c0`, `mul_c1`, `mul_c2`: the limbs of `r·d` as the reductions of the XOR network of the six
  products;
- `red_asm`: the reduction as the code computes it, `lo ^ z ^ z·x^3 ^ spill(hi >> 60)` with
  `z = hi ^ hi·x`, the last term the table lookup (`spill`).
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open LeanVM.Parameters LeanVM.Fast.Field

@[expose] public section

/-! ## Kraken's carry-less product as the statement's loop -/

/-- Kraken's `BitVec.clmul` loop from bit `i`, `n` bits left: the statement's `clmulWide`. -/
theorem clmulWide_eq_foldl (x y : BitVec 64) (n i : Nat) (acc : BitVec 128) :
    clmulWide n (y >>> i) (x.setWidth 128 <<< i) acc =
      (List.range' i n).foldl
        (fun acc j => if y.getLsbD j then acc ^^^ (x.setWidth 128 <<< j) else acc) acc := by
  induction n generalizing i acc with
  | zero => rfl
  | succ n ih =>
    rw [clmulWide, ← BitVec.shiftRight_add, ← BitVec.shiftLeft_add, ih (i + 1),
      List.range'_succ, List.foldl_cons, BitVec.getLsbD_ushiftRight, Nat.add_zero]

/-- **Kraken's carry-less product is the statement's loop** over the second factor's bits. -/
theorem clmul_eq (x y : BitVec 64) : BitVec.clmul x y = clmulWide 64 y (x.setWidth 128) 0 := by
  have h := clmulWide_eq_foldl x y 64 0 0
  rw [BitVec.ushiftRight_zero, BitVec.shiftLeft_zero] at h
  rw [h]
  show (List.range 64).foldl _ 0#128 = _
  rw [List.range_eq_range']
  rfl

theorem wide_zero_left (b : UInt64) : wide 0 b = b.toBitVec.setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_wide, BitVec.getLsbD_setWidth]
  by_cases h : i < 64
  · simp [h, hi]
  · simp [h, BitVec.getLsbD_of_ge b.toBitVec i (by omega)]

theorem wide_lo (h l : UInt64) : (wide h l).setWidth 64 = l.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, getLsbD_wide]
  simp [hi]

theorem wide_hi (h l : UInt64) : (wide h l >>> 64).setWidth 64 = h.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, getLsbD_wide]
  simp [hi, show ¬64 + i < 64 by omega]

/-! ## Products and the reduction on words -/

/-- The low word of the carry-less product. -/
def pl (a b : BitVec 64) : BitVec 64 := (BitVec.clmul a b).setWidth 64

/-- The high word of the carry-less product. -/
def ph (a b : BitVec 64) : BitVec 64 := (BitVec.clmul a b >>> 64).setWidth 64

/-- The statement's reduction of the 128-bit word `hi·x^64 + lo`, on words. -/
def red (lo hi : BitVec 64) : BitVec 64 :=
  (K.reduce (UInt64.ofBitVec hi) (UInt64.ofBitVec lo)).toBitVec

/-- **The product of two `K` lanes** is the reduction of their carry-less product. -/
theorem lane_mul (a b : BitVec 64) :
    (K.ofLane (UInt64.ofBitVec a) * K.ofLane (UInt64.ofBitVec b)).lane.toBitVec =
      red (pl a b) (ph a b) := by
  show (K.reduce (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).1
    (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).2).toBitVec = _
  have hw := wide_clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0
  rw [wide_zero, clmulWide_comm _ _ 64 (BitVec.ushiftRight_eq_zero (by simp)),
    wide_zero_left, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, ← clmul_eq] at hw
  have h1 := wide_hi (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).1
    (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).2
  have h2 := wide_lo (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).1
    (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).2
  rw [hw] at h1 h2
  unfold red pl ph
  rw [h1, h2, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]

theorem xor_lc (a b c : BitVec 64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

/-- The UInt64 shifts by the constants the reduction uses, as shifts by numbers. -/
theorem shl_u (x : BitVec 64) (k : UInt64) : x <<< (k.toBitVec % 64) = x <<< (k.toNat % 64) := by
  rw [BitVec.shiftLeft_eq']
  congr 1

theorem shr_u (x : BitVec 64) (k : UInt64) : x >>> (k.toBitVec % 64) = x >>> (k.toNat % 64) := by
  rw [BitVec.ushiftRight_eq']
  congr 1

/-- The statement's reduction on words, its shifts by numbers. -/
theorem red_def (lo hi : BitVec 64) : red lo hi =
    lo ^^^ (hi ^^^ hi <<< 1 ^^^ hi <<< 3 ^^^ hi <<< 4) ^^^
      ((hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60) ^^^ (hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60) <<< 1 ^^^
        (hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60) <<< 3 ^^^ (hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60) <<< 4) := by
  simp only [red, K.reduce, K.tailLow, K.tailHigh, UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, shl_u, shr_u]
  rfl

/-- **The reduction is linear.** -/
theorem red_xor (l h l' h' : BitVec 64) : red (l ^^^ l') (h ^^^ h') = red l h ^^^ red l' h' := by
  simp only [red_def, BitVec.shiftLeft_xor_distrib, BitVec.ushiftRight_xor_distrib]
  ac_rfl

/-! ## Linearity of the carry-less product -/

theorem ite_xor (c : Bool) (a t : BitVec 128) :
    (if c then a ^^^ t else a) = a ^^^ (if c then t else 0) := by
  cases c <;> simp

/-- A fold that adds a term per index is linear in the terms. -/
theorem foldl_xor (l : List Nat) (c c' c'' : Nat → Bool) (t t' t'' : Nat → BitVec 128)
    (h : ∀ j, (if c'' j then t'' j else 0) = (if c j then t j else 0) ^^^ (if c' j then t' j else 0))
    (acc acc' : BitVec 128) :
    l.foldl (fun a j => if c'' j then a ^^^ t'' j else a) (acc ^^^ acc') =
      l.foldl (fun a j => if c j then a ^^^ t j else a) acc ^^^
        l.foldl (fun a j => if c' j then a ^^^ t' j else a) acc' := by
  induction l generalizing acc acc' with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ite_xor, ite_xor (c j), ite_xor (c' j), h j,
      show acc ^^^ acc' ^^^ ((if c j then t j else 0) ^^^ (if c' j then t' j else 0)) =
        (acc ^^^ (if c j then t j else 0)) ^^^ (acc' ^^^ (if c' j then t' j else 0)) by ac_rfl]
    exact ih _ _

theorem clmul_xor_left (x x' y : BitVec 64) :
    BitVec.clmul (x ^^^ x') y = BitVec.clmul x y ^^^ BitVec.clmul x' y := by
  show (List.range 64).foldl _ 0#128 = (List.range 64).foldl _ 0#128 ^^^ (List.range 64).foldl _ 0#128
  rw [show (0#128 : BitVec 128) = 0#128 ^^^ 0#128 from rfl]
  refine foldl_xor _ _ _ _ _ _ _ (fun j => ?_) _ _
  rw [BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib]
  cases y.getLsbD j <;> simp

theorem clmul_xor_right (x y y' : BitVec 64) :
    BitVec.clmul x (y ^^^ y') = BitVec.clmul x y ^^^ BitVec.clmul x y' := by
  show (List.range 64).foldl _ 0#128 = (List.range 64).foldl _ 0#128 ^^^ (List.range 64).foldl _ 0#128
  rw [show (0#128 : BitVec 128) = 0#128 ^^^ 0#128 from rfl]
  refine foldl_xor _ _ _ _ _ _ _ (fun j => ?_) _ _
  rw [BitVec.getLsbD_xor]
  cases y.getLsbD j <;> cases y'.getLsbD j <;> simp

theorem pl_xor_left (a a' b : BitVec 64) : pl (a ^^^ a') b = pl a b ^^^ pl a' b := by
  simp only [pl, clmul_xor_left, BitVec.setWidth_xor]

theorem pl_xor_right (a b b' : BitVec 64) : pl a (b ^^^ b') = pl a b ^^^ pl a b' := by
  simp only [pl, clmul_xor_right, BitVec.setWidth_xor]

theorem ph_xor_left (a a' b : BitVec 64) : ph (a ^^^ a') b = ph a b ^^^ ph a' b := by
  simp only [ph, clmul_xor_left, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]

theorem ph_xor_right (a b b' : BitVec 64) : ph a (b ^^^ b') = ph a b ^^^ ph a b' := by
  simp only [ph, clmul_xor_right, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]

/-! ## `E`'s product -/

/-- The reduction of a product's two words, the statement's product. -/
abbrev rp (a b : BitVec 64) : BitVec 64 := red (pl a b) (ph a b)

theorem xor_cancel_left (x y : BitVec 64) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

section
variable (r d : E)

/-- The limbs of an element as words. -/
abbrev lw0 (x : E) : BitVec 64 := x.c0.lane.toBitVec
abbrev lw1 (x : E) : BitVec 64 := x.c1.lane.toBitVec
abbrev lw2 (x : E) : BitVec 64 := x.c2.lane.toBitVec

theorem k_mul (a b : K) : (a * b).lane.toBitVec = rp a.lane.toBitVec b.lane.toBitVec := by
  have := lane_mul a.lane.toBitVec b.lane.toBitVec
  rw [UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at this
  exact this

theorem k_add (a b : K) : (a + b).lane.toBitVec = a.lane.toBitVec ^^^ b.lane.toBitVec := by
  show (a.lane ^^^ b.lane).toBitVec = _
  rw [UInt64.toBitVec_xor]

set_option linter.unusedSimpArgs false in
/-- **Limb 0 of `r·d`**: `p0 + p1 + p2 + p12`. -/
theorem mul_c0 : lw0 (r * d) =
    red (pl (lw0 r) (lw0 d) ^^^ pl (lw1 r) (lw1 d) ^^^ pl (lw2 r) (lw2 d) ^^^
        pl (lw1 r ^^^ lw2 r) (lw1 d ^^^ lw2 d))
      (ph (lw0 r) (lw0 d) ^^^ ph (lw1 r) (lw1 d) ^^^ ph (lw2 r) (lw2 d) ^^^
        ph (lw1 r ^^^ lw2 r) (lw1 d ^^^ lw2 d)) := by
  show (r.c0 * d.c0 + (r.c1 * d.c2 + r.c2 * d.c1)).lane.toBitVec = _
  simp only [k_add, k_mul, rp, ← red_xor, pl_xor_left, pl_xor_right, ph_xor_left, ph_xor_right]
  congr 1 <;> simp only [lw0, lw1, lw2, BitVec.xor_assoc, BitVec.xor_comm, xor_lc, BitVec.xor_self,
    BitVec.xor_zero, BitVec.zero_xor, xor_cancel_left]

set_option linter.unusedSimpArgs false in
/-- **Limb 1 of `r·d`**: `p0 + p01 + p12`. -/
theorem mul_c1 : lw1 (r * d) =
    red (pl (lw0 r) (lw0 d) ^^^ pl (lw0 r ^^^ lw1 r) (lw0 d ^^^ lw1 d) ^^^
        pl (lw1 r ^^^ lw2 r) (lw1 d ^^^ lw2 d))
      (ph (lw0 r) (lw0 d) ^^^ ph (lw0 r ^^^ lw1 r) (lw0 d ^^^ lw1 d) ^^^
        ph (lw1 r ^^^ lw2 r) (lw1 d ^^^ lw2 d)) := by
  show (r.c0 * d.c1 + r.c1 * d.c0 + (r.c1 * d.c2 + r.c2 * d.c1) + r.c2 * d.c2).lane.toBitVec = _
  simp only [k_add, k_mul, rp, ← red_xor, pl_xor_left, pl_xor_right, ph_xor_left, ph_xor_right]
  congr 1 <;> simp only [lw0, lw1, lw2, BitVec.xor_assoc, BitVec.xor_comm, xor_lc, BitVec.xor_self,
    BitVec.xor_zero, BitVec.zero_xor, xor_cancel_left]

set_option linter.unusedSimpArgs false in
/-- **Limb 2 of `r·d`**: `p0 + p1 + p02`. -/
theorem mul_c2 : lw2 (r * d) =
    red (pl (lw0 r) (lw0 d) ^^^ pl (lw1 r) (lw1 d) ^^^ pl (lw0 r ^^^ lw2 r) (lw0 d ^^^ lw2 d))
      (ph (lw0 r) (lw0 d) ^^^ ph (lw1 r) (lw1 d) ^^^ ph (lw0 r ^^^ lw2 r) (lw0 d ^^^ lw2 d)) := by
  show (r.c0 * d.c2 + r.c1 * d.c1 + r.c2 * d.c0 + r.c2 * d.c2).lane.toBitVec = _
  simp only [k_add, k_mul, rp, ← red_xor, pl_xor_left, pl_xor_right, ph_xor_left, ph_xor_right]
  congr 1 <;> simp only [lw0, lw1, lw2, BitVec.xor_assoc, BitVec.xor_comm, xor_lc, BitVec.xor_self,
    BitVec.xor_zero, BitVec.zero_xor, xor_cancel_left]

end

/-! ## The reduction as the code computes it -/

/-- What the top nibble of the high word spills past `x^63` after one fold, folded again: the
table `.LCPI693_0` the code looks up by the nibble. -/
def spill (y : BitVec 64) : BitVec 64 :=
  let s := y ^^^ y >>> 1 ^^^ y >>> 3
  s ^^^ s <<< 1 ^^^ s <<< 3 ^^^ s <<< 4

/-- **The reduction as the code computes it**: `lo ^ z ^ z·x^3 ^ spill (hi >> 60)`, `z = hi ^ 2·hi`. -/
theorem red_asm (lo hi : BitVec 64) :
    red lo hi = lo ^^^ (hi ^^^ (hi + hi)) ^^^ (hi ^^^ (hi + hi)) <<< 3 ^^^ spill (hi >>> 60) := by
  have h2 : hi + hi = hi <<< 1 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 1 = 2#64 by decide]
    rw [show hi + hi = hi * 2#64 by bv_omega]
  have s3 : hi >>> 60 >>> 3 = hi >>> 63 := by rw [← BitVec.shiftRight_add]
  have s1 : hi >>> 60 >>> 1 = hi >>> 61 := by rw [← BitVec.shiftRight_add]
  simp only [red_def, spill, h2, s1, s3, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  ac_rfl

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
