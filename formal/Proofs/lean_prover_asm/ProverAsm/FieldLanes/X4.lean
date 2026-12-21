module

public import ProverAsm.FieldLanes.Reduce
public import Common.KBits
public import Mathlib.Data.Fin.VecNotation
import Common.FieldLaws
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# `x4.rs`: four lanes of `K` and `E` in `ymm` registers

The lane-wise reference of `crates/prover/primitives/src/field/x4.rs`, on Kraken's values of the
registers, and its equality with the statement's `K` and `E`, lane by lane.

The layout, as in the Rust:

- `F64x4` (`x4.rs:16`): one register, lane `i` in qword `i` (`F64x4.get`).
- `F192x4` (`x4.rs:21`): three registers, register `k` holding coefficient `k` of lanes `0..4`
  (`F192x4.get`).
- `Mixed4` (`x4.rs:25`): per coefficient, the 128-bit unreduced partials of the even lanes (`even`,
  lane `2 j` in block `j`) apart from those of the odd lanes (`odd`, lane `2 j + 1` in block `j`):
  the even products are `vpclmulqdq` with immediate `0x00`, the odd ones `0x11`
  (`Mixed4.unreduced`, `Mixed4.get`).
- `Sum4` (`x4.rs:32`): per coefficient, two 128-bit partials whose sum is the sum over the lanes.

A product of two `E` words is Karatsuba's six carry-less products and one `fold` (`x86_64::fold`
of `gf2_64x3.rs`), the three 128-bit coefficients of the unreduced product (`mulWide` per lane),
each then reduced (`F192Unreduced.reduce`). The vector forms read lane by lane are these scalar
forms (`lane_karatsuba`, with `ProverAsm.Lanes.ClmulQwords`' `vpclmulqdq` lemmas), and the scalar
forms are `E`'s product (`reduce_mulWide`), so:

- `F64x4.get_mul`, `F192x4.get_mul`: the products are `K`'s and `E`'s, lane by lane;
- `Mixed4.get_mulUnreduced`, `Mixed4.get_add`, `Mixed4.get_xor`, `Mixed4.get_reduce`,
  `Mixed4.sum_eq`: the accumulator of unreduced products;
- `Sum4.reduce_mulSum`, `Sum4.reduce_xor`: the lane sums.
-/

namespace ProverAsm.FieldLanes

open LeanVM.Parameters ProverAsm.Lanes

@[expose] public section

/-! ## The scalar forms -/

/-- `gf2_64.rs`'s `reduce` of a 128-bit product, as a `K` word. -/
def toK (p : BitVec 128) : K := K.ofBitVec (ProverAsm.Field.reduce p)

/-- `F192Unreduced::reduce` (`gf2_64x3.rs:451`): each 128-bit coefficient reduced. -/
def F192Unreduced.reduce (w : Fin 3 → BitVec 128) : E := E.ofLimbs (toK (w 0)) (toK (w 1)) (toK (w 2))

/-- `x86_64::fold` (`gf2_64x3.rs:758`): Karatsuba's recombination and the `y`-fold of the six
products `p0 = a0 b0`, `p1 = a1 b1`, `p2 = a2 b2` and `pij = (ai + aj)(bi + bj)`, for any register
width. -/
def fold {V : Type} (p0 p1 p2 p01 p02 p12 : V) (xor : V → V → V) : Fin 3 → V :=
  let q := xor p0 p12
  ![xor (xor q p1) p2, xor q p01, xor (xor p0 p1) p02]

/-- One lane's unreduced product of `E` words: `fold` of the six carry-less products of their
coefficients, as `gf2_64x3.rs`'s `x86_64::karatsuba` computes it on one pair. -/
def mulWide (x y : Fin 3 → BitVec 64) : Fin 3 → BitVec 128 :=
  let sum (i j : Fin 3) := BitVec.clmul (x i ^^^ x j) (y i ^^^ y j)
  fold (BitVec.clmul (x 0) (y 0)) (BitVec.clmul (x 1) (y 1)) (BitVec.clmul (x 2) (y 2)) (sum 0 1)
    (sum 0 2) (sum 1 2) (· ^^^ ·)

/-! ## The registers, as in the Rust -/

/-- `clmul::<I>` (`x4.rs:42`): `vpclmulqdq` with immediate `I`. -/
def clmul (imm : BitVec 8) (a b : BitVec 256) : BitVec 256 := BitVec.clmulQwords (w := .W256) a b imm

/-- `karatsuba` (`x4.rs:49`): the `y`-folded Karatsuba product, its six coefficient products taken
by `product`. -/
def karatsuba (a b : Fin 3 → BitVec 256) (product : BitVec 256 → BitVec 256 → BitVec 256) :
    Fin 3 → BitVec 256 :=
  let sum (i j : Fin 3) := product (a i ^^^ a j) (b i ^^^ b j)
  fold (product (a 0) (b 0)) (product (a 1) (b 1)) (product (a 2) (b 2)) (sum 0 1) (sum 0 2)
    (sum 1 2) (· ^^^ ·)

/-- `reduce_lanes` (`x4.rs:57`): the two blocks of each coefficient register summed (`vmovdqa` of
the low block, `vextracti128` of the high one, `vpxor`), then `F192Unreduced::reduce`. -/
def reduceLanes (c : Fin 3 → BitVec 256) : E :=
  F192Unreduced.reduce fun k ↦ (c k).lane 128 0 ^^^ (c k).lane 128 1

/-- `F64x4` (`x4.rs:16`): four `K` words in one register. -/
structure F64x4 where
  /-- The register. -/
  reg : BitVec 256

/-- `F192x4` (`x4.rs:21`): four `E` words in three registers. -/
structure F192x4 where
  /-- Register `k` holds coefficient `k` of the four lanes. -/
  regs : Fin 3 → BitVec 256

/-- `Mixed4` (`x4.rs:25`): per-lane unreduced sums of products. -/
structure Mixed4 where
  /-- Per coefficient, the even lanes' 128-bit partials: lane `2 j` in block `j`. -/
  even : Fin 3 → BitVec 256
  /-- Per coefficient, the odd lanes' 128-bit partials: lane `2 j + 1` in block `j`. -/
  odd : Fin 3 → BitVec 256

/-- `Sum4` (`x4.rs:32`): unreduced sums of products over the lanes. -/
structure Sum4 where
  /-- Per coefficient, two 128-bit partials, one per block. -/
  regs : Fin 3 → BitVec 256

/-- Lane `i` of an `F64x4`: qword `i` (`to_array`). -/
def F64x4.get (v : F64x4) (i : Fin 4) : K := K.ofBitVec (v.reg.lane 64 i)

/-- `F64x4::load` and `F64x4::new` (`x4.rs:75`): lane `i` from word `i`. -/
def F64x4.load (k : Fin 4 → K) : F64x4 := ⟨BitVec.ofLanes .W256 .W64 fun i ↦ (k i).toBitVec⟩

/-- `F64x4::splat` (`x4.rs:81`, `vpbroadcastq`): the word in every lane. -/
def F64x4.splat (k : K) : F64x4 := F64x4.load fun _ ↦ k

/-- `Add for F64x4` (`x4.rs:95`): `vpxor`. -/
def F64x4.add (a b : F64x4) : F64x4 := ⟨a.reg ^^^ b.reg⟩

/-- `Mul for F64x4` (`x4.rs:103`): the even and odd lanes' products, reduced. -/
def F64x4.mul (a b : F64x4) : F64x4 := ⟨reduceHalves256 (clmul 0x00#8 a.reg b.reg) (clmul 0x11#8 a.reg b.reg)⟩

/-- Lane `i` of an `F192x4`: qword `i` of each register (`store`, `write`, `to_array`). -/
def F192x4.get (v : F192x4) (i : Fin 4) : E :=
  E.ofLimbs (K.ofBitVec ((v.regs 0).lane 64 i)) (K.ofBitVec ((v.regs 1).lane 64 i))
    (K.ofBitVec ((v.regs 2).lane 64 i))

/-- `F192x4::load` (`x4.rs:129`): one plane per coefficient (`_mm256_set_epi64x`). -/
def F192x4.load (e : Fin 4 → E) : F192x4 :=
  ⟨![(F64x4.load fun i ↦ (e i).c0).reg, (F64x4.load fun i ↦ (e i).c1).reg,
    (F64x4.load fun i ↦ (e i).c2).reg]⟩

/-- `F192x4::splat` (`x4.rs:116`): the word in every lane. -/
def F192x4.splat (e : E) : F192x4 := F192x4.load fun _ ↦ e

/-- `Add for F192x4` (`x4.rs:228`): `vpxor` per register. -/
def F192x4.add (a b : F192x4) : F192x4 := ⟨fun k ↦ a.regs k ^^^ b.regs k⟩

/-- `From<F64x4> for F192x4` (`x4.rs:218`): the embedding of `K`. -/
def F192x4.ofF64x4 (k : F64x4) : F192x4 := ⟨![k.reg, 0#256, 0#256]⟩

/-- `F192x4::mul_unreduced` (`x4.rs:163`): the even lanes' products (`0x00`) and the odd lanes'
(`0x11`). -/
def F192x4.mulUnreduced (a b : F192x4) : Mixed4 :=
  ⟨karatsuba a.regs b.regs (clmul 0x00#8), karatsuba a.regs b.regs (clmul 0x11#8)⟩

/-- `F192x4::mul_sum` (`x4.rs:173`): each coefficient product of the even and the odd lanes summed
before the one `fold`. -/
def F192x4.mulSum (a b : F192x4) : Sum4 :=
  ⟨karatsuba a.regs b.regs fun x y ↦ clmul 0x00#8 x y ^^^ clmul 0x11#8 x y⟩

/-- `Mixed4::ZERO` (`x4.rs:235`). -/
def Mixed4.zero : Mixed4 := ⟨fun _ ↦ 0#256, fun _ ↦ 0#256⟩

/-- `Mixed4::add` (`x4.rs:242`): `c[i] · k[i]` added to lane `i`, three base products per half. -/
def Mixed4.add (m : Mixed4) (c : F192x4) (k : F64x4) : Mixed4 :=
  ⟨fun i ↦ m.even i ^^^ clmul 0x00#8 (c.regs i) k.reg,
    fun i ↦ m.odd i ^^^ clmul 0x11#8 (c.regs i) k.reg⟩

/-- `BitXorAssign for Mixed4` (`x4.rs:269`). -/
def Mixed4.xor (m n : Mixed4) : Mixed4 :=
  ⟨fun i ↦ m.even i ^^^ n.even i, fun i ↦ m.odd i ^^^ n.odd i⟩

/-- `Mixed4::reduce` (`x4.rs:259`): each coefficient's lanes reduced (`reduce_halves256`). -/
def Mixed4.reduce (m : Mixed4) : F192x4 := ⟨fun i ↦ reduceHalves256 (m.even i) (m.odd i)⟩

/-- `Mixed4::sum` (`x4.rs:254`): the four lanes summed, reduced once. -/
def Mixed4.sum (m : Mixed4) : E := reduceLanes fun i ↦ m.even i ^^^ m.odd i

/-- `Mul for F192x4` (`x4.rs:183`). -/
def F192x4.mul (a b : F192x4) : F192x4 := (F192x4.mulUnreduced a b).reduce

/-- `Sum4::ZERO` (`x4.rs:190`). -/
def Sum4.zero : Sum4 := ⟨fun _ ↦ 0#256⟩

/-- `BitXorAssign for Sum4` (`x4.rs:201`). -/
def Sum4.xor (s t : Sum4) : Sum4 := ⟨fun k ↦ s.regs k ^^^ t.regs k⟩

/-- `Sum4::reduce` (`x4.rs:194`). -/
def Sum4.reduce (s : Sum4) : E := reduceLanes s.regs

/-! ## The meaning of `Mixed4` -/

/-- Lane `i`'s three 128-bit partials: block `i / 2` of `even` for an even lane, of `odd` for an
odd one. -/
def Mixed4.unreduced (m : Mixed4) (i : Fin 4) (c : Fin 3) : BitVec 128 :=
  (if i.val % 2 = 0 then m.even c else m.odd c).lane 128 (i.val / 2)

/-- Lane `i` of a `Mixed4`: its partials reduced. -/
def Mixed4.get (m : Mixed4) (i : Fin 4) : E := F192Unreduced.reduce (m.unreduced i)

/-! ## The scalar forms are `K`'s and `E`'s operations -/

theorem reduce_xor (p q : BitVec 128) :
    ProverAsm.Field.reduce (p ^^^ q) = ProverAsm.Field.reduce p ^^^ ProverAsm.Field.reduce q := by
  simp only [ProverAsm.Field.reduce, ProverAsm.Field.reduceHalves, BitVec.setWidth_xor,
    BitVec.ushiftRight_xor_distrib, BitVec.shiftLeft_xor_distrib]
  ac_rfl

theorem toK_xor (p q : BitVec 128) : toK (p ^^^ q) = toK p + toK q := by
  rw [toK, reduce_xor, K.add_def]
  rfl

/-- `toK_xor` at the width of a carry-less product of qwords. -/
theorem toK_xor' (p q : BitVec (2 * 64)) : toK (p ^^^ q) = toK p + toK q := toK_xor p q

theorem toK_zero : toK 0#128 = 0 := by
  rw [toK, show ProverAsm.Field.reduce 0#128 = 0#64 by
    simp [ProverAsm.Field.reduce, ProverAsm.Field.reduceHalves]]
  rfl

/-- A reduced carry-less product is `K`'s product. -/
theorem toK_clmul (x y : BitVec 64) : toK (BitVec.clmul x y) = K.ofBitVec x * K.ofBitVec y :=
  congrArg K.ofBitVec (ProverAsm.Field.reduce_clmul (K.ofBitVec x) (K.ofBitVec y))

theorem F192Unreduced.reduce_xor (u v : Fin 3 → BitVec 128) :
    F192Unreduced.reduce (fun c ↦ u c ^^^ v c) = F192Unreduced.reduce u + F192Unreduced.reduce v := by
  simp only [F192Unreduced.reduce, toK_xor, E.add_def]

theorem F192Unreduced.reduce_zero : F192Unreduced.reduce (fun _ ↦ 0#128) = 0 := by
  simp only [F192Unreduced.reduce, toK_zero, E.zero_def]

/-- **One lane's Karatsuba product, reduced, is `E`'s product.** -/
theorem reduce_mulWide (x y : Fin 3 → BitVec 64) :
    F192Unreduced.reduce (mulWide x y) =
      E.ofLimbs (K.ofBitVec (x 0)) (K.ofBitVec (x 1)) (K.ofBitVec (x 2)) *
        E.ofLimbs (K.ofBitVec (y 0)) (K.ofBitVec (y 1)) (K.ofBitVec (y 2)) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  simp only [F192Unreduced.reduce, mulWide, fold, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ProverAsm.Field.clmul_xor,
    ProverAsm.Field.xor_clmul, toK_xor, toK_xor', toK_clmul, E.mul_def]
  generalize K.ofBitVec (x 0) = a0
  generalize K.ofBitVec (x 1) = a1
  generalize K.ofBitVec (x 2) = a2
  generalize K.ofBitVec (y 0) = b0
  generalize K.ofBitVec (y 1) = b1
  generalize K.ofBitVec (y 2) = b2
  refine E.ext_c ?_ ?_ ?_
  · linear_combination (a1 * b1 + a2 * b2) * h2
  · linear_combination (a0 * b0 + a1 * b1) * h2
  · linear_combination (a0 * b0) * h2

/-- A coefficient triple times one word, each coefficient reduced, is the product by `ofK`. -/
theorem reduce_clmul_base (x : Fin 3 → BitVec 64) (y : BitVec 64) :
    F192Unreduced.reduce (fun c ↦ BitVec.clmul (x c) y) =
      E.ofLimbs (K.ofBitVec (x 0)) (K.ofBitVec (x 1)) (K.ofBitVec (x 2)) * ofK (K.ofBitVec y) := by
  simp [F192Unreduced.reduce, toK_clmul, E.mul_def, ofK_def]

/-! ## The registers read lane by lane -/

/-- `vpclmulqdq` with `0x00`, on an even lane `i`: block `i / 2` is lane `i`'s product. -/
theorem lane_clmul_00 (x y : BitVec 256) (i : Nat) (hi4 : i < 4) (h : i % 2 = 0) :
    (clmul 0x00#8 x y).lane 128 (i / 2) = BitVec.clmul (x.lane 64 i) (y.lane 64 i) := by
  rw [clmul, clmulQwords_lane_00 x y (i / 2) (by show i / 2 < 2; omega),
    show 2 * (i / 2) = i by omega]

/-- `vpclmulqdq` with `0x11`, on an odd lane `i`: block `i / 2` is lane `i`'s product. -/
theorem lane_clmul_11 (x y : BitVec 256) (i : Nat) (hi4 : i < 4) (h : i % 2 = 1) :
    (clmul 0x11#8 x y).lane 128 (i / 2) = BitVec.clmul (x.lane 64 i) (y.lane 64 i) := by
  rw [clmul, clmulQwords_lane_11 x y (i / 2) (by show i / 2 < 2; omega),
    show 2 * (i / 2) + 1 = i by omega]

theorem lane_fold (p0 p1 p2 p01 p02 p12 : BitVec 256) (j : Nat) (c : Fin 3) :
    (fold p0 p1 p2 p01 p02 p12 (· ^^^ ·) c).lane 128 j =
      fold (p0.lane 128 j) (p1.lane 128 j) (p2.lane 128 j) (p01.lane 128 j) (p02.lane 128 j)
        (p12.lane 128 j) (· ^^^ ·) c := by
  fin_cases c <;> simp [fold, lane_xor]

/-- **`karatsuba` read on one block** is `mulWide` of one lane's qwords, when `product` is that
lane's carry-less product there. -/
theorem lane_karatsuba (a b : Fin 3 → BitVec 256) (product : BitVec 256 → BitVec 256 → BitVec 256)
    (j l : Nat) (h : ∀ x y, (product x y).lane 128 j = BitVec.clmul (x.lane 64 l) (y.lane 64 l))
    (c : Fin 3) :
    (karatsuba a b product c).lane 128 j =
      mulWide (fun k ↦ (a k).lane 64 l) (fun k ↦ (b k).lane 64 l) c := by
  simp only [karatsuba, mulWide]
  rw [lane_fold]
  simp only [h, lane_xor]

/-- `karatsuba` is additive in `product`. -/
theorem karatsuba_xor (a b : Fin 3 → BitVec 256) (P Q : BitVec 256 → BitVec 256 → BitVec 256)
    (c : Fin 3) :
    karatsuba a b (fun x y ↦ P x y ^^^ Q x y) c = karatsuba a b P c ^^^ karatsuba a b Q c := by
  fin_cases c <;>
    simp only [karatsuba, fold, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    ac_rfl

/-! ## `F64x4` -/

theorem F64x4.lane_load (k : Fin 4 → K) (i : Fin 4) : (F64x4.load k).reg.lane 64 i = (k i).toBitVec := by
  rw [F64x4.load, lane_ofLanes .W256 .W64 _ _ i i.isLt]
  rfl

theorem F64x4.get_load (k : Fin 4 → K) (i : Fin 4) : (F64x4.load k).get i = k i := by
  rw [F64x4.get, F64x4.lane_load]
  rfl

theorem F64x4.get_splat (k : K) (i : Fin 4) : (F64x4.splat k).get i = k :=
  F64x4.get_load _ i

theorem F64x4.get_add (a b : F64x4) (i : Fin 4) : (a.add b).get i = a.get i + b.get i := by
  rw [F64x4.get, F64x4.add, lane_xor, K.add_def]
  rfl

/-- **`Mul for F64x4` is `K`'s product, lane by lane.** -/
theorem F64x4.get_mul (a b : F64x4) (i : Fin 4) : (a.mul b).get i = a.get i * b.get i := by
  rw [F64x4.get, F64x4.mul, reduceHalves256_lane _ _ _ i.isLt]
  have hi := i.isLt
  have hprod : (if i.val % 2 = 0 then clmul 0x00#8 a.reg b.reg else clmul 0x11#8 a.reg b.reg).lane
      128 (i.val / 2) = BitVec.clmul (a.reg.lane 64 i) (b.reg.lane 64 i) := by
    split
    · exact lane_clmul_00 _ _ _ hi (by assumption)
    · exact lane_clmul_11 _ _ _ hi (by omega)
  rw [hprod]
  exact toK_clmul _ _

/-! ## `F192x4` -/

theorem F192x4.get_load (e : Fin 4 → E) (i : Fin 4) : (F192x4.load e).get i = e i := by
  simp only [F192x4.get, F192x4.load, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, F64x4.lane_load, K.ofBitVec_toBitVec]

theorem F192x4.get_splat (e : E) (i : Fin 4) : (F192x4.splat e).get i = e :=
  F192x4.get_load _ i

theorem F192x4.get_add (a b : F192x4) (i : Fin 4) : (a.add b).get i = a.get i + b.get i := by
  simp only [F192x4.get, F192x4.add, lane_xor, E.add_def, K.add_def, K.toBitVec_ofBitVec]

theorem F192x4.get_ofF64x4 (k : F64x4) (i : Fin 4) : (F192x4.ofF64x4 k).get i = ofK (k.get i) := by
  simp only [F192x4.get, F192x4.ofF64x4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, F64x4.get, lane_zero_bv, ofK_def]
  rfl

/-! ## `Mixed4` -/

/-- **The unreduced products, lane by lane, are `mulWide` of the lanes' coefficients.** -/
theorem Mixed4.unreduced_mulUnreduced (a b : F192x4) (i : Fin 4) :
    (F192x4.mulUnreduced a b).unreduced i =
      mulWide (fun k ↦ (a.regs k).lane 64 i) (fun k ↦ (b.regs k).lane 64 i) := by
  have hi := i.isLt
  funext c
  simp only [Mixed4.unreduced, F192x4.mulUnreduced]
  split
  · exact lane_karatsuba _ _ _ _ _ (fun x y ↦ lane_clmul_00 x y _ hi (by assumption)) c
  · exact lane_karatsuba _ _ _ _ _ (fun x y ↦ lane_clmul_11 x y _ hi (by omega)) c

/-- **`mul_unreduced` is `E`'s product, lane by lane.** -/
theorem Mixed4.get_mulUnreduced (a b : F192x4) (i : Fin 4) :
    (F192x4.mulUnreduced a b).get i = a.get i * b.get i := by
  rw [Mixed4.get, Mixed4.unreduced_mulUnreduced, reduce_mulWide]
  rfl

/-- **`Mixed4::reduce` keeps each lane's value.** -/
theorem Mixed4.get_reduce (m : Mixed4) (i : Fin 4) : m.reduce.get i = m.get i := by
  simp only [F192x4.get, Mixed4.reduce, reduceHalves256_lane _ _ _ i.isLt]
  rfl

/-- **`Mul for F192x4` is `E`'s product, lane by lane.** -/
theorem F192x4.get_mul (a b : F192x4) (i : Fin 4) : (a.mul b).get i = a.get i * b.get i := by
  rw [F192x4.mul, Mixed4.get_reduce, Mixed4.get_mulUnreduced]

theorem Mixed4.get_zero (i : Fin 4) : Mixed4.zero.get i = 0 := by
  have h : Mixed4.zero.unreduced i = fun _ ↦ 0#128 := by
    funext c
    simp only [Mixed4.unreduced, Mixed4.zero, ite_self, lane_zero_bv]
  rw [Mixed4.get, h, F192Unreduced.reduce_zero]

theorem Mixed4.get_xor (m n : Mixed4) (i : Fin 4) : (m.xor n).get i = m.get i + n.get i := by
  rw [Mixed4.get, Mixed4.get, Mixed4.get, ← F192Unreduced.reduce_xor]
  congr 1
  funext c
  simp only [Mixed4.unreduced, Mixed4.xor]
  split <;> exact lane_xor _ _ _ _

/-- **`Mixed4::add` adds `c[i] · k[i]` to lane `i`.** -/
theorem Mixed4.get_add (m : Mixed4) (c : F192x4) (k : F64x4) (i : Fin 4) :
    (m.add c k).get i = m.get i + c.get i * ofK (k.get i) := by
  have hi := i.isLt
  have hu : (m.add c k).unreduced i =
      fun c' ↦ m.unreduced i c' ^^^ BitVec.clmul ((c.regs c').lane 64 i) (k.reg.lane 64 i) := by
    funext c'
    simp only [Mixed4.unreduced, Mixed4.add]
    split
    · rw [lane_xor, lane_clmul_00 _ _ _ hi (by assumption)]
    · rw [lane_xor, lane_clmul_11 _ _ _ hi (by omega)]
  rw [Mixed4.get, hu, F192Unreduced.reduce_xor, reduce_clmul_base]
  rfl

/-- **`Mixed4::sum` is the sum of the four lanes.** -/
theorem Mixed4.sum_eq (m : Mixed4) : m.sum = m.get 0 + m.get 1 + m.get 2 + m.get 3 := by
  simp only [Mixed4.get, ← F192Unreduced.reduce_xor]
  rw [Mixed4.sum, reduceLanes]
  congr 1
  funext c
  simp only [Mixed4.unreduced, lane_xor, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [show (3 : Fin 4).val = 3 from rfl, Nat.zero_div, Nat.one_mod,
    Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
  ac_rfl

/-! ## `Sum4` -/

theorem Sum4.reduce_zero : Sum4.zero.reduce = 0 := by
  simp only [Sum4.reduce, Sum4.zero, reduceLanes, lane_zero_bv, BitVec.xor_self]
  exact F192Unreduced.reduce_zero

theorem Sum4.reduce_xor (s t : Sum4) : (s.xor t).reduce = s.reduce + t.reduce := by
  rw [Sum4.reduce, Sum4.reduce, Sum4.reduce, reduceLanes, reduceLanes, reduceLanes,
    ← F192Unreduced.reduce_xor]
  congr 1
  funext c
  simp only [Sum4.xor, lane_xor]
  ac_rfl

/-- **`mul_sum` is the sum over the lanes of `E`'s products.** -/
theorem Sum4.reduce_mulSum (a b : F192x4) :
    (F192x4.mulSum a b).reduce =
      a.get 0 * b.get 0 + a.get 1 * b.get 1 + a.get 2 * b.get 2 + a.get 3 * b.get 3 := by
  have h : (F192x4.mulSum a b).reduce = (F192x4.mulUnreduced a b).sum := by
    rw [Sum4.reduce, Mixed4.sum, F192x4.mulSum, F192x4.mulUnreduced]
    congr 1
    funext c
    exact karatsuba_xor _ _ _ _ c
  rw [h, Mixed4.sum_eq, Mixed4.get_mulUnreduced, Mixed4.get_mulUnreduced, Mixed4.get_mulUnreduced,
    Mixed4.get_mulUnreduced]

end

end ProverAsm.FieldLanes
