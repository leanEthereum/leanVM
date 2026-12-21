module

public import ProverAsm.FieldE.Equiv
public import ProverAsm.FieldLanes.X4
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# `gf2_64x3.rs`'s batched products on the pinned tier

The x86 tier with `vpclmulqdq` and `avx2` but no `avx512f` (`x86v3clmul`) compiles these batched
forms of `crates/prover/primitives/src/field/gf2_64x3.rs`, written here as the Rust writes them,
with the intrinsics as Kraken's semantics:

- `mul2`: `x86_64::mul_vec2`, two products in the two 128-bit blocks of a `ymm` register
  (`x86_64::karatsuba_vec2`, then `reduce_halves256` and `reduce_lanes256`);
- `mul4`: two `mul2`;
- `mul_unreduced4`: two `x86_64::mul_unreduced_vec2`;
- `Weights8`: eight weights laid out for `dot_base` (`Weights8::new`, `Weights8::get`);
- `dot_base`: `x86_64::dot_base_ymm`, the mixed inner product `∑ w_i k_i`, unreduced.

Each is proved equal, lane by lane, to the scalar model of `ProverAsm.FieldE.Model`
(`mul2_eq`, `mul4_eq`, `mulUnreduced4_eq`, `Weights8.get_new`), hence to `E`'s operations
(`toE_mul4`, `toE_dotBase`). The lane lemmas of the `ymm` registers and the 256-bit reductions are
`ProverAsm.FieldLanes`'.
-/

namespace ProverAsm.FieldE

open LeanVM.Parameters

@[expose] public section

/-! ## Two products per register -/

/-- `karatsuba_vec2`'s `pack`: `_mm256_set_epi64x(0, c[1], 0, c[0])`, `c[i]` in the low qword of
block `i`. -/
def pack2 (c : Fin 2 → BitVec 64) : BitVec 256 :=
  BitVec.ofLanes .W256 .W64 fun q ↦ if q.val = 0 then c 0 else if q.val = 2 then c 1 else 0#64

/-- `x86_64::karatsuba_vec2`: one coefficient of both elements per register, one `vpclmulqdq`
per base product, then `fold`. -/
def karatsubaVec2 (a b : Fin 2 → F192) : Fin 3 → BitVec 256 :=
  let a0 := pack2 fun i ↦ (a i).c0
  let a1 := pack2 fun i ↦ (a i).c1
  let a2 := pack2 fun i ↦ (a i).c2
  let b0 := pack2 fun i ↦ (b i).c0
  let b1 := pack2 fun i ↦ (b i).c1
  let b2 := pack2 fun i ↦ (b i).c2
  let mul := fun x y ↦ BitVec.clmulQwords (w := .W256) x y 0x00#8
  FieldLanes.fold (mul a0 b0) (mul a1 b1) (mul a2 b2) (mul (a0 ^^^ a1) (b0 ^^^ b1))
    (mul (a0 ^^^ a2) (b0 ^^^ b2)) (mul (a1 ^^^ a2) (b1 ^^^ b2)) (· ^^^ ·)

/-- `x86_64::mul_vec2`: the coefficients of `y^0` and `y^1` reduced by `reduce_halves256`, that
of `y^2` by `reduce_lanes256`; element `i` is qwords `2i`, `2i + 1` of the first and qword `2i`
of the second. -/
def mulVec2 (a b : Fin 2 → F192) : Fin 2 → F192 :=
  let d := karatsubaVec2 a b
  let c01 := FieldLanes.reduceHalves256 (d 0) (d 1)
  let c2 := FieldLanes.reduceLanes256 (d 2) (BitVec.unpack (w := .W256) .W64 true (d 2) (d 2))
  fun i ↦ ⟨c01.lane 64 (2 * i), c01.lane 64 (2 * i + 1), c2.lane 64 (2 * i)⟩

/-- `x86_64::mul_unreduced_vec2`: element `i`'s coefficients are block `i` of each register. -/
def mulUnreducedVec2 (a b : Fin 2 → F192) : Fin 2 → F192Unreduced :=
  let d := karatsubaVec2 a b
  fun i ↦ ⟨(d 0).lane 128 i, (d 1).lane 128 i, (d 2).lane 128 i⟩

/-- `mul2` on the tier: `x86_64::mul_vec2`. -/
def mul2 (a b : Fin 2 → F192) : Fin 2 → F192 := mulVec2 a b

/-- `mul4` without `avx512f`: `mul2` on each half. -/
def mul4 (a b : Fin 4 → F192) : Fin 4 → F192 :=
  let lo := mul2 ![a 0, a 1] ![b 0, b 1]
  let hi := mul2 ![a 2, a 3] ![b 2, b 3]
  ![lo 0, lo 1, hi 0, hi 1]

/-- `mul_unreduced4` with `avx2` and no `avx512f`: `mul_unreduced_vec2` on each half. -/
def mulUnreduced4 (a b : Fin 4 → F192) : Fin 4 → F192Unreduced :=
  let lo := mulUnreducedVec2 ![a 0, a 1] ![b 0, b 1]
  let hi := mulUnreducedVec2 ![a 2, a 3] ![b 2, b 3]
  ![lo 0, lo 1, hi 0, hi 1]

/-! ## `Weights8` and `dot_base` -/

/-- `Weights8`: eight weights in three arrays of eight words. Block `j` of `lo` holds
`[w_2j.c0, w_2j.c1]`, of `hi` `[w_2j+1.c0, w_2j+1.c1]`, of `c2` `[w_2j.c2, w_2j+1.c2]`. -/
structure Weights8 where
  /-- `lo`. -/
  lo : Fin 8 → BitVec 64
  /-- `hi`. -/
  hi : Fin 8 → BitVec 64
  /-- `c2`. -/
  c2 : Fin 8 → BitVec 64

/-- `Weights8::new`: word `q` of each array, as the loop over `j = q / 2` writes it. -/
def Weights8.new (w : Fin 8 → F192) : Weights8 where
  lo q :=
    let e := w ⟨2 * (q.val / 2), by omega⟩
    if q.val % 2 = 0 then e.c0 else e.c1
  hi q :=
    let o := w ⟨2 * (q.val / 2) + 1, by omega⟩
    if q.val % 2 = 0 then o.c0 else o.c1
  c2 q :=
    if q.val % 2 = 0 then (w ⟨2 * (q.val / 2), by omega⟩).c2
    else (w ⟨2 * (q.val / 2) + 1, by omega⟩).c2

/-- `Weights8::get`: weight `i`, its first two coefficients from `lo` or `hi` by `i`'s parity. -/
def Weights8.get (ws : Weights8) (i : Fin 8) : F192 :=
  let j := i.val / 2
  let pair := if i.val % 2 = 0 then ws.lo else ws.hi
  ⟨pair ⟨2 * j, by omega⟩, pair ⟨2 * j + 1, by omega⟩, ws.c2 ⟨2 * j + i.val % 2, by omega⟩⟩

/-- Half `half` of an array of eight words as a `ymm` register (`bits::<[u64; 4], __m256i>`). -/
def load4 (c : Fin 8 → BitVec 64) (half : Fin 2) : BitVec 256 :=
  BitVec.ofLanes .W256 .W64 fun q ↦ c ⟨(4 * half.val + q.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- `x86_64::mul_by_pairs_ymm`: `[e0, e1, o0, o1, e2, o2]`. -/
def mulByPairsYmm (lo hi c2 k : BitVec 256) : Fin 6 → BitVec 256 :=
  ![BitVec.clmulQwords (w := .W256) lo k 0x00#8, BitVec.clmulQwords (w := .W256) lo k 0x01#8,
    BitVec.clmulQwords (w := .W256) hi k 0x10#8, BitVec.clmulQwords (w := .W256) hi k 0x11#8,
    BitVec.clmulQwords (w := .W256) c2 k 0x00#8, BitVec.clmulQwords (w := .W256) c2 k 0x11#8]

/-- One `half` of `dot_base_ymm`'s loop body: the six products of four weights and their four
scalars, added to the three sums. -/
def dotHalf (acc : Fin 3 → BitVec 256) (ws : Weights8) (k : Fin 8 → BitVec 64) (half : Fin 2) :
    Fin 3 → BitVec 256 :=
  let kv := load4 k half
  let p := mulByPairsYmm (load4 ws.lo half) (load4 ws.hi half) (load4 ws.c2 half) kv
  ![acc 0 ^^^ (p 0 ^^^ p 2), acc 1 ^^^ (p 1 ^^^ p 3), acc 2 ^^^ (p 4 ^^^ p 5)]

/-- The sums' two blocks added (`_mm256_castsi256_si128`, `_mm256_extracti128_si256::<1>`,
`_mm_xor_si128`), as an unreduced element. -/
def accUnreduced (acc : Fin 3 → BitVec 256) : F192Unreduced :=
  let lanes (a : BitVec 256) : BitVec 128 := a.lane 128 0 ^^^ a.lane 128 1
  ⟨lanes (acc 0), lanes (acc 1), lanes (acc 2)⟩

/-- `x86_64::dot_base_ymm`, on the weights `w` and the chunks of eight scalars of `k`
(`k.as_chunks::<8>()`, which the caller's `assert_eq!(k.len(), 8 * w.len())` makes cover `k`). -/
def dotBaseYmm (w : List Weights8) (k : List (Fin 8 → BitVec 64)) : F192Unreduced :=
  accUnreduced ((w.zip k).foldl (fun acc wk ↦ dotHalf (dotHalf acc wk.1 wk.2 0) wk.1 wk.2 1)
    fun _ ↦ 0#256)

/-! ## The products, lane by lane -/

/-- The three limbs as a function. -/
def F192.limbs (a : F192) : Fin 3 → BitVec 64 := ![a.c0, a.c1, a.c2]

/-- Qword `2 i` of `pack2 c` is `c i`. -/
theorem lane_pack2 (c : Fin 2 → BitVec 64) (i : Fin 2) : (pack2 c).lane 64 (2 * i) = c i := by
  rw [pack2, FieldLanes.lane_ofLanes .W256 .W64 _ _ (2 * i) (by show 2 * i.val < 4; omega)]
  fin_cases i <;> rfl

/-- `karatsuba_vec2` is `x4.rs`'s `karatsuba` on its packed registers. -/
theorem karatsubaVec2_eq (a b : Fin 2 → F192) :
    karatsubaVec2 a b =
      FieldLanes.karatsuba
        ![pack2 fun i ↦ (a i).c0, pack2 fun i ↦ (a i).c1, pack2 fun i ↦ (a i).c2]
        ![pack2 fun i ↦ (b i).c0, pack2 fun i ↦ (b i).c1, pack2 fun i ↦ (b i).c2]
        fun x y ↦ BitVec.clmulQwords (w := .W256) x y 0x00#8 := rfl

/-- The one-lane Karatsuba product of `x4.rs` is the scalar `mul_unreduced`'s. -/
theorem mulWide_limbs (a b : F192) :
    FieldLanes.mulWide a.limbs b.limbs =
      ![(mulUnreduced a b).d0, (mulUnreduced a b).d1, (mulUnreduced a b).d2] := by
  rw [mulUnreduced_eq]
  funext c
  fin_cases c <;> rfl

/-- **Block `i` of `karatsuba_vec2`'s registers is element `i`'s unreduced product.** -/
theorem karatsubaVec2_lane (a b : Fin 2 → F192) (i : Fin 2) :
    (karatsubaVec2 a b 0).lane 128 i = (mulUnreduced (a i) (b i)).d0 ∧
      (karatsubaVec2 a b 1).lane 128 i = (mulUnreduced (a i) (b i)).d1 ∧
      (karatsubaVec2 a b 2).lane 128 i = (mulUnreduced (a i) (b i)).d2 := by
  have h (c : Fin 3) : (karatsubaVec2 a b c).lane 128 i =
      FieldLanes.mulWide (a i).limbs (b i).limbs c := by
    rw [karatsubaVec2_eq, FieldLanes.lane_karatsuba _ _ _ i (2 * i)
      (fun x y ↦ FieldLanes.clmulQwords_lane_00 x y i (by show i.val < 2; omega))]
    have hl (e : Fin 2 → F192) :
        (fun k ↦ ((![pack2 fun j ↦ (e j).c0, pack2 fun j ↦ (e j).c1, pack2 fun j ↦ (e j).c2] :
          Fin 3 → BitVec 256) k).lane 64 (2 * i)) = (e i).limbs := by
      funext k
      fin_cases k <;> simp [F192.limbs, lane_pack2]
    rw [hl a, hl b]
  rw [h 0, h 1, h 2, mulWide_limbs]
  exact ⟨rfl, rfl, rfl⟩

/-- **Element `i` of `mul_unreduced_vec2` is the scalar `mul_unreduced`.** -/
theorem mulUnreducedVec2_eq (a b : Fin 2 → F192) (i : Fin 2) :
    mulUnreducedVec2 a b i = mulUnreduced (a i) (b i) := by
  obtain ⟨h0, h1, h2⟩ := karatsubaVec2_lane a b i
  simp only [mulUnreducedVec2, h0, h1, h2]

/-- **Element `i` of `mul_vec2` is the scalar product.** -/
theorem mulVec2_eq (a b : Fin 2 → F192) (i : Fin 2) : mulVec2 a b i = mul (a i) (b i) := by
  obtain ⟨h0, h1, h2⟩ := karatsubaVec2_lane a b i
  have hi4 : 2 * i.val < 4 := by omega
  have hi4' : 2 * i.val + 1 < 4 := by omega
  rw [mul, F192Unreduced.reduce_eq, ← h0, ← h1, ← h2]
  simp only [mulVec2, F192.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [FieldLanes.reduceHalves256_lane _ _ _ hi4]
    simp only [show 2 * i.val % 2 = 0 by omega, ↓reduceIte, show 2 * i.val / 2 = i.val by omega]
  · rw [FieldLanes.reduceHalves256_lane _ _ _ hi4']
    simp only [show (2 * i.val + 1) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
      show (2 * i.val + 1) / 2 = i.val by omega]
  · rw [FieldLanes.reduceLanes256_lane _ _ _ hi4, FieldLanes.lane_unpack _ _ _ _ hi4,
      ProverAsm.Field.reduce_eq, ← ProverAsm.Field.lane_one, ← ProverAsm.Field.lane_zero,
      FieldLanes.lane_lane_128 _ _ 0 (by decide), FieldLanes.lane_lane_128 _ _ 1 (by decide)]
    simp only [ite_self, ↓reduceIte, show 2 * (2 * i.val / 2) + 1 = 2 * i.val + 1 by omega,
      Nat.add_zero]

/-- **Element `i` of `mul2` is the scalar product.** -/
theorem mul2_eq (a b : Fin 2 → F192) (i : Fin 2) : mul2 a b i = mul (a i) (b i) :=
  mulVec2_eq a b i

/-- **Element `i` of `mul4` is the scalar product.** -/
theorem mul4_eq (a b : Fin 4 → F192) (i : Fin 4) : mul4 a b i = mul (a i) (b i) := by
  fin_cases i <;> simp [mul4, mul2_eq]

/-- **Element `i` of `mul_unreduced4` is the scalar `mul_unreduced`.** -/
theorem mulUnreduced4_eq (a b : Fin 4 → F192) (i : Fin 4) :
    mulUnreduced4 a b i = mulUnreduced (a i) (b i) := by
  fin_cases i <;> simp [mulUnreduced4, mulUnreducedVec2_eq]

/-- **`mul2` is `E`'s product, element by element.** -/
theorem toE_mul2 (a b : Fin 2 → F192) (i : Fin 2) : (mul2 a b i).toE = (a i).toE * (b i).toE := by
  rw [mul2_eq, toE_mul]

/-- **`mul4` is `E`'s product, element by element.** -/
theorem toE_mul4 (a b : Fin 4 → F192) (i : Fin 4) : (mul4 a b i).toE = (a i).toE * (b i).toE := by
  rw [mul4_eq, toE_mul]

/-- **`mul_unreduced4`, reduced, is `E`'s product, element by element.** -/
theorem toE_mulUnreduced4 (a b : Fin 4 → F192) (i : Fin 4) :
    (mulUnreduced4 a b i).reduce.toE = (a i).toE * (b i).toE := by
  rw [mulUnreduced4_eq, ← mul, toE_mul]

/-! ## `Weights8` and `dot_base` -/

/-- **`Weights8::get` reads back what `Weights8::new` laid out.** -/
theorem Weights8.get_new (w : Fin 8 → F192) (i : Fin 8) : (Weights8.new w).get i = w i := by
  fin_cases i <;> rfl

/-- Qword `q` of `load4 c half` is word `4 half + q` of `c`. -/
theorem lane_load4 (c : Fin 8 → BitVec 64) (half : Fin 2) (q : Nat) (hq : q < 4) :
    (load4 c half).lane 64 q = c ⟨4 * half.val + q, by omega⟩ := by
  have := half.isLt
  rw [load4, FieldLanes.lane_ofLanes .W256 .W64 _ _ q hq]
  exact congrArg c (Fin.ext
    (show (4 * half.val + q) % 8 = 4 * half.val + q from Nat.mod_eq_of_lt (by omega)))

/-- **One half of `dot_base_ymm`'s body adds four mixed products**, `w_i.mul_base_unreduced(k_i)`
for `i = 4 half, …, 4 half + 3`, as `dot_base`'s portable form does. -/
theorem accUnreduced_dotHalf (acc : Fin 3 → BitVec 256) (ws : Weights8) (k : Fin 8 → BitVec 64)
    (half : Fin 2) :
    accUnreduced (dotHalf acc ws k half) =
      ((((accUnreduced acc).xor
        (mulBaseUnreduced (ws.get ⟨4 * half.val, by omega⟩) (k ⟨4 * half.val, by omega⟩))).xor
        (mulBaseUnreduced (ws.get ⟨4 * half.val + 1, by omega⟩)
          (k ⟨4 * half.val + 1, by omega⟩))).xor
        (mulBaseUnreduced (ws.get ⟨4 * half.val + 2, by omega⟩)
          (k ⟨4 * half.val + 2, by omega⟩))).xor
        (mulBaseUnreduced (ws.get ⟨4 * half.val + 3, by omega⟩)
          (k ⟨4 * half.val + 3, by omega⟩)) := by
  simp only [accUnreduced, dotHalf, mulByPairsYmm, F192Unreduced.xor, mulBaseUnreduced_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val, FieldLanes.lane_xor,
    FieldLanes.clmulQwords_lane_00 (w := .W256) _ _ 0 (by decide),
    FieldLanes.clmulQwords_lane_00 (w := .W256) _ _ 1 (by decide),
    FieldLanes.clmulQwords_lane_01 (w := .W256) _ _ 0 (by decide),
    FieldLanes.clmulQwords_lane_01 (w := .W256) _ _ 1 (by decide),
    FieldLanes.clmulQwords_lane_10 (w := .W256) _ _ 0 (by decide),
    FieldLanes.clmulQwords_lane_10 (w := .W256) _ _ 1 (by decide),
    FieldLanes.clmulQwords_lane_11 (w := .W256) _ _ 0 (by decide),
    FieldLanes.clmulQwords_lane_11 (w := .W256) _ _ 1 (by decide)]
  fin_cases half <;>
    simp only [lane_load4 _ _ _ (by decide : (0 : Nat) < 4),
      lane_load4 _ _ _ (by decide : (1 : Nat) < 4), lane_load4 _ _ _ (by decide : (2 : Nat) < 4),
      lane_load4 _ _ _ (by decide : (3 : Nat) < 4), Weights8.get] <;>
    simp only [Fin.isValue, mul_zero, mul_one, add_zero, zero_add, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, ↓reduceIte, Nat.zero_div, Nat.mod_succ, one_ne_zero, Nat.reduceDiv,
      Nat.reduceMul, Order.lt_two_iff, zero_le, Nat.div_self, Nat.reduceMod, Nat.reduceAdd,
      Nat.zero_mod, Nat.mod_self, F192Unreduced.mk.injEq] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    ac_rfl

/-- The mixed products of one chunk: `∑ i, w_i · k_i` in `E`. -/
def dotTerm (wk : Weights8 × (Fin 8 → BitVec 64)) : E :=
  ∑ i : Fin 8, (wk.1.get i).toE * ofK (kOf (wk.2 i))

/-- A mixed product, reduced, is `E`'s product by `ofK k`. -/
theorem toE_reduce_mulBaseUnreduced (a : F192) (k : BitVec 64) :
    (mulBaseUnreduced a k).reduce.toE = a.toE * ofK (kOf k) :=
  toE_mulBase_eq_mul a k

/-- One iteration of `dot_base_ymm`'s loop adds the chunk's mixed products. -/
theorem toE_accUnreduced_step (acc : Fin 3 → BitVec 256) (wk : Weights8 × (Fin 8 → BitVec 64)) :
    (accUnreduced (dotHalf (dotHalf acc wk.1 wk.2 0) wk.1 wk.2 1)).reduce.toE =
      (accUnreduced acc).reduce.toE + dotTerm wk := by
  rw [accUnreduced_dotHalf, toE_reduce_xor, toE_reduce_xor, toE_reduce_xor, toE_reduce_xor,
    accUnreduced_dotHalf, toE_reduce_xor, toE_reduce_xor, toE_reduce_xor, toE_reduce_xor]
  simp only [toE_reduce_mulBaseUnreduced, dotTerm, Fin.sum_univ_eight]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.zero_add,
    Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  abel

/-- The sums start at `0`. -/
theorem toE_accUnreduced_zero : (accUnreduced fun _ ↦ 0#256).reduce.toE = 0 := by
  have h : ProverAsm.Field.reduce 0#128 = 0#64 := by
    simp [ProverAsm.Field.reduce, ProverAsm.Field.reduceHalves]
  simp only [accUnreduced, FieldLanes.lane_zero_bv, BitVec.xor_self, F192Unreduced.reduce_eq, h,
    F192.toE, E.zero_def]
  rfl

/-- `dot_base_ymm`'s loop adds the mixed products of every chunk. -/
theorem toE_accUnreduced_foldl (l : List (Weights8 × (Fin 8 → BitVec 64)))
    (acc : Fin 3 → BitVec 256) :
    (accUnreduced (l.foldl (fun acc wk ↦ dotHalf (dotHalf acc wk.1 wk.2 0) wk.1 wk.2 1)
      acc)).reduce.toE =
      (accUnreduced acc).reduce.toE + (l.map dotTerm).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons wk l ih => rw [List.foldl_cons, ih, toE_accUnreduced_step, List.map_cons, List.sum_cons,
      add_assoc]

/-- **`dot_base` is the mixed inner product in `E`**: reduced, it is the sum over the chunks of
`∑ i, w_i · k_i`. -/
theorem toE_dotBase (w : List Weights8) (k : List (Fin 8 → BitVec 64)) :
    (dotBaseYmm w k).reduce.toE = ((w.zip k).map dotTerm).sum := by
  rw [dotBaseYmm, toE_accUnreduced_foldl, toE_accUnreduced_zero, zero_add]

end

end ProverAsm.FieldE
