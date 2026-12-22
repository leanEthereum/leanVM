module

public import ProverAsm.FieldE.Batch
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# `f192x8.rs` on the pinned tier

The eight-element `F192` kernels of `crates/prover/primitives/src/field/f192x8.rs` as the x86 tier
with `vpclmulqdq` and `avx2` but no `avx512f` (`x86v3clmul`) compiles them, written as the Rust
writes them. On that tier `f192x8.rs` uses its `avx2` module, two halves of four lanes in `x4.rs`'s
form (`ProverAsm.FieldLanes.X4`), and its `sum` module for `Acc8`; `x8.rs` is compiled only with
`avx512f` (`field/mod.rs`), so it is not on the tier.

- `avx2` (`f192x8.rs:323`): `F192x8` (two `F192x4`), `F64x8` (two `F64x4`), `Prod8` (two
  `Mixed4`), with `splat`, `from_array`, `to_array`, `mul_unreduced`, `mul_base_unreduced`,
  `even_odd`, `load_runs`, `store_interleaved`, `halves`, `Add`, `Mul`, `From<F64x8>`,
  `F64x8::from_array`, `Add for F64x8`, `Prod8::ZERO`, `reduce`, `reduce_lanes`, `BitXor`.
- `sum` (`f192x8.rs:209`): `Acc8` (one `F192Unreduced`), `ZERO`, `reduce`, `From`, `BitXorAssign`,
  `dot_ext` on `gf2_64x3::mul_unreduced4`.
- The free functions `fold_pairs8_ext`, `msg_terms8_ext`, `msg_lone8_ext`, `mul_base_splat8`,
  `xor_into8`.

Lane `j` of an eight-lane value is lane `j % 4` of half `j / 4` (`F192x8.get`, `F64x8.get`,
`Prod8.get`). Each operation is proved to be `E`'s operation lane by lane, and every sum the
exact sum over `E` of its lanes' products (`Prod8.reduce_eq`, `toE_dotExt`, `toE_msgTerms8`).
-/

namespace ProverAsm.FieldE

open LeanVM.Parameters

@[expose] public section

/-! ## Lanes of eight -/

/-- The half that holds lane `j`. -/
def hi8 (j : Fin 8) : Fin 2 := ⟨j.val / 4, by omega⟩

/-- Lane `j`'s place in its half. -/
def lo8 (j : Fin 8) : Fin 4 := ⟨j.val % 4, by omega⟩

/-- Lane `i` of half `h`: lane `4h + i`. -/
def at8 (h : Fin 2) (i : Fin 4) : Fin 8 := ⟨4 * h.val + i.val, by omega⟩

@[simp] theorem at8_hi8_lo8 (j : Fin 8) : at8 (hi8 j) (lo8 j) = j := by
  ext; simp only [at8, hi8, lo8]; omega

@[simp] theorem hi8_at8 (h : Fin 2) (i : Fin 4) : hi8 (at8 h i) = h := by
  ext; simp only [at8, hi8]; omega

@[simp] theorem lo8_at8 (h : Fin 2) (i : Fin 4) : lo8 (at8 h i) = i := by
  ext; simp only [at8, lo8]; omega

/-- The eight lanes by half and place. -/
theorem at8_lits : at8 0 0 = 0 ∧ at8 0 1 = 1 ∧ at8 0 2 = 2 ∧ at8 0 3 = 3 ∧ at8 1 0 = 4 ∧
    at8 1 1 = 5 ∧ at8 1 2 = 6 ∧ at8 1 3 = 7 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A sum over the eight lanes, half by half. -/
theorem sum_eight_at8 {M : Type} [AddCommMonoid M] (f : Fin 8 → M) :
    ∑ j : Fin 8, f j = (f (at8 0 0) + f (at8 0 1) + f (at8 0 2) + f (at8 0 3)) +
      (f (at8 1 0) + f (at8 1 1) + f (at8 1 2) + f (at8 1 3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := at8_lits
  rw [Fin.sum_univ_eight, h0, h1, h2, h3, h4, h5, h6, h7]
  abel

/-! ## The `avx2` module -/

/-- `avx2::F192x8` (`f192x8.rs:332`): lanes `4h ..= 4h + 3` in half `h`. -/
structure F192x8 where
  /-- Half `h`. -/
  half : Fin 2 → FieldLanes.F192x4

/-- `avx2::F64x8` (`f192x8.rs:340`): lanes `4h ..= 4h + 3` in half `h`. -/
structure F64x8 where
  /-- Half `h`. -/
  half : Fin 2 → FieldLanes.F64x4

/-- `avx2::Prod8` (`f192x8.rs:347`): unreduced lane-wise products, half by half. -/
structure Prod8 where
  /-- Half `h`. -/
  half : Fin 2 → FieldLanes.Mixed4

/-- Lane `j` of an `F192x8`. -/
def F192x8.get (x : F192x8) (j : Fin 8) : E := (x.half (hi8 j)).get (lo8 j)

/-- Lane `j` of an `F64x8`. -/
def F64x8.get (k : F64x8) (j : Fin 8) : K := (k.half (hi8 j)).get (lo8 j)

/-- Lane `j` of a `Prod8`: its partials reduced. -/
def Prod8.get (p : Prod8) (j : Fin 8) : E := (p.half (hi8 j)).get (lo8 j)

/-- `F192x8::splat` (`f192x8.rs:351`): `F192x4::splat` in both halves. -/
def F192x8.splat (r : F192) : F192x8 := ⟨fun _ ↦ FieldLanes.F192x4.splat r.toE⟩

/-- `F192x8::from_array` (`f192x8.rs:356`): `F192x4::load` of each chunk of four. -/
def F192x8.fromArray (e : Fin 8 → F192) : F192x8 :=
  ⟨fun h ↦ FieldLanes.F192x4.load fun i ↦ (e (at8 h i)).toE⟩

/-- `F192x8::to_array` (`f192x8.rs:362`): `F192x4::store` of each half, element `4h + i` the
qwords `i` of half `h`'s planes. -/
def F192x8.toArray (x : F192x8) (j : Fin 8) : F192 :=
  let v := x.half (hi8 j)
  ⟨(v.regs 0).lane 64 (lo8 j), (v.regs 1).lane 64 (lo8 j), (v.regs 2).lane 64 (lo8 j)⟩

/-- `F192x8::mul_unreduced` (`f192x8.rs:371`): `F192x4::mul_unreduced` per half. -/
def F192x8.mulUnreduced (x y : F192x8) : Prod8 :=
  ⟨fun h ↦ (x.half h).mulUnreduced (y.half h)⟩

/-- `F192x8::mul_base_unreduced` (`f192x8.rs:377`): `Mixed4::ZERO` plus `self · k` per half. -/
def F192x8.mulBaseUnreduced (x : F192x8) (k : F64x8) : Prod8 :=
  ⟨fun h ↦ FieldLanes.Mixed4.zero.add (x.half h) (k.half h)⟩

/-- `vpermq` (`_mm256_permute4x64_epi64::<IMM>`, Intel SDM): qword `i` of the result is qword
`IMM[2i+1:2i]` of `a`. Kraken parses `vpermq` but gives it no semantics yet; this is the
instruction's lane form. -/
def permute4x64 (imm : Nat) (a : BitVec 256) : BitVec 256 :=
  BitVec.ofLanes .W256 .W64 fun i ↦ a.lane 64 ((imm >>> (2 * i.val)) % 4)

/-- `even_odd`'s `split`: per plane, `vpunpcklqdq` (or `vpunpckhqdq`) of the halves' planes, then
`vpermq` by `0xD8`. -/
def F192x8.split (x : F192x8) : FieldLanes.F192x4 × FieldLanes.F192x4 :=
  let lo := (x.half 0).regs
  let hi := (x.half 1).regs
  (⟨fun k ↦ permute4x64 0xD8 (BitVec.unpack (w := .W256) .W64 false (lo k) (hi k))⟩,
    ⟨fun k ↦ permute4x64 0xD8 (BitVec.unpack (w := .W256) .W64 true (lo k) (hi k))⟩)

/-- `F192x8::even_odd` (`f192x8.rs:387`): `([a0, a2, a4, a6, b0, b2, b4, b6],
[a1, a3, a5, a7, b1, b3, b5, b7])`. -/
def F192x8.evenOdd (a b : F192x8) : F192x8 × F192x8 :=
  let (ae, ao) := a.split
  let (be, bo) := b.split
  (⟨![ae, be]⟩, ⟨![ao, bo]⟩)

/-- `F192x8::load_runs` (`f192x8.rs:409`): `out[j]` lane `p` is `src[8p + j]`. -/
def F192x8.loadRuns (src : Fin 64 → F192) (j : Fin 8) : F192x8 :=
  ⟨fun h ↦ FieldLanes.F192x4.load fun i ↦ (src ⟨8 * (4 * h.val + i.val) + j.val, by omega⟩).toE⟩

/-- `F192x8::store_interleaved` (`f192x8.rs:419`): the lanes `a0 b0 a1 b1 … a7 b7`. -/
def F192x8.storeInterleaved (a b : F192x8) (i : Fin 16) : F192 :=
  if i.val % 2 = 0 then a.toArray ⟨i.val / 2, by omega⟩ else b.toArray ⟨i.val / 2, by omega⟩

/-- `F192x8::halves` (`f192x8.rs:428`): lanes `0..4` and `4..8`. -/
def F192x8.halves (x : F192x8) : Fin 2 → FieldLanes.F192x4 := x.half

/-- `Add for F192x8` (`f192x8.rs:437`). -/
def F192x8.add (x y : F192x8) : F192x8 := ⟨fun h ↦ (x.half h).add (y.half h)⟩

/-- `Prod8::reduce_lanes` (`f192x8.rs:489`): `Mixed4::reduce` per half. -/
def Prod8.reduceLanes (p : Prod8) : F192x8 := ⟨fun h ↦ (p.half h).reduce⟩

/-- `Mul for F192x8` (`f192x8.rs:446`): `mul_unreduced`, then `reduce_lanes`. -/
def F192x8.mul (x y : F192x8) : F192x8 := (x.mulUnreduced y).reduceLanes

/-- `From<F64x8> for F192x8` (`f192x8.rs:454`). -/
def F192x8.ofF64x8 (k : F64x8) : F192x8 := ⟨fun h ↦ FieldLanes.F192x4.ofF64x4 (k.half h)⟩

/-- `F64x8::from_array` (`f192x8.rs:461`): `F64x4::load` of each chunk of four. -/
def F64x8.fromArray (k : Fin 8 → BitVec 64) : F64x8 :=
  ⟨fun h ↦ FieldLanes.F64x4.load fun i ↦ kOf (k (at8 h i))⟩

/-- `Add for F64x8` (`f192x8.rs:471`). -/
def F64x8.add (a b : F64x8) : F64x8 := ⟨fun h ↦ (a.half h).add (b.half h)⟩

/-- `Prod8::ZERO` (`f192x8.rs:477`). -/
def Prod8.zero : Prod8 := ⟨fun _ ↦ FieldLanes.Mixed4.zero⟩

/-- `BitXor` and `BitXorAssign for Prod8` (`f192x8.rs:494`). -/
def Prod8.xor (p q : Prod8) : Prod8 := ⟨fun h ↦ (p.half h).xor (q.half h)⟩

/-- `Prod8::reduce` (`f192x8.rs:481`): the halves' `xor`, then `Mixed4::sum`. -/
def Prod8.reduce (p : Prod8) : E := ((p.half 0).xor (p.half 1)).sum

/-! ## The `sum` module -/

/-- `sum::halves` (`f192x8.rs:216`): the two quads of eight lanes. -/
def halves8 {α : Type} (x : Fin 8 → α) : (Fin 4 → α) × (Fin 4 → α) :=
  (fun i ↦ x (at8 0 i), fun i ↦ x (at8 1 i))

/-- `sum::Acc8` (`f192x8.rs:225`): one unreduced sum. -/
structure Acc8 where
  /-- The sum. -/
  sum : F192Unreduced

/-- `F192Unreduced::ZERO`. -/
def F192Unreduced.zero : F192Unreduced := ⟨0#128, 0#128, 0#128⟩

/-- `Acc8::ZERO` (`f192x8.rs:228`). -/
def Acc8.zero : Acc8 := ⟨F192Unreduced.zero⟩

/-- `Acc8::reduce` (`f192x8.rs:231`). -/
def Acc8.reduce (a : Acc8) : F192 := a.sum.reduce

/-- `BitXorAssign for Acc8` (`f192x8.rs:245`). -/
def Acc8.xor (a b : Acc8) : Acc8 := ⟨a.sum.xor b.sum⟩

/-- `sum::dot_ext` (`f192x8.rs:251`): the eight products of `mul_unreduced4` on each half, folded
by `xor` from `ZERO`, in the order of `chain`. -/
def dotExt (x y : Fin 8 → F192) : Acc8 :=
  let p0 := mulUnreduced4 (halves8 x).1 (halves8 y).1
  let p1 := mulUnreduced4 (halves8 x).2 (halves8 y).2
  ⟨(List.ofFn p0 ++ List.ofFn p1).foldl F192Unreduced.xor F192Unreduced.zero⟩

/-! ## The free functions -/

/-- `fold_pairs8_ext` (`f192x8.rs:263`): `x0 + r · (x0 + x1)`, elementwise. -/
def foldPairs8 (x0 x1 : Fin 8 → F192) (r : F192) : Fin 8 → F192 :=
  let a := F192x8.fromArray x0
  (a.add ((F192x8.splat r).mul (a.add (F192x8.fromArray x1)))).toArray

/-- `msg_terms8_ext` without `avx512f` (`f192x8.rs:277`): `(Σ x0·y0, Σ (x0 + x1)·(y0 + y1))`. -/
def msgTerms8 (x0 x1 y0 y1 : Fin 8 → F192) : Acc8 × Acc8 :=
  let xs := fun j ↦ (x0 j).add (x1 j)
  let ys := fun j ↦ (y0 j).add (y1 j)
  (dotExt x0 y0, dotExt xs ys)

/-- `msg_lone8_ext` without `avx512f` (`f192x8.rs:290`): `Σ x0·y0`. -/
def msgLone8 (x0 y0 : Fin 8 → F192) : Acc8 := dotExt x0 y0

/-- `mul_base_splat8` (`f192x8.rs:296`): the eight mixed products `c · k_i`, unreduced. -/
def mulBaseSplat8 (c : F192) (k : Fin 8 → BitVec 64) : Prod8 :=
  (F192x8.splat c).mulBaseUnreduced (F64x8.fromArray k)

/-- `xor_into8` without `avx512f` (`f192x8.rs:310`): `out[i] += add[i]`. -/
def xorInto8 (out add : Fin 8 → F192) : Fin 8 → F192 := fun j ↦ (out j).add (add j)

/-! ## The `avx2` module, lane by lane -/

theorem F192x8.get_splat (r : F192) (j : Fin 8) : (F192x8.splat r).get j = r.toE :=
  FieldLanes.F192x4.get_splat _ _

theorem F192x8.get_fromArray (e : Fin 8 → F192) (j : Fin 8) :
    (F192x8.fromArray e).get j = (e j).toE := by
  rw [F192x8.get, F192x8.fromArray, FieldLanes.F192x4.get_load, at8_hi8_lo8]

/-- **`to_array` stores the lanes.** -/
theorem toE_toArray (x : F192x8) (j : Fin 8) : (x.toArray j).toE = x.get j := rfl

/-- `from_array` then `to_array` is the identity. -/
theorem toE_toArray_fromArray (e : Fin 8 → F192) (j : Fin 8) :
    ((F192x8.fromArray e).toArray j).toE = (e j).toE := by
  rw [toE_toArray, F192x8.get_fromArray]

theorem F192x8.get_add (x y : F192x8) (j : Fin 8) : (x.add y).get j = x.get j + y.get j :=
  FieldLanes.F192x4.get_add _ _ _

theorem F192x8.get_halves (x : F192x8) (h : Fin 2) (i : Fin 4) :
    (x.halves h).get i = x.get (at8 h i) := by
  rw [F192x8.get, hi8_at8, lo8_at8]; rfl

theorem Prod8.get_mulUnreduced (x y : F192x8) (j : Fin 8) :
    (x.mulUnreduced y).get j = x.get j * y.get j :=
  FieldLanes.Mixed4.get_mulUnreduced _ _ _

theorem F192x8.get_reduceLanes (p : Prod8) (j : Fin 8) : p.reduceLanes.get j = p.get j :=
  FieldLanes.Mixed4.get_reduce _ _

/-- **`Mul for F192x8` is `E`'s product, lane by lane.** -/
theorem F192x8.get_mul (x y : F192x8) (j : Fin 8) : (x.mul y).get j = x.get j * y.get j := by
  rw [F192x8.mul, F192x8.get_reduceLanes, Prod8.get_mulUnreduced]

theorem F64x8.get_fromArray (k : Fin 8 → BitVec 64) (j : Fin 8) :
    (F64x8.fromArray k).get j = kOf (k j) := by
  rw [F64x8.get, F64x8.fromArray, FieldLanes.F64x4.get_load, at8_hi8_lo8]

theorem F64x8.get_add (a b : F64x8) (j : Fin 8) : (a.add b).get j = a.get j + b.get j :=
  FieldLanes.F64x4.get_add _ _ _

theorem F192x8.get_ofF64x8 (k : F64x8) (j : Fin 8) : (F192x8.ofF64x8 k).get j = ofK (k.get j) :=
  FieldLanes.F192x4.get_ofF64x4 _ _

/-- **`mul_base_unreduced` is the product by `ofK k`, lane by lane.** -/
theorem Prod8.get_mulBaseUnreduced (x : F192x8) (k : F64x8) (j : Fin 8) :
    (x.mulBaseUnreduced k).get j = x.get j * ofK (k.get j) := by
  rw [Prod8.get, F192x8.mulBaseUnreduced, FieldLanes.Mixed4.get_add, FieldLanes.Mixed4.get_zero,
    zero_add]
  rfl

theorem Prod8.get_zero (j : Fin 8) : Prod8.zero.get j = 0 := FieldLanes.Mixed4.get_zero _

theorem Prod8.get_xor (p q : Prod8) (j : Fin 8) : (p.xor q).get j = p.get j + q.get j :=
  FieldLanes.Mixed4.get_xor _ _ _

/-- **`Prod8::reduce` is the sum of the eight lanes.** -/
theorem Prod8.reduce_eq (p : Prod8) : p.reduce = ∑ j : Fin 8, p.get j := by
  have e (h : Fin 2) (i : Fin 4) : p.get (at8 h i) = (p.half h).get i := by
    rw [Prod8.get, hi8_at8, lo8_at8]
  rw [Prod8.reduce, FieldLanes.Mixed4.sum_eq, FieldLanes.Mixed4.get_xor,
    FieldLanes.Mixed4.get_xor, FieldLanes.Mixed4.get_xor, FieldLanes.Mixed4.get_xor,
    sum_eight_at8]
  simp only [e]
  abel

theorem lane_permute4x64 (imm : Nat) (a : BitVec 256) (i : Nat) (hi : i < 4) :
    (permute4x64 imm a).lane 64 i = a.lane 64 ((imm >>> (2 * i)) % 4) := by
  rw [permute4x64, Lanes.lane_ofLanes .W256 .W64 _ _ i hi]

/-- Qword `i` of a plane of `split`'s first half: lane `2i` of the eight. -/
theorem lane_split_fst (x : F192x8) (k : Fin 3) (i : Fin 4) :
    ((x.split.1.regs k)).lane 64 i =
      ((x.half (hi8 ⟨2 * i.val, by omega⟩)).regs k).lane 64 (lo8 ⟨2 * i.val, by omega⟩) := by
  simp only [F192x8.split]
  rw [lane_permute4x64 _ _ _ i.isLt, Lanes.lane_unpack (w := .W256) _ _ _ _ _ (by
    show (0xD8 >>> (2 * i.val)) % 4 < 4; omega)]
  fin_cases i <;> rfl

/-- Qword `i` of a plane of `split`'s second half: lane `2i + 1` of the eight. -/
theorem lane_split_snd (x : F192x8) (k : Fin 3) (i : Fin 4) :
    ((x.split.2.regs k)).lane 64 i =
      ((x.half (hi8 ⟨2 * i.val + 1, by omega⟩)).regs k).lane 64
        (lo8 ⟨2 * i.val + 1, by omega⟩) := by
  simp only [F192x8.split]
  rw [lane_permute4x64 _ _ _ i.isLt, Lanes.lane_unpack (w := .W256) _ _ _ _ _ (by
    show (0xD8 >>> (2 * i.val)) % 4 < 4; omega)]
  fin_cases i <;> rfl

/-- **`even_odd`'s first output**: lane `i` of half `0` is `a`'s lane `2i`, of half `1` `b`'s. -/
theorem F192x8.get_evenOdd_fst (a b : F192x8) (h : Fin 2) (i : Fin 4) :
    (F192x8.evenOdd a b).1.get (at8 h i) =
      (if h = 0 then a else b).get ⟨2 * i.val, by omega⟩ := by
  rw [F192x8.get, hi8_at8, lo8_at8]
  fin_cases h
  · show FieldLanes.F192x4.get a.split.1 i = a.get ⟨2 * i.val, by omega⟩
    simp only [FieldLanes.F192x4.get, lane_split_fst, F192x8.get]
  · show FieldLanes.F192x4.get b.split.1 i = b.get ⟨2 * i.val, by omega⟩
    simp only [FieldLanes.F192x4.get, lane_split_fst, F192x8.get]

/-- **`even_odd`'s second output**: lane `i` of half `0` is `a`'s lane `2i + 1`, of half `1`
`b`'s. -/
theorem F192x8.get_evenOdd_snd (a b : F192x8) (h : Fin 2) (i : Fin 4) :
    (F192x8.evenOdd a b).2.get (at8 h i) =
      (if h = 0 then a else b).get ⟨2 * i.val + 1, by omega⟩ := by
  rw [F192x8.get, hi8_at8, lo8_at8]
  fin_cases h
  · show FieldLanes.F192x4.get a.split.2 i = a.get ⟨2 * i.val + 1, by omega⟩
    simp only [FieldLanes.F192x4.get, lane_split_snd, F192x8.get]
  · show FieldLanes.F192x4.get b.split.2 i = b.get ⟨2 * i.val + 1, by omega⟩
    simp only [FieldLanes.F192x4.get, lane_split_snd, F192x8.get]

/-- **`load_runs`**: lane `p` of `out[j]` is `src[8p + j]`. -/
theorem F192x8.get_loadRuns (src : Fin 64 → F192) (j p : Fin 8) :
    (F192x8.loadRuns src j).get p = (src ⟨8 * p.val + j.val, by omega⟩).toE := by
  rw [F192x8.get, F192x8.loadRuns, FieldLanes.F192x4.get_load]
  congr 3
  simp only [hi8, lo8]
  omega

/-- **`store_interleaved`** writes `a`'s lane `i / 2` at even `i`, `b`'s at odd `i`. -/
theorem toE_storeInterleaved (a b : F192x8) (i : Fin 16) :
    (F192x8.storeInterleaved a b i).toE =
      (if i.val % 2 = 0 then a else b).get ⟨i.val / 2, by omega⟩ := by
  unfold F192x8.storeInterleaved
  split <;> rfl

/-! ## The `sum` module, as sums over `E` -/

theorem toE_reduce_zero : F192Unreduced.zero.reduce.toE = 0 := by
  have h : ProverAsm.Field.reduce 0#128 = 0#64 := by
    simp [ProverAsm.Field.reduce, ProverAsm.Field.reduceHalves]
  simp only [F192Unreduced.zero, F192Unreduced.reduce_eq, h, F192.toE, E.zero_def]
  rfl

theorem toE_foldl_xor (l : List F192Unreduced) (u : F192Unreduced) :
    (l.foldl F192Unreduced.xor u).reduce.toE = u.reduce.toE + (l.map (·.reduce.toE)).sum := by
  induction l generalizing u with
  | nil => simp
  | cons v l ih => rw [List.foldl_cons, ih, toE_reduce_xor, List.map_cons, List.sum_cons, add_assoc]

/-- **`dot_ext` is the sum of the eight products in `E`.** -/
theorem toE_dotExt (x y : Fin 8 → F192) :
    (dotExt x y).reduce.toE = ∑ j : Fin 8, (x j).toE * (y j).toE := by
  rw [Acc8.reduce, dotExt, toE_foldl_xor, toE_reduce_zero, zero_add, List.map_append,
    List.sum_append, sum_eight_at8]
  simp only [List.map_ofFn, List.sum_ofFn, Fin.sum_univ_four, Function.comp_apply,
    toE_mulUnreduced4, halves8]

theorem Acc8.toE_reduce_zero : Acc8.zero.reduce.toE = 0 := ProverAsm.FieldE.toE_reduce_zero

theorem Acc8.toE_reduce_xor (a b : Acc8) :
    (a.xor b).reduce.toE = a.reduce.toE + b.reduce.toE := ProverAsm.FieldE.toE_reduce_xor _ _

/-- **`msg_terms8_ext`**: `Σ x0·y0` and `Σ (x0 + x1)·(y0 + y1)` over `E`. -/
theorem toE_msgTerms8 (x0 x1 y0 y1 : Fin 8 → F192) :
    (msgTerms8 x0 x1 y0 y1).1.reduce.toE = ∑ j : Fin 8, (x0 j).toE * (y0 j).toE ∧
      (msgTerms8 x0 x1 y0 y1).2.reduce.toE =
        ∑ j : Fin 8, ((x0 j).toE + (x1 j).toE) * ((y0 j).toE + (y1 j).toE) := by
  refine ⟨toE_dotExt _ _, ?_⟩
  rw [msgTerms8, toE_dotExt]
  simp only [toE_add]

/-- **`msg_lone8_ext`**: `Σ x0·y0` over `E`. -/
theorem toE_msgLone8 (x0 y0 : Fin 8 → F192) :
    (msgLone8 x0 y0).reduce.toE = ∑ j : Fin 8, (x0 j).toE * (y0 j).toE := toE_dotExt _ _

/-- **`fold_pairs8_ext`**: `x0 + r · (x0 + x1)` in `E`, elementwise. -/
theorem toE_foldPairs8 (x0 x1 : Fin 8 → F192) (r : F192) (j : Fin 8) :
    (foldPairs8 x0 x1 r j).toE = (x0 j).toE + r.toE * ((x0 j).toE + (x1 j).toE) := by
  rw [foldPairs8, toE_toArray, F192x8.get_add, F192x8.get_mul, F192x8.get_splat,
    F192x8.get_add, F192x8.get_fromArray, F192x8.get_fromArray]

/-- **`mul_base_splat8`**: lane `i` is `c · k_i`. -/
theorem Prod8.get_mulBaseSplat8 (c : F192) (k : Fin 8 → BitVec 64) (j : Fin 8) :
    (mulBaseSplat8 c k).get j = c.toE * ofK (kOf (k j)) := by
  rw [mulBaseSplat8, Prod8.get_mulBaseUnreduced, F192x8.get_splat, F64x8.get_fromArray]

/-- **`xor_into8`**: `out[i] + add[i]` in `E`. -/
theorem toE_xorInto8 (out add : Fin 8 → F192) (j : Fin 8) :
    (xorInto8 out add j).toE = (out j).toE + (add j).toE := toE_add _ _

end

end ProverAsm.FieldE
