module

public import ProverAsm.Model.KeccakGkr.Clmul.Basis
public import ProverAsm.FieldE.Equiv
import ProverAsm.Heavy
public meta import ProverAsm.Model.KeccakGkr.Clmul.Basis

/-!
# From a field element to a binary polynomial in `s`: `basis::PowerBasis`

`PowerBasis::new` (`basis.rs:23`) finds, for each bit `r` of an element's three limbs, a
combination of `1, s, …, s^191` equal to the element whose only bit is `r`, by Gauss-Jordan
elimination on 192 columns; each column holds an element's limbs (`.1`) beside the powers it
combines (`.2`, a bit per power). `PowerBasis::to_poly` (`basis.rs:61`) then adds the
combinations of an element's set bits, a byte at a time through 24 tables.

`toPolyR_eval`: when `new s` succeeds, the polynomial `to_poly a`, evaluated at `s`, is `a`. The
proof keeps two invariants of the elimination (`Inv`): every column's powers sum to its element,
and after row `R` the limbs of every column have bit `r < R` set exactly at column `r`. At the end
column `r`'s limbs are the unit `r` (`unitL`), so `to_poly a` sums `s`-combinations equal to `a`'s
bits.
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

open Polynomial BinaryField ProverAsm.Field LeanVM.Parameters
open ProverAsm.FieldE (F192 F192.toE toE_mul)

@[expose] public section

/-! ## Limbs -/

/-- Three `u64` limbs, index `0 .. 2`. -/
abbrev Limbs := ℕ → BitVec 64

/-- `F192::to_limbs`: `[c0, c1, c2]`. -/
def limbsOf (a : E) : Limbs := fun k ↦
  if k = 0 then a.c0.lane.toBitVec else if k = 1 then a.c1.lane.toBitVec else a.c2.lane.toBitVec

/-- The element whose limbs are `v 0, v 1, v 2`. -/
def ofLimbsE (v : Limbs) : E :=
  ⟨⟨UInt64.ofBitVec (v 0)⟩, ⟨UInt64.ofBitVec (v 1)⟩, ⟨UInt64.ofBitVec (v 2)⟩⟩

/-- Limb-wise `xor`. -/
def xorL (v w : Limbs) : Limbs := fun k ↦ v k ^^^ w k

/-- Bit `r` of three limbs: bit `r mod 64` of limb `r / 64`. -/
def bitL (v : Limbs) (r : ℕ) : Bool := (v (r / 64)).getLsbD (r % 64)

/-- `[0; 3]` with `[b / 64] = 1 << (b % 64)`: the limbs whose only bit is `b`. -/
def unitL (b : ℕ) : Limbs := Function.update (fun _ ↦ 0#64) (b / 64) (1#64 <<< (b % 64))

/-- `F192::to_limbs` (`gf2_64x3.rs:61`) on `ProverAsm.FieldE`'s model: `[c0, c1, c2]`. -/
def toLimbs (a : F192) : Limbs := fun k ↦ if k = 0 then a.c0 else if k = 1 then a.c1 else a.c2

/-- `F192::ONE`. -/
def oneF : F192 := ⟨1#64, 0#64, 0#64⟩

theorem ofLimbsE_toLimbs (a : F192) : ofLimbsE (toLimbs a) = a.toE := rfl

theorem limbsOf_toE (a : F192) : limbsOf a.toE = toLimbs a := rfl

theorem toE_oneF : oneF.toE = 1 := rfl

theorem ofLimbsE_xorL (v w : Limbs) : ofLimbsE (xorL v w) = ofLimbsE v + ofLimbsE w := rfl

theorem ofLimbsE_limbsOf (a : E) : ofLimbsE (limbsOf a) = a := rfl

/-- Limbs equal on their 192 bits give the same element. -/
theorem ofLimbsE_congr {v w : Limbs} (h : ∀ r < 192, bitL v r = bitL w r) :
    ofLimbsE v = ofLimbsE w := by
  have hk : ∀ k < 3, v k = w k := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := h (64 * k + i) (by omega)
    simpa [bitL, show (64 * k + i) / 64 = k by omega, show (64 * k + i) % 64 = i by omega] using this
  simp only [ofLimbsE, hk 0 (by norm_num), hk 1 (by norm_num), hk 2 (by norm_num)]

theorem wordsPoly_xorL (n : ℕ) (v w : Limbs) :
    wordsPoly n (xorL v w) = wordsPoly n v + wordsPoly n w := by
  simp only [wordsPoly, xorL, toPoly_xor', mul_add, Finset.sum_add_distrib]

theorem wordsPoly_zero (n : ℕ) : wordsPoly n (fun _ ↦ 0#64) = 0 := by
  simp [wordsPoly, toPoly_zero']

theorem one_shiftLeft (n : ℕ) : 1#64 <<< n = ((1 <<< n : ℕ) : BitVec 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft]

theorem getLsbD_one_shiftLeft {i j : ℕ} (hi : i < 64) :
    (1#64 <<< j).getLsbD i = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp [hi]
  · simp [hi, h]; omega

/-- The limbs whose only bit is `b` are `x^b`. -/
theorem wordsPoly_unitL {b : ℕ} (hb : b < 192) : wordsPoly 3 (unitL b) = X ^ b := by
  rw [wordsPoly, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (show b / 64 < 3 by omega)),
    Finset.sum_eq_zero fun k hk ↦ by
      rw [unitL, Function.update_of_ne (Finset.ne_of_mem_erase hk), toPoly_zero', mul_zero],
    add_zero, unitL, Function.update_self, one_shiftLeft, toPoly_one_shiftLeft _ (by omega),
    ← pow_add]
  congr 1; omega

/-- A run of three limbs is the sum of the powers at its set bits. -/
theorem wordsPoly_three (v : Limbs) :
    wordsPoly 3 v = ∑ r ∈ Finset.range 192, if bitL v r then X ^ r else 0 := by
  rw [as_sum_range' (wordsPoly 3 v) 192 (by
    have := natDegree_wordsPoly_lt (by norm_num : 0 < 3) v; omega)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' := Finset.mem_range.1 hr
  rw [show r = 64 * (r / 64) + r % 64 by omega, coeff_wordsPoly v (by omega) (Nat.mod_lt _ (by norm_num)),
    coeff_toPoly, ← show r = 64 * (r / 64) + r % 64 by omega, bitL]
  split_ifs <;> simp [← C_mul_X_pow_eq_monomial]

/-- The limbs of an element, as a polynomial: injective and additive. -/
noncomputable def limbsPoly : E →+ (ZMod 2)[X] where
  toFun a := wordsPoly 3 (limbsOf a)
  map_zero' := by
    rw [show limbsOf 0 = fun _ ↦ 0#64 by funext k; simp [limbsOf], wordsPoly_zero]
  map_add' a b := by
    rw [← wordsPoly_xorL]
    exact wordsPoly_congr fun k hk ↦ by
      simp only [limbsOf, xorL]
      split_ifs <;> rfl

theorem limbsPoly_injective : Function.Injective limbsPoly := by
  intro a b h
  have hk := wordsPoly_inj h
  have h0 := hk 0 (by norm_num)
  have h1 := hk 1 (by norm_num)
  have h2 := hk 2 (by norm_num)
  simp only [limbsOf, ite_true, show (1 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 0 by norm_num,
    show (2 : ℕ) ≠ 1 by norm_num, ite_false] at h0 h1 h2
  rw [← ofLimbsE_limbsOf a, ← ofLimbsE_limbsOf b]
  simp only [ofLimbsE, limbsOf, ite_true, show (1 : ℕ) ≠ 0 by norm_num,
    show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ite_false, h0, h1, h2]

theorem limbsPoly_ofLimbsE (v : Limbs) : limbsPoly (ofLimbsE v) = wordsPoly 3 v :=
  wordsPoly_congr fun k hk ↦ by
    interval_cases k <;> rfl

/-- **An element is the sum of the unit elements at its set bits.** -/
theorem eq_sum_units (a : E) :
    a = ∑ r ∈ Finset.range 192, if bitL (limbsOf a) r then ofLimbsE (unitL r) else 0 := by
  apply limbsPoly_injective
  rw [map_sum]
  change wordsPoly 3 (limbsOf a) = _
  rw [wordsPoly_three]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  split_ifs
  · rw [limbsPoly_ofLimbsE, wordsPoly_unitL (Finset.mem_range.1 hr)]
  · rw [map_zero]

/-! ## The model -/

/-- A column: an element's limbs, beside the powers of `s` it combines (bit `i` for `s^i`). -/
abbrev Column := Limbs × Limbs

/-- The columns before the elimination (`basis.rs:27`): column `b` is `s^b`, its powers bit `b`,
`power` running over `1, s, s^2, …` by `power *= s` (`FieldE.mul`). -/
def initColumns (s : F192) : ℕ → Column :=
  ((List.range 192).foldl (fun (st : (ℕ → Column) × F192) b ↦
    (Function.update st.1 b (toLimbs st.2, unitL b), FieldE.mul st.2 s))
    (fun _ ↦ (fun _ ↦ 0#64, fun _ ↦ 0#64), oneF)).1

/-- The pivot of row `r` (`basis.rs:35`): the first column from `r` on whose limbs have bit `r`. -/
def pivot (cols : ℕ → Column) (r : ℕ) : Option ℕ :=
  (List.range' r (192 - r)).find? fun b ↦ bitL (cols b).1 r

/-- `columns.swap(r, pivot)`. -/
def swapCols (cols : ℕ → Column) (r p : ℕ) : ℕ → Column := fun b ↦
  if b = r then cols p else if b = p then cols r else cols b

/-- The masked elimination of row `r` (`basis.rs:37`): every column but `r` with bit `r` adds
column `r`, under the mask `0 - ((limbs[r / 64] >> (r % 64)) & (b != r))`. -/
def eliminate (cols : ℕ → Column) (r : ℕ) : ℕ → Column := fun b ↦
  let (pa, pi) := cols r
  let column := cols b
  let mask := 0#64 - (((column.1 (r / 64)) >>> (r % 64)) &&& if b ≠ r then 1#64 else 0#64)
  (fun k ↦ column.1 k ^^^ (pa k &&& mask), fun k ↦ column.2 k ^^^ (pi k &&& mask))

/-- Row `r` of the elimination; `none` when no column has a pivot. -/
def elimStep (cols : Option (ℕ → Column)) (r : ℕ) : Option (ℕ → Column) :=
  cols.bind fun cols ↦ (pivot cols r).map fun p ↦ eliminate (swapCols cols r p) r

/-- `usize::trailing_zeros`, below `64`. -/
def ctz (n : ℕ) : ℕ := ((List.range 64).find? n.testBit).getD 64

/-- Table `k` of `PowerBasis` (`basis.rs:48`): entry `byte` from the entry with its lowest set bit
cleared, adding the powers of column `8 k + ctz byte`. -/
def table (cols : ℕ → Column) (k : ℕ) : ℕ → Limbs :=
  (List.range 255).foldl (fun t m ↦
    let byte := m + 1
    Function.update t byte (xorL (t (byte &&& (byte - 1))) (cols (8 * k + ctz byte)).2))
    fun _ ↦ fun _ ↦ 0#64

/-- **`PowerBasis::new`** (`basis.rs:23`): the 24 tables, or `none` when a row has no pivot. -/
def PowerBasis.new (s : F192) : Option (ℕ → ℕ → Limbs) :=
  ((List.range 192).foldl elimStep (some (initColumns s))).map table

/-- **`PowerBasis::to_poly`** (`basis.rs:61`): the tables at the bytes of `a`'s limbs, added. -/
def PowerBasis.toPoly (tables : ℕ → ℕ → Limbs) (a : F192) : Limbs :=
  (List.range 24).foldl (fun p k ↦
    xorL p (tables k (((toLimbs a (k / 8)) >>> (8 * (k % 8))).toNat &&& 0xff))) fun _ ↦ 0#64

/-! ## The elimination's invariants -/

/-- The image at `s` of a column's powers. -/
noncomputable def φ (s : E) (v : Limbs) : E := evalE s (wordsPoly 3 v)

theorem φ_xorL (s : E) (v w : Limbs) : φ s (xorL v w) = φ s v + φ s w := by
  rw [φ, wordsPoly_xorL, evalE_add]; rfl

/-- The invariants after rows `0 .. R - 1`: each column's powers sum to its element, and bit
`r < R` of the limbs is set in column `r` alone. -/
def Inv (s : E) (R : ℕ) (cols : ℕ → Column) : Prop :=
  (∀ b < 192, φ s (cols b).2 = ofLimbsE (cols b).1) ∧
    ∀ r < R, ∀ b < 192, bitL (cols b).1 r = decide (b = r)

theorem initColumns_apply (s : F192) {b : ℕ} (hb : b < 192) :
    ofLimbsE (initColumns s b).1 = s.toE ^ b ∧ (initColumns s b).2 = unitL b := by
  have h : ∀ n ≤ 192, ((List.range n).foldl (fun (st : (ℕ → Column) × F192) b ↦
      (Function.update st.1 b (toLimbs st.2, unitL b), FieldE.mul st.2 s))
      (fun _ ↦ (fun _ ↦ 0#64, fun _ ↦ 0#64), oneF)).2.toE = s.toE ^ n ∧
      ∀ b < n, ofLimbsE (((List.range n).foldl (fun (st : (ℕ → Column) × F192) b ↦
        (Function.update st.1 b (toLimbs st.2, unitL b), FieldE.mul st.2 s))
        (fun _ ↦ (fun _ ↦ 0#64, fun _ ↦ 0#64), oneF)).1 b).1 = s.toE ^ b ∧
        (((List.range n).foldl (fun (st : (ℕ → Column) × F192) b ↦
        (Function.update st.1 b (toLimbs st.2, unitL b), FieldE.mul st.2 s))
        (fun _ ↦ (fun _ ↦ 0#64, fun _ ↦ 0#64), oneF)).1 b).2 = unitL b := by
    intro n hn
    induction n with
    | zero => exact ⟨by simp [toE_oneF], fun b hb ↦ absurd hb (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by dsimp only; rw [toE_mul, h1, pow_succ], fun b hb ↦ ?_⟩
      dsimp only
      rw [Function.update_apply]
      split_ifs with hbn
      · rw [hbn, ofLimbsE_toLimbs, h1]; exact ⟨rfl, rfl⟩
      · exact h2 b (by omega)
  exact (h 192 le_rfl).2 b hb

theorem inv_init (s : F192) : Inv s.toE 0 (initColumns s) := by
  refine ⟨fun b hb ↦ ?_, fun r hr ↦ absurd hr (Nat.not_lt_zero _)⟩
  rw [(initColumns_apply s hb).2, (initColumns_apply s hb).1, φ, wordsPoly_unitL hb, evalE,
    eval₂_X_pow]

theorem bitL_xorL (v w : Limbs) (r : ℕ) : bitL (xorL v w) r = (bitL v r ^^ bitL w r) := by
  simp [bitL, xorL]

theorem eliminate_apply (cols : ℕ → Column) (r b : ℕ) :
    eliminate cols r b = if bitL (cols b).1 r ∧ b ≠ r then
      (xorL (cols b).1 (cols r).1, xorL (cols b).2 (cols r).2) else cols b := by
  have hbit : ((cols b).1 (r / 64) >>> (r % 64)) &&& (if b ≠ r then 1#64 else 0#64) =
      if bitL (cols b).1 r ∧ b ≠ r then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hbr : b = r
    · simp [hbr]
    · by_cases hi0 : i = 0
      · subst hi0; by_cases hb : bitL (cols b).1 r <;> simp_all [bitL]
      · by_cases hb : bitL (cols b).1 r <;> simp_all
  simp only [eliminate, hbit]
  by_cases hc : bitL (cols b).1 r ∧ b ≠ r
  · simp only [hc, ne_eq, not_false_eq_true, and_self, ite_true]
    rw [show 0#64 - 1#64 = BitVec.allOnes 64 from by decide]
    simp only [BitVec.and_allOnes]
    rfl
  · simp only [hc, ite_false, BitVec.sub_zero, BitVec.and_zero, BitVec.xor_zero]

/-- A row of the elimination keeps the invariants. -/
theorem inv_step (s : E) {R : ℕ} (hR : R < 192) {cols : ℕ → Column} (h : Inv s R cols)
    {p : ℕ} (hp : pivot cols R = some p) :
    Inv s (R + 1) (eliminate (swapCols cols R p) R) := by
  obtain ⟨h1, h2⟩ := h
  have hmem := List.mem_of_find?_eq_some hp
  have hpbit : bitL (cols p).1 R = true := by simpa using List.find?_some hp
  rw [List.mem_range'_1] at hmem
  set c := swapCols cols R p with hc
  have hc1 : ∀ b < 192, φ s (c b).2 = ofLimbsE (c b).1 := by
    intro b hb
    simp only [hc, swapCols]
    split_ifs
    · exact h1 p (by omega)
    · exact h1 R hR
    · exact h1 b hb
  have hc2 : ∀ r < R, ∀ b < 192, bitL (c b).1 r = decide (b = r) := by
    intro r hr b hb
    simp only [hc, swapCols]
    split_ifs with hbR hbp
    · rw [h2 r hr p (by omega)]; simp [hbR]; omega
    · rw [h2 r hr R hR]; simp [hbp]; omega
    · exact h2 r hr b hb
  have hcR : bitL (c R).1 R = true := by simp [hc, swapCols, hpbit]
  refine ⟨fun b hb ↦ ?_, fun r hr b hb ↦ ?_⟩
  · rw [eliminate_apply]
    split_ifs
    · rw [φ_xorL, ofLimbsE_xorL, hc1 b hb, hc1 R hR]
    · exact hc1 b hb
  · rw [eliminate_apply]
    by_cases hrR : r < R
    · split_ifs
      · rw [bitL_xorL, hc2 r hrR b hb, hc2 r hrR R hR, decide_eq_false (show ¬ R = r by omega),
          Bool.xor_false]
      · exact hc2 r hrR b hb
    · have hr' : r = R := by omega
      subst hr'
      by_cases hbr : b = r
      · subst hbr; simp [hcR]
      · by_cases hb' : bitL (c b).1 r = true
        · simp only [hb', ne_eq, hbr, not_false_eq_true, and_self, ite_true, bitL_xorL, hcR]
          simp
        · simp [hb', hbr]

/-- The elimination keeps the invariants, row by row. -/
theorem inv_elim (s : F192) : ∀ n ≤ 192, ∀ cols,
    (List.range n).foldl elimStep (some (initColumns s)) = some cols → Inv s.toE n cols := by
  intro n hn
  induction n with
  | zero => intro cols h; simp only [List.range_zero, List.foldl_nil, Option.some.injEq] at h
            subst h; exact inv_init s
  | succ n ih =>
    intro cols h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases hprev : (List.range n).foldl elimStep (some (initColumns s)) with
    | none => rw [hprev] at h; simp [elimStep] at h
    | some prev =>
      rw [hprev] at h
      simp only [elimStep, Option.bind_some] at h
      cases hp : pivot prev n with
      | none => rw [hp] at h; simp at h
      | some p =>
        rw [hp, Option.map_some, Option.some.injEq] at h
        subst h
        exact inv_step s.toE (by omega) (ih (by omega) prev hprev) hp

/-! ## The tables -/

/-- The bits of a byte: its lowest set bit `ctz b`, and the rest `b &&& (b - 1)`, below it. -/
theorem byte_bits : ∀ b < 256, 0 < b → ctz b < 8 ∧ b &&& (b - 1) < b ∧
    (b &&& (b - 1)).testBit (ctz b) = false ∧
    ∀ t < 8, b.testBit t = ((b &&& (b - 1)).testBit t || decide (t = ctz b)) := by
  heavy_decide

/-- **Table `k`'s entry `b`** sums, at `s`, the powers of the columns `8 k + t` at the set bits `t`
of `b`. -/
theorem φ_table (s : E) (cols : ℕ → Column) (k : ℕ) {b : ℕ} (hb : b < 256) :
    φ s (table cols k b) =
      ∑ t ∈ Finset.range 8, if b.testBit t then φ s (cols (8 * k + t)).2 else 0 := by
  have h : ∀ n ≤ 255, ∀ b ≤ n, φ s (((List.range n).foldl (fun t m ↦
      let byte := m + 1
      Function.update t byte (xorL (t (byte &&& (byte - 1))) (cols (8 * k + ctz byte)).2))
      fun _ ↦ fun _ ↦ 0#64) b) =
      ∑ t ∈ Finset.range 8, if b.testBit t then φ s (cols (8 * k + t)).2 else 0 := by
    intro n hn
    induction n with
    | zero =>
      intro b hb
      have : b = 0 := by omega
      subst this
      simp [φ, wordsPoly_zero, evalE]
    | succ n ih =>
      intro b hb
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [Function.update_apply]
      split_ifs with hbn
      · subst hbn
        obtain ⟨hc, hlt, hclear, hbits⟩ := byte_bits (n + 1) (by omega) (by omega)
        rw [φ_xorL, ih (by omega) _ (by omega)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hc),
          ← Finset.add_sum_erase (Finset.range 8) (fun t ↦ if (n + 1).testBit t then
            φ s (cols (8 * k + t)).2 else 0) (Finset.mem_range.2 hc)]
        rw [hbits _ hc, hclear]
        simp only [decide_true, Bool.or_true, ite_true, Bool.false_eq_true, ite_false, zero_add]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hbits t (Finset.mem_range.1 (Finset.mem_of_mem_erase ht)),
          decide_eq_false (Finset.ne_of_mem_erase ht), Bool.or_false]
      · exact ih (by omega) b (by omega)
  by_cases h0 : b = 0
  · subst h0; exact h 255 le_rfl 0 (by omega)
  · exact h 255 le_rfl b (by omega)

/-! ## `to_poly` -/

/-- **`to_poly` inverts the evaluation at `s`**: when `PowerBasis::new s` succeeds with the
tables `tb`, the polynomial `to_poly a`, three words, is `a` at `s`. -/
theorem toPoly_eval {s : F192} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new s = some tb) (a : F192) :
    evalE s.toE (wordsPoly 3 (PowerBasis.toPoly tb a)) = a.toE := by
  obtain ⟨cols, hcols, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := inv_elim s 192 le_rfl cols hcols
  -- Each column's powers are its unit at `s`.
  have hunit : ∀ r < 192, φ s.toE (cols r).2 = ofLimbsE (unitL r) := by
    intro r hr
    rw [h1 r hr]
    refine ofLimbsE_congr fun q hq ↦ ?_
    rw [h2 q hq r hr, bitL, unitL, Function.update_apply]
    split_ifs with hk
    · rw [getLsbD_one_shiftLeft (Nat.mod_lt _ (by norm_num)), decide_eq_decide]
      omega
    · rw [BitVec.getLsbD_zero, decide_eq_false_iff_not]
      omega
  have hacc := (foldl_range_sum (φ s.toE) (fun p k ↦
    xorL p (table cols k (((toLimbs a (k / 8)) >>> (8 * (k % 8))).toNat &&& 0xff)))
    (fun _ ↦ True) (fun k ↦ φ s.toE (table cols k (((toLimbs a (k / 8)) >>> (8 * (k % 8))).toNat &&& 0xff)))
    24 (fun p k _ _ ↦ ⟨trivial, φ_xorL s.toE _ _⟩) 24 le_rfl (fun _ ↦ 0#64) trivial).2
  change φ s.toE _ = a.toE
  have hzero : φ s.toE (fun _ ↦ 0#64) = 0 := by rw [φ, wordsPoly_zero, evalE, eval₂_zero]
  rw [PowerBasis.toPoly, hacc, hzero, zero_add]
  conv_rhs => rw [eq_sum_units a.toE, limbsOf_toE]
  rw [show Finset.range 192 = Finset.range (8 * 24) from rfl, sum_range_mul_split]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [φ_table s.toE cols k (Nat.and_lt_two_pow _ (by norm_num : 0xff < 2 ^ 8))]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.1 ht
  rw [testBit_byte _ _ ht', hunit _ (by omega), bitL,
    show (8 * k + t) / 64 = k / 8 by omega, show (8 * k + t) % 64 = 8 * (k % 8) + t by omega]

end

end ProverAsm.Model.KeccakGkr.Clmul
