module

public import ProverAsm.Mle.Loop
public import Spec.Prover.KeccakTables
public import Common.FieldLaws
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# `BitFold::new`

A Rust-shaped model of `BitFold::new` (`crates/prover/primitives/src/bit_fold.rs`) on the pinned
tier, which has AVX2 and no GFNI: `portable::Imp` with its byte tables (`lookup_tables`) and the
nibble tables of `avx2::fold_columns` (`nibble_tables::<32>`).

Each byte table is the specification's `byteSums` of its eight weights (`lookupTable_eq`): the
loop adds each entry's lowest set bit's weight to the entry without it, which an earlier step
wrote. Each nibble table entry is byte `o` of a byte-table entry (`nibbleEntry_eq`): bytes of `E`
are `xor`-linear (`byteOf_add`).
-/

namespace ProverAsm.Mle

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr Finset

@[expose] public section

/-! ## Bits -/

/-- `usize::trailing_zeros` of a nonzero word. -/
def trailingZeros (v : Nat) : Nat :=
  if v = 0 then 0 else if v % 2 = 1 then 0 else trailingZeros (v / 2) + 1
termination_by v
decreasing_by omega

/-- `usize::isolate_lowest_one` of a nonzero word. -/
def isolateLowestOne (v : Nat) : Nat := 2 ^ trailingZeros v

theorem testBit_trailingZeros (v : Nat) (hv : v ≠ 0) : v.testBit (trailingZeros v) = true := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rw [trailingZeros]
    by_cases hodd : v % 2 = 1
    · simp [hv, hodd]
    · simp only [hv, hodd, ↓reduceIte]
      rw [Nat.testBit_succ]
      exact ih (v / 2) (by omega) (by omega)

theorem trailingZeros_two_pow (k : Nat) : trailingZeros (2 ^ k) = k := by
  induction k with
  | zero => rw [trailingZeros]; simp
  | succ k ih =>
    rw [trailingZeros]
    have h0 : 2 ^ (k + 1) ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
    have h1 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
    have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
    simp [h1, h2, ih]

/-! ## The byte tables -/

/-- The subset sum of the weights `w 0, …, w 7` selected by the bits of `x`. -/
def subsetSum (w : Nat → E) (x : Nat) : E := ∑ j ∈ range 8, if x.testBit j then w j else 0

/-- `lookup_tables`' table of one byte's weights `w`: `[ZERO; 259]`, then for `v` in `1..256`,
`low = v.isolate_lowest_one()`, `sums[v] = sums[v ^ low] + w[low.trailing_zeros()]`. -/
def lookupTable (w : Nat → E) : Buf E :=
  forRange 255 (fun s sums ↦
    let v := s + 1
    let low := isolateLowestOne v
    Function.update sums v (sums (v ^^^ low) + w (trailingZeros low))) fun _ ↦ 0

/-- `lookup_tables(weights)`: table `j` is `lookupTable` of `weights[8j..8j+8]`. -/
def lookupTables (weights : Array E) (j : Nat) : Buf E :=
  lookupTable fun t ↦ weights.getD (8 * j + t) 0

private theorem subsetSum_zero (w : Nat → E) : subsetSum w 0 = 0 := by
  simp [subsetSum]

/-- Removing the lowest set bit `k` of `v` removes `w k` from its subset sum. -/
private theorem subsetSum_clear (w : Nat → E) {v : Nat} (hv : v ≠ 0) (h256 : v < 256) :
    subsetSum w v = subsetSum w (v ^^^ 2 ^ trailingZeros v) + w (trailingZeros v) := by
  set k := trailingZeros v
  have hk : v.testBit k = true := testBit_trailingZeros v hv
  have hk8 : k < 8 := by
    by_contra h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h256 (by
      calc 256 = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)))] at hk
    exact Bool.false_ne_true hk
  have hpt : ∀ j, (if v.testBit j then w j else 0) =
      (if (v ^^^ 2 ^ k).testBit j then w j else 0) + (if j = k then w j else 0) := by
    intro j
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hj : j = k
    · subst hj; simp [hk]
    · simp [hj, Ne.symm hj]
  rw [subsetSum, subsetSum, Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (range 8) k w, ite_eq_left (mem_range.mpr hk8)]

private theorem lookupTable_partial (w : Nat → E) : ∀ s, s ≤ 255 →
    forRange s (fun s sums ↦
      let v := s + 1
      let low := isolateLowestOne v
      Function.update sums v (sums (v ^^^ low) + w (trailingZeros low))) (fun _ ↦ 0) =
    fun x ↦ if x ≤ s then subsetSum w x else 0 := by
  intro s
  induction s with
  | zero =>
    intro _
    funext x
    by_cases hx : x = 0
    · subst hx; simp [subsetSum_zero]
    · simp [show ¬ x ≤ 0 by omega]
  | succ s ih =>
    intro hs
    rw [forRange_succ, ih (by omega)]
    dsimp only
    rw [isolateLowestOne, trailingZeros_two_pow]
    have hlt : (s + 1) ^^^ 2 ^ trailingZeros (s + 1) < s + 1 := by
      have hk := testBit_trailingZeros (s + 1) (by omega)
      apply Nat.lt_of_testBit (trailingZeros (s + 1))
      · simp [Nat.testBit_xor, hk]
      · exact hk
      · intro j hj
        simp [Nat.testBit_xor, show trailingZeros (s + 1) ≠ j by omega]
    rw [ite_eq_left (show (s + 1) ^^^ 2 ^ trailingZeros (s + 1) ≤ s by omega),
      ← subsetSum_clear w (by omega) (by omega)]
    funext x
    rw [Function.update_apply]
    split_ifs <;> first | omega | rfl | (subst_vars; rfl)

/-- **The byte table of `w` is the specification's `byteSums w`**, padded by three zeros. -/
theorem lookupTable_eq (w : Nat → E) {b : Nat} (hb : b < 256) :
    lookupTable w b = (byteSums w).getD b 0 := by
  rw [lookupTable, lookupTable_partial w 255 le_rfl]
  simp only [show b ≤ 255 by omega, ↓reduceIte]
  rw [byteSums, getD_ofFn _ _ hb]
  dsimp only
  rw [foldl_if_add_eq_sum]
  rfl

theorem lookupTable_pad (w : Nat → E) {b : Nat} (hb : 256 ≤ b) : lookupTable w b = 0 := by
  rw [lookupTable, lookupTable_partial w 255 le_rfl]
  simp [show ¬ b ≤ 255 by omega]

/-- An entry of `byteSums` is the subset sum. -/
theorem byteSums_getD (w : Nat → E) {b : Nat} (hb : b < 256) :
    (byteSums w).getD b 0 = subsetSum w b := by
  rw [byteSums, getD_ofFn _ _ hb]
  dsimp only
  rw [foldl_if_add_eq_sum]
  rfl

/-- Table `8l + k` of `lookup_tables` is the specification's `laneTabs` table `k` of lane `l`. -/
theorem lookupTables_eq_laneTabs (weights : Array E) (j : Nat) {b : Nat} (hb : b < 256) :
    lookupTables weights j b =
      ((laneTabs (fun s ↦ weights.getD s 0) (j / 8)).getD (j % 8) #[]).getD b 0 := by
  rw [lookupTables, lookupTable_eq _ hb, laneTabs, getD_ofFn _ _ (Nat.mod_lt _ (by norm_num))]
  dsimp only
  congr 2
  funext t
  congr 1
  omega

/-! ## The nibble tables -/

/-- Limb `k < 3` of an `E` word: `to_limbs()[k]`. -/
def limbOf (w : E) : Nat → K
  | 0 => w.c0
  | 1 => w.c1
  | _ => w.c2

/-- Byte `o < 24` of an `E` word: `(w.to_limbs()[o / 8] >> (8 * (o % 8))) as u8`. -/
def byteOf (w : E) (o : Nat) : UInt8 :=
  ((limbOf w (o / 8)).lane >>> UInt64.ofNat (8 * (o % 8))).toUInt8

theorem limbOf_add (x y : E) (k : Nat) : limbOf (x + y) k = limbOf x k + limbOf y k := by
  match k with
  | 0 => simp [limbOf]
  | 1 => simp [limbOf]
  | _ + 2 => simp [limbOf]

theorem byteOf_add (x y : E) (o : Nat) : byteOf (x + y) o = byteOf x o ^^^ byteOf y o := by
  rw [byteOf, byteOf, byteOf, limbOf_add, show ∀ a b : K, (a + b).lane = a.lane ^^^ b.lane from
    fun _ _ ↦ rfl, UInt64.shiftRight_xor, UInt64.toUInt8_xor]

theorem byteOf_zero (o : Nat) : byteOf 0 o = 0 := by
  have h : ∀ k, limbOf 0 k = 0 := fun k ↦ by
    match k with
    | 0 => simp [limbOf]
    | 1 => simp [limbOf]
    | _ + 2 => simp [limbOf]
  simp [byteOf, h]

/-- Entry `i` of nibble table `half` for output byte `o` and the weights `w` of one input byte
(`nibble_tables`): the `xor` of byte `o` of the weights `w[4·half + t]` over the set bits `t` of
`i % 16`. -/
def nibbleEntry (w : Nat → E) (o half i : Nat) : UInt8 :=
  (List.range 4).foldl (fun acc t ↦
    if (i % 16) >>> t &&& 1 = 1 then acc ^^^ byteOf (w (4 * half + t)) o else acc) 0

/-- `nibble_tables::<32>(weights)`: entry `24·j + o` holds the two tables of input byte `j`'s
weights and output byte `o`, entry `i < 32` of table `half` read at `i % 16`. -/
def nibbleTables (weights : Array E) (e half i : Nat) : UInt8 :=
  nibbleEntry (fun t ↦ weights.getD (8 * (e / 24) + t) 0) (e % 24) half i

private theorem foldl_byteOf (c : Nat → Prop) [DecidablePred c] (f : Nat → E) (o : Nat) :
    ∀ n, (List.range n).foldl (fun acc t ↦ if c t then acc ^^^ byteOf (f t) o else acc) 0 =
      byteOf (∑ t ∈ range n, if c t then f t else 0) o := by
  intro n
  induction n with
  | zero => simp [byteOf_zero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, byteOf_add]
    split_ifs <;> simp [byteOf_zero]

/-- The subset sum of a nibble placed at bit `4·half`. -/
private theorem subsetSum_nibble (w : Nat → E) {n half : Nat} (hn : n < 16) (hh : half < 2) :
    subsetSum w (n <<< (4 * half)) = ∑ t ∈ range 4, if n.testBit t then w (4 * half + t) else 0 := by
  have hhigh : ∀ j, 4 ≤ j → n.testBit j = false := fun j hj ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj))
  rw [subsetSum]
  rcases (show half = 0 ∨ half = 1 by omega) with rfl | rfl
  · rw [sum_range_of_zero _ (show 4 ≤ 8 by norm_num) fun j hj ↦ by simp [hhigh j hj]]
    simp
  · rw [show 8 = 4 + 4 by norm_num, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj ↦ by simp [Nat.testBit_shiftLeft, (mem_range.mp hj)], zero_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [Nat.testBit_shiftLeft]

/-- **A nibble table entry is byte `o` of a byte table entry**: entry `i` of table `half` is byte
`o` of the subset sum of `i % 16` placed at bit `4·half`. -/
theorem nibbleEntry_eq (w : Nat → E) (o : Nat) {half : Nat} (hh : half < 2) (i : Nat) :
    nibbleEntry w o half i = byteOf ((byteSums w).getD ((i % 16) <<< (4 * half)) 0) o := by
  have hn : i % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have hlt : (i % 16) <<< (4 * half) < 256 := by
    rw [Nat.shiftLeft_eq]
    rcases (show half = 0 ∨ half = 1 by omega) with rfl | rfl <;> simp <;> omega
  have hc : ∀ t, ((i % 16) >>> t &&& 1 = 1) ↔ (i % 16).testBit t = true := fun t ↦ by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    simp
  rw [byteSums_getD w hlt, subsetSum_nibble w hn hh, nibbleEntry, foldl_byteOf]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [hc]

/-! ## `BitFold::new` -/

/-- The pinned tier's `BitFold`: its bytes per row, and `portable::Imp`'s byte tables and AVX2
nibble tables. -/
structure BitFoldM where
  /-- `n_chunks`: bytes per row. -/
  nChunks : Nat
  /-- `imp.tables`: table `j` of input byte `j`, entry `v < 259`. -/
  tables : Nat → Buf E
  /-- `imp.nibbles`: entry `e = 24·j + o`, table `half`, byte `i`. -/
  nibbles : Nat → Nat → Nat → UInt8

/-- `BitFold::new(weights)`, one weight per bit of a row; it asserts that a row is `8` to `128`
bytes, a power of two. -/
def bitFoldNew (weights : Array E) : BitFoldM :=
  ⟨weights.size / 8, lookupTables weights, nibbleTables weights⟩

/-- **`BitFold::new`'s byte tables are the specification's `laneTabs`.** -/
theorem bitFoldNew_tables (weights : Array E) (j : Nat) {b : Nat} (hb : b < 256) :
    (bitFoldNew weights).tables j b =
      ((laneTabs (fun s ↦ weights.getD s 0) (j / 8)).getD (j % 8) #[]).getD b 0 := by
  simp only [bitFoldNew]
  exact lookupTables_eq_laneTabs weights j hb

/-- `BitFold::new`'s byte tables end with three zeros. -/
theorem bitFoldNew_tables_pad (weights : Array E) (j : Nat) {b : Nat} (hb : 256 ≤ b) :
    (bitFoldNew weights).tables j b = 0 := by
  simp only [bitFoldNew, lookupTables]
  exact lookupTable_pad _ hb

/-- **`BitFold::new`'s nibble tables**: entry `i` of table `half` for input byte `j` and output
byte `o < 24` is byte `o` of the subset sum of byte `j`'s weights at `i % 16` placed at bit
`4·half`. -/
theorem bitFoldNew_nibbles (weights : Array E) (j : Nat) {o half : Nat} (ho : o < 24)
    (hh : half < 2) (i : Nat) :
    (bitFoldNew weights).nibbles (24 * j + o) half i =
      byteOf ((byteSums fun t ↦ weights.getD (8 * j + t) 0).getD ((i % 16) <<< (4 * half)) 0) o := by
  have h1 : (24 * j + o) / 24 = j := by omega
  have h2 : (24 * j + o) % 24 = o := by omega
  simp only [bitFoldNew]
  rw [nibbleTables, h1, h2, nibbleEntry_eq _ _ hh]

end

end ProverAsm.Mle
