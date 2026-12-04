/-
  LeanVM.Guest.B1.Da.VectorMath

  The product trees of `da_vector` compute the dual codeword: the top leaves (`topLeaf_eq`) and a
  column's leaves (`cellLeaf_eq`), from `Ŵ_j`'s additivity over the bits of a point.
-/

module

public import LeanVM.Parameters.Field
public import LeanVM.Guest.Value.Tower
public import LeanVM.Guest.B1.Da.Interface
public import LeanVM.Guest.B1.Da.DualMath
public import LeanVM.Guest.Data.NameStrings

/-!
# The product trees compute the dual codeword

`wK j x` sums `Ŵ_j(e_c)` over the bits `c ≥ j` of `x` (`wK_congr`: only those bits matter); at a
node splitting bit `j`, the factor's point (the bits above `j`), the shift's (the bits of the
cell index) and the bit `j` itself make up the point (`wK_level`). So leaf `e` of column `h`'s
tree, `da_expand` from the top leaf `h` with the cell factors and the column's shifts, is
`dualAt z (128 h + e)` (`cellLeaf_eq`), and leaf `h` of the tree over the cell index is `topLeaf z h`
(`topLeaf_eq`).
-/

/-!
# The dual codeword's builders: meanings

`da_vector(z)` returns four pointers: the powers `z_j = z^(2^j)`, `j < 13`, and `0` at `13`
(`zs`, `ZsAt`); the leaves of the product tree over the cell index (`top_leaves`,
`da_expand__L13_L7`: `topLeaf z h`, the factors `j = 7 … 12` of the dual codeword at the cell
`h`'s first point); the factors of the tree inside a cell (`cell_factors`,
`da_factors__L6_L7_L128`); each column's shifts of them (`offsets`, `da_column_offsets`:
`z_j Ŵ_j(128 h)`). `da_weights` expands each column's tree from its top leaf with them
(`da_expand__L6_L7`), whose leaves are the dual codeword's entries `128 h + e` (`VectorMath`).

A product tree over the bits `top, top - 1, …` of depth `D`, in heap order: node `n = 2^d + y` at
depth `d` splits the bit `j = top - d`, `y` the bits above it. `da_factors(zs, top, D, at)`
writes node `n`'s factor `1 + z_j Ŵ_j(y · 2^(j + 1))` (`DA_VHAT[at + n]`, the bits
above `j` of the point, `factorAt`); `da_expand(root, factors, zs, shifts, top, D)`
multiplies down the tree: a node's children are it times its factor plus the shift of its bit and,
for the child of bit one, `z_j` (`expandLeaf`). `da_column_offsets(zs)` writes
`offsets[7h + j] = z_j · Ŵ_j(128 h)`, one doubling per bit of `h` (`DA_VHAT_COLUMN`, `Ŵ_j` at the
basis elements `e_(7 + b)`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## The values -/

/-- `zs[j]`: `z^(2^j)` for `j < 13`, `0` at `13` (`da_vector`). -/
def zsVal (z : E) (j : ℕ) : E := if j < 13 then z ^ 2 ^ j else 0

/-- The factor at node `n` of a product tree over the bits `top, top - 1, …`, with the bit powers
`Z`: `Z_j · Ŵ_j(y · 2^(j + 1)) + 1`, `n = 2^d + y`, `j = top - d` (`da_factors`). -/
def factorAt (Z : ℕ → E) (top n : ℕ) : E :=
  Z (top - Nat.log 2 n) * ofK (wK (top - Nat.log 2 n) ((n - 2 ^ Nat.log 2 n) * 2 ^ (top - Nat.log 2 n + 1))) + 1

/-- **Leaf `y` of `da_expand`'s tree**: `root` times, at each depth `k < D`, the factor of the
node on `y`'s path, its bit's shift and, if the bit is one, `Z_(top - k)`. -/
def expandLeaf (root : E) (F Z S : ℕ → E) (top D y : ℕ) : E :=
  root * ((List.range D).map fun k ↦ F (2 ^ k + y >>> (D - k)) + S (top - k) +
    if y.testBit (D - 1 - k) then Z (top - k) else 0).prod

/-- The dual codeword's factors `j = 7 … 12` at the cell `h`'s first point: leaf `h` of the tree
over the cell index. -/
def topLeaf (z : E) (h : ℕ) : E :=
  ((List.range 6).map fun i ↦ 1 + z ^ 2 ^ (7 + i) * ofK (wK (7 + i) (128 * h))).prod

/-! ## The meanings -/

/-- The powers at `zs`. -/
def ZsAt (rd : Reader) (zs z : E) : Prop := ∀ j < 14, LoadHolds rd zs j (zsVal z j)

/-- A frame run at `p`: every word readable at `p · g^k`, `k < n`, is `f k`. -/
def RunAt (rd : Reader) (p : E) (n : ℕ) (f : ℕ → E) : Prop :=
  IsInK p ∧ ∀ k < n, ∀ w, rd (p.limb 0 * addressOfIndex k) = some w → w = f k

/-- **`da_factors(zs, top, D, at)`** (`D ≤ 7`): some powers `Z` at `zs` (the bits `top - d`,
`d < D`), and node `n`'s factor `factorAt Z top n` at `p · g^n`, `1 ≤ n < 2^D`. -/
def MeaningDaFactors (top D : ℕ) (rd : Reader) : List E → List E → Prop
  | [zs], [p] => ∃ Z : ℕ → E, (∀ d < D, LoadHolds rd zs (top - d) (Z (top - d))) ∧
      ∀ n, 1 ≤ n → n < 2 ^ D → LoadHolds rd p n (factorAt Z top n)
  | _, _ => False

/-- **`da_expand(root, factors, zs, shifts, top, D)`**: some factors `F`, powers `Z` and shifts
`S` read, and the returned frame run holds the leaves (`expandLeaf`). -/
def MeaningDaExpand (top D : ℕ) (rd : Reader) : List E → List E → Prop
  | [root, fs, zs, sh], [p] => ∃ F Z S : ℕ → E,
      (∀ n, 1 ≤ n → n < 2 ^ D → LoadHolds rd fs n (F n)) ∧
      (∀ d < D, LoadHolds rd zs (top - d) (Z (top - d))) ∧
      (∀ d < D, LoadHolds rd sh (top - d) (S (top - d))) ∧
      RunAt rd p (2 ^ D) (expandLeaf root F Z S top D)
  | _, _ => False

/-- **`da_column_offsets(zs)`**: some powers `Z` at `zs` (`j < 7`), and
`offsets[7h + j] = Z_j · Ŵ_j(128 h)`, `h < 128`. -/
def MeaningDaColumnOffsets (rd : Reader) : List E → List E → Prop
  | [zs], [off] => ∃ Z : ℕ → E, (∀ j < 7, LoadHolds rd zs j (Z j)) ∧
      ∀ h < 128, ∀ j < 7, LoadHolds rd off (7 * h + j) (Z j * ofK (wK j (128 * h)))
  | _, _ => False

/-- **`da_vector(z)`**: the powers, the top leaves (a frame run), the cell tree's factors and the
column offsets, of `z`. -/
def MeaningDaVector (rd : Reader) : List E → List E → Prop
  | [z], [zs, tl, cf, off] => ZsAt rd zs z ∧ RunAt rd tl 128 (topLeaf z) ∧
      (∀ n, 1 ≤ n → n < 128 → LoadHolds rd cf n (factorAt (zsVal z) 6 n)) ∧
      ∀ h < 128, ∀ j < 7, LoadHolds rd off (7 * h + j) (zsVal z j * ofK (wK j (128 * h)))
  | _, _ => False

def da_factors_sound_Spec : Prop :=
  (∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd fn_idx% «da_factors__L13_L7_L0» args rets → MeaningDaFactors 13 7 rd args rets) ∧
  ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd fn_idx% «da_factors__L6_L7_L128» args rets → MeaningDaFactors 6 7 rd args rets

def da_expand_sound_Spec : Prop :=
  (∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd fn_idx% «da_expand__L13_L7» args rets → MeaningDaExpand 13 7 rd args rets) ∧
  ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd fn_idx% «da_expand__L6_L7» args rets → MeaningDaExpand 6 7 rd args rets

def da_column_offsets_sound_Spec : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd fn_idx% «da_column_offsets» args rets → MeaningDaColumnOffsets rd args rets

def da_vector_sound_Spec : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd fn_idx% «da_vector» args rets → MeaningDaVector rd args rets

end
end LeanVM.Guest.B1.Da

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Guest.Value

@[expose] public section

/-! ## `wK` on bits -/

theorem omegaK_self : ∀ j < 13, omegaK j j = 1 := by decide +kernel

/-- `wK j` reads only the bits from `j` up. -/
theorem wK_congr {j x x' : ℕ} (h : ∀ c < 14, j ≤ c → x.testBit c = x'.testBit c) :
    wK j x = wK j x' := by
  unfold wK
  refine congrArg _ (List.map_congr_left fun c hc ↦ ?_)
  by_cases hcj : c < j
  · simp [omegaK, hcj]
  · rw [h c (List.mem_range.mp hc) (by omega)]

theorem sum_range_single (f : ℕ → K) {j : ℕ} :
    ∀ n, j < n → ((List.range n).map fun c ↦ if c = j then f c else 0).sum = f j
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    rcases Nat.lt_or_ge j n with hj | hj
    · rw [sum_range_single f n hj]
      simp [show n ≠ j by omega]
    · have hz : ((List.range n).map fun c ↦ if c = j then f c else 0).sum = 0 := by
        refine List.sum_eq_zero fun v hv ↦ ?_
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
        simp [show c ≠ j by have := List.mem_range.mp hc; omega]
      rw [hz, show j = n by omega]
      simp

/-- **One level**: the bits of `x` above `j` are those of `A` and `B`, disjoint, both without
bits up to `j`; then `wK j x` is theirs and bit `j` of `x`. -/
theorem wK_level {j x A B : ℕ} (hj : j < 13)
    (hab : ∀ c < 14, j < c → x.testBit c = (A.testBit c || B.testBit c) ∧
      ¬(A.testBit c = true ∧ B.testBit c = true))
    (hA : ∀ c < 14, c ≤ j → A.testBit c = false) (hB : ∀ c < 14, c ≤ j → B.testBit c = false) :
    wK j x = wK j A + wK j B + if x.testBit j then 1 else 0 := by
  have hbit : (if x.testBit j then (1 : K) else 0) =
      ((List.range 14).map fun c ↦ if c = j then (if x.testBit j then omegaK j c else 0) else 0).sum := by
    rw [sum_range_single (fun c ↦ if x.testBit j then omegaK j c else 0) 14 (by omega),
      omegaK_self j hj]
  rw [hbit]
  unfold wK
  rw [← List.sum_map_add, ← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun c hc ↦ ?_)
  have hc15 := List.mem_range.mp hc
  rcases Nat.lt_trichotomy c j with hcj | rfl | hcj
  · simp [omegaK, hcj, show c ≠ j by omega]
  · simp [hA c hc15 le_rfl, hB c hc15 le_rfl]
  · obtain ⟨hx, hd⟩ := hab c hc15 hcj
    rw [hx]
    cases ha : A.testBit c <;> cases hb : B.testBit c <;> simp_all [show c ≠ j by omega]

theorem testBit_128_mul_add {h e c : ℕ} (he : e < 128) :
    (128 * h + e).testBit c = if c < 7 then e.testBit c else h.testBit (c - 7) := by
  rw [show 128 * h + e = 2 ^ 7 * h + e by norm_num, Nat.testBit_two_pow_mul_add h (by norm_num [he])]

theorem testBit_128_mul {h c : ℕ} :
    (128 * h).testBit c = (decide (c ≥ 7) && h.testBit (c - 7)) := by
  rw [show 128 * h = 2 ^ 7 * h by norm_num, Nat.testBit_two_pow_mul]

theorem testBit_high_mul {m j c : ℕ} :
    (m * 2 ^ (j + 1)).testBit c = (decide (j + 1 ≤ c) && m.testBit (c - (j + 1))) :=
  Nat.testBit_mul_two_pow m c (j + 1)

theorem testBit_lt_eq_false {e c n : ℕ} (he : e < 2 ^ n) (hc : n ≤ c) : e.testBit c = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) hc))

/-! ## The factors -/

theorem log_two_pow_add {k m : ℕ} (hm : m < 2 ^ k) : Nat.log 2 (2 ^ k + m) = k :=
  Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)

theorem factorAt_node (Z : ℕ → E) {top k m : ℕ} (hm : m < 2 ^ k) :
    factorAt Z top (2 ^ k + m) = Z (top - k) * ofK (wK (top - k) (m * 2 ^ (top - k + 1))) + 1 := by
  rw [factorAt, log_two_pow_add hm, Nat.add_sub_cancel_left]

/-! ## A column's leaves -/

/-- The dual codeword's factor `j` at point `x`. -/
def dualFactor (z : E) (x j : ℕ) : E := 1 + z ^ 2 ^ j * ofK (wK j x)

theorem prod_range_reflect' (f : ℕ → E) (n : ℕ) :
    ((List.range n).map fun k ↦ f (n - 1 - k)).prod = ((List.range n).map f).prod := by
  rw [LeanDa.prod_map_range, LeanDa.prod_map_range]
  exact Finset.prod_range_reflect f n

/-- **A column's tree computes the dual codeword**: leaf `e` of `da_expand` from the top leaf
`h`, with the cell factors and the shifts `z_j Ŵ_j(128 h)`, is `dualAt z (128 h + e)`. -/
theorem cellLeaf_eq (z : E) {h e : ℕ} (he : e < 128) :
    expandLeaf (topLeaf z h) (factorAt (zsVal z) 6) (zsVal z)
      (fun j ↦ zsVal z j * ofK (wK j (128 * h))) 6 7 e = dualAt z (128 * h + e) := by
  have hterm : ∀ k < 7, factorAt (zsVal z) 6 (2 ^ k + e >>> (7 - k)) +
      zsVal z (6 - k) * ofK (wK (6 - k) (128 * h)) +
      (if e.testBit (7 - 1 - k) then zsVal z (6 - k) else 0) = dualFactor z (128 * h + e) (6 - k) := by
    intro k hk
    have hm : e >>> (7 - k) < 2 ^ k := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by
        rw [← pow_add, show 7 - k + k = 7 by omega]; exact lt_of_lt_of_eq he (by norm_num))
    rw [factorAt_node _ hm, show 6 - k + 1 = 7 - k by omega, show 7 - 1 - k = 6 - k by omega]
    simp only [zsVal, show 6 - k < 13 by omega, ↓reduceIte]
    have hl := wK_level (j := 6 - k) (x := 128 * h + e) (A := e >>> (7 - k) * 2 ^ (7 - k))
      (B := 128 * h) (by omega) ?_ ?_ ?_
    · rw [dualFactor, hl, testBit_128_mul_add he]
      simp only [show 6 - k < 7 by omega, ↓reduceIte]
      rw [ofK_add, ofK_add]
      split_ifs <;> simp only [ofK_one, ofK_zero] <;> ring
    · intro c hc hjc
      rw [testBit_128_mul_add he, show 7 - k = 6 - k + 1 by omega, testBit_high_mul,
        testBit_128_mul, Nat.testBit_shiftRight]
      by_cases c7 : c < 7
      · simp [c7, show 6 - k + 1 ≤ c by omega, show 6 - k + 1 + (c - (6 - k + 1)) = c by omega]
      · have : e.testBit c = false := testBit_lt_eq_false (n := 7) (by omega) (by omega)
        simp [c7, show 6 - k + 1 ≤ c by omega, show 6 - k + 1 + (c - (6 - k + 1)) = c by omega,
          this, show c ≥ 7 by omega]
    · intro c _ hcj
      rw [show 7 - k = 6 - k + 1 by omega, testBit_high_mul]
      simp [show ¬ (6 - k + 1 ≤ c) by omega]
    · intro c _ hcj
      rw [testBit_128_mul]
      simp [show ¬ (c ≥ 7) by omega]
  have hcell : ((List.range 7).map fun k ↦ factorAt (zsVal z) 6 (2 ^ k + e >>> (7 - k)) +
      (fun j ↦ zsVal z j * ofK (wK j (128 * h))) (6 - k) +
      if e.testBit (7 - 1 - k) then zsVal z (6 - k) else 0).prod =
      ((List.range 7).map (dualFactor z (128 * h + e))).prod := by
    rw [← prod_range_reflect' (dualFactor z (128 * h + e)) 7]
    exact congrArg _ (List.map_congr_left fun k hk ↦ hterm k (List.mem_range.mp hk))
  have htop : topLeaf z h = ((List.range 6).map fun i ↦ dualFactor z (128 * h + e) (7 + i)).prod := by
    unfold topLeaf
    refine congrArg _ (List.map_congr_left fun i hi ↦ ?_)
    have hi6 := List.mem_range.mp hi
    rw [dualFactor, wK_congr (x := 128 * h + e) (x' := 128 * h) fun c _ hc ↦ by
      rw [testBit_128_mul_add he, testBit_128_mul]
      simp [show ¬ c < 7 by omega, show c ≥ 7 by omega]]
  rw [expandLeaf, hcell, htop, dualAt, LeanDa.prod_map_range, LeanDa.prod_map_range,
    LeanDa.prod_map_range, show (13 : ℕ) = 7 + 6 from rfl, Finset.prod_range_add, mul_comm]
  rfl

/-! ## The top leaves -/

/-- **The tree over the cell index computes the top leaves**: leaf `h` of `da_expand` from `1`
with the top factors, no shifts and `z_13 = 0`, is `topLeaf z h`. -/
theorem topLeaf_eq (z : E) {h : ℕ} (hh : h < 128) :
    expandLeaf 1 (factorAt (zsVal z) 13) (zsVal z) (fun _ ↦ 0) 13 7 h = topLeaf z h := by
  have hterm : ∀ k < 6, factorAt (zsVal z) 13 (2 ^ (k + 1) + h >>> (7 - (k + 1))) + 0 +
      (if h.testBit (7 - 1 - (k + 1)) then zsVal z (13 - (k + 1)) else 0) =
      dualFactor z (128 * h) (7 + (6 - 1 - k)) := by
    intro k hk
    have hm : h >>> (7 - (k + 1)) < 2 ^ (k + 1) := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by
        rw [← pow_add, show 7 - (k + 1) + (k + 1) = 7 by omega]; exact lt_of_lt_of_eq hh (by norm_num))
    rw [factorAt_node _ hm, show 13 - (k + 1) = 7 + (6 - 1 - k) by omega,
      show 7 + (6 - 1 - k) + 1 = 7 - (k + 1) + 7 by omega]
    simp only [zsVal, show 7 + (6 - 1 - k) < 13 by omega, ↓reduceIte]
    have hl := wK_level (j := 7 + (6 - 1 - k)) (x := 128 * h)
      (A := h >>> (7 - (k + 1)) * 2 ^ (7 - (k + 1) + 7)) (B := 0) (by omega) ?_ ?_ ?_
    · rw [dualFactor, hl, testBit_128_mul, show 7 - 1 - (k + 1) = 7 + (6 - 1 - k) - 7 by omega]
      simp only [show 7 + (6 - 1 - k) ≥ 7 by omega, decide_true, Bool.true_and]
      have h0 : wK (7 + (6 - 1 - k)) 0 = 0 := by
        unfold wK; refine List.sum_eq_zero fun v hv ↦ ?_
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv; simp
      rw [h0, ofK_add, ofK_add, ofK_zero]
      split_ifs <;> simp only [ofK_one, ofK_zero] <;> ring
    · intro c hc hjc
      rw [show 7 - (k + 1) + 7 = 7 + (6 - 1 - k) + 1 by omega, testBit_high_mul, testBit_128_mul,
        Nat.testBit_shiftRight, Nat.zero_testBit]
      simp [show 7 + (6 - 1 - k) + 1 ≤ c by omega, show c ≥ 7 by omega]
      congr 1
      omega
    · intro c _ hcj
      rw [show 7 - (k + 1) + 7 = 7 + (6 - 1 - k) + 1 by omega, testBit_high_mul]
      simp [show ¬ (7 + (6 - 1 - k) + 1 ≤ c) by omega]
    · intro c _ _
      exact Nat.zero_testBit c
  have hwk : ∀ i < 6, dualFactor z (128 * h) (7 + i) = 1 + z ^ 2 ^ (7 + i) * ofK (wK (7 + i) (128 * h)) :=
    fun _ _ ↦ rfl
  rw [expandLeaf, one_mul, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  have h0 : factorAt (zsVal z) 13 (2 ^ 0 + h >>> (7 - 0)) + (fun _ ↦ (0 : E)) (13 - 0) +
      (if h.testBit (7 - 1 - 0) then zsVal z (13 - 0) else 0) = 1 := by
    have h7 : h >>> 7 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (lt_of_lt_of_eq hh (by norm_num))
    simp [factorAt, zsVal, h7]
  rw [h0, one_mul]
  have hmap : ((List.range 6).map ((fun k ↦ factorAt (zsVal z) 13 (2 ^ k + h >>> (7 - k)) +
      (fun _ ↦ (0 : E)) (13 - k) + if h.testBit (7 - 1 - k) then zsVal z (13 - k) else 0) ∘
      Nat.succ)).prod = ((List.range 6).map fun k ↦ dualFactor z (128 * h) (7 + (6 - 1 - k))).prod :=
    congrArg _ (List.map_congr_left fun k hk ↦ hterm k (List.mem_range.mp hk))
  rw [hmap, prod_range_reflect' (fun i ↦ dualFactor z (128 * h) (7 + i)) 6, topLeaf]
  exact congrArg _ (List.map_congr_left fun i hi ↦ (hwk i (List.mem_range.mp hi)).symm)

end
end LeanVM.Guest.B1.Da
