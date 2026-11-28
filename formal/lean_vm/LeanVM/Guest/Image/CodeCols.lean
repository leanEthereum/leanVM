/-
  LeanVM.Guest.Image.CodeCols

  The bytecode's image as columns: a chunk of instructions' records, from one pass over their list,
  as packed columns of bit slices.
-/

module

public import LeanVM.Guest.Image.Cols
public import LeanVM.Guest.Image.Code
public import LeanVM.Guest.Packed.ListCol

/-!
# The bytecode's columns

The bytecode's image is a list (`Gen.code`, in slices), not a range tree: a chunk of at most `2^17`
consecutive records `S` becomes rows by one pass (`listCol`, each row `codeRow r`, the record's
low 255 bits with bit 255 set so that no row is `0`), the rows `X = packL 256 (S.map codeRow)`
become columns block by block of `2^15` rows (`codeCut`, `transpose`, `codeRaw`), and the packed
columns are whole-column bit slices of those (`codeChunk`): lane `j` of entry `i` of
`codeChunk X` is bits `[O_i, O_i + M_i)` of record `S[j]` (`0` past `S`, `lane_codeChunk`):

* `0`: bits `20` to `71`, the kind (3 bits) and offsets 0 and 1 (24 bits each);
* `1`: bits `71` to `119`, offsets 2 and 3 (a `deref`'s mode in bits 24 and 25);
* `2`: bits `119` to `167`, offsets 4 and 5;
* `3`: bits `167` to `219`, offsets 6 and 7, a `KECCAK`'s parities and output cells;
* `4`, `5`: a `set`'s limbs, bits `47` to `111` and `111` to `175`.
-/

namespace LeanVM.Guest.Image

open LeanVM.Guest.Packed

@[expose] public section

/-- An instruction record's row: its low 255 bits, and bit 255 set. -/
def codeRow (r : ℕ) : ℕ :=
  Nat.add (Nat.mod r 57896044618658097711785492504343953926634992332820282019728792003956564819968)
    57896044618658097711785492504343953926634992332820282019728792003956564819968

/-- Block `s` of `2^15` rows of the rows `X`, 256 bits each. -/
def codeCut (X s : ℕ) : ℕ := (X >>> (256 * 2 ^ 15 * s)) % 2 ^ (256 * 2 ^ 15)

/-- Column `c` of the rows `X`, `2^17` lanes: each block of `2^15` rows transposed, its column `c` taken. -/
def codeRaw (X c : ℕ) : ℕ :=
  RTree.run (64 * 2 ^ 15) (fun t ↦ lane (transpose 64 15 2 (codeCut X t)) (64 * 2 ^ 15) c) 4

/-- The packed columns of the rows `X`, `2^17` lanes (`lane_codeChunk`). -/
def codeChunk (X : ℕ) : List ℕ :=
  [bitsCol 131072 (codeRaw X 0) (codeRaw X 1) 20 51, bitsCol 131072 (codeRaw X 1) (codeRaw X 2) 7 48,
    bitsCol 131072 (codeRaw X 1) (codeRaw X 2) 55 48, bitsCol 131072 (codeRaw X 2) (codeRaw X 3) 39 52,
    bitsCol 131072 (codeRaw X 0) (codeRaw X 1) 47 64, bitsCol 131072 (codeRaw X 1) (codeRaw X 2) 47 64]

/-- The packed columns of the rows of the slices `Ls`' records, and their number (`codeRowsChunk_eq`). -/
def codeRowsChunk (Ls : List (List ℕ)) : List ℕ × ℕ :=
  (codeChunk (catR 256 (Ls.map (listCol 256 codeRow))).1, (catR 256 (Ls.map (listCol 256 codeRow))).2)

/-- Each packed column's first bit and width. -/
def codeSlices : List (ℕ × ℕ) := [(20, 51), (71, 48), (119, 48), (167, 52), (47, 64), (111, 64)]

theorem codeRow_pos (r : ℕ) : 0 < codeRow r ∧ codeRow r < 2 ^ 256 := by
  have := Nat.mod_lt r (show 0 < 57896044618658097711785492504343953926634992332820282019728792003956564819968 by norm_num)
  show 0 < r % _ + _ ∧ r % _ + _ < _
  constructor <;> omega

theorem bits_codeRow {r o m : ℕ} (h : o + m ≤ 255) : bits (codeRow r) o m = bits r o m := by
  rw [bits_eq, bits_eq]
  have hc : (57896044618658097711785492504343953926634992332820282019728792003956564819968 : ℕ) = 2 ^ 255 := by norm_num
  show (r % _ + _) / _ % _ = _
  rw [hc]
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases ht : t < m
  · rw [show r % 2 ^ 255 + 2 ^ 255 = 2 ^ 255 * 1 + r % 2 ^ 255 by ring,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
      ite_eq_left (by omega), Nat.testBit_mod_two_pow, decide_eq_true (by omega : t + o < 255)]
    rfl
  · simp [ht]

theorem lane_codeCut (X s : ℕ) {j : ℕ} (hj : j < 2 ^ 15) :
    codeCut X s < 2 ^ (64 * 2 ^ (15 + 2)) ∧ lane (codeCut X s) 256 j = lane X 256 (j + 2 ^ 15 * s) := by
  have e : codeCut X s = (X >>> (256 * (2 ^ 15 * s))) &&& (2 ^ (256 * 2 ^ 15) - 1) := by
    rw [Nat.and_two_pow_sub_one_eq_mod, codeCut, Nat.mul_assoc]
  refine ⟨?_, by rw [e, lane_all hj, lane_shiftRight_mul]⟩
  rw [e, show 64 * 2 ^ (15 + 2) = 256 * 2 ^ 15 by norm_num]
  exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) one_pos)

theorem rot_ok_code : rotOk 15 2 (rotSwaps 15 2) = true := by decide

/-- **Lane `j` of column `c` of the rows `X`** is lane `c` of row `j`. -/
theorem lane_codeRaw (X : ℕ) {c j : ℕ} (hc : c < 4) (hj : j < 2 ^ 17) :
    lane (codeRaw X c) 64 j = lane (lane X 256 j) 64 c := by
  have hk : 0 < 2 ^ 15 := Nat.two_pow_pos 15
  have ht : j / 2 ^ 15 < 4 := by rw [Nat.div_lt_iff_lt_mul hk]; norm_num at hj ⊢; omega
  have hj' := Nat.mod_lt j hk
  obtain ⟨r1, r2⟩ := lane_codeCut X (j / 2 ^ 15) hj'
  obtain ⟨-, t2⟩ := lane_transpose (w := 64) rot_ok_code r1
  rw [← Nat.div_add_mod j (2 ^ 15), ← lane_lane _ 64 (2 ^ 15) _ _ hj', codeRaw, RTree.run_eq,
    lane_packL (fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ (Nat.two_pow_pos _)),
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some,
    Nat.mod_eq_of_lt (lane_lt _ _ _), lane_lane _ 64 _ _ _ hj', t2 c (by norm_num; omega) _ hj',
    ← lane_lane _ 64 (2 ^ 2) _ _ (by norm_num; omega), show 64 * 2 ^ 2 = 256 by norm_num, r2, Nat.add_comm]

/-- Bits `[64·c + o, 64·c + o + m)` of row `j`, from two neighbouring columns. -/
theorem lane_codePair (X : ℕ) {c o m j : ℕ} (hc : c < 3) (ho : o < 64) (hm : m ≤ 64) (hj : j < 2 ^ 17) :
    lane (bitsCol 131072 (codeRaw X c) (codeRaw X (c + 1)) o m) 64 j = bits (lane X 256 j) (64 * c + o) m := by
  rw [lane_bitsCol ho hm (by norm_num at hj ⊢; omega), lane_codeRaw X (by omega) hj, lane_codeRaw X (by omega) hj,
    lane_bits, lane_bits, show 64 * (c + 1) = 64 * c + 64 by ring, ← bits_add, ← bits_eq, bits_bits (by omega)]

/-- Row `n` of a chunk of records' rows, in bits below 255: record `S[n]`'s, `0` past `S`. -/
theorem bits_rows (S : List ℕ) (n : ℕ) {o m : ℕ} (h : o + m ≤ 255) :
    bits (lane (packL 256 (S.map codeRow)) 256 n) o m = bits (S.getD n 0) o m := by
  rw [lane_packL (fun x hx ↦ by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact (codeRow_pos y).2)]
  by_cases hn : n < S.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some,
      Option.getD_some, bits_codeRow h, getD_lt hn]
  · rw [getD_ge (by simpa using hn), getD_ge (by omega)]

/-- **The packed columns of a chunk of records**: lane `j` of entry `i` is bits `codeSlices[i]` of record
`S[j]` (`0` past `S`). -/
theorem lane_codeChunk (S : List ℕ) {i j : ℕ} (hi : i < 6) (hj : j < 2 ^ 17) :
    lane ((codeChunk (packL 256 (S.map codeRow))).getD i 0) 64 j =
      bits (S.getD j 0) (codeSlices.getD i (0, 0)).1 (codeSlices.getD i (0, 0)).2 := by
  match i, hi with
  | 0, _ => exact (lane_codePair _ (c := 0) (by norm_num) (by norm_num) (by norm_num) hj).trans (bits_rows _ _ (by norm_num))
  | 1, _ => exact (lane_codePair _ (c := 1) (by norm_num) (by norm_num) (by norm_num) hj).trans (bits_rows _ _ (by norm_num))
  | 2, _ => exact (lane_codePair _ (c := 1) (by norm_num) (by norm_num) (by norm_num) hj).trans (bits_rows _ _ (by norm_num))
  | 3, _ => exact (lane_codePair _ (c := 2) (by norm_num) (by norm_num) (by norm_num) hj).trans (bits_rows _ _ (by norm_num))
  | 4, _ => exact (lane_codePair _ (c := 0) (by norm_num) (by norm_num) (by norm_num) hj).trans (bits_rows _ _ (by norm_num))
  | 5, _ => exact (lane_codePair _ (c := 1) (by norm_num) (by norm_num) (by norm_num) hj).trans (bits_rows _ _ (by norm_num))

theorem codeRows_eq (Ls : List (List ℕ)) :
    catR 256 (Ls.map (listCol 256 codeRow)) = (packL 256 (Ls.flatten.map codeRow), Ls.flatten.length) := by
  have e : Ls.map (listCol 256 codeRow) = (Ls.map (List.map codeRow)).map fun L ↦ (packL 256 L, L.length) := by
    rw [List.map_map]
    exact List.map_congr_left fun L _ ↦ by rw [listCol_eq (fun a ↦ codeRow_pos a), Function.comp_apply, List.length_map]
  rw [e, catR_eq, ← List.map_flatten, List.length_map]

theorem codeRowsChunk_eq (Ls : List (List ℕ)) :
    codeRowsChunk Ls = (codeChunk (packL 256 (Ls.flatten.map codeRow)), Ls.flatten.length) := by
  unfold codeRowsChunk; rw [codeRows_eq]

theorem getD_append_mid {P S Q : List ℕ} {n j : ℕ} (hn : P.length = n) (hj : j < S.length) :
    (P ++ (S ++ Q)).getD (n + j) 0 = S.getD j 0 := by
  subst hn
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

end
end LeanVM.Guest.Image
