/-
  LeanVM.Guest.B1.Tables.VtPlainCells

  `verify_tables`' own buffers' cells: apart from each other, its token cells (the round records' first words), and
  the data cells of its node.
-/

module

public import LeanVM.Guest.B1.Tables.VtAccs
public import LeanVM.Guest.Memory.RetokWin
import LeanVM.Guest.B1.Tables.VtWordsC
import LeanVM.Guest.B1.Tables.VtC.AMain
import LeanVM.Guest.B1.Tables.VtC.ARelIn
import LeanVM.Parameters.Generator

/-!
# `verify_tables`' own cells

Own buffer `j`'s cell `k` is word `(H.ownB B)[j] + k`. Two cells of different buffers are apart (`own_apart`), and
so are their addresses (`own_addr_ne`: the own buffers span less than the generator's order). `vtTok`: the table
sumcheck's token cells, round record `i`'s first word (`i ≤ n`), cells of buffer `91` at multiples of `3`.
`own_dataAddrs`: an own cell is a data cell of `verify_tables`' node.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## Bases -/

theorem bases_getD : ∀ (b : ℕ) (l : List ℕ) (j : ℕ), j < l.length → (bases b l).getD j 0 = b + (l.take j).sum
  | _, _ :: _, 0, _ => by simp [bases]
  | b, s :: l, j + 1, h => by
    simp only [bases, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [bases_getD (b + s) l j (by simpa using h)]
    omega

theorem take_sum_lt {l : List ℕ} {j j' k : ℕ} (hj : j < j') (hj' : j' ≤ l.length) (hk : k < l.getD j 0) :
    (l.take j).sum + k < (l.take j').sum := by
  have h1 : (l.take (j + 1)).sum = (l.take j).sum + l.getD j 0 := by
    rw [List.sum_take_succ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have h2 : (l.take (j + 1)).sum ≤ (l.take j').sum := by
    have e : (l.take j').take (j + 1) = l.take (j + 1) := by rw [List.take_take]; congr 1; omega
    have := List.sum_take_add_sum_drop (l.take j') (j + 1)
    rw [e] at this
    omega
  omega

theorem take_sum_le (l : List ℕ) (j : ℕ) : (l.take j).sum ≤ l.sum := by
  have := List.sum_take_add_sum_drop l j
  omega

variable {H : VtHonest} {B : VtBases}

/-! ## Own cells -/

theorem own_base {j : ℕ} (hj : j < 95) : (H.ownB B).getD j 0 = B.own + (H.sizes.take j).sum :=
  bases_getD _ _ _ (by rw [sizes_length]; exact hj)

theorem own_lt {j k : ℕ} (hj : j < 95) (hk : k < H.sizes.getD j 0) :
    (H.ownB B).getD j 0 + k < B.own + H.sizes.sum := by
  rw [own_base hj]
  have := take_sum_lt (l := H.sizes) (j' := j + 1) (Nat.lt_succ_self j) (by rw [sizes_length]; omega) hk
  have := take_sum_le H.sizes (j + 1)
  omega

theorem own_ge {j k : ℕ} (hj : j < 95) : B.own ≤ (H.ownB B).getD j 0 + k := by
  rw [own_base hj]; omega

/-- **Cells of two own buffers are apart.** -/
theorem own_apart {j j' k k' : ℕ} (hj : j < 95) (hj' : j' < 95) (hne : j ≠ j') (hk : k < H.sizes.getD j 0)
    (hk' : k' < H.sizes.getD j' 0) : (H.ownB B).getD j 0 + k ≠ (H.ownB B).getD j' 0 + k' := by
  rw [own_base hj, own_base hj']
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := take_sum_lt (l := H.sizes) h (by rw [sizes_length]; omega) hk
    omega
  · have := take_sum_lt (l := H.sizes) h (by rw [sizes_length]; omega) hk'
    omega

/-- **The addresses of two own cells are equal only for equal cells**, the own buffers spanning less than the
generator's order. -/
theorem own_addr_inj (hμ : H.μ < 32) {j j' k k' : ℕ} (hj : j < 95) (hj' : j' < 95) (hk : k < H.sizes.getD j 0)
    (hk' : k' < H.sizes.getD j' 0)
    (h : addressOfIndex ((H.ownB B).getD j 0 + k) = addressOfIndex ((H.ownB B).getD j' 0 + k')) :
    (H.ownB B).getD j 0 + k = (H.ownB B).getD j' 0 + k' := by
  have hs := H.sizes_sum_le hμ
  have h1 := own_lt (B := B) hj hk
  have h2 := own_lt (B := B) hj' hk'
  exact gpow_eq_win (a := B.own) h ⟨own_ge hj, by omega⟩ ⟨own_ge hj', by omega⟩

/-- **The table sumcheck's token cells**: round record `i`'s first word, `i ≤ n`. -/
def vtTok (H : VtHonest) (B : VtBases) (A : K) : Prop :=
  ∃ i ≤ H.n, A = addressOfIndex ((H.ownB B).getD 91 0 + 3 * i)

theorem sizes_91 : H.sizes.getD 91 0 = 105 := sizes_zc H

/-- **An own cell off the token cells**: of another buffer, or of the records' at an offset not a multiple of
`3`. -/
theorem own_not_tok (hμ : H.μ < 32) (hn : H.n < 31) {j k : ℕ} (hj : j < 95) (hk : k < H.sizes.getD j 0)
    (hoff : j = 91 → k % 3 ≠ 0) : ¬ vtTok H B (addressOfIndex ((H.ownB B).getD j 0 + k)) := by
  rintro ⟨i, hi, e⟩
  have hi' : 3 * i < H.sizes.getD 91 0 := by rw [sizes_91]; omega
  have := own_addr_inj hμ hj (by norm_num) hk hi' e
  by_cases h91 : j = 91
  · subst h91
    have := hoff rfl
    omega
  · exact own_apart hj (by norm_num) h91 hk hi' this

/-- **A buffer of the layout but the records'**: own buffer `i ≠ 91`. -/
theorem mem_ownL_eraseIdx {q : ℕ × List E} (hq : q ∈ (H.ownL B).eraseIdx 91) :
    ∃ i < 95, i ≠ 91 ∧ q.1 = (H.ownB B).getD i 0 ∧ q.2.length = H.sizes.getD i 0 := by
  obtain ⟨a, b⟩ := q
  obtain ⟨i, hi91, hiq⟩ := List.mem_eraseIdx_iff_getElem?.mp hq
  rw [VtHonest.ownL, List.getElem?_zip_eq_some] at hiq
  obtain ⟨h1, h2⟩ := hiq
  have hi : i < 95 := by have := (List.getElem?_eq_some_iff.mp h1).1; rwa [ownB_length] at this
  refine ⟨i, hi, hi91, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, h1]; rfl
  · rw [← ownW_lengths H B, ← getD_length_map, List.getD_eq_getElem?_getD, h2]; rfl

end

end LeanVM.Guest.B1.Tables
