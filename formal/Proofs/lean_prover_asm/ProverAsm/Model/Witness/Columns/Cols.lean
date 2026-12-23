module

public import ProverAsm.Model.Witness.Columns.Facts
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.IntervalCases

/-!
# `colsOf`, word by word

The columns of `colsOf` by global number: a table's column (`tableCol`, what `tables::fill_table`
writes), `q_keccak`'s word at a slot and a step (`getD_qkeccakColumn`), their sizes
(`size_colsOf`), and a column `q_keccak` carries equal to its slot of `q_keccak`
(`colsOf_slot`).
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover

/-- Column `i` of table `t` in `colsOf`: a `KECCAK` output word's from its rows and the padding
row's, every other its rows' cells, zero past them. -/
def tableCol (acc : Rows) (logs : List Nat) (t i : Nat) : Array K :=
  if t = opKeccak ∧ keccakOut ≤ i ∧ i < keccakInw then
    keccakOutColumn (acc.tabs.getD 5 #[]) (logs.getD 5 0) i
  else tableColumn (acc.tabs.getD t #[]) (logs.getD t 0) i

/-- `build`'s tables' columns `fill` are `colsOf`'s (`tableCol`) on every column with a window: all but the
`KECCAK` input lanes, local columns `keccakIn` to `keccakOut - 1`, which `q_keccak`'s states carry and `build`
hands an empty window (`&mut []`, `buildWinOf`). -/
def FillsTables (acc : Rows) (logs : List Nat) (fill : Nat → Nat → Array K) : Prop :=
  ∀ t < 6, ∀ i < tableWidths.getD t 0, ¬ (t = opKeccak ∧ keccakIn ≤ i ∧ i < keccakOut) →
    fill t i = tableCol acc logs t i

/-- A global column from `6` on is a table's column. -/
theorem exists_table {c : Nat} (h1 : 6 ≤ c) (h2 : c < 210) :
    ∃ t < 6, ∃ i < tableWidths.getD t 0, globalColumnBases.getD t 0 + i = c := by
  rw [tableWidths_eq, globalColumnBases_eq]
  rcases (show c < 21 ∨ (21 ≤ c ∧ c < 36) ∨ (36 ≤ c ∧ c < 44) ∨ (44 ≤ c ∧ c < 59) ∨
      (59 ≤ c ∧ c < 73) ∨ 73 ≤ c by omega) with h | h | h | h | h | h
  · exact ⟨0, by decide, c - 6, by simp; omega, by simp; omega⟩
  · exact ⟨1, by decide, c - 21, by simp; omega, by simp; omega⟩
  · exact ⟨2, by decide, c - 36, by simp; omega, by simp; omega⟩
  · exact ⟨3, by decide, c - 44, by simp; omega, by simp; omega⟩
  · exact ⟨4, by decide, c - 59, by simp; omega, by simp; omega⟩
  · exact ⟨5, by decide, c - 73, by simp; omega, by simp; omega⟩

section

variable {κ : Nat} (img : MemoryImage κ) (acc : Rows) (logs : List Nat)

theorem colsOf_getD {c : Nat} (hc : c < 210) :
    (colsOf img acc logs).getD c #[] =
      columnAt img acc logs (midStates (acc.tabs.getD 5 #[]) (logs.getD 5 0)) c := by
  simp [colsOf, Array.getD_eq_getD_getElem?, hc]

theorem tableIndexOf_base {t i : Nat} (ht : t < 6) (hi : i < tableWidths.getD t 0) :
    tableIndexOf (globalColumnBases.getD t 0 + i) = t ∧ 6 ≤ globalColumnBases.getD t 0 + i ∧
      globalColumnBases.getD t 0 + i < 210 := by
  rw [tableWidths_eq] at hi
  rw [globalColumnBases_eq]
  unfold tableIndexOf
  interval_cases t <;> simp at hi ⊢ <;> split_ifs <;> omega

/-- **A table's column** is `tableCol`. -/
theorem colsOf_table {t i : Nat} (ht : t < 6) (hi : i < tableWidths.getD t 0) :
    (colsOf img acc logs).getD (globalColumnBases.getD t 0 + i) #[] = tableCol acc logs t i := by
  obtain ⟨h1, h2, h3⟩ := tableIndexOf_base ht hi
  rw [colsOf_getD img acc logs h3]
  unfold columnAt
  generalize hc : globalColumnBases.getD t 0 + i = c at h1 h2 h3
  simp only [show ¬ c = 0 by omega, show ¬ c = 1 by omega, show ¬ c = 2 by omega,
    show ¬ c = 3 by omega, show ¬ c = 4 by omega, show ¬ c = 5 by omega, ↓reduceIte, h1]
  rw [← hc, Nat.add_sub_cancel_left]
  rfl

theorem getD_tableColumn (R : Array (Array K)) (h i j : Nat) (hj : j < 2 ^ h) :
    (tableColumn R h i).getD j 0 = cellAt R j i := by
  simp [tableColumn, Array.getD_eq_getD_getElem?, hj]

theorem getD_midStates (R : Array (Array K)) (h x : Nat) (hx : x < 2 ^ h) :
    (midStates R h).getD x zeroState =
      if x < R.size then roundsOf 0 12 (inState R x) else roundsOf 0 12 zeroState := by
  simp [midStates, Array.getD_eq_getD_getElem?, hx]

/-- **`q_keccak`'s word** of slot `s` and step `j`: an input lane's, a state lane's after twelve
rounds, or a spare slot's column's. -/
theorem getD_qkeccakColumn (R : Array (Array K)) (h : Nat) (mids : Array KeccakState) {s j : Nat}
    (hs : s < 64) (hj : j < 2 ^ h) :
    (qkeccakColumn R h mids).getD (s * 2 ^ h + j) 0 =
      if s < 25 then cellAt R j (keccakIn + s)
      else if s < 50 then laneK (mids.getD j zeroState) (s - 25) else cellAt R j (s - 50) := by
  have hlt : s * 2 ^ h + j < 2 ^ (h + 6) := by
    rw [Nat.pow_add]
    have : (s + 1) * 2 ^ h ≤ 2 ^ h * 2 ^ 6 := by
      rw [Nat.mul_comm (2 ^ h)]; exact Nat.mul_le_mul_right _ (by norm_num; omega)
    rw [Nat.add_one_mul] at this; omega
  have hp : 0 < 2 ^ h := Nat.two_pow_pos h
  have hmod : (s * 2 ^ h + j) % 2 ^ h = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hdiv : (s * 2 ^ h + j) / 2 ^ h = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hj, Nat.zero_add]
  simp [qkeccakColumn, Array.getD_eq_getD_getElem?, hlt, hmod, hdiv]

/-- **The columns' sizes**: each column of `colsOf` has `2 ^ kappaAt` words, when the counters
do. -/
theorem size_colsOf {lb : Nat} (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ lb)
    {c : Nat} (hc : c < 210) :
    ((colsOf img acc logs).getD c #[]).size = 2 ^ kappaAt κ lb logs c := by
  rw [colsOf_getD img acc logs hc]
  unfold columnAt kappaAt
  by_cases h0 : c = 0
  · subst h0; simp
  by_cases h1 : c = 1
  · subst h1; simp
  by_cases h2 : c = 2
  · subst h2; simp
  by_cases h3 : c = 3
  · subst h3; simp [hmem]
  by_cases h4 : c = 4
  · subst h4; simp [hbc]
  by_cases h5 : c = 5
  · subst h5; simp [qkeccakColumn, opKeccak]
  simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, show ¬ c < 4 by omega]
  split_ifs with hk
  · rw [hk.1]; simp [keccakOutColumn]
  · simp [tableColumn]

/-- `kappaAt` of a `KECCAK` column is the `KECCAK` table's height. -/
theorem kappaAt_keccak {κ' lb : Nat} {c : Nat} (h1 : 73 ≤ c) (h2 : c < 210) :
    kappaAt κ' lb logs c = logs.getD 5 0 := by
  unfold kappaAt tableIndexOf
  simp only [show ¬ c < 4 by omega, show ¬ c = 4 by omega, show ¬ c = 5 by omega,
    show ¬ c < 21 by omega, show ¬ c < 36 by omega, show ¬ c < 44 by omega, show ¬ c < 59 by omega,
    show ¬ c < 73 by omega, ↓reduceIte]

/-- **A column `q_keccak` carries is its slot of `q_keccak`.** -/
theorem colsOf_slot {lb c s : Nat} (hc : c < 210) (hs : keccakSlot c = some s) :
    (s + 1) * 2 ^ kappaAt κ lb logs c ≤ 2 ^ kappaAt κ lb logs 5 ∧
      ∀ j < 2 ^ kappaAt κ lb logs c, ((colsOf img acc logs).getD c #[]).getD j 0 =
        ((colsOf img acc logs).getD 5 #[]).getD (s * 2 ^ kappaAt κ lb logs c + j) 0 := by
  rw [keccakSlot_eq] at hs
  have hk : 73 ≤ c ∧ c < 116 ∧ s < 64 ∧
      ((73 ≤ c ∧ c < 87 ∧ s = c - 23) ∨ (91 ≤ c ∧ c < 116 ∧ s = c - 91)) := by
    split_ifs at hs with h1 h2 <;> cases hs <;> omega
  rw [kappaAt_keccak logs hk.1 hc, show kappaAt κ lb logs 5 = logs.getD 5 0 + 6 from rfl]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [Nat.pow_add, Nat.mul_comm (2 ^ _) (2 ^ 6)]
    exact Nat.mul_le_mul_right _ (by norm_num; omega)
  have hi : c - 73 < tableWidths.getD 5 0 := by rw [tableWidths_eq]; simp; omega
  have htab := colsOf_table img acc logs (show 5 < 6 by omega) hi
  rw [show globalColumnBases.getD 5 0 + (c - 73) = c by rw [globalColumnBases_eq]; simp; omega]
    at htab
  rw [htab, colsOf_getD img acc logs (show 5 < 210 by omega)]
  unfold tableCol
  simp only [show ¬ (5 = opKeccak ∧ keccakOut ≤ c - 73 ∧ c - 73 < keccakInw) by
    rw [keccakOut_eq]; omega, ↓reduceIte]
  rw [getD_tableColumn _ _ _ _ hj]
  show _ = (qkeccakColumn _ _ _).getD _ 0
  rw [getD_qkeccakColumn _ _ _ hk.2.2.1 hj]
  rcases hk.2.2.2 with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · simp only [show ¬ c - 23 < 25 by omega, show ¬ c - 23 < 50 by omega, ↓reduceIte,
      show c - 23 - 50 = c - 73 by omega]
  · simp only [show c - 91 < 25 by omega, ↓reduceIte, keccakIn_eq, show 18 + (c - 91) = c - 73 by omega]

end

end ProverAsm.Model.Witness.Columns

end
