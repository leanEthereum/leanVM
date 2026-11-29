module

public import LeanVM.Ram.Price.Decoder.Basic
public import LeanVM.Cost.Bounds.Decoder.PcTable
public import LeanVM.Cost.Decoder.EntryTableEq

/-!
# The fast decoder's prices: the pc table's lookup

`fileR` finds the functions entered at a state's pc in `pcTable` (`Located/ReplayFast.lean`), a
`SortedMap`: a binary search (`searchIn`) in each of its levels. A probe costs `822`
(`searchStep`), a search of `n < 2^W` entries `W` probes (`searchIn.priceModel_le`); the table has
at most `12` levels of at most `2^12` entries (`pcTable_levels`, from the compiled table's
`pcTableT_good`), so a lookup costs at most `134521` (`pcGet.priceModel_le`), and finds at most
two functions (`pcTable_getD_length`).
-/

namespace LeanVM.Extraction.Fast

open LeanVM.Ram

@[expose] public section

/-- One probe of `searchIn t k lo hi`: `lo < hi`, the middle (computed four times: twice for the
entry's bound and read, twice for the next bounds), the entry, the comparison, its `case`, the
recursive call. -/
def searchStep : ℕ :=
  9 * Glue.wide + 4 * Price.case + Price.arrSize + Price.arrGet + 2 * Price.ctor 1 +
    Price.fields 1 + 2 * Price.field + Glue.cmp + Price.call 4 + Price.body

/-- An empty range: the test, the `if`, the body. -/
def searchEnd : ℕ := Glue.wide + Price.case + Price.body

/-- **`searchIn t k lo hi`**, both halves' prices bounded by the larger. -/
def searchIn.priceModel (lo hi : ℕ) : ℕ :=
  if lo < hi then
    searchStep + max (searchIn.priceModel ((lo + hi) / 2 + 1) hi)
      (searchIn.priceModel lo ((lo + hi) / 2))
  else searchEnd
termination_by hi - lo
decreasing_by all_goals omega

/-- **A range of fewer than `2^W` entries: at most `W` probes.** -/
theorem searchIn.priceModel_le :
    ∀ (W lo hi : ℕ), hi - lo < 2 ^ W → searchIn.priceModel lo hi ≤ W * searchStep + searchEnd
  | 0, lo, hi, h => by
    rw [searchIn.priceModel]
    split_ifs <;> omega
  | W + 1, lo, hi, h => by
    rw [searchIn.priceModel, Nat.succ_mul]
    rw [Nat.pow_succ] at h
    split_ifs with hlt
    · have h1 := searchIn.priceModel_le W ((lo + hi) / 2 + 1) hi (by omega)
      have h2 := searchIn.priceModel_le W lo ((lo + hi) / 2) (by omega)
      omega
    · omega

theorem search_values : searchStep = 822 ∧ searchEnd = 84 := by
  refine ⟨?_, ?_⟩ <;> simp only [searchStep, searchEnd, Glue.values]

end

end LeanVM.Extraction.Fast

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Guest.Located LeanVM.Extraction.Fast

@[expose] public section

/-- `m.get? k`'s walk of the levels (`List.findSome?`): per level the closure applied, the
level's entries and their size, the search, the `case` on its result. -/
def levelsP : List (Level ℕ (List ℕ)) → ℕ
  | [] => Glue.listE
  | l :: ls => levelsP ls + Glue.allS + Price.capture 1 + 2 * Price.field + Price.arrSize +
      Price.call 4 + searchIn.priceModel 0 l.entries.size + Price.body + Price.case +
      Price.fields 1

theorem levelsP_le :
    ∀ {ls : List (Level ℕ (List ℕ))}, (∀ l ∈ ls, l.entries.size ≤ 2 ^ 12) →
      levelsP ls ≤ 11188 * ls.length + 54
  | [], _ => by simp only [levelsP, Glue.values, List.length_nil]; omega
  | l :: ls, h => by
    have h1 := searchIn.priceModel_le 13 0 l.entries.size
      (by have := h l List.mem_cons_self; omega)
    have h2 := levelsP_le fun l' hl' ↦ h l' (List.mem_cons_of_mem _ hl')
    rw [levelsP, List.length_cons]
    simp only [search_values, Glue.values] at *
    omega

/-- **`pcTable.getD c []`**: `get?`'s walk of the levels, `getD`. -/
noncomputable def pcGet.priceModel : ℕ :=
  Price.call 3 + Price.field + Price.call 2 + levelsP pcTable.levels + Price.case +
    Price.fields 1 + 2 * Price.body

/-- The pc table's shape: at most `12` levels of at most `2^12` entries. -/
theorem pcTable_levels :
    pcTable.levels.length ≤ 12 ∧ ∀ l ∈ pcTable.levels, l.entries.size ≤ 2 ^ 12 := by
  obtain ⟨hg, -, hw⟩ := LeanVM.Cost.Bounds.pcTableT_good
  obtain ⟨hlev, hsz⟩ := LeanVM.Cost.Bounds.smGood_levels_le hg (D := 12) (by rw [hw]; norm_num)
  rw [← LeanVM.Cost.Decoder.pcTableT_eq]
  exact ⟨hlev, fun l hl ↦ (hsz l hl).1.trans (hsz l hl).2⟩

/-- **A lookup in the pc table: at most `134521`.** -/
theorem pcGet.priceModel_le : pcGet.priceModel ≤ 134521 := by
  have h := levelsP_le pcTable_levels.2
  have := pcTable_levels.1
  simp only [pcGet.priceModel, Glue.values]
  omega

/-- **At most two functions are entered at one pc.** -/
theorem pcTable_getD_length (c : ℕ) : (pcTable.getD c []).length ≤ 2 := by
  rw [← LeanVM.Cost.Decoder.pcTableT_eq]
  exact LeanVM.Cost.Bounds.pcTableT_getD_length c

end

end LeanVM.Guest.DecodeR
