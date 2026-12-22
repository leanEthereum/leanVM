module

public import ProverAsm.Model.Witness.Columns.Stack
public import ProverAsm.Model.Witness.Columns.Tiling
import Mathlib.Tactic.SplitIfs
import Common.Log2Ceil

/-!
# The placements of `placementsOf`, and the stack they give

The columns with a block of their own (`blockColsOf`) are laid end to end from `0` in an order
(`exists_corder`) up to their total (`placedTotal`); a column `q_keccak` carries sits at its slot of
`q_keccak`'s block (`placementsOf_getD`). Then the stack `stackArray` writes (`stackArray_placed`):
every placed column's words where it is placed, and zero from the total on, when the columns have
the sizes the placements give and a column `q_keccak` carries is its slot of `q_keccak`.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

variable (ks : List Nat)

/-- The columns with a block of their own: neither carried by `q_keccak` nor virtual. -/
def blockColsOf : List Nat :=
  (List.range ks.length).filter fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns

/-- The first word of a column's block. -/
def offOf (c : Nat) : Nat :=
  (stackOffsets ((blockColsOf ks).map (ks.getD · 0))).1.getD ((blockColsOf ks).idxOf c) 0

/-- The words of the columns with a block of their own. -/
def placedTotal : Nat := ((blockColsOf ks).map fun c ↦ 2 ^ ks.getD c 0).sum

/-- The placement of a column of log-size `kappa` (`placementsOf`'s). -/
def placementOf (kappa column : Nat) : Option Placement :=
  match keccakSlot column with
  | some slot => some { variableCount := kappa, index := offOf ks qkeccak + slot * 2 ^ kappa }
  | none =>
    if column ∈ keccakVirtualColumns then none
    else some { variableCount := kappa, index := offOf ks column }

theorem placementsOf_eq : placementsOf ks =
    (ks.zipIdx.map fun (kappa, column) ↦ placementOf ks kappa column,
      max Whir.minLogStack (log2Ceil (placedTotal ks)),
      committedLanes (placedTotal ks) (max Whir.minLogStack (log2Ceil (placedTotal ks)))) := by
  obtain ⟨order, hp, -, h2, -⟩ := stackOffsets_prefix ((blockColsOf ks).map (ks.getD · 0))
  have htot : (stackOffsets ((blockColsOf ks).map (ks.getD · 0))).2 = log2Ceil (placedTotal ks) := by
    rw [h2, placedTotal]
    congr 1
    rw [(hp.map _).sum_nat]
    congr 1
    apply List.ext_getElem (by simp)
    intro m h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  unfold placementsOf
  simp only [← htot]
  apply Prod.ext
  · simp only
    congr 1
  · rfl

/-- **A column's placement.** -/
theorem placementsOf_getD (c : Nat) :
    (placementsOf ks).1.getD c none = if c < ks.length then placementOf ks (ks.getD c 0) c else none := by
  rw [placementsOf_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
  split_ifs with h
  · simp [List.getElem?_eq_getElem h]
  · simp [List.getElem?_eq_none (by omega : ks.length ≤ c)]

theorem placementsOf_length : (placementsOf ks).1.length = ks.length := by
  rw [placementsOf_eq]; simp

theorem nodup_blockColsOf : (blockColsOf ks).Nodup := List.nodup_range.filter _

theorem mem_blockColsOf {c : Nat} : c ∈ blockColsOf ks ↔
    c < ks.length ∧ keccakSlot c = none ∧ c ∉ keccakVirtualColumns := by
  simp [blockColsOf, Option.isNone_iff_eq_none]

/-- A prefix sum along a mapped order. -/
theorem prefixSum_map_of_mem (f g : Nat → Nat) (h : Nat → Nat) (o : List Nat)
    (hfg : ∀ m ∈ o, f m = g (h m)) (k : Nat) :
    prefixSum f o k = prefixSum g (o.map h) k := by
  simp only [prefixSum, ← List.map_take, List.map_map]
  congr 1
  exact List.map_congr_left fun m hm ↦ hfg m (List.mem_of_mem_take hm)

/-- **The blocks are laid end to end**: in an order of the columns with a block of their own,
each block starts at the sum of the sizes before it. -/
theorem exists_corder : ∃ corder : List Nat, corder.Perm (blockColsOf ks) ∧
    ∀ k (hk : k < corder.length), offOf ks corder[k] = prefixSum (2 ^ ks.getD · 0) corder k := by
  let bc := blockColsOf ks
  obtain ⟨order, hp, -, -, h3⟩ := stackOffsets_prefix (bc.map (ks.getD · 0))
  simp only [List.length_map] at hp
  have hlt : ∀ m ∈ order, m < bc.length := fun m hm ↦ by simpa using hp.subset hm
  refine ⟨order.map (bc.getD · 0), ?_, fun k hk ↦ ?_⟩
  · have := hp.map (bc.getD · 0)
    rwa [show (List.range bc.length).map (bc.getD · 0) = bc from
      List.ext_getElem (by simp) fun m h1 h2 ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]] at this
  · simp only [List.length_map] at hk
    have hm := hlt _ (List.getElem_mem hk)
    simp only [List.getElem_map, offOf]
    rw [← List.getElem_eq_getD (h := hm) 0, List.Nodup.idxOf_getElem (nodup_blockColsOf ks)]
    rw [h3 k hk]
    exact prefixSum_map_of_mem _ _ _ order (fun m hm' ↦ by
        have := hlt m hm'
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]) k

/-- The first column with a block of its own whose block holds word `p`, if there is one, and
the word's value there. -/
def blockValue (cols : Array (Array K)) (p : Nat) : K :=
  match (blockColsOf ks).find? fun c ↦ decide (offOf ks c ≤ p ∧ p < offOf ks c + 2 ^ ks.getD c 0) with
  | some c => (cols.getD c #[]).getD (p - offOf ks c) 0
  | none => 0

/-- Each block lies below the total, and holds no word of another. -/
theorem blocks_tile : (∀ c ∈ blockColsOf ks, offOf ks c + 2 ^ ks.getD c 0 ≤ placedTotal ks) ∧
    (∀ c ∈ blockColsOf ks, ∀ c' ∈ blockColsOf ks, ∀ p,
      offOf ks c ≤ p ∧ p < offOf ks c + 2 ^ ks.getD c 0 →
      offOf ks c' ≤ p ∧ p < offOf ks c' + 2 ^ ks.getD c' 0 → c = c') ∧
    (∀ p < placedTotal ks, ∃ c ∈ blockColsOf ks, offOf ks c ≤ p ∧ p < offOf ks c + 2 ^ ks.getD c 0) := by
  obtain ⟨corder, hperm, hoff⟩ := exists_corder ks
  have htot : placedTotal ks = (corder.map (2 ^ ks.getD · 0)).sum := ((hperm.map _).sum_nat).symm
  have hidx : ∀ c ∈ blockColsOf ks, ∃ k, ∃ hk : k < corder.length, corder[k] = c := fun c hc ↦
    List.mem_iff_getElem.mp (hperm.symm.subset hc)
  refine ⟨fun c hc ↦ ?_, fun c hc c' hc' p h h' ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hidx c hc
    rw [hoff k hk, htot]
    exact block_end_le _ corder hk
  · obtain ⟨k, hk, rfl⟩ := hidx c hc
    obtain ⟨k', hk', rfl⟩ := hidx c' hc'
    rw [hoff k hk] at h
    rw [hoff k' hk'] at h'
    obtain rfl := eq_of_mem_block _ corder hk hk' h h'
    rfl
  · rw [htot] at hp
    obtain ⟨k, hk, h⟩ := exists_mem_block _ corder hp
    exact ⟨corder[k], hperm.subset (List.getElem_mem hk), by rw [hoff k hk]; exact h⟩

theorem blockValue_of_mem (cols : Array (Array K)) {c : Nat} (hc : c ∈ blockColsOf ks) {j : Nat}
    (hj : j < 2 ^ ks.getD c 0) : blockValue ks cols (offOf ks c + j) = (cols.getD c #[]).getD j 0 := by
  unfold blockValue
  have hin : offOf ks c ≤ offOf ks c + j ∧ offOf ks c + j < offOf ks c + 2 ^ ks.getD c 0 := by omega
  rcases hf : (blockColsOf ks).find? fun c' ↦
      decide (offOf ks c' ≤ offOf ks c + j ∧ offOf ks c + j < offOf ks c' + 2 ^ ks.getD c' 0) with _ | c'
  · rw [List.find?_eq_none] at hf
    exact absurd (by simpa using hin) (hf c hc)
  · have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [decide_eq_true_eq] at h2
    rw [(blocks_tile ks).2.1 c' h1 c hc _ h2 hin]
    simp

theorem size_foldl_stackStep : ∀ (E : List (Option Placement × Array K)) (s : Array K),
    (E.foldl stackStep s).size = s.size
  | [], _ => rfl
  | e :: E, s => by rw [List.foldl_cons, size_foldl_stackStep E, size_stackStep]

theorem placedTotal_le (L : Layout) (hlog : L.stackLog = (placementsOf ks).2.1) :
    placedTotal ks ≤ 2 ^ L.stackLog := by
  rw [hlog, placementsOf_eq]
  refine (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) ?_)
  rw [← log2Ceil_eq_clog]
  exact Nat.le_max_right _ _

/-- **The stack of placed columns**: when the columns have the sizes their placements give and a
column `q_keccak` carries is its slot of `q_keccak`, the stack holds each placed column's words where
it is placed, below the total of the blocks, and zeros from the total on. -/
theorem stackArray_placed (L : Layout) (cols : Array (Array K))
    (hpl : L.placements = (placementsOf ks).1) (hlog : L.stackLog = (placementsOf ks).2.1)
    (hsize : cols.size = ks.length)
    (hcol : ∀ c < cols.size, (cols.getD c #[]).size = 2 ^ ks.getD c 0)
    (h5 : qkeccak ∈ blockColsOf ks)
    (hslot : ∀ c s, c < ks.length → keccakSlot c = some s →
      (s + 1) * 2 ^ ks.getD c 0 ≤ 2 ^ ks.getD qkeccak 0 ∧ ∀ j < 2 ^ ks.getD c 0,
        (cols.getD c #[]).getD j 0 = (cols.getD qkeccak #[]).getD (s * 2 ^ ks.getD c 0 + j) 0) :
    (stackArray L cols).size = 2 ^ L.stackLog ∧
    (∀ c pl, L.placements.getD c none = some pl → ∀ j < 2 ^ pl.variableCount,
      pl.index + j < placedTotal ks ∧
        (stackArray L cols).getD (pl.index + j) 0 = (cols.getD c #[]).getD j 0) ∧
    (∀ p, placedTotal ks ≤ p → (stackArray L cols).getD p 0 = 0) := by
  have htile := blocks_tile ks
  have hN := placedTotal_le ks L hlog
  -- a placed column's words lie below the total and are `blockValue`'s
  have hplaced : ∀ c pl, L.placements.getD c none = some pl → c < ks.length ∧
      pl.variableCount = ks.getD c 0 ∧ ∀ j < 2 ^ pl.variableCount, pl.index + j < placedTotal ks ∧
        blockValue ks cols (pl.index + j) = (cols.getD c #[]).getD j 0 := by
    intro c pl h
    rw [hpl, placementsOf_getD] at h
    split_ifs at h with hc
    refine ⟨hc, ?_⟩
    unfold placementOf at h
    rcases hs : keccakSlot c with _ | s <;> rw [hs] at h <;> simp only at h
    · split_ifs at h with hv
      cases h
      have hb : c ∈ blockColsOf ks := (mem_blockColsOf ks).mpr ⟨hc, hs, hv⟩
      refine ⟨rfl, fun j hj ↦ ?_⟩
      dsimp only at hj ⊢
      exact ⟨by have := htile.1 c hb; omega, blockValue_of_mem ks cols hb hj⟩
    · cases h
      obtain ⟨hfit, hval⟩ := hslot c s hc hs
      refine ⟨rfl, fun j hj ↦ ?_⟩
      dsimp only at hj ⊢
      have hj' : s * 2 ^ ks.getD c 0 + j < 2 ^ ks.getD qkeccak 0 := by
        rw [Nat.add_one_mul] at hfit; omega
      refine ⟨by have := htile.1 qkeccak h5; omega, ?_⟩
      rw [Nat.add_assoc, blockValue_of_mem ks cols h5 hj', hval j hj]
  -- the entries of the fold are the placed columns
  have hentry : ∀ e ∈ L.placements.zip cols.toList, ∀ pl, e.1 = some pl →
      ∃ c, L.placements.getD c none = some pl ∧ e.2 = cols.getD c #[] := by
    intro e he pl hpl'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    simp only [List.length_zip, Array.length_toList] at hi
    refine ⟨i, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      simpa [List.getElem_zip] using hpl'
    · simp [List.getElem_zip, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : i < cols.size)]
  have hfold := foldl_stackStep (blockValue ks cols) (2 ^ L.stackLog) (L.placements.zip cols.toList)
    (fun e he pl hpl' j hj ↦ by
      obtain ⟨c, hc, he2⟩ := hentry e he pl hpl'
      obtain ⟨hcl, hv, hw⟩ := hplaced c pl hc
      rw [he2, hcol c (by omega), ← hv] at hj
      obtain ⟨h1, h2⟩ := hw j hj
      exact ⟨by omega, by rw [he2, h2]⟩)
    (Array.replicate (2 ^ L.stackLog) 0) (fun _ ↦ False) (by simp) (fun p hp ↦ by simp [hp])
  rw [← stackArray_eq_foldl] at hfold
  have hcov : ∀ p < placedTotal ks, Covered (L.placements.zip cols.toList) p := by
    intro p hp
    obtain ⟨c, hc, hin⟩ := htile.2.2 p hp
    obtain ⟨hcl, hs, hv⟩ := (mem_blockColsOf ks).mp hc
    have hcs : c < cols.size := by omega
    refine ⟨(L.placements[c]'(by rw [hpl, placementsOf_length]; exact hcl), cols[c]),
      List.mem_iff_getElem.mpr ⟨c, by simp [hpl, placementsOf_length, hsize]; omega, by simp⟩,
      ⟨ks.getD c 0, offOf ks c⟩, ?_, ?_⟩
    · have h2 : L.placements.getD c none = some ⟨ks.getD c 0, offOf ks c⟩ := by
        rw [hpl, placementsOf_getD]; simp [hcl, placementOf, hs, hv]
      have hl : c < L.placements.length := by rw [hpl, placementsOf_length]; exact hcl
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] using h2
    · have := hcol c hcs
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hcs, Option.getD_some] at this
      simp only [this]; exact hin
  refine ⟨by rw [stackArray_eq_foldl, size_foldl_stackStep]; simp, fun c pl h j hj ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨-, -, hw⟩ := hplaced c pl h
    obtain ⟨h1, h2⟩ := hw j hj
    exact ⟨h1, by rw [(hfold _ (by omega)).1 (Or.inr (hcov _ h1)), h2]⟩
  · by_cases hp' : p < 2 ^ L.stackLog
    · refine (hfold p hp').2 ?_
      rintro (h | ⟨e, he, pl, hpl', h1, h2⟩)
      · exact h
      · obtain ⟨c, hc, he2⟩ := hentry e he pl hpl'
        obtain ⟨-, hv, hw⟩ := hplaced c pl hc
        have hcs : c < cols.size := by
          rcases Nat.lt_or_ge c cols.size with h | h
          · exact h
          · rw [hpl, placementsOf_getD] at hc
            simp only [hsize] at h
            simp [show ¬ c < ks.length by omega] at hc
        rw [he2, hcol c hcs, ← hv] at h2
        have := (hw (p - pl.index) (by omega)).1
        omega
    · have hsz : (stackArray L cols).size = 2 ^ L.stackLog := by
        rw [stackArray_eq_foldl, size_foldl_stackStep]; simp
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show (stackArray L cols).size ≤ p by omega)]

end ProverAsm.Model.Witness.Columns

end
