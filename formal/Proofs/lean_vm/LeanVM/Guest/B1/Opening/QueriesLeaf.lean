/-
  LeanVM.Guest.B1.Opening.QueriesLeaf

  One query's leaf hash: `keccak_cells` of the packed row is the Keccak-256 of the row's words.
-/

module

public import LeanVM.Facts.MerkleLeaf
public import LeanVM.Guest.B1.Opening.QueriesT
public import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Core.Value.Tower
import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Value.KeccakChain
import VCVio.EvalDist.ProbabilityNotation
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# A query's leaf hash (`opening_query`)

`keccak_cells(packed_row[0:leaf_cells], leaf_hash_state)` over the `n = R / 2` packed cells is
`B = 16n/136 + 1` chained `KECCAK`s (`oqLeafT`): block `k` reads the previous output plus its words of the padded
cells, the cells from `17k / 2` but the halves of those two blocks share (`halfWord`), the padding `0x01` at cell
`n` (the zero/padding run's first cell) and `0x80` at cell `n + 1`. Such a chain is the Keccak-256 of the cells'
bytes (`chain_digest`, on `chain_writes`), so `oqLeaf_sound`: its digest cells are
`digestHalves (merkleLeafDigest row)`, the packed cells' bytes being the row's words' bytes.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## The padded cells -/

theorem getD_xorByte_cell (cs : List E) (pos v m : ℕ) (hm : m < cs.length) :
    (xorByte cs pos v).getD m 0 = cs.getD m 0 + (if m = pos / 16 then byteCell pos v else 0) := by
  simp only [xorByte, List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_eq_getElem hm]
  by_cases h : pos / 16 = m
  · simp [h]
  · simp [h, Ne.symm h]

/-- The last cell the last block reads: `17(B-1)/2 + 8`. -/
def Oq.lc (s : Oq) : ℕ := 17 * (s.B - 1) / 2 + 8

/-- The deployed row shapes: level 0 (`base = 1`, `folds = 6`) and deeper (`base = 0`,
`folds = 4`). -/
def Oq.RowShape (s : Oq) : Prop := (s.base = 1 ∧ s.folds = 6) ∨ (s.base = 0 ∧ s.folds = 4)

instance (s : Oq) : Decidable s.RowShape := by unfold Oq.RowShape; infer_instance

/-- The leaf shapes: `n` cells hashed in `B` blocks, the last reading cells `17(B-1)/2 .. lc`,
`lc` the cell after the row (its `0x01` and `0x80` share it) or the one after that, the middle
blocks row cells only. -/
structure LeafShape (s : Oq) : Prop where
  B2 : 2 ≤ s.B
  last : s.lc = s.ncells + 1 ∨ s.lc = s.ncells
  mid : ∀ k, k + 1 < s.B → 17 * k / 2 + 8 < s.ncells
  read : padRead (16 * s.ncells) = s.lc + 1
  w80 : (rate * (16 * s.ncells / rate + 1) - 1) / 16 = s.lc
  w80c : byteCell (rate * (16 * s.ncells / rate + 1) - 1) 0x80 = oqW80 s
  pad1 : byteCell (16 * s.ncells) 1 = word 1 0
  w81 : oqW81 s = word 1 0 + oqW80 s

theorem leafShape_of (s : Oq) (hs : s.RowShape) : LeafShape s := by
  have key : (s.ncells = 32 ∧ s.B = 4) ∨ (s.ncells = 24 ∧ s.B = 3) := by
    rcases hs with ⟨hb, hI⟩ | ⟨hb, hI⟩
    · left; simp [Oq.B, Oq.ncells, Oq.I, hb, hI, rate]
    · right; simp [Oq.B, Oq.ncells, Oq.I, hb, hI, rate]
  have hB : s.B = 16 * s.ncells / rate + 1 := rfl
  rcases key with ⟨hn, hB'⟩ | ⟨hn, hB'⟩
  all_goals
    refine ⟨by omega, by simp [Oq.lc, hB', hn], fun k hk => by
      have hk' : k < 4 := by omega
      interval_cases k <;> omega, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [hn, rate, oqW80, oqW81, padRead, byteCell, hB', Oq.lc]
    all_goals norm_num
  all_goals (rw [word, word, word, add_limbs]; congr 1)

/-- The padded cells of the leaf: the row's cells, then the padding `0x01` and `0x80`, in one cell
or two. -/
theorem getD_padCells_leaf {s : Oq} (hL : LeafShape s) (cells : List E)
    (hc : cells.length = s.ncells) (m : ℕ) (hm : m ≤ s.lc) :
    (padCells cells (16 * s.ncells)).getD m 0 =
      if m < s.ncells then cells.getD m 0
      else if m = s.ncells then (if m = s.lc then oqW81 s else word 1 0) else oqW80 s := by
  have hl : (cells ++ List.replicate (padRead (16 * s.ncells) - cells.length) 0).length =
      s.lc + 1 := by have := hL.last; simp [hL.read, hc]; omega
  have h16 : 16 * s.ncells / 16 = s.ncells := by omega
  unfold padCells padCellsWith
  rw [getD_xorByte_cell _ _ _ _ (by rw [length_xorByte, hl]; omega),
    getD_xorByte_cell _ _ _ _ (by rw [hl]; omega), hL.w80, h16]
  have hz : m ≥ cells.length → (List.replicate (padRead (16 * s.ncells) - cells.length) (0 : E)).getD
      (m - cells.length) 0 = 0 := fun _ ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  by_cases h1 : m < s.ncells
  · rw [List.getD_append _ _ _ _ (by omega)]
    have := hL.last
    simp [h1, show m ≠ s.ncells by omega, show m ≠ s.lc by omega]
  · rw [List.getD_append_right _ _ _ _ (by omega), hz (by omega)]
    by_cases h2 : m = s.ncells
    · by_cases h3 : m = s.lc
      · simp [h2, ← h3, hL.pad1, hL.w81, hL.w80c]
      · simp [h2, hL.pad1, show s.ncells ≠ s.lc by omega]
    · have h3 : m = s.lc := by have := hL.last; omega
      simp [h3, hL.w80c, show s.lc ≠ s.ncells by omega, show ¬ s.lc < s.ncells by omega]

/-! ## The chain -/

/-- **A chain of `KECCAK`s over padded cells is Keccak-256**: when block `k`, in its layout, reads the words the block
before it wrote (zero at first) plus its words of the padded cells (`chainWord`), the halves of each cell two blocks
share summing to it or being its own, the last block's two words are the digest of the message's `len` bytes. -/
theorem chain_digest {cs : List E} {len B : ℕ} {L H : ℕ → E} {fl : ℕ → KeccakFlags} {is os : ℕ → List E}
    (hB : len / rate + 1 = B) (hlen : len ≤ 16 * cs.length) (hz : ∀ j, len ≤ j → (cellsBytes cs).getD j 0 = 0)
    (hr : ∀ k < B, (fl k).read = cellLayout (Keccak.inLayout k))
    (hw : ∀ k < B, (fl k).write = if k + 1 = B then .two else .state (cellOutLayout (Keccak.inLayout (k + 1))))
    (hK : ∀ k < B, KeccakHolds (fl k) (is k) (os k))
    (hs : ∀ j, 2 * j + 1 < B → L j + y * H j = (padCells cs len).getD (17 * j + 8) 0 ∨
      L j = lowHalf ((padCells cs len).getD (17 * j + 8) 0) ∧ H j = highHalf ((padCells cs len).getD (17 * j + 8) 0))
    (hi : ∀ k < B, ∀ c : Fin 13, cellsOf (is k) c =
      (if k = 0 then 0 else (os (k - 1)).getD c 0) + if c.val < 9 then chainWord (padCells cs len) L H B k c else 0) :
    ((os (B - 1)).getD 0 0, (os (B - 1)).getD 1 0) = digestHalves (keccak256 ((cellsBytes cs).take len)) := by
  have hB0 : 0 < B := hB ▸ Nat.succ_pos _
  have hW := chain_writes (P := padCells cs len) (S0 := zeroState) hr
    (fun k hk ↦ by rw [hw k (by omega), ite_eq_right (by omega)]) hK hs
    (fun k hk c ↦ by rw [hi k hk c, Value.Keccak.cellsOfState_zero]) (B - 1) (by omega)
  have hwr : (fl (B - 1)).write = .two := by rw [hw _ (by omega), ite_eq_left (by omega)]
  have hdig : digestOf (absorbChunks (B - 1 + 1) zeroState (cellsBytes (padCells cs len))) =
      keccak256 ((cellsBytes cs).take len) := by
    rw [← absorbChunks_take, show B - 1 + 1 = len / rate + 1 by rw [hB]; omega, padCells_bytes cs len hlen hz,
      keccak256_eq_absorbChunks, List.length_take, length_cellsBytes, Nat.min_eq_left hlen]
  rw [hW.first (.inl hwr), hW.second (.inl hwr), hdig]

/-- **A chain's message cells have zero top limbs**: each block's `KECCAK` asks a zero top limb of the words it reads,
the state's plus the message's, and a shared cell is the sum of two halves, each a word of eight bytes. -/
theorem chain_tops {P : List E} {B : ℕ} {L H : ℕ → E} {fl : ℕ → KeccakFlags} {is os : ℕ → List E}
    (hr : ∀ k < B, (fl k).read = cellLayout (Keccak.inLayout k))
    (hw : ∀ k, k + 1 < B → (fl k).write = .state (cellOutLayout (Keccak.inLayout (k + 1))))
    (hK : ∀ k < B, KeccakHolds (fl k) (is k) (os k))
    (hs : ∀ j, 2 * j + 1 < B → L j + y * H j = P.getD (17 * j + 8) 0)
    (hi : ∀ k < B, ∀ c : Fin 13, cellsOf (is k) c =
      (if k = 0 then 0 else (os (k - 1)).getD c 0) + if c.val < 9 then chainWord P L H B k c else 0)
    {i : ℕ} (hiB : 2 * i < 17 * B) : (P.getD i 0).limb 2 = 0 := by
  -- The state's word before a block has zero limbs where the block's word must.
  have hprev : ∀ k < B, ∀ c : Fin 13, ∃ S : KeccakState,
      (if k = 0 then 0 else (os (k - 1)).getD c 0) = cellsOfState S (Keccak.inLayout k) c := by
    intro k hk c
    split
    · subst_vars
      exact ⟨zeroState, (Value.Keccak.cellsOfState_zero _ c).symm⟩
    · refine ⟨_, ((hK (k - 1) (by omega)).out_plain (hr _ (by omega))).cell_all ?_ c⟩
      rw [hw _ (by omega), show k - 1 + 1 = k by omega]
  have hread : ∀ k < B, (∀ c < 9, (chainWord P L H B k c).limb 2 = 0) ∧
      (k % 2 = 1 → (chainWord P L H B k 0).limb 1 = 0) := by
    intro k hk
    obtain ⟨ht, hl⟩ := ((keccakHolds_cells (hr k hk)).mp (hK k hk)).1
    refine ⟨fun c hc ↦ ?_, fun ho ↦ ?_⟩
    · have := ht ⟨c, by omega⟩
      obtain ⟨S, hS⟩ := hprev k hk ⟨c, by omega⟩
      rw [hi k hk, hS, ite_eq_left hc, limb_add] at this
      rwa [show (cellsOfState S (Keccak.inLayout k) ⟨c, by omega⟩).limb 2 = 0 from rfl, zero_add] at this
    · have hin : Keccak.inLayout k = true := by simp [Keccak.inLayout, ho]
      obtain ⟨S, hS⟩ := hprev k hk 0
      rw [hin] at hl hS
      rw [show Value.Keccak.halfCell true = 0 from rfl, hi k hk, hS, ite_eq_left (by decide), limb_add] at hl
      rwa [show (cellsOfState S true 0).limb 1 = 0 from rfl, zero_add] at hl
  obtain ⟨j, r, hr17, rfl⟩ : ∃ j r, r < 17 ∧ i = 17 * j + r := ⟨i / 17, i % 17, by omega, by omega⟩
  rcases (by omega : r < 8 ∨ r = 8 ∨ 8 < r) with h8 | rfl | h8
  · have := (hread (2 * j) (by omega)).1 r (by omega)
    rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega), show 17 * (2 * j) / 2 = 17 * j by omega] at this
  · by_cases hB : 2 * j + 1 < B
    · have hLo := (hread (2 * j) (by omega)).1 8 (by omega)
      have hHi := (hread (2 * j + 1) hB).2 (by omega)
      rw [chainWord, ite_eq_right (by omega), ite_eq_left (by omega), show 2 * j / 2 = j by omega] at hLo
      rw [chainWord, ite_eq_left (by omega), show (2 * j + 1) / 2 = j by omega] at hHi
      rw [← hs j hB, limb_add, hLo, zero_add, mul_comm, eq_ofLimbs (H j), ofLimbs_mul_y, ofLimbs_limb2, hHi]
    · have := (hread (2 * j) (by omega)).1 8 (by omega)
      rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega), show 17 * (2 * j) / 2 = 17 * j by omega] at this
  · have := (hread (2 * j + 1) (by omega)).1 (r - 8) (by omega)
    rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega),
      show 17 * (2 * j + 1) / 2 + (r - 8) = 17 * j + r by omega] at this

theorem cellsOf_block (f g : ℕ → V) (c : Fin 13) :
    cellsOf ((((List.range 9).map f) ++ ((List.range 4).map g)).map σ) c =
      if c.val < 9 then σ (f c.val) else σ (g (c.val - 9)) := by
  fin_cases c <;> simp [cellsOf, List.range_succ]

/-- The zero/padding run's cells `1` to `4`, the zero capacity. -/
theorem capacity_range (pr : ℕ) : ([.n (pr + 1), .n (pr + 2), .n (pr + 3), .n (pr + 4)] : List V) =
    (List.range 4).map fun c ↦ V.n (pr + 1 + c) := by simp [List.range_succ, Nat.add_assoc]

theorem getD_map_range {f : ℕ → V} {N c : ℕ} (h : c < N) :
    (((List.range N).map f).map σ).getD c 0 = σ (f c) := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **The halves of a shared cell sum to it.** -/
theorem halves_sum {n : ℕ} {pk : ℕ → ℕ} {h : ℕ} (hA : ∀ a, Stmt.atom a ∈ halvesT n pk h → a.Holds rd σ)
    {j : ℕ} (hj : j < n) : σ (.n (h + 4 * j)) + y * σ (.n (h + 4 * j + 1)) = σ (.n (pk (17 * j + 8))) := by
  have hm : ∀ {a}, Stmt.atom a ∈ halfT (pk (17 * j + 8)) (h + 4 * j) → a.Holds rd σ := fun ha ↦
    hA _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ha⟩)
  have e1 := hm (a := .const (.n (h + 4 * j + 2)) (word 0 1)) (by simp [halfT])
  have e2 := hm (a := .mul (.n (h + 4 * j + 3)) (.n (h + 4 * j + 2)) (.n (h + 4 * j + 1))) (by simp [halfT])
  have e3 := hm (a := .add (.n (pk (17 * j + 8))) (.n (h + 4 * j)) (.n (h + 4 * j + 3))) (by simp [halfT])
  simp only [Atom.Holds] at e1 e2 e3
  rw [e3, e2, e1, word_y]

theorem mem_oqLeafT {s : Oq} {pk : ℕ → ℕ} {h pr kL k : ℕ} (hk : k < s.B) {a : Atom}
    (ha : Stmt.atom a ∈ oqBlockT s pk h pr kL k) : Stmt.atom a ∈ oqLeafT s pk h pr kL :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ha⟩

theorem keccakOutCount_oqBlockFlags (s : Oq) (k : ℕ) :
    keccakOutCount (oqBlockFlags s k) = oqOutN s k := by
  unfold oqBlockFlags oqOutN keccakOutCount; split <;> simp

/-- The words block `k` of the leaf hash reads. -/
def oqIns (s : Oq) (pk : ℕ → ℕ) (h pr kL k : ℕ) : List V :=
  if k = 0 then ((List.range 9).map fun c ↦ V.n (halfWord s.B pk h 0 c)) ++ (List.range 4).map fun c ↦ V.n (pr + 1 + c)
  else ((List.range 9).map fun c ↦ V.n (oqIn s kL k c)) ++ (List.range 4).map fun c ↦ V.n (oqOut s kL (k - 1) (9 + c))

/-- The words block `k` of the leaf hash writes. -/
def oqOuts (s : Oq) (kL k : ℕ) : List V := (List.range (oqOutN s k)).map fun c ↦ .n (oqOut s kL k c)

/-- Block `k` of the leaf hash ends in its `KECCAK`. -/
theorem mem_oqBlockT_keccak (s : Oq) (pk : ℕ → ℕ) (h pr kL k : ℕ) :
    Stmt.atom (.keccak (oqIns s pk h pr kL k) (oqOuts s kL k) (oqBlockFlags s k)) ∈ oqBlockT s pk h pr kL k := by
  unfold oqBlockT oqIns oqOuts
  split
  · subst_vars
    rw [capacity_range]
    exact List.mem_singleton_self _
  · exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Block `k ≥ 1`'s sum for its word `c < 9`. -/
theorem mem_oqBlockT_xor {s : Oq} {pk : ℕ → ℕ} {h pr kL k c : ℕ} (hk : k ≠ 0) (hc : c < 9) {a : Atom}
    (ha : Stmt.atom a ∈ oqXorT s pk h pr kL k c) : Stmt.atom a ∈ oqBlockT s pk h pr kL k := by
  rw [oqBlockT, ite_eq_right hk]
  exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩, ha⟩)

/-- The row shapes' cells and blocks. -/
theorem Oq.RowShape.nums {s : Oq} (hs : s.RowShape) :
    (s.ncells = 32 ∧ s.B = 4 ∧ s.lc = 33) ∨ (s.ncells = 24 ∧ s.B = 3 ∧ s.lc = 25) := by
  rcases hs with ⟨hb, hI⟩ | ⟨hb, hI⟩
  · left; simp [Oq.lc, Oq.B, Oq.ncells, Oq.I, hb, hI, rate]
  · right; simp [Oq.lc, Oq.B, Oq.ncells, Oq.I, hb, hI, rate]

/-- **The words a block reads** are those the block before it wrote plus its words of the padded cells `P`: for a cell
`m < n`, `P`'s is `pk m`'s, or the half of it at `halfWord`. -/
theorem oqIns_eq {s : Oq} (hs : s.RowShape) {pk : ℕ → ℕ} {h pr kL : ℕ} {cs : List E}
    (hA : ∀ a, Stmt.atom a ∈ oqLeafT s pk h pr kL → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hcl : cs.length = s.ncells) (hpk : ∀ j < s.ncells, σ (.n (pk j)) = cs.getD j 0) {k : ℕ} (hk : k < s.B)
    (c : Fin 13) :
    cellsOf ((oqIns s pk h pr kL k).map σ) c =
      (if k = 0 then 0 else ((oqOuts s kL (k - 1)).map σ).getD c 0) + if c.val < 9 then
        chainWord (padCells cs (16 * s.ncells)) (fun j ↦ σ (.n (h + 4 * j))) (fun j ↦ σ (.n (h + 4 * j + 1))) s.B k c
      else 0 := by
  have hL := leafShape_of s hs
  have hn := hs.nums
  -- The word of a hinted cell, or its half.
  have hword : ∀ c < 9, 17 * k / 2 + c < s.ncells → σ (.n (halfWord s.B pk h k c)) =
      chainWord (padCells cs (16 * s.ncells)) (fun j ↦ σ (.n (h + 4 * j))) (fun j ↦ σ (.n (h + 4 * j + 1)))
        s.B k c := by
    intro c hc hm
    unfold halfWord chainWord
    split_ifs
    · rfl
    · rfl
    · rw [getD_padCells_leaf hL cs hcl _ (by have := hL.last; omega), ite_eq_left hm, hpk _ hm]
  -- A later word is the padding.
  have htail : ∀ c < 9, k ≠ 0 → s.ncells ≤ 17 * k / 2 + c →
      k + 1 = s.B ∧ 17 * k / 2 + c ≤ s.lc ∧ c ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [oqIns, ite_eq_left rfl, cellsOf_block, ite_eq_left rfl, zero_add]
    split
    · rename_i hc
      exact hword _ hc (by omega)
    · exact hz _ (by omega)
  · have hk0 : k ≠ 0 := by omega
    have hN : oqOutN s (k - 1) = 13 := by rw [oqOutN, ite_eq_right (by omega)]
    have hout : ((oqOuts s kL (k - 1)).map σ).getD c 0 = σ (.n (oqOut s kL (k - 1) c)) := by
      rw [oqOuts, hN]; exact getD_map_range c.isLt
    rw [oqIns, ite_eq_right hk0, cellsOf_block, ite_eq_right hk0, hout]
    split
    · rename_i hc
      have hx : ∀ {a}, Stmt.atom a ∈ oqXorT s pk h pr kL k c → a.Holds rd σ := fun ha ↦
        hA _ (mem_oqLeafT hk (mem_oqBlockT_xor hk0 hc ha))
      unfold oqXorT at hx
      dsimp only at hx
      by_cases hm : 17 * k / 2 + c < s.ncells
      · have h3 : oqTwo s k c = false := by simp [oqTwo]; omega
        rw [ite_eq_left hm] at hx
        rw [oqIn, h3, ← hword _ hc hm]
        exact hx (List.mem_singleton_self _)
      · obtain ⟨hB, hlc, hc0⟩ := htail _ hc hk0 (by omega)
        rw [ite_eq_right hm] at hx
        have hP : chainWord (padCells cs (16 * s.ncells)) (fun j ↦ σ (.n (h + 4 * j)))
            (fun j ↦ σ (.n (h + 4 * j + 1))) s.B k c =
              if 17 * k / 2 + c = s.ncells then (if 17 * k / 2 + c = s.lc then oqW81 s else word 1 0) else oqW80 s := by
          rw [chainWord, ite_eq_right (by omega), ite_eq_right (by omega),
            getD_padCells_leaf hL cs hcl _ hlc, ite_eq_right hm]
        rw [hP, oqIn]
        cases h3 : oqTwo s k c
        · rw [h3] at hx
          have hmn : 17 * k / 2 + c = s.ncells ∧ 17 * k / 2 + c ≠ s.lc := by
            simp only [oqTwo, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff] at h3
            omega
          rw [ite_eq_left hmn.1, ite_eq_right hmn.2, ← hpad]
          exact hx (List.mem_singleton_self _)
        · rw [h3] at hx
          have hlc' : 17 * k / 2 + c = s.lc := by
            simp only [oqTwo, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h3
            omega
          have e1 := hx (List.mem_cons_self ..)
          have e2 := hx (List.mem_cons_of_mem _ (List.mem_singleton_self _))
          simp only [Atom.Holds] at e1 e2
          simp only [↓reduceIte]
          rw [e2, e1, ite_eq_left hlc']
    · rename_i hc
      rw [show 9 + (c.val - 9) = c.val by omega, add_zero]

/-- The leaf hash's blocks hold. -/
theorem oqLeaf_keccak {s : Oq} {pk : ℕ → ℕ} {h pr kL k : ℕ} (hk : k < s.B)
    (hA : ∀ a, Stmt.atom a ∈ oqLeafT s pk h pr kL → a.Holds rd σ) :
    KeccakHolds (oqBlockFlags s k) ((oqIns s pk h pr kL k).map σ) ((oqOuts s kL k).map σ) :=
  (hA _ (mem_oqLeafT hk (mem_oqBlockT_keccak ..))).2.2

/-- The packed cells' bytes are the row's words' bytes. -/
theorem cellsBytes_packed (row : List K) (n : ℕ) (hn : row.length = 2 * n) :
    cellsBytes ((List.range n).map fun j ↦ E.ofLimbs (row.getD (2 * j) 0) (row.getD (2 * j + 1) 0) 0) =
      row.flatMap K.toBytes := by
  induction n generalizing row with
  | zero => simp_all
  | succ n ih =>
    obtain ⟨front, x, y, rfl⟩ : ∃ front x y, row = front ++ [x, y] := by
      refine ⟨row.take (2 * n), row.getD (2 * n) 0, row.getD (2 * n + 1) 0, ?_⟩
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.getElem_append, List.length_take, List.getD_eq_getElem?_getD]
        split
        · simp
        · rename_i h
          have : i = 2 * n ∨ i = 2 * n + 1 := by simp at h1 h; omega
          rcases this with rfl | rfl <;> simp [List.getElem?_eq_getElem h1, hn]
    have hf : front.length = 2 * n := by simp at hn; omega
    have e : ∀ j, j < n → (front ++ [x, y]).getD (2 * j) 0 = front.getD (2 * j) 0 ∧
        (front ++ [x, y]).getD (2 * j + 1) 0 = front.getD (2 * j + 1) 0 := fun j hj => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show 2 * j < front.length by omega),
        List.getElem?_append_left (show 2 * j + 1 < front.length by omega)]
    have hmap : (List.range n).map (fun j ↦ E.ofLimbs ((front ++ [x, y]).getD (2 * j) 0)
        ((front ++ [x, y]).getD (2 * j + 1) 0) 0) =
        (List.range n).map (fun j ↦ E.ofLimbs (front.getD (2 * j) 0) (front.getD (2 * j + 1) 0) 0) :=
      List.map_congr_left (fun j hj => by
        rw [(e j (List.mem_range.mp hj)).1, (e j (List.mem_range.mp hj)).2])
    have h1 : (front ++ [x, y]).getD (2 * n) 0 = x := by
      simp [List.getD_eq_getElem?_getD, hf]
    have h2 : (front ++ [x, y]).getD (2 * n + 1) 0 = y := by
      simp [List.getD_eq_getElem?_getD, hf]
    rw [List.range_succ, List.map_append, cellsBytes_append, hmap, ih front hf, List.flatMap_append]
    simp only [List.map_cons, List.map_nil]
    rw [h1, h2]
    simp [cellsBytes, cellBytes]

/-- A deeper row's cells' bytes are its `K` words' bytes, both limbs of each cell. -/
theorem cellsBytes_limbs (cs : List E) :
    cellsBytes cs = (cs.flatMap fun c ↦ [c.limb 0, c.limb 1]).flatMap K.toBytes := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [cellsBytes_cons, ih, List.flatMap_cons, List.flatMap_append]
    simp [cellBytes]

/-- **The leaf hash** (`keccak_cells` of the leaf's cells): with the padding run `1, 0, 0, 0, 0` at
`pr`, the shared cells' halves from `h` and the leaf's cells `cs` whose bytes are the row's words' bytes, the last
block's two cells are the digest of the row, `digestHalves (merkleLeafDigest row)` (the leaf of
`openOneWithHash`). -/
theorem oqLeaf_sound {s : Oq} (hs : s.RowShape) {pk : ℕ → ℕ} {h pr kL : ℕ} {row : List K} {cs : List E}
    (hH : ∀ a, Stmt.atom a ∈ halvesT (s.B / 2) pk h → a.Holds rd σ)
    (hA : ∀ a, Stmt.atom a ∈ oqLeafT s pk h pr kL → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hcl : cs.length = s.ncells) (hpk : ∀ j < s.ncells, σ (.n (pk j)) = cs.getD j 0)
    (hbytes : cellsBytes cs = row.flatMap K.toBytes) :
    (σ (.n (oqOut s kL (s.B - 1) 0)), σ (.n (oqOut s kL (s.B - 1) 1))) =
      digestHalves (merkleLeafDigest row) := by
  have hL := leafShape_of s hs
  have hn := hs.nums
  have key := chain_digest (cs := cs) (len := 16 * s.ncells) (B := s.B) (L := fun j ↦ σ (.n (h + 4 * j)))
    (H := fun j ↦ σ (.n (h + 4 * j + 1))) (fl := oqBlockFlags s) (is := fun k ↦ (oqIns s pk h pr kL k).map σ)
    (os := fun k ↦ (oqOuts s kL k).map σ) rfl (by rw [hcl]) (getD_cellsBytes_of_le (by rw [hcl]))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun k hk ↦ oqLeaf_keccak hk hA)
    (fun j hj ↦ .inl (by
      rw [halves_sum hH (by omega), getD_padCells_leaf hL cs hcl _ (by omega), ite_eq_left (by omega),
        hpk _ (by omega)]))
    (fun k hk c ↦ oqIns_eq hs hA hpad hz hcl hpk hk c)
  have hN : oqOutN s (s.B - 1) = 2 := by rw [oqOutN, ite_eq_left (by omega)]
  simp only [oqOuts, hN] at key
  rw [getD_map_range (by omega), getD_map_range (by omega), List.take_of_length_le (by simp [hcl]), hbytes] at key
  exact key

/-- **The leaf's cells' top limbs are zero**: each is a word a block's `KECCAK` reads, or one added to a block's output
to form one, or the sum of two halves, each a word of eight bytes. -/
theorem oqLeaf_tops {s : Oq} (hs : s.RowShape) {pk : ℕ → ℕ} {h pr kL : ℕ}
    (hH : ∀ a, Stmt.atom a ∈ halvesT (s.B / 2) pk h → a.Holds rd σ)
    (hA : ∀ a, Stmt.atom a ∈ oqLeafT s pk h pr kL → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0) :
    ∀ m < s.ncells, (σ (.n (pk m))).limb 2 = 0 := by
  intro m hm
  have hn := hs.nums
  have hL := leafShape_of s hs
  set cs := (List.range s.ncells).map fun j ↦ σ (.n (pk j)) with hcs
  have hcl : cs.length = s.ncells := by simp [hcs]
  have hpk : ∀ j < s.ncells, σ (.n (pk j)) = cs.getD j 0 := fun j hj ↦ by simp [hcs, List.getD_eq_getElem?_getD, hj]
  have key := chain_tops (P := padCells cs (16 * s.ncells)) (B := s.B) (L := fun j ↦ σ (.n (h + 4 * j)))
    (H := fun j ↦ σ (.n (h + 4 * j + 1))) (fl := oqBlockFlags s) (is := fun k ↦ (oqIns s pk h pr kL k).map σ)
    (os := fun k ↦ (oqOuts s kL k).map σ) (fun _ _ ↦ rfl) (fun _ hk ↦ ite_eq_right (by omega))
    (fun k hk ↦ oqLeaf_keccak hk hA)
    (fun j hj ↦ by
      rw [halves_sum hH (by omega), getD_padCells_leaf hL cs hcl _ (by omega), ite_eq_left (by omega),
        hpk _ (by omega)])
    (fun k hk c ↦ oqIns_eq hs hA hpad hz hcl hpk hk c) (i := m) (by omega)
  rwa [getD_padCells_leaf hL cs hcl _ (by omega), ite_eq_left hm, ← hpk m hm] at key

/-! ## Atoms and the padding run -/

/-- A list literal of atoms. -/
theorem allAtoms_of_forall {ss : List Stmt} (h : ∀ s ∈ ss, ∃ a, s = .atom a) : AllAtoms ss := h

theorem oqPadT_atoms (pr : ℕ) : AllAtoms (oqPadT pr) :=
  allAtoms_of_forall fun x hx => by simp [oqPadT] at hx; rcases hx with h | h | h | h | h <;> exact ⟨_, h⟩

theorem halvesT_atoms (n : ℕ) (pk : ℕ → ℕ) (h : ℕ) : AllAtoms (halvesT n pk h) :=
  allAtoms_map_flatten fun _ _ ↦ allAtoms_cons (allAtoms_cons (allAtoms_cons (allAtoms_cons allAtoms_nil)))

theorem oqXorT_atoms (s : Oq) (pk : ℕ → ℕ) (h pr kL k c : ℕ) :
    AllAtoms (oqXorT s pk h pr kL k c) := by
  unfold oqXorT
  dsimp only
  split
  · exact allAtoms_cons allAtoms_nil
  · split
    · exact allAtoms_cons (allAtoms_cons allAtoms_nil)
    · exact allAtoms_cons allAtoms_nil

theorem oqBlockT_atoms (s : Oq) (pk : ℕ → ℕ) (h pr kL k : ℕ) :
    AllAtoms (oqBlockT s pk h pr kL k) := by
  unfold oqBlockT
  split
  · exact allAtoms_cons allAtoms_nil
  · exact allAtoms_append (allAtoms_map_flatten fun _ _ => oqXorT_atoms _ _ _ _ _ _ _)
      (allAtoms_cons allAtoms_nil)

theorem oqLeafT_atoms (s : Oq) (pk : ℕ → ℕ) (h pr kL : ℕ) : AllAtoms (oqLeafT s pk h pr kL) :=
  allAtoms_map_flatten fun _ _ => oqBlockT_atoms _ _ _ _ _ _

/-- The padding run's values: `1, 0, 0, 0, 0`. -/
theorem oqPad_values {pr : ℕ} (hA : ∀ a, Stmt.atom a ∈ oqPadT pr → a.Holds rd σ) :
    σ (.n pr) = word 1 0 ∧ ∀ i < 4, σ (.n (pr + 1 + i)) = 0 := by
  refine ⟨hA _ (by simp [oqPadT] : Stmt.atom (.const (.n pr) (word 1 0)) ∈ _), fun i hi => ?_⟩
  interval_cases i
  · exact (hA _ (by simp [oqPadT] : Stmt.atom (.const (.n (pr + 1)) (word 0 0)) ∈ _)).trans word_zero
  · exact (hA _ (by simp [oqPadT] : Stmt.atom (.const (.n (pr + 2)) (word 0 0)) ∈ _)).trans word_zero
  · exact (hA _ (by simp [oqPadT] : Stmt.atom (.const (.n (pr + 3)) (word 0 0)) ∈ _)).trans word_zero
  · exact (hA _ (by simp [oqPadT] : Stmt.atom (.const (.n (pr + 4)) (word 0 0)) ∈ _)).trans word_zero

end
end LeanVM.Guest.B1
