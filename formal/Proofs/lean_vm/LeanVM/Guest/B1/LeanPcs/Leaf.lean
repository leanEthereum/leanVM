/-
  LeanVM.Guest.B1.LeanPcs.Leaf

  `lean_pcs_leaf0` and `lean_pcs_leaf1`: a row's leaf node and fold, from their templates.
-/

module

public import LeanVM.Guest.B1.LeanPcs.LeafBody
public import LeanVM.Guest.B1.LeanPcs.ShakeCells
public import LeanVM.Guest.B1.LeanPcs.Witness
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.B1.Opening.QueriesRow
public import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_leaf0»
import LeanVM.Guest.Data.ValNames.«lean_pcs_leaf1»
import LeanVM.Guest.B1.Opening.Level0
import LeanVM.Guest.B1.Opening.QueriesLeaf
import LeanVM.Core.Value.Tower
import LeanVM.ToMathlib.List
import LeanVM.Core.Lemmas

/-!
# A row's leaf node and fold (`lean_pcs_leaf0`, `lean_pcs_leaf1`)

`lean_pcs_leaf_call`: a call of level `i`'s leaf function returns a pointer to the leaf node of the
row in its frame (`leafRow i σ`), which is the row's digest, and writes the row's fold in the
query's fold cell.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest
open LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Core.Value.Keccak
open _root_.LeanPcs

/-- A list literal of atoms. -/
local macro "lf_atoms" : tactic => `(tactic| (repeat' apply allAtoms_cons) <;> exact allAtoms_nil)

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## A leaf's digest over cells -/

/-- **A leaf's digest is `absorbChunks` over cells `cs` that hold the row's bytes, then cells `pad`
that hold SHAKE256's padding.** -/
theorem leafDigest_cells {row : List K} {cs pad : List E} {z : ℕ}
    (hrow : cellsBytes cs = row.flatMap K.toBytes) (hlen : row.length % 17 ≠ 16)
    (hz : 15 - row.length % 17 = z)
    (hpad : cellsBytes pad =
      ((0x1F : UInt64) :: (List.replicate z 0 ++ [0x8000000000000000])).flatMap wordBytes) :
    leafDigest row =
      digest320Of (absorbChunks (row.length / 17 + 1) zeroState (cellsBytes (cs ++ pad))) := by
  have hb : row.flatMap K.toBytes = (row.map K.lane).flatMap wordBytes := by
    rw [List.flatMap_map]
    rfl
  have hn : ((row.map K.lane).flatMap wordBytes).length / rate + 1 = row.length / 17 + 1 := by
    rw [length_flatMap_wordBytes, List.length_map]
    simp only [rate]
    omega
  rw [leafDigest, shake256_320_eq_absorbChunks, hb, hn,
    shakePadBytes_flatMap_wordBytes _ (by rwa [List.length_map]), shakePadLanes, List.length_map,
    hz, List.flatMap_append, ← hb, ← hrow, ← hpad, ← cellsBytes_append]

/-- The padding of a two-lane tail, as bytes. -/
theorem pad2_bytes : cellsBytes [padLo, closeHi] =
    ((0x1F : UInt64) :: (List.replicate 2 0 ++ [0x8000000000000000])).flatMap wordBytes := by
  decide

/-- The padding of a three-cell tail, as bytes. -/
theorem pad3_bytes : cellsBytes [padLo, 0, closeHi] =
    ((0x1F : UInt64) :: (List.replicate 4 0 ++ [0x8000000000000000])).flatMap wordBytes := by
  decide

/-! ## The hash -/

/-- SHAKE256's padding cells: the first byte, `z` zero cells, the last byte. -/
def leafPad (z : ℕ) : List E := padLo :: (List.replicate z 0 ++ [closeHi])

/-- The padded message of a leaf's hash: the row's `m` cells from the value `2`, then the padding to the end of `B`
blocks. -/
def leafMsg (m B : ℕ) (σ : Val) : List E :=
  (List.range m).map (fun j ↦ σ (.n (2 + j))) ++ leafPad (17 * B / 2 - m - 2)

/-- A leaf's splits are atoms. -/
theorem halvesT_atoms (n : ℕ) (pk : ℕ → ℕ) (h : ℕ) : AllAtoms (halvesT n pk h) :=
  allAtoms_map_flatten fun _ _ ↦ by unfold halfT; lf_atoms

/-- A leaf's hash is atoms. -/
theorem leafHashT_atoms (m B pr kL : ℕ) : AllAtoms (leafHashT m B pr kL) := by
  unfold leafHashT
  refine allAtoms_append (allAtoms_append (allAtoms_append (by lf_atoms) (halvesT_atoms _ _ _)) (oqPadT_atoms _))
    (allAtoms_map_flatten fun k _ ↦ allAtoms_append ?_ (by lf_atoms))
  split
  · exact allAtoms_nil
  · refine allAtoms_map_flatten fun c _ ↦ ?_
    unfold lfSumT
    split_ifs <;> lf_atoms

section Hash

variable {m B pr kL : ℕ}

/-- Block `k`'s statements are in the hash. -/
theorem mem_leafHashT_block {k : ℕ} (hk : k < B) {s : Stmt} (hs : s ∈ lfBlockT m B (2 + m) pr kL k) :
    s ∈ leafHashT m B pr kL :=
  List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, hs⟩)

/-- The sum of word `c` of block `k ≥ 1` is in the hash. -/
theorem mem_leafHashT_sum {k c : ℕ} (hk : k < B) (hk0 : k ≠ 0) (hc : c < 9) {s : Stmt}
    (hs : s ∈ lfSumT m B (2 + m) kL k c) : s ∈ leafHashT m B pr kL := by
  refine mem_leafHashT_block hk ?_
  rw [lfBlockT, ite_eq_right hk0]
  exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩, hs⟩)

/-- The split of the cell that blocks `2 j` and `2 j + 1` share is in the hash. -/
theorem mem_leafHashT_half {j : ℕ} (hj : 2 * j + 1 < B) {s : Stmt}
    (hs : s ∈ halfT (2 + (17 * j + 8)) (2 + m + 4 * j)) : s ∈ leafHashT m B pr kL := by
  have : s ∈ halvesT (B / 2) (2 + ·) (2 + m) :=
    List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩, hs⟩
  simp only [leafHashT, List.mem_append]
  tauto

/-- **A leaf's hash is a chain of `KECCAK`s** over the padded row (`Digest.ChainR`), when the padding starts in its last
block, an odd one, and ends it: that block writes the frame's thirteen values from `lfOut m B kL (B - 1) 0`. -/
theorem leafHash_chainR (hB : 2 ≤ B) (hB2 : B % 2 = 0) (hm : 17 * (B - 1) / 2 < m) (hm' : m + 2 ≤ 17 * B / 2)
    (hA : ∀ a, Stmt.atom a ∈ leafHashT m B pr kL → a.Holds rd σ) :
    Digest.ChainR [] (leafMsg m B σ) B (.state .odd)
      ((List.range 13).map fun c ↦ σ (.n (lfOut m B kL (B - 1) c))) := by
  obtain ⟨P, hP⟩ : ∃ P, P = leafMsg m B σ := ⟨_, rfl⟩
  rw [← hP]
  have hz := (oqPad_values (rd := rd) (σ := σ) (pr := pr) fun a ha ↦ hA a (by
    simp only [leafHashT, List.mem_append]; tauto)).2
  -- the padded message's cells
  have hrow : ∀ i < m, P.getD i 0 = σ (.n (2 + i)) := fun i hi ↦ by
    rw [hP, leafMsg, List.getD_append _ _ _ _ (by simpa using hi), List.getD_map_range _ hi]
  have hpad : ∀ i, P.getD (m + i) 0 = (leafPad (17 * B / 2 - m - 2)).getD i 0 := fun i ↦ by
    rw [hP, leafMsg, List.getD_append_right _ _ _ _ (by simp)]
    simp
  have hzero : ∀ i, m < i → i + 1 < 17 * B / 2 → P.getD i 0 = 0 := fun i h1 h2 ↦ by
    obtain ⟨j, rfl⟩ : ∃ j, i = m + (j + 1) := ⟨i - m - 1, by omega⟩
    rw [hpad, leafPad, List.getD_cons_succ, List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    split <;> rfl
  have hlast : P.getD (17 * B / 2 - 1) 0 = closeHi := by
    rw [show 17 * B / 2 - 1 = m + (17 * B / 2 - m - 2 + 1) by omega, hpad, leafPad, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by simp)]
    simp
  let lo j := σ (.n (2 + m + 4 * j))
  let hi j := σ (.n (2 + m + 4 * j + 1))
  -- a word of the row: the half of a shared cell, or a cell
  have hword : ∀ k c, 17 * k / 2 + c < m → σ (.n (halfWord B (2 + ·) (2 + m) k c)) = chainWord P lo hi B k c := by
    intro k c hc
    unfold halfWord chainWord
    split_ifs
    · rfl
    · rfl
    · exact (hrow _ hc).symm
  -- a later block's sums
  have hsum : ∀ k < B, k ≠ 0 → ∀ c < 9,
      σ (.n (lfIn m B kL k c)) = σ (.n (lfOut m B kL (k - 1) c)) + chainWord P lo hi B k c := fun k hk hk0 c hc ↦ by
    have hs : ∀ {a : Atom}, Stmt.atom a ∈ lfSumT m B (2 + m) kL k c → a.Holds rd σ := fun ha ↦
      hA _ (mem_leafHashT_sum hk hk0 hc ha)
    by_cases h1 : 17 * k / 2 + c < m
    · have hoff : lfOff m k c = c := ite_eq_left (by omega)
      rw [← hword k c h1, lfIn, ite_eq_left h1]
      exact hs (a := .add _ _ _) (by simp [lfSumT, h1, hoff])
    -- past the row: the last block
    have hkB : k = B - 1 := by omega
    have hcw : chainWord P lo hi B k c = P.getD (17 * k / 2 + c) 0 := by
      rw [chainWord, ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases h2 : 17 * k / 2 + c = m ∨ c = 8
    · have hc : σ (.n (oqBs kL k + lfOff m k c)) = if 17 * k / 2 + c = m then word 31 0 else word 0 (2 ^ 63) :=
        hs (a := .const _ _) (by simp [lfSumT, h1, h2])
      have ha : σ (.n (oqBs kL k + lfOff m k c + 1)) =
          σ (.n (lfOut m B kL (k - 1) c)) + σ (.n (oqBs kL k + lfOff m k c)) :=
        hs (a := .add _ _ _) (by simp [lfSumT, h1, h2])
      rw [lfIn, ite_eq_right h1, ite_eq_left h2, ha, hc, hcw]
      congr 1
      split
      · rename_i h
        rw [h, ← Nat.add_zero m, hpad]
        exact word_padLo
      · rw [show 17 * k / 2 + c = 17 * B / 2 - 1 by omega, hlast]
        exact word_closeHi
    · rw [lfIn, ite_eq_right h1, ite_eq_right h2, hcw, hzero _ (by omega) (by omega), add_zero]
  refine ⟨fun k ↦ (List.range 13).map fun c ↦ σ (.n (lfOut m B kL k c)), lo, hi, fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · have hc : σ (.n (2 + m + 4 * j + 2)) = word 0 1 := hA (.const _ _) (mem_leafHashT_half hj (by simp [halfT]))
    have hmul : σ (.n (2 + m + 4 * j + 3)) = σ (.n (2 + m + 4 * j + 2)) * σ (.n (2 + m + 4 * j + 1)) :=
      hA (.mul _ _ _) (mem_leafHashT_half hj (by simp [halfT]))
    have hadd : σ (.n (2 + (17 * j + 8))) = σ (.n (2 + m + 4 * j)) + σ (.n (2 + m + 4 * j + 3)) :=
      hA (.add _ _ _) (mem_leafHashT_half hj (by simp [halfT]))
    rw [hrow _ (by omega), hadd, hmul, hc, word_y]
  · have hK := hA (lfKeccak m B (2 + m) pr kL k)
      (mem_leafHashT_block hk (List.mem_append_right _ (List.mem_singleton_self _)))
    simp only [lfKeccak, Atom.Holds] at hK
    have hins : (lfIns m B (2 + m) pr kL k).map σ = Digest.blockIns [] P lo hi B
        (fun k ↦ (List.range 13).map fun c ↦ σ (.n (lfOut m B kL k c))) k := by
      refine List.ext_getD 0 (by unfold lfIns; split <;> simp [Digest.blockIns]) fun c hc ↦ ?_
      have hc13 : c < 13 := by unfold lfIns at hc; split at hc <;> simpa using hc
      rw [Digest.getD_blockIns _ _ _ _ _ _ _ hc13, Digest.prevCell, lfIns]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left rfl, ite_eq_left rfl, List.map_append, List.map_map, List.map_map]
        by_cases h9 : c < 9
        · rw [List.getD_append _ _ _ _ (by simpa using h9), List.getD_map_range _ h9, ite_eq_left h9,
            ← hword 0 c (by omega)]
          exact (zero_add _).symm
        · rw [List.getD_append_right _ _ _ _ (by simp; omega), ite_eq_right h9]
          simp only [List.length_map, List.length_range]
          rw [List.getD_map_range _ (by omega)]
          exact (hz (c - 9) (by omega)).trans (add_zero (0 : E)).symm
      · rw [ite_eq_right hk0, ite_eq_right hk0, List.map_append, List.map_map, List.map_map,
          List.getD_map_range _ hc13]
        by_cases h9 : c < 9
        · rw [List.getD_append _ _ _ _ (by simpa using h9), List.getD_map_range _ h9, ite_eq_left h9]
          exact hsum k hk hk0 c h9
        · rw [List.getD_append_right _ _ _ _ (by simp; omega), ite_eq_right h9, add_zero]
          simp only [List.length_map, List.length_range]
          rw [List.getD_map_range _ (by omega)]
          show σ (.n (lfOut m B kL (k - 1) (9 + (c - 9)))) = _
          rw [show 9 + (c - 9) = c by omega]
    have hout : (if k + 1 = B then (List.range 13).map fun c ↦ σ (.n (lfOut m B kL (B - 1) c))
        else (List.range 13).map fun c ↦ σ (.n (lfOut m B kL k c))) =
          ((List.range 13).map fun c ↦ V.n (lfOut m B kL k c)).map σ := by
      rw [List.map_map]
      split
      · rw [show B - 1 = k by omega]
        rfl
      · rfl
    rw [hout, ← hins]
    exact ⟨by rw [List.length_map]; exact hK.1, by rw [List.length_map]; exact hK.2.1, hK.2.2⟩

/-- **A leaf's hash**: its last state's thirteen cells hold the state after the padded row, in the odd layout, and the
row's cells have zero top limbs. -/
theorem leafHash_sound (hB : 2 ≤ B) (hB2 : B % 2 = 0) (hm : 17 * (B - 1) / 2 < m) (hm' : m + 2 ≤ 17 * B / 2)
    (hA : ∀ a, Stmt.atom a ∈ leafHashT m B pr kL → a.Holds rd σ) :
    (∀ c : Fin 13, σ (.n (lfOut m B kL (B - 1) c)) =
        cellsOfState (absorbChunks B zeroState (cellsBytes (leafMsg m B σ))) true c) ∧
      ∀ j < m, (σ (.n (2 + j))).limb 2 = 0 := by
  have hR := leafHash_chainR hB hB2 hm hm' hA
  refine ⟨fun c ↦ ?_, fun j hj ↦ ?_⟩
  · have := (hR.writes Digest.InitR.nil (by omega)).cell_all (odd := true) (Digest.absorbFlags_last _ (by omega)) c
    rwa [List.getD_map_range _ c.isLt] at this
  · have := hR.tops Digest.InitR.nil (i := j) (by omega)
    rwa [leafMsg, List.getD_append _ _ _ _ (by simpa using hj), List.getD_map_range _ hj] at this

end Hash

/-! ## The leaf's node behind its address -/

/-- **A state's node behind the address of its cells**: where the thirteen values from `o` hold a
state's cells in the odd layout, their run's address reads the state's digest as a node. -/
theorem nodeIf_of_frameAddr {p : V} {o : ℕ} {S : KeccakState}
    (hF : (Atom.frameAddr p ((List.range 13).map fun c ↦ V.n (o + c))).Holds rd σ)
    (hS : ∀ c : Fin 13, σ (.n (o + c)) = cellsOfState S true c) :
    NodeIf rd (σ p) (digest320Of S) := by
  obtain ⟨hK, hF⟩ := hF
  refine ⟨hK, fun k hk v hv ↦ ?_⟩
  have hk3 : k < 3 := by simpa [digestOdd] using hk
  have hi : k < ((List.range 13).map fun c ↦ V.n (o + c)).length := by simp; omega
  rw [hF k hi v hv, List.getElem_map, List.getElem_range, hS ⟨k, by omega⟩,
    digestOdd_digest320Of S ⟨k, by omega⟩ hk3]
  exact List.getD_eq_getElem _ _ hk

/-- A state's digest read off its first three cells in the odd layout. -/
theorem nodeOfCells_state {o : ℕ} {S : KeccakState}
    (hS : ∀ c : Fin 13, σ (.n (o + c)) = cellsOfState S true c) :
    nodeOfCells (σ (.n o)) (σ (.n (o + 1))) (σ (.n (o + 2))) = digest320Of S := by
  have h0 := hS 0
  have h1 := hS 1
  have h2 := hS 2
  rw [digestOdd_digest320Of S 0 (by decide)] at h0
  rw [digestOdd_digest320Of S 1 (by decide)] at h1
  rw [digestOdd_digest320Of S 2 (by decide)] at h2
  simp only [Fin.val_zero, Nat.add_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  rw [h0, h1, h2]
  exact nodeOfCells_digestOdd _

/-- The first cell of the last state `lean_pcs_leaf0` (`i = 0`) or `lean_pcs_leaf1` writes. -/
def leafOut (i : ℕ) : ℕ :=
  if i = 0 then val% «lean_pcs_leaf0» "digest" else val% «lean_pcs_leaf1» "digest"

/-- **The leaf's node, read off the frame of level `i`'s leaf function**: the first three cells of
its last state. -/
def leafNodeOf (i : ℕ) (σ : Val) : Digest320 :=
  nodeOfCells (σ (.n (leafOut i))) (σ (.n (leafOut i + 1))) (σ (.n (leafOut i + 2)))

/-! ## `lean_pcs_leaf0` -/

theorem leafEnd_atoms (P O : ℕ) : AllAtoms (leafEnd P O) := by
  unfold leafEnd
  lf_atoms

theorem leanPcsLeaf0H_atoms : AllAtoms leanPcsLeaf0H := leafHashT_atoms _ _ _ _

theorem leanPcsLeaf0R_atoms : AllAtoms leanPcsLeaf0R := by
  unfold leanPcsLeaf0R
  exact allAtoms_append (allAtoms_append (allAtoms_append leanPcsLeaf0H_atoms (l0LoadT_atoms _ _ _))
    (l0FoldT_atoms _ _ _ _)) (by lf_atoms)

theorem leanPcsLeaf0A_atoms : AllAtoms leanPcsLeaf0A :=
  allAtoms_append leanPcsLeaf0R_atoms (leafEnd_atoms _ _)

/-- A level-0 row off `lean_pcs_leaf0`'s frame is the leaf `level0_fold` folds, its `64` lanes
hinted from the value `2`. -/
private theorem leafRow_zero (σ : Val) : leafRow 0 σ = l0Row 0 2 σ := by
  have h : leafRow 0 σ = l0Limbs 0 2 σ := rfl
  rw [l0Row, ← h, List.take_of_length_le (by rw [h, length_l0Limbs]; decide)]

/-- **`lean_pcs_leaf0`'s hash**: the last state's cells hold the state after the hinted cells and
the padding, in the odd layout, and the hinted cells' top limbs are zero. -/
theorem leanPcsLeaf0H_sound (hA : ∀ a, Stmt.atom a ∈ leanPcsLeaf0H → a.Holds rd σ) :
    (∀ c : Fin 13, σ (.n (val% «lean_pcs_leaf0» "digest" + c)) =
      cellsOfState (absorbChunks 4 zeroState (cellsBytes
        (((List.range 32).map fun j ↦ σ (.n (2 + j))) ++ [padLo, closeHi]))) true c) ∧
      ∀ j < 32, (σ (.n (2 + j))).limb 2 = 0 :=
  leafHash_sound (m := 32) (B := 4) (by decide) (by decide) (by decide) (by decide) hA

/-- **`lean_pcs_leaf0`'s atoms**: the returned address reads the row's leaf node, the row's fold is
in the query's fold cell, and the node in the frame is the row's digest. -/
theorem leanPcsLeaf0A_sound (hA : ∀ a, Stmt.atom a ∈ leanPcsLeaf0A → a.Holds rd σ) :
    LeafIf rd 1 6 (σ (.n (val% «lean_pcs_leaf0» "eqw"))) (σ (.n (val% «lean_pcs_leaf0» "query")))
      (σ (.n (val% «lean_pcs_leaf0» "node"))) (leafRow 0 σ) ∧
      leafNodeOf 0 σ = leafDigest (leafRow 0 σ) := by
  have sub : ∀ t : List Stmt, (∀ s ∈ t, s ∈ leanPcsLeaf0R) → ∀ a, Stmt.atom a ∈ t → a.Holds rd σ :=
    fun t ht a ha ↦ hA a (List.mem_append_left _ (ht _ ha))
  have hload := sub pl0Load (fun s hs ↦ by simp only [leanPcsLeaf0R, List.mem_append]; tauto)
  have hfold := sub pl0Fold
    (fun s hs ↦ by simp only [leanPcsLeaf0R, List.mem_append]; tauto)
  have hst : LoadHolds rd (σ (.n (val% «lean_pcs_leaf0» "query"))) qFold
      (σ (.n (val% «lean_pcs_leaf0» "fold"))) :=
    hA (.load _ _ _) (by simp [leanPcsLeaf0A, leanPcsLeaf0R])
  have hF := hA (.frameAddr (.n (val% «lean_pcs_leaf0» "node"))
    ((List.range 13).map fun c ↦ .n (val% «lean_pcs_leaf0» "digest" + c)))
    (by simp [leanPcsLeaf0A, leafEnd])
  obtain ⟨hS, htop⟩ := leanPcsLeaf0H_sound
    (sub leanPcsLeaf0H (fun s hs ↦ by simp only [leanPcsLeaf0R, List.mem_append]; tauto))
  have hlen : (leafRow 0 σ).length = 64 := by rw [leafRow_zero]; exact length_l0Row 0 2 σ
  have hbytes : cellsBytes ((List.range 32).map fun j ↦ σ (.n (2 + j))) =
      (leafRow 0 σ).flatMap K.toBytes := by
    rw [cellsBytes_limbs, List.flatMap_map]
    rfl
  have hdig := leafDigest_cells (z := 2) hbytes (by rw [hlen]; decide) (by rw [hlen]) pad2_bytes
  rw [show (leafRow 0 σ).length / 17 + 1 = 4 by rw [hlen]] at hdig
  unfold LeafIf
  rw [hdig]
  refine ⟨⟨hlen, nodeIf_of_frameAddr hF hS, fun alphas hal hE ↦ ?_⟩, nodeOfCells_state hS⟩
  have hcell : ∀ c < l0N 0, σ (.n (2 + c)) = rowCell (leafRow 0 σ) c := fun c hc ↦ by
    rw [leafRow_zero]
    exact (rowCell_l0Row hc (htop c hc) fun h ↦ absurd h (by decide)).symm
  have := l0Fold_sound (by decide) hfold (by rw [hlen]; decide) hcell hal (l0Load_sound hload hal hE)
  rw [show l0Val 0 (val% «lean_pcs_leaf0» "dot") = val% «lean_pcs_leaf0» "fold" from rfl] at this
  rw [rowFold, baseIndex_one, hal, ← this]
  exact hst

/-- **`lean_pcs_leaf0`'s body**: it returns a pointer through which its row's leaf node is read, the
row's fold in the query's fold cell. -/
theorem leanPcsLeaf0_holds {C : CallRel} {rets : List E}
    (h : Stmt.HoldsList C rd σ leanPcsLeaf0T False (fun rs ↦ rs = rets)) :
    ∃ leaf : E, rets = [leaf] ∧
      LeafIf rd 1 6 (σ (.n (val% «lean_pcs_leaf0» "eqw"))) (σ (.n (val% «lean_pcs_leaf0» "query"))) leaf
        (leafRow 0 σ) ∧
      leafNodeOf 0 σ = leafDigest (leafRow 0 σ) := by
  unfold leanPcsLeaf0T at h
  rw [holdsList_append, holdsList_atoms leanPcsLeaf0A_atoms] at h
  obtain ⟨hA, hT⟩ := h
  simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hT
  have hc : σ (.n (val% «lean_pcs_leaf0» "node" + 1)) = σ (.n (val% «lean_pcs_leaf0» "node")) :=
    hA (.copy _ _) (by simp [leanPcsLeaf0A, leafEnd])
  obtain ⟨h1, h2⟩ := leanPcsLeaf0A_sound hA
  exact ⟨_, hT.symm, by rw [hc]; exact h1, h2⟩

/-! ## `lean_pcs_leaf1` -/

theorem leanPcsLeaf1H_atoms : AllAtoms leanPcsLeaf1H := leafHashT_atoms _ _ _ _

theorem leanPcsLeaf1R_atoms : AllAtoms leanPcsLeaf1R := by
  unfold leanPcsLeaf1R
  exact allAtoms_append (allAtoms_append (allAtoms_append leanPcsLeaf1H_atoms (oqSplitsT_atoms _ _ _))
    (dotT_atoms _ _ _ _)) (by lf_atoms)

theorem leanPcsLeaf1A_atoms : AllAtoms leanPcsLeaf1A :=
  allAtoms_append leanPcsLeaf1R_atoms (leafEnd_atoms _ _)

/-- **`lean_pcs_leaf1`'s hash**: the last state's cells hold the state after the hinted cells and
the padding, in the odd layout, and the hinted cells' top limbs are zero. -/
theorem leanPcsLeaf1H_sound (hA : ∀ a, Stmt.atom a ∈ leanPcsLeaf1H → a.Holds rd σ) :
    (∀ c : Fin 13, σ (.n (val% «lean_pcs_leaf1» "digest" + c)) =
      cellsOfState (absorbChunks 6 zeroState (cellsBytes
        (((List.range 48).map fun j ↦ σ (.n (2 + j))) ++ [padLo, 0, closeHi]))) true c) ∧
      ∀ j < 48, (σ (.n (2 + j))).limb 2 = 0 :=
  leafHash_sound (m := 48) (B := 6) (by decide) (by decide) (by decide) (by decide) hA

/-- **`lean_pcs_leaf1`'s atoms**: the returned address reads the row's leaf node, the row's fold is
in the query's fold cell, and the node in the frame is the row's digest. -/
theorem leanPcsLeaf1A_sound (hA : ∀ a, Stmt.atom a ∈ leanPcsLeaf1A → a.Holds rd σ) :
    LeafIf rd 0 5 (σ (.n (val% «lean_pcs_leaf1» "eqw"))) (σ (.n (val% «lean_pcs_leaf1» "query")))
      (σ (.n (val% «lean_pcs_leaf1» "node"))) (leafRow 1 σ) ∧
      leafNodeOf 1 σ = leafDigest (leafRow 1 σ) := by
  have sub : ∀ t : List Stmt, (∀ s ∈ t, s ∈ leanPcsLeaf1R) → ∀ a, Stmt.atom a ∈ t → a.Holds rd σ :=
    fun t ht a ha ↦ hA a (List.mem_append_left _ (ht _ ha))
  have hsplit := sub pl1Splits (fun s hs ↦ by simp only [leanPcsLeaf1R, List.mem_append]; tauto)
  have hdot := sub pl1Dot (fun s hs ↦ by simp only [leanPcsLeaf1R, List.mem_append]; tauto)
  have hst : LoadHolds rd (σ (.n (val% «lean_pcs_leaf1» "query"))) qFold
      (σ (.n (val% «lean_pcs_leaf1» "fold"))) :=
    hA (.load _ _ _) (by simp [leanPcsLeaf1A, leanPcsLeaf1R])
  have hF := hA (.frameAddr (.n (val% «lean_pcs_leaf1» "node"))
    ((List.range 13).map fun c ↦ .n (val% «lean_pcs_leaf1» "digest" + c)))
    (by simp [leanPcsLeaf1A, leafEnd])
  obtain ⟨hS, htop⟩ := leanPcsLeaf1H_sound
    (sub leanPcsLeaf1H (fun s hs ↦ by simp only [leanPcsLeaf1R, List.mem_append]; tauto))
  have hrow : leafRow 1 σ = oqRow pl1Oq 2 σ := rfl
  have hlen : (leafRow 1 σ).length = 96 := by rw [hrow, length_oqRow]; rfl
  have hbytes : cellsBytes ((List.range 48).map fun j ↦ σ (.n (2 + j))) =
      (leafRow 1 σ).flatMap K.toBytes := by
    rw [cellsBytes_limbs, List.flatMap_map]
    rfl
  have hdig := leafDigest_cells (z := 4) hbytes (by rw [hlen]; decide) (by rw [hlen]) pad3_bytes
  rw [show (leafRow 1 σ).length / 17 + 1 = 6 by rw [hlen]] at hdig
  unfold LeafIf
  rw [hdig]
  refine ⟨⟨hlen, nodeIf_of_frameAddr hF hS, fun alphas hal hE ↦ ?_⟩, nodeOfCells_state hS⟩
  have := oqFold_sound (s := pl1Oq) (by decide) (by decide) hsplit hdot (fun j hj ↦ htop j (by
    have : pl1Oq.ncells = 48 := rfl
    omega)) hal hE
  rw [show dotAcc (val% «lean_pcs_leaf1» "dot") (pl1Oq.I - 1) = val% «lean_pcs_leaf1» "fold" from rfl,
    ← hrow] at this
  rw [show rowFold 0 alphas (leafRow 1 σ) = rowFold pl1Oq.base alphas (leafRow 1 σ) from rfl, rowFold,
    ← this]
  exact hst

/-- **`lean_pcs_leaf1`'s body**: it returns a pointer through which its row's leaf node is read, the
row's fold in the query's fold cell. -/
theorem leanPcsLeaf1_holds {C : CallRel} {rets : List E}
    (h : Stmt.HoldsList C rd σ leanPcsLeaf1T False (fun rs ↦ rs = rets)) :
    ∃ leaf : E, rets = [leaf] ∧
      LeafIf rd 0 5 (σ (.n (val% «lean_pcs_leaf1» "eqw"))) (σ (.n (val% «lean_pcs_leaf1» "query"))) leaf
        (leafRow 1 σ) ∧
      leafNodeOf 1 σ = leafDigest (leafRow 1 σ) := by
  unfold leanPcsLeaf1T at h
  rw [holdsList_append, holdsList_atoms leanPcsLeaf1A_atoms] at h
  obtain ⟨hA, hT⟩ := h
  simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hT
  have hc : σ (.n (val% «lean_pcs_leaf1» "node" + 1)) = σ (.n (val% «lean_pcs_leaf1» "node")) :=
    hA (.copy _ _) (by simp [leanPcsLeaf1A, leafEnd])
  obtain ⟨h1, h2⟩ := leanPcsLeaf1A_sound hA
  exact ⟨_, hT.symm, by rw [hc]; exact h1, h2⟩

/-! ## The functions -/

/-- **A call of level `i`'s leaf function** on `[eqw, query]` returns a pointer to the leaf node of
the row in the callee's frame, which is the row's digest, with the row's fold in the query's fold
cell. -/
theorem lean_pcs_leaf_call {C : CallRel} {F : FrameMap} (hU : UnfoldsVP coreProgram rd C F) (i : ℕ)
    {args rets : List E} (h : C (leafFn i) args rets) :
    ∃ eqw query leaf : E, args = [eqw, query] ∧ rets = [leaf] ∧
      LeafIf rd (levelBase i) (levelFolds i) eqw query leaf (leafRow i (F (leafFn i) args rets)) ∧
      leafNodeOf i (F (leafFn i) args rets) = leafDigest (leafRow i (F (leafFn i) args rets)) := by
  obtain ⟨fn, hfn, hpar, hbody⟩ := hU _ _ _ h
  rcases i with _ | i
  · obtain ⟨f, hf, hp, hb⟩ := lean_pcs_leaf_fn (i := 0) (by decide)
    rw [show leafFn 0 = leanPcsLeafNames.getD 0 0 from rfl, hf] at hfn
    cases hfn
    rw [hp] at hpar
    rw [hb] at hbody
    obtain ⟨leaf, hr, h1, h2⟩ := leanPcsLeaf0_holds hbody
    exact ⟨_, _, leaf, hpar.symm, hr, h1, h2⟩
  · obtain ⟨f, hf, hp, hb⟩ := lean_pcs_leaf_fn (i := 1) (by decide)
    rw [show leafFn (i + 1) = leanPcsLeafNames.getD 1 0 from rfl, hf] at hfn
    cases hfn
    rw [hp] at hpar
    rw [hb] at hbody
    obtain ⟨leaf, hr, h1, h2⟩ := leanPcsLeaf1_holds hbody
    exact ⟨_, _, leaf, hpar.symm, hr, h1, h2⟩

end
end LeanVM.Guest.B1.LeanPcs
