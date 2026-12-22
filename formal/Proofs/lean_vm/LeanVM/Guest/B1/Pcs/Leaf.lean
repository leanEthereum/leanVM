/-
  LeanVM.Guest.B1.Pcs.Leaf

  `pcs_leaf0` and `pcs_leaf1`: a row's leaf node and fold, from their templates.
-/

module

public import LeanVM.Guest.B1.Pcs.LeafBody
public import LeanVM.Guest.B1.Pcs.ShakeCells
public import LeanVM.Guest.B1.Pcs.Witness
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.B1.Opening.QueriesRow
import LeanVM.Guest.B1.Opening.Level0
import LeanVM.Guest.B1.Opening.QueriesLeaf
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import Mathlib.Tactic.IntervalCases

/-!
# A row's leaf node and fold (`pcs_leaf0`, `pcs_leaf1`)

The row a leaf's call hashed and folded is read off its frame: `leafRow i σ` (`Witness.lean`), `64`
hinted words of `K` at level `0`, the limbs of `48` hinted cells later.

* `leafDigest_cells`: a leaf's digest is `absorbChunks` over cells that hold the row's bytes and
  then SHAKE256's padding.
* `sponge_sound`: `sponge_blocks`' chain of `KECCAK`s leaves, in its last state's cells, the state
  after `absorbChunks` of the message cells' bytes; every message cell's top limb is zero.
* `pcsLeaf0_holds`, `pcsLeaf1_holds`: the bodies return a pointer through which the row's leaf node
  is read, with the row's fold in the query's fold cell (`LeafIf`), and the node read off the
  frame (`leafNodeOf`) is the row's digest.
* **`pcs_leaf_call`**: the same of a call of level `i`'s leaf function (`leafFn i`) under a call
  relation unfolding at a frame map, the row read off the callee's frame.
* **`pcs_leaf0_holds`, `pcs_leaf1_holds`**: the functions' relations give `MeaningPcsLeafIf`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest
open LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.Value.Keccak
open LeanPcs

/-- A list literal of atoms. -/
local macro "lf_atoms" : tactic => `(tactic| (repeat' apply allAtoms_cons) <;> exact allAtoms_nil)

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## A leaf's digest over cells -/

/-- **A leaf's digest is `absorbChunks` over its cells and the padding's**: cells `cs` that hold
the row's bytes, then cells `pad` that hold the suffix `0x1F`, the zero lanes left in the block but
one, and `0x80` in the top byte of the block's last lane. -/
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

private theorem pad2_bytes : cellsBytes [padLo, closeHi] =
    ((0x1F : UInt64) :: (List.replicate 2 0 ++ [0x8000000000000000])).flatMap wordBytes := by
  decide

private theorem pad3_bytes : cellsBytes [padLo, 0, closeHi] =
    ((0x1F : UInt64) :: (List.replicate 4 0 ++ [0x8000000000000000])).flatMap wordBytes := by
  decide

/-! ## The sponge -/

/-- The message cells a sponge of `B` blocks reads, at `pk`. -/
def spCells (pk : ℕ → ℕ) (B : ℕ) (σ : Val) : List E :=
  (List.range ((17 * B + 1) / 2)).map fun m ↦ σ (.n (pk m))

theorem spPerm_spPerm {c : ℕ} (hc : c < 9) : spPerm (spPerm c) = c := by
  unfold spPerm
  split_ifs <;> omega

theorem spPerm_lt {c : ℕ} (hc : c < 9) : spPerm c < 9 := by
  unfold spPerm
  split_ifs <;> omega

theorem mem_spongeT {pk : ℕ → ℕ} {pr kL B k : ℕ} (hk : k < B) {s : Stmt}
    (h : s ∈ spBlockT pk pr kL B k) : s ∈ spongeT pk pr kL B :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, h⟩

theorem spongeT_atoms (pk : ℕ → ℕ) (pr kL B : ℕ) : AllAtoms (spongeT pk pr kL B) :=
  allAtoms_map_flatten fun k _ ↦ by
    unfold spBlockT spSumsT
    refine allAtoms_append ?_ (by lf_atoms)
    split
    · exact allAtoms_nil
    · exact fun s hs ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs; exact ⟨_, rfl⟩

/-- The state a sponge's block `k` starts from: zero, then block `k - 1`'s outputs. -/
def spO (kL : ℕ) (σ : Val) : ℕ → Fin 13 → E
  | 0, _ => 0
  | k + 1, c => σ (.n (spOut kL k c))

/-- **The sponge**: with the padding run's zeros, the last block's thirteen cells hold the state
after the message cells' whole blocks, in the odd layout, and every message cell's top limb is
zero. -/
theorem sponge_sound {pk : ℕ → ℕ} {pr kL B : ℕ} (hB : 0 < B)
    (hA : ∀ a, Stmt.atom a ∈ spongeT pk pr kL B → a.Holds rd σ)
    (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0) :
    (∀ c : Fin 13, σ (.n (spOut kL (B - 1) c)) =
        cellsOfState (absorbChunks B zeroState (cellsBytes (spCells pk B σ))) true c) ∧
      ∀ m < (17 * B + 1) / 2, (σ (.n (pk m))).limb 2 = 0 := by
  obtain ⟨P, hP⟩ : ∃ P, P = spCells pk B σ := ⟨_, rfl⟩
  rw [← hP]
  have hPget : ∀ k < B, ∀ c < 9,
      (P.drop (17 * k / 2)).getD c 0 = σ (.n (pk (17 * k / 2 + c))) := fun k hk c hc ↦ by
    have hlt : 17 * k / 2 + c < (17 * B + 1) / 2 := by omega
    simp [hP, spCells, List.getD_eq_getElem?_getD, List.getElem?_drop, hlt]
  have hkec : ∀ k < B, KeccakHolds (spFlags B k) ((spIns pk pr kL k).map σ)
      ((spOuts kL k).map σ) := fun k hk ↦
    (hA (spKeccak pk pr kL B k) (mem_spongeT hk (by simp [spBlockT]))).2.2
  have hcell : ∀ k (c : Fin 13), cells13 ((spIns pk pr kL k).map σ) c =
      if c.val < 9 then σ (spInV pk kL k c.val) else σ (spCapV pr kL k (c.val - 9)) := fun k c ↦
    cells13_block _ _ _ c
  have hsum : ∀ k, k + 1 < B → ∀ c < 9, σ (.n (spBs kL (k + 1) + spPerm c)) =
      σ (.n (spOut kL k c)) + σ (.n (pk (17 * (k + 1) / 2 + c))) := fun k hk c hc ↦
    hA (.add (.n (spBs kL (k + 1) + spPerm c)) (.n (spOut kL k c))
      (.n (pk (17 * (k + 1) / 2 + c)))) (mem_spongeT hk (by
        rw [spBlockT, spSumsT, ite_eq_right (Nat.succ_ne_zero k)]
        refine List.mem_append_left _
          (List.mem_map.mpr ⟨spPerm c, List.mem_range.mpr (spPerm_lt hc), ?_⟩)
        rw [spPerm_spPerm hc, Nat.add_sub_cancel]))
  -- the cells a block reads: the state's before it plus the message's block
  have hin : ∀ k < B, ∀ c : Fin 13, cells13 ((spIns pk pr kL k).map σ) c =
      spO kL σ k c + if c.val < 9 then (P.drop (17 * k / 2)).getD c 0 else 0 := by
    intro k hk c
    rw [hcell]
    by_cases hc : c.val < 9
    · rw [ite_eq_left hc, ite_eq_left hc, hPget k hk c hc]
      rcases k with _ | k
      · simp [spInV, spO]
      · rw [spInV, ite_eq_right (Nat.succ_ne_zero k), hsum k hk c hc]
        rfl
    · rw [ite_eq_right hc, ite_eq_right hc, add_zero]
      rcases k with _ | k
      · rw [spCapV, ite_eq_left rfl]
        exact hz (c.val - 9) (by omega)
      · rw [spCapV, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
          show 9 + (c.val - 9) = c.val by omega]
        rfl
  -- block `k` absorbs its block into the state before it
  have hwrite : ∀ k < B, (∀ c : Fin 13, spO kL σ k c =
        cellsOfState (chainPrev zeroState (oqLeafS P) k) (Keccak.inLayout k) c) →
      ∀ c : Fin 13, σ (.n (spOut kL k c)) = cellsOfState (oqLeafS P k) (spOutOdd B k) c := by
    intro k hk hprev c
    have := ((hkec k hk).out_block rfl (S := chainPrev zeroState (oqLeafS P) k)
      (blk := P.drop (17 * k / 2)) (fun c ↦ by
        rw [hin k hk c, hprev c]
        rfl)).cell_all rfl rfl c
    rw [spOuts, getD_map_range c.isLt] at this
    rw [this, oqLeafS_eq P k]
    rfl
  have hstate : ∀ k, k < B → ∀ c : Fin 13,
      σ (.n (spOut kL k c)) = cellsOfState (oqLeafS P k) (spOutOdd B k) c := by
    intro k
    induction k with
    | zero =>
      intro hk c
      exact hwrite 0 hk (fun c ↦ by simp [spO, chainPrev, Value.Keccak.cellsOfState_zero]) c
    | succ k ih =>
      intro hk c
      refine hwrite (k + 1) hk (fun c ↦ ?_) c
      have e : spOutOdd B k = Keccak.inLayout (k + 1) := by
        rw [spOutOdd, ite_eq_right (by omega)]
      simp only [spO, chainPrev, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih (by omega) c, e]
  refine ⟨fun c ↦ ?_, fun m hm ↦ ?_⟩
  · have e : spOutOdd B (B - 1) = true := by rw [spOutOdd, ite_eq_left (by omega)]
    rw [hstate (B - 1) (by omega) c, e, chain_last (fun k _ ↦ oqLeafS_eq P k) hB]
  · by_cases h9 : m < 9
    · have ht : (((spIns pk pr kL 0).map σ).getD m 0).limb 2 = 0 :=
        ((keccakHolds_noVal (f := spFlags B 0) rfl).mp (hkec 0 hB)).1 ⟨m, by omega⟩
      have e : ((spIns pk pr kL 0).map σ).getD m 0 = σ (spInV pk kL 0 m) := by
        have := hcell 0 ⟨m, by omega⟩
        rw [ite_eq_left (show (⟨m, by omega⟩ : Fin 13).val < 9 from h9)] at this
        exact this
      rw [e, spInV, ite_eq_left rfl] at ht
      exact ht
    · obtain ⟨k, hk⟩ : ∃ k, 2 * m / 17 = k + 1 := ⟨2 * m / 17 - 1, by omega⟩
      obtain ⟨c, hcm⟩ : ∃ c, 17 * (k + 1) / 2 + c = m := ⟨m - 17 * (k + 1) / 2, by omega⟩
      have hc : c < 9 := by omega
      have hkB : k + 1 < B := by omega
      have ht : (((spIns pk pr kL (k + 1)).map σ).getD c 0).limb 2 = 0 :=
        ((keccakHolds_noVal (f := spFlags B (k + 1)) rfl).mp (hkec (k + 1) hkB)).1 ⟨c, by omega⟩
      have e : ((spIns pk pr kL (k + 1)).map σ).getD c 0 = σ (spInV pk kL (k + 1) c) := by
        have := hcell (k + 1) ⟨c, by omega⟩
        rw [ite_eq_left (show (⟨c, by omega⟩ : Fin 13).val < 9 from hc)] at this
        exact this
      have ho : (σ (.n (spOut kL k c))).limb 2 = 0 := by
        rw [hstate k (by omega) ⟨c, by omega⟩]
        rfl
      rw [e, spInV, ite_eq_right (Nat.succ_ne_zero k), hsum k hkB c hc, limb_add, ho, zero_add,
        hcm] at ht
      exact ht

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

/-- The first cell of the last state `pcs_leaf0` (`i = 0`) or `pcs_leaf1` writes. -/
def leafOut (i : ℕ) : ℕ := if i = 0 then 235 else 168

/-- **The leaf's node, read off the frame of level `i`'s leaf function**: the first three cells of
its last state. -/
def leafNodeOf (i : ℕ) (σ : Val) : Digest320 :=
  nodeOfCells (σ (.n (leafOut i))) (σ (.n (leafOut i + 1))) (σ (.n (leafOut i + 2)))

/-! ## `pcs_leaf0` -/

theorem pl0PacksT_atoms : AllAtoms pl0PacksT :=
  allAtoms_map_flatten fun _ _ ↦ l0PackT_atoms _ _ _

theorem pcsLeaf0A_atoms : AllAtoms pcsLeaf0A := by
  unfold pcsLeaf0A l0DotT
  exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append
    (allAtoms_append (by lf_atoms) pl0PacksT_atoms) (by lf_atoms)) (oqPadT_atoms _))
    (spongeT_atoms _ _ _ _)) (dotT_atoms _ _ _ _)) (by lf_atoms)

theorem leafRow_zero (σ : Val) :
    leafRow 0 σ = (List.range 64).map fun t ↦ (σ (.n (2 + t))).limb 0 := rfl

theorem leafRow_succ (i : ℕ) (σ : Val) : leafRow (i + 1) σ = oqRow pl1Oq 2 σ := rfl

theorem getD_leafRow_zero (σ : Val) {j : ℕ} (hj : j < 64) :
    (leafRow 0 σ).getD j 0 = (σ (.n (2 + j))).limb 0 := by
  simp [leafRow_zero, List.getD_eq_getElem?_getD, hj]

/-- **`pcs_leaf0`'s atoms**: the returned address reads the row's leaf node, the row's fold is in
the query's fold cell, and the node in the frame is the row's digest. -/
theorem pcsLeaf0A_sound (hA : ∀ a, Stmt.atom a ∈ pcsLeaf0A → a.Holds rd σ) :
    LeafIf rd 1 6 (σ (.n 0)) (σ (.n 1)) (σ (.n 439)) (leafRow 0 σ) ∧
      leafNodeOf 0 σ = leafDigest (leafRow 0 σ) := by
  have sub : ∀ t : List Stmt, (∀ s ∈ t, s ∈ pcsLeaf0A) → ∀ a, Stmt.atom a ∈ t → a.Holds rd σ :=
    fun t ht a ha ↦ hA a (ht _ ha)
  have hpacks := sub pl0PacksT (fun s hs ↦ by simp only [pcsLeaf0A, List.mem_append]; tauto)
  have hpadA := oqPad_values (rd := rd) (σ := σ) (pr := 164)
    (sub _ (fun s hs ↦ by simp only [pcsLeaf0A, List.mem_append]; tauto))
  have hsp := sub (spongeT pl0Pk 164 169 4)
    (fun s hs ↦ by simp only [pcsLeaf0A, List.mem_append]; tauto)
  have hdot := sub (l0DotT 0 248 (.n 0) 2)
    (fun s hs ↦ by simp only [pcsLeaf0A, List.mem_append]; tauto)
  have c162 : σ (.n 162) = word 31 0 := hA (.const _ _) (by simp [pcsLeaf0A])
  have c163 : σ (.n 163) = word 0 (2 ^ 63) := hA (.const _ _) (by simp [pcsLeaf0A])
  have hst : LoadHolds rd (σ (.n 1)) qFold (σ (.n 438)) := hA (.load _ _ _) (by simp [pcsLeaf0A])
  have hF := hA (.frameAddr (.n 439) ((List.range 13).map fun c ↦ .n (235 + c)))
    (by simp [pcsLeaf0A])
  rw [word_padLo] at c162
  rw [word_closeHi] at c163
  -- the packed cells
  have hpack : ∀ i < 32, IsInK (σ (.n (2 + 2 * i))) ∧ IsInK (σ (.n (2 + 2 * i + 1))) ∧
      σ (.n (66 + 3 * i + 2)) =
        E.ofLimbs ((σ (.n (2 + 2 * i))).limb 0) ((σ (.n (2 + 2 * i + 1))).limb 0) 0 := fun i hi ↦
    l0Pack_sound fun a ha ↦ hpacks a
      (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ha⟩)
  have hlen : (leafRow 0 σ).length = 64 := by simp [leafRow_zero]
  -- the message cells: the row's packed cells, then the padding
  have hcells : spCells pl0Pk 4 σ =
      ((List.range 32).map fun j ↦ E.ofLimbs ((leafRow 0 σ).getD (2 * j) 0)
        ((leafRow 0 σ).getD (2 * j + 1) 0) 0) ++ [padLo, closeHi] := by
    rw [spCells, show (17 * 4 + 1) / 2 = 32 + 2 from rfl, List.range_add, List.map_append]
    congr 1
    · refine List.map_congr_left fun j hj ↦ ?_
      have hj := List.mem_range.mp hj
      have h := (hpack j hj).2.2
      rw [show 66 + 3 * j + 2 = 68 + 3 * j by omega,
        show 2 + 2 * j + 1 = 2 + (2 * j + 1) by omega] at h
      rw [pl0Pk, ite_eq_left hj, getD_leafRow_zero σ (by omega), getD_leafRow_zero σ (by omega)]
      exact h
    · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append]
      rw [← c162, ← c163]
      rfl
  obtain ⟨hS, -⟩ := sponge_sound (by decide) hsp hpadA.2
  rw [hcells] at hS
  have hdig := leafDigest_cells (z := 2) (cellsBytes_packed (leafRow 0 σ) 32 hlen)
    (by rw [hlen]; decide) (by rw [hlen]) pad2_bytes
  rw [show (leafRow 0 σ).length / 17 + 1 = 4 by rw [hlen]] at hdig
  unfold LeafIf
  rw [hdig]
  -- the fold
  have hK : ∀ j, 0 ≤ j → j < 64 → IsInK (σ (.n (l0W 0 2 j))) := fun j _ hj ↦ by
    have e : l0W 0 2 j = 2 + j := rfl
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have := (hpack (j / 2) (by omega)).1
      rwa [show 2 + 2 * (j / 2) = 2 + j by omega] at this
    · have := (hpack (j / 2) (by omega)).2.1
      rwa [show 2 + 2 * (j / 2) + 1 = 2 + j by omega] at this
  refine ⟨⟨hlen, nodeIf_of_frameAddr hF hS, fun alphas hal hE ↦ ?_⟩, nodeOfCells_state hS⟩
  have := l0Fold_sound (z := 0) (D := 248) (b := 2) (by decide) hdot hK hal hE
  rw [show l0Val 0 248 = 438 from rfl, show l0Row 0 2 σ = leafRow 0 σ from rfl] at this
  rw [← this]
  exact hst

/-- **`pcs_leaf0`'s body**: it returns a pointer through which its row's leaf node is read, the
row's fold in the query's fold cell. -/
theorem pcsLeaf0_holds {C : CallRel} {rets : List E}
    (h : Stmt.HoldsList C rd σ pcsLeaf0T False (fun rs ↦ rs = rets)) :
    ∃ leaf : E, rets = [leaf] ∧ LeafIf rd 1 6 (σ (.n 0)) (σ (.n 1)) leaf (leafRow 0 σ) ∧
      leafNodeOf 0 σ = leafDigest (leafRow 0 σ) := by
  unfold pcsLeaf0T at h
  rw [holdsList_append, holdsList_atoms pcsLeaf0A_atoms] at h
  obtain ⟨hA, hT⟩ := h
  simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hT
  have hc : σ (.n 440) = σ (.n 439) := hA (.copy _ _) (by simp [pcsLeaf0A])
  obtain ⟨h1, h2⟩ := pcsLeaf0A_sound hA
  exact ⟨_, hT.symm, by rw [hc]; exact h1, h2⟩

/-! ## `pcs_leaf1` -/

theorem pcsLeaf1A_atoms : AllAtoms pcsLeaf1A := by
  unfold pcsLeaf1A
  exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append
    (by lf_atoms) (oqPadT_atoms _)) (spongeT_atoms _ _ _ _)) (oqSplitsT_atoms _ _ _))
    (dotT_atoms _ _ _ _)) (by lf_atoms)

/-- **`pcs_leaf1`'s atoms**: the returned address reads the row's leaf node, the row's fold is in
the query's fold cell, and the node in the frame is the row's digest. -/
theorem pcsLeaf1A_sound (hA : ∀ a, Stmt.atom a ∈ pcsLeaf1A → a.Holds rd σ) :
    LeafIf rd 0 5 (σ (.n 0)) (σ (.n 1)) (σ (.n 436)) (leafRow 1 σ) ∧
      leafNodeOf 1 σ = leafDigest (leafRow 1 σ) := by
  have sub : ∀ t : List Stmt, (∀ s ∈ t, s ∈ pcsLeaf1A) → ∀ a, Stmt.atom a ∈ t → a.Holds rd σ :=
    fun t ht a ha ↦ hA a (ht _ ha)
  have hpadA := oqPad_values (rd := rd) (σ := σ) (pr := 53)
    (sub _ (fun s hs ↦ by simp only [pcsLeaf1A, List.mem_append]; tauto))
  have hsp := sub (spongeT pl1Pk 53 58 6)
    (fun s hs ↦ by simp only [pcsLeaf1A, List.mem_append]; tauto)
  have hsplit := sub (oqSplitsT pl1Oq 2 181)
    (fun s hs ↦ by simp only [pcsLeaf1A, List.mem_append]; tauto)
  have hdot := sub (dotT (.n 0) 341 (oqLane 181) 32)
    (fun s hs ↦ by simp only [pcsLeaf1A, List.mem_append]; tauto)
  have c50 : σ (.n 50) = word 31 0 := hA (.const _ _) (by simp [pcsLeaf1A])
  have c51 : σ (.n 51) = word 0 0 := hA (.const _ _) (by simp [pcsLeaf1A])
  have c52 : σ (.n 52) = word 0 (2 ^ 63) := hA (.const _ _) (by simp [pcsLeaf1A])
  have hst : LoadHolds rd (σ (.n 1)) qFold (σ (.n 435)) := hA (.load _ _ _) (by simp [pcsLeaf1A])
  have hF := hA (.frameAddr (.n 436) ((List.range 13).map fun c ↦ .n (168 + c)))
    (by simp [pcsLeaf1A])
  rw [word_padLo] at c50
  rw [word_zero] at c51
  rw [word_closeHi] at c52
  have hrow : leafRow 1 σ = oqRow pl1Oq 2 σ := rfl
  have hlen : (leafRow 1 σ).length = 96 := by rw [hrow, length_oqRow]; rfl
  -- the message cells: the row's hinted cells, then the padding
  have hcells : spCells pl1Pk 6 σ =
      ((List.range 48).map fun j ↦ σ (.n (2 + j))) ++ [padLo, 0, closeHi] := by
    rw [spCells, show (17 * 6 + 1) / 2 = 48 + 3 from rfl, List.range_add, List.map_append]
    congr 1
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, pl1Pk]
    rw [← c50, ← c51, ← c52]
  have hbytes : cellsBytes ((List.range 48).map fun j ↦ σ (.n (2 + j))) =
      (leafRow 1 σ).flatMap K.toBytes := by
    rw [cellsBytes_limbs, List.flatMap_map]
    rfl
  obtain ⟨hS, htop⟩ := sponge_sound (by decide) hsp hpadA.2
  rw [hcells] at hS
  have hdig := leafDigest_cells (z := 4) hbytes (by rw [hlen]; decide) (by rw [hlen]) pad3_bytes
  rw [show (leafRow 1 σ).length / 17 + 1 = 6 by rw [hlen]] at hdig
  unfold LeafIf
  rw [hdig]
  refine ⟨⟨hlen, nodeIf_of_frameAddr hF hS, fun alphas hal hE ↦ ?_⟩, nodeOfCells_state hS⟩
  have := oqFold_sound (s := pl1Oq) (b := 2) (S := 181) (D := 341) (eqw := .n 0) (by decide)
    (by decide) hsplit hdot (fun j hj ↦ htop j (by
      have : pl1Oq.ncells = 48 := rfl
      omega)) hal hE
  rw [show dotAcc 341 (pl1Oq.I - 1) = 435 from rfl, ← hrow] at this
  rw [← this]
  exact hst

/-- **`pcs_leaf1`'s body**: it returns a pointer through which its row's leaf node is read, the
row's fold in the query's fold cell. -/
theorem pcsLeaf1_holds {C : CallRel} {rets : List E}
    (h : Stmt.HoldsList C rd σ pcsLeaf1T False (fun rs ↦ rs = rets)) :
    ∃ leaf : E, rets = [leaf] ∧ LeafIf rd 0 5 (σ (.n 0)) (σ (.n 1)) leaf (leafRow 1 σ) ∧
      leafNodeOf 1 σ = leafDigest (leafRow 1 σ) := by
  unfold pcsLeaf1T at h
  rw [holdsList_append, holdsList_atoms pcsLeaf1A_atoms] at h
  obtain ⟨hA, hT⟩ := h
  simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hT
  have hc : σ (.n 437) = σ (.n 436) := hA (.copy _ _) (by simp [pcsLeaf1A])
  obtain ⟨h1, h2⟩ := pcsLeaf1A_sound hA
  exact ⟨_, hT.symm, by rw [hc]; exact h1, h2⟩

/-! ## The functions -/

/-- **A call of level `i`'s leaf function**, under a call relation unfolding at `F`: on
`[eqw, query]` it returns a pointer through which the leaf node of the row in the callee's frame is
read, that row's fold in the query's fold cell; the node in the callee's frame is the row's
digest. -/
theorem pcs_leaf_call {C : CallRel} {F : FrameMap} (hU : UnfoldsVP coreProgram rd C F) (i : ℕ)
    {args rets : List E} (h : C (leafFn i) args rets) :
    ∃ eqw query leaf : E, args = [eqw, query] ∧ rets = [leaf] ∧
      LeafIf rd (levelBase i) (levelFolds i) eqw query leaf (leafRow i (F (leafFn i) args rets)) ∧
      leafNodeOf i (F (leafFn i) args rets) = leafDigest (leafRow i (F (leafFn i) args rets)) := by
  obtain ⟨fn, hfn, hpar, hbody⟩ := hU _ _ _ h
  rcases i with _ | i
  · obtain ⟨f, hf, hp, hb⟩ := pcs_leaf_fn (i := 0) (by decide)
    rw [show leafFn 0 = pcsLeafNames.getD 0 0 from rfl, hf] at hfn
    cases hfn
    rw [hp] at hpar
    rw [hb] at hbody
    obtain ⟨leaf, hr, h1, h2⟩ := pcsLeaf0_holds hbody
    exact ⟨_, _, leaf, hpar.symm, hr, h1, h2⟩
  · obtain ⟨f, hf, hp, hb⟩ := pcs_leaf_fn (i := 1) (by decide)
    rw [show leafFn (i + 1) = pcsLeafNames.getD 1 0 from rfl, hf] at hfn
    cases hfn
    rw [hp] at hpar
    rw [hb] at hbody
    obtain ⟨leaf, hr, h1, h2⟩ := pcsLeaf1_holds hbody
    exact ⟨_, _, leaf, hpar.symm, hr, h1, h2⟩

/-- **`pcs_leaf0`'s relation is the leaf's meaning** at level `0`: `64` words of `K`, six fold
rounds. -/
theorem pcs_leaf0_holds (rd : Reader) (args rets : List E)
    (h : coreProgram.Rel rd fn_idx% «pcs_leaf0» args rets) : MeaningPcsLeafIf 1 6 rd args rets := by
  obtain ⟨f, hf, hp, hb⟩ := pcs_leaf_fn (i := 0) (by decide)
  obtain ⟨σ, hpar, hbody⟩ := (rel_iff_sem hf args rets).mp h
  rw [hp] at hpar
  rw [hb] at hbody
  obtain ⟨leaf, rfl, h1, -⟩ := pcsLeaf0_holds hbody
  subst hpar
  exact ⟨_, leaf, rfl, h1⟩

/-- **`pcs_leaf1`'s relation is the leaf's meaning** at a later level: `32` elements of `E`, five
fold rounds. -/
theorem pcs_leaf1_holds (rd : Reader) (args rets : List E)
    (h : coreProgram.Rel rd fn_idx% «pcs_leaf1» args rets) : MeaningPcsLeafIf 0 5 rd args rets := by
  obtain ⟨f, hf, hp, hb⟩ := pcs_leaf_fn (i := 1) (by decide)
  obtain ⟨σ, hpar, hbody⟩ := (rel_iff_sem hf args rets).mp h
  rw [hp] at hpar
  rw [hb] at hbody
  obtain ⟨leaf, rfl, h1, -⟩ := pcsLeaf1_holds hbody
  subst hpar
  exact ⟨_, leaf, rfl, h1⟩

end
end LeanVM.Guest.B1.Pcs
