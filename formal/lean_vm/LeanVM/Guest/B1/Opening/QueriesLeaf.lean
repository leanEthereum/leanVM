/-
  LeanVM.Guest.B1.Opening.QueriesLeaf

  One query's leaf hash: `keccak_cells` of the packed row is the Keccak-256 of the row's words.
-/

module

public import LeanVM.Facts.MerkleLeaf
public import LeanVM.Guest.B1.Opening.QueriesT
public import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.KeccakChain
import VCVio.EvalDist.ProbabilityNotation
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# A query's leaf hash (`opening_query`)

`keccak_cells(row[0:leaf_cells], walk[0:2])` over the leaf's `n` cells is `B = 16n/136 + 1`
`KECCAK`s chained through tokens (`oqLeafT`): block `k` reads the padded leaf's cells from
`17k / 2` (`padCells`: the padding `0x01` at cell `n` and `0x80` in the last block's cell `8`)
and continues the block before. `oqLeaf_sound`: its digest cells are
`digestHalves (merkleLeafDigest row)` (`final_chain`, the leaf's cells' bytes being the row's
words' bytes).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak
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
  have key : (s.ncells = 32 ∧ s.B = 4) ∨ (s.ncells = 16 ∧ s.B = 2) := by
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
  unfold padCells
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

theorem mem_oqLeafT_block {s : Oq} {pk : ℕ → ℕ} {kL k : ℕ} (hk : k + 1 < s.B) {a : Atom}
    (ha : Stmt.atom a ∈ oqBlockT pk kL k) : Stmt.atom a ∈ oqLeafT s pk kL :=
  List.mem_append_left _
    (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩, ha⟩)

theorem mem_oqLeafT_last {s : Oq} {pk : ℕ → ℕ} {kL : ℕ} {a : Atom}
    (ha : Stmt.atom a ∈ oqLastT s pk kL) : Stmt.atom a ∈ oqLeafT s pk kL :=
  List.mem_append_right _ ha

/-- The padded leaf's cell `j` below the leaf's end is the leaf's value there. -/
theorem getD_padCells_data {s : Oq} (hL : LeafShape s) {pk : ℕ → ℕ} {cs : List E}
    (hcl : cs.length = s.ncells) (hpk : ∀ j < s.ncells, σ (.n (pk j)) = cs.getD j 0) {j : ℕ}
    (hj : j < s.ncells) : (padCells cs (16 * s.ncells)).getD j 0 = σ (.n (pk j)) := by
  rw [getD_padCells_leaf hL cs hcl j (by have := hL.last; omega)]
  simp [hj, hpk j hj]

/-- The message cells of a block reading `blk`, read from the list of their values. -/
theorem cells9_eq_blockMsg {ws blk : List E} (h : ∀ c < 9, ws.getD c 0 = blk.getD c 0) :
    withImmediate (cells9 ws) (K.ofBits 0) = blockMsg blk := by
  rw [withImmediate_zero]
  funext c
  exact h c.val c.isLt

/-- **A middle block of the leaf hash** (`k + 1 < B`): a `KECCAK` whose message cells are the
padded leaf's from `17k/2`. -/
theorem oqBlockT_keccak (hf : rd.free = false) {s : Oq} (hL : LeafShape s) {pk : ℕ → ℕ}
    {kL k : ℕ} {cs : List E} (hk : k + 1 < s.B) (hA : ∀ a, Stmt.atom a ∈ oqBlockT pk kL k → a.Holds rd σ)
    (hcl : cs.length = s.ncells) (hpk : ∀ j < s.ncells, σ (.n (pk j)) = cs.getD j 0) :
    ∃ msgs p, p < rd.rows ∧
      KeccakAt rd p msgs (σ (.n (if k = 0 then pk 8 else kL + k + 1)))
        [σ (.n (kL + k)), σ (.n (kL + k + 1)), σ (.n (kL + k + 2))] 0
        (oqBlockFlags k) ∧
      withImmediate (cells9 msgs) (K.ofBits 0) = blockMsg ((padCells cs (16 * s.ncells)).drop (17 * k / 2)) := by
  obtain ⟨-, -, hK | ⟨p, hp, hK⟩⟩ := hA _ (List.mem_singleton_self _)
  · rw [hf] at hK; cases hK
  refine ⟨((List.range 9).map fun c ↦ V.n (pk (17 * k / 2 + c))).map σ, p, hp,
    by simpa [List.range_succ] using hK, cells9_eq_blockMsg fun c hc ↦ ?_⟩
  have hm := hL.mid k hk
  have hr := getD_padCells_data hL hcl hpk (j := 17 * k / 2 + c) (by omega)
  rw [List.getD_eq_getElem?_getD] at hr
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_range hc, hr]

/-- **The last block of the leaf hash**: a `KECCAK` continuing the block before, whose message
cells are the padded leaf's from `Oq.lastAt`, writing the digest's two cells. -/
theorem oqLastT_keccak (hf : rd.free = false) {s : Oq} (hL : LeafShape s) {pk : ℕ → ℕ} {kL : ℕ}
    {cs : List E}
    (hA : ∀ a, Stmt.atom a ∈ oqLastT s pk kL → a.Holds rd σ)
    (hcl : cs.length = s.ncells) (hpk : ∀ j < s.ncells, σ (.n (pk j)) = cs.getD j 0) :
    ∃ msgs p, p < rd.rows ∧
      KeccakAt rd p msgs (σ (.n (kL + s.B))) [σ (.n (oqDigAt s kL)), σ (.n (oqDigAt s kL + 1))] 0
        (oqLastFlags s) ∧
      withImmediate (cells9 msgs) (K.ofBits 0) = blockMsg ((padCells cs (16 * s.ncells)).drop s.lastAt) := by
  have hlc : s.lc = s.lastAt + 8 := rfl
  have hpad := getD_padCells_leaf hL cs hcl
  have hdat := fun j ↦ getD_padCells_data (σ := σ) hL hcl hpk (j := j)
  have hdat' : ∀ j < s.ncells, ((padCells cs (16 * s.ncells))[j]?).getD 0 = σ (.n (pk j)) :=
    fun j hj ↦ by rw [← List.getD_eq_getElem?_getD]; exact hdat j hj
  have hpad' : ∀ j ≤ s.lc, ((padCells cs (16 * s.ncells))[j]?).getD 0 =
      if j < s.ncells then cs.getD j 0
      else if j = s.ncells then (if j = s.lc then oqW81 s else word 1 0) else oqW80 s :=
    fun j hj ↦ by rw [← List.getD_eq_getElem?_getD]; exact hpad j hj
  by_cases h8 : s.ncells = s.lastAt + 8
  · simp only [oqLastT, h8, ↓reduceIte] at hA
    have hc : (Atom.const (.n (kL + s.B + 1)) (oqW81 s)).Holds rd σ := hA _ (by simp)
    obtain ⟨-, -, hK | ⟨p, hp, hK⟩⟩ := hA (.keccak (((List.range 8).map fun c ↦ V.n (pk (s.lastAt + c))) ++
      [.n (kL + s.B + 1)]) (.n (kL + s.B)) [.n (kL + s.B + 1 + 1), .n (kL + s.B + 1 + 2)] 0
      (oqLastFlags s)) (by simp)
    · rw [hf] at hK; cases hK
    have hD : oqDigAt s kL = kL + s.B + 1 + 1 := by simp [oqDigAt, Oq.lastN, h8]
    refine ⟨_, p, hp, by simpa [hD] using hK, cells9_eq_blockMsg fun c hc9 ↦ ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    simp only [Atom.Holds] at hc
    interval_cases c
    case «8» => simp [List.range_succ, hc]; rw [hpad' _ (by omega)]; simp [← h8, hlc]
    all_goals simp [List.range_succ]; rw [hdat' _ (by omega)]
  · have h7 : s.ncells = s.lastAt + 7 := by have := hL.last; omega
    simp only [oqLastT, h8, ↓reduceIte] at hA
    have hcp : (Atom.copy (.n (kL + s.B + 1)) (.n (pk (s.lastAt + 6)))).Holds rd σ := hA _ (by simp)
    have hc1 : (Atom.const (.n (kL + s.B + 1 + 1)) (word 1 0)).Holds rd σ := hA _ (by simp)
    have hc2 : (Atom.const (.n (kL + s.B + 1 + 2)) (oqW80 s)).Holds rd σ := hA _ (by simp)
    obtain ⟨-, -, hK | ⟨p, hp, hK⟩⟩ := hA (.keccak (((List.range 6).map fun c ↦ V.n (pk (s.lastAt + c))) ++
      [.n (kL + s.B + 1), .n (kL + s.B + 1 + 1), .n (kL + s.B + 1 + 2)]) (.n (kL + s.B))
      [.n (kL + s.B + 1 + 3), .n (kL + s.B + 1 + 4)] 0
      (oqLastFlags s)) (by simp)
    · rw [hf] at hK; cases hK
    have hD : oqDigAt s kL = kL + s.B + 1 + 3 := by simp [oqDigAt, Oq.lastN, h8]
    refine ⟨_, p, hp, by simpa [hD] using hK, cells9_eq_blockMsg fun c hc9 ↦ ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    simp only [Atom.Holds] at hcp hc1 hc2
    interval_cases c
    case «6» => simp [List.range_succ, hcp]; rw [hdat' _ (by omega)]
    case «7» => simp [List.range_succ, hc1]; rw [hpad' _ (by omega)]; simp [← h7, hlc, h8]
    case «8» =>
      simp [List.range_succ, hc2]; rw [hpad' _ (by omega)]
      simp [show ¬ s.lastAt + 8 < s.ncells by omega, show s.lastAt + 8 ≠ s.ncells by omega]
    all_goals simp [List.range_succ]; rw [hdat' _ (by omega)]

/-- The packed cells' bytes are the row's words' bytes. -/
theorem cellsBytes_packed (row : List K) (n : ℕ) (hn : row.length = 2 * n) :
    cellsBytes ((List.range n).map fun j ↦ E.ofLimbs (row.getD (2 * j) 0) (row.getD (2 * j + 1) 0)) =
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
        ((front ++ [x, y]).getD (2 * j + 1) 0)) =
        (List.range n).map (fun j ↦ E.ofLimbs (front.getD (2 * j) 0) (front.getD (2 * j + 1) 0)) :=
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

/-- **The leaf hash** (`keccak_cells` of the leaf's cells): in a table of at most `2^30` rows, with
the leaf's cells `cs` whose bytes are the row's words' bytes, the digest's two cells are the digest
of the row, `digestHalves (merkleLeafDigest row)` (the leaf of `openOneWithHash`). -/
theorem oqLeaf_sound {s : Oq} (hs : s.RowShape) {pk : ℕ → ℕ} {kL : ℕ} {row : List K} {cs : List E}
    (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    (hA : ∀ a, Stmt.atom a ∈ oqLeafT s pk kL → a.Holds rd σ)
    (hcl : cs.length = s.ncells) (hpk : ∀ j < s.ncells, σ (.n (pk j)) = cs.getD j 0)
    (hbytes : cellsBytes cs = row.flatMap K.toBytes) :
    (σ (.n (oqDigAt s kL)), σ (.n (oqDigAt s kL + 1))) = digestHalves (merkleLeafDigest row) := by
  have hL := leafShape_of s hs
  have hB2 := hL.B2
  -- the blocks' positions in the table
  have hmid : ∀ k, ∃ p, k + 1 < s.B → ∃ msgs, p < rd.rows ∧
      KeccakAt rd p msgs (σ (.n (if k = 0 then pk 8 else kL + k + 1)))
        [σ (.n (kL + k)), σ (.n (kL + k + 1)), σ (.n (kL + k + 2))] 0
        (oqBlockFlags k) ∧
      withImmediate (cells9 msgs) (K.ofBits 0) =
        blockMsg ((padCells cs (16 * s.ncells)).drop (17 * k / 2)) := fun k ↦ by
    by_cases hk : k + 1 < s.B
    · obtain ⟨msgs, p, h⟩ := oqBlockT_keccak hf hL hk (fun a ha ↦ hA a (mem_oqLeafT_block hk ha)) hcl hpk
      exact ⟨p, fun _ ↦ ⟨msgs, h⟩⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose pm hpm using hmid
  obtain ⟨msgsL, pl, hpl, hKl, hcL⟩ :=
    oqLastT_keccak hf hL (fun a ha ↦ hA a (mem_oqLeafT_last ha)) hcl hpk
  let O : ℕ → KeccakState := fun k ↦ rd.out (if k + 1 < s.B then pm k else pl)
  -- each block's token names the state of the block before
  have htok : ∀ k, k + 1 < s.B → rd.TokenOf (σ (.n (kL + k + 2))) (O k) := fun k hk ↦ by
    obtain ⟨_, hp, hK, -⟩ := hpm k hk
    simpa [O, hk] using Core.KeccakAt.tokenOf_more hp hK rfl
  have hO : ∀ k < 16 * s.ncells / rate + 1, O k = absorbBlock (chainPrev (absorbChunks 0
      zeroState []) O k) (blockBytes (inLayout k) ((padCells cs (16 * s.ncells)).drop
      (17 * k / 2))) := by
    intro k hk
    change k < s.B at hk
    by_cases hkl : k + 1 < s.B
    · obtain ⟨_, hp, hK, hc⟩ := hpm k hkl
      simp only [O, hkl, ↓reduceIte]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simpa [chainPrev, absorbChunks, inLayout] using
          Core.KeccakAt.out_fresh hK rfl rfl (odd := false) rfl hc
      · have ht := htok (k - 1) (by omega)
        rw [show kL + (k - 1) + 2 = kL + k + 1 by omega] at ht
        simp only [show k ≠ 0 by omega, ↓reduceIte] at hK
        rw [Core.KeccakAt.out_cont hrows hp hK rfl (by simp [oqBlockFlags, show k ≠ 0 by omega])
          (odd := inLayout k) rfl ht hc]
        simp [chainPrev, show k ≠ 0 by omega, O, show k - 1 + 1 < s.B by omega]
    · obtain rfl : k = s.B - 1 := by omega
      have ht := htok (s.B - 2) (by omega)
      rw [show kL + (s.B - 2) + 2 = kL + s.B by omega] at ht
      simp only [O, hkl, ↓reduceIte]
      rw [Core.KeccakAt.out_cont hrows hpl hKl rfl rfl (odd := inLayout (s.B - 1)) rfl ht hcL]
      simp [chainPrev, show s.B - 1 ≠ 0 by omega, show s.B - 1 - 1 = s.B - 2 by omega, O, Oq.lastAt,
        show s.B - 2 + 1 < s.B by omega]
  have hfin := (final_chain (cells := cs) (len := 16 * s.ncells) (pre := []) (n := 0) rfl
    (by omega) (getD_cellsBytes_of_le (by omega)) hO).2
  have hlast : 16 * s.ncells / rate = s.B - 1 := by
    show 16 * s.ncells / rate = 16 * s.ncells / rate + 1 - 1
    exact (Nat.add_sub_cancel _ _).symm
  rw [hlast, List.nil_append, List.take_of_length_le (by simp [hcl]), hbytes] at hfin
  simp only [O, show ¬ s.B - 1 + 1 < s.B by omega, ↓reduceIte] at hfin
  have h0 := Core.KeccakAt.first hKl rfl rfl
  have h1 := Core.KeccakAt.second_full hKl rfl rfl rfl
  rw [hfin] at h0 h1
  rw [merkleLeafDigest]
  exact Prod.ext h0 h1

/-! ## Atoms and the padding run -/

/-- A list literal of atoms. -/
theorem allAtoms_of_forall {ss : List Stmt} (h : ∀ s ∈ ss, ∃ a, s = .atom a) : AllAtoms ss := h

theorem oqPadT_atoms (pr : ℕ) : AllAtoms (oqPadT pr) :=
  allAtoms_of_forall fun x hx => by simp [oqPadT] at hx; rcases hx with h | h | h <;> exact ⟨_, h⟩

theorem oqBlockT_atoms (pk : ℕ → ℕ) (kL k : ℕ) : AllAtoms (oqBlockT pk kL k) :=
  allAtoms_cons allAtoms_nil

theorem oqLastT_atoms (s : Oq) (pk : ℕ → ℕ) (kL : ℕ) : AllAtoms (oqLastT s pk kL) := by
  unfold oqLastT
  dsimp only
  split
  · exact allAtoms_of_forall fun x hx => by simp at hx; rcases hx with h | h <;> exact ⟨_, h⟩
  · exact allAtoms_of_forall fun x hx => by simp at hx; rcases hx with h | h | h | h <;> exact ⟨_, h⟩

theorem oqLeafT_atoms (s : Oq) (pk : ℕ → ℕ) (kL : ℕ) : AllAtoms (oqLeafT s pk kL) :=
  allAtoms_append (allAtoms_map_flatten fun _ _ => oqBlockT_atoms _ _ _) (oqLastT_atoms _ _ _)

/-- The padding run's values: `0x01, 0, 0`. -/
theorem oqPad_values {pr : ℕ} (hA : ∀ a, Stmt.atom a ∈ oqPadT pr → a.Holds rd σ) :
    σ (.n pr) = word 1 0 ∧ ∀ i < 2, σ (.n (pr + 1 + i)) = 0 := by
  refine ⟨hA _ (by simp [oqPadT] : Stmt.atom (.const (.n pr) (word 1 0)) ∈ _), fun i hi => ?_⟩
  interval_cases i
  · exact (hA _ (by simp [oqPadT] : Stmt.atom (.const (.n (pr + 1)) (word 0 0)) ∈ _)).trans word_zero
  · exact (hA _ (by simp [oqPadT] : Stmt.atom (.const (.n (pr + 2)) (word 0 0)) ∈ _)).trans word_zero

end
end LeanVM.Guest.B1
