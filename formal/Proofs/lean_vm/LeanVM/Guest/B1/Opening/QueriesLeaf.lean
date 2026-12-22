/-
  LeanVM.Guest.B1.Opening.QueriesLeaf

  One query's leaf hash: `keccak_cells` of the packed row is the Keccak-256 of the row's words.
-/

module

public import LeanVM.Facts.MerkleLeaf
public import LeanVM.Guest.B1.Opening.QueriesT
public import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Value.KeccakChain
import VCVio.EvalDist.ProbabilityNotation
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# A query's leaf hash (`opening_query`)

`keccak_cells(packed_row[0:leaf_cells], leaf_hash_state)` over the `n = R / 2` packed cells is
`B = 16n/136 + 1` chained `KECCAK`s (`oqLeafT`): block `k` reads the previous output plus the
cells from `17k / 2`, the padding `0x01` at cell `n` (the zero/padding run's first cell) and
`0x80` at cell `n + 1`, so that it absorbs the padded cells' block `k` into the state the block
before wrote (`keccak_plain_block`). `oqLeaf_sound`: its digest cells are
`digestHalves (merkleLeafDigest row)` (`final_chain`, the packed cells' bytes being the row's words'
bytes).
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

/-- The state the leaf's block `k` starts from: zero, then block `k - 1`'s outputs. -/
def oqLeafO (s : Oq) (kL : ℕ) (σ : Val) : ℕ → Fin 13 → E
  | 0, _ => 0
  | k + 1, c => σ (.n (oqOut s kL k c))

/-- The cells the leaf's block `k` reads. -/
def oqLeafI (s : Oq) (pk : ℕ → ℕ) (pr kL : ℕ) (σ : Val) : ℕ → Fin 13 → E
  | 0, c => if c.val < 9 then σ (.n (pk c.val)) else σ (.n (pr + (c.val - 8)))
  | k + 1, c => if c.val < 9 then σ (.n (oqIn s kL (k + 1) c.val)) else σ (.n (oqOut s kL k c.val))

theorem cells13_block (f g : ℕ → V) (zs : List V) (c : Fin 13) :
    cells13 ((((List.range 9).map f) ++ ((List.range 4).map g) ++ zs).map σ) c =
      if c.val < 9 then σ (f c.val) else σ (g (c.val - 9)) := by
  fin_cases c <;> simp [cells13, List.range_succ]

/-- A hash row's value slots, the padding run's zeros, read zero. -/
theorem slots_zero {pr : ℕ} (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0) {xs : List V}
    (hx : xs.length = 13 := by simp) :
    ∀ k : Fin 4, ((xs ++ oqZeroSlots pr).map σ).getD (13 + k) 0 = 0 := by
  have z1 := hz 0 (by omega)
  have z2 := hz 1 (by omega)
  rw [Nat.add_zero] at z1
  rw [show pr + 1 + 1 = pr + 2 by omega] at z2
  intro k
  rw [List.map_append, List.getD_append_right _ _ _ _ (by simp [hx])]
  simp only [List.length_map, hx, Nat.add_sub_cancel_left]
  fin_cases k <;> simp [oqZeroSlots, z1, z2]

theorem mem_oqLeafT {s : Oq} {pk : ℕ → ℕ} {pr kL k : ℕ} (hk : k < s.B) {a : Atom}
    (ha : Stmt.atom a ∈ oqBlockT s pk pr kL k) : Stmt.atom a ∈ oqLeafT s pk pr kL :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ha⟩

/-- The leaf hash's blocks have no value slots and no placed write. -/
theorem oqBlockFlags_val (s : Oq) (k : ℕ) : (oqBlockFlags s k).val = false := by
  unfold oqBlockFlags; split <;> rfl

theorem oqBlockFlags_place (s : Oq) (k : ℕ) : (oqBlockFlags s k).place = none := by
  unfold oqBlockFlags; split <;> rfl

theorem oqBlockFlags_odd (s : Oq) (k : ℕ) : (oqBlockFlags s k).odd = Keccak.inLayout k := by
  unfold oqBlockFlags; split <;> rfl

theorem keccakOutCount_oqBlockFlags (s : Oq) (k : ℕ) :
    keccakOutCount (oqBlockFlags s k) = oqOutN s k := by
  unfold oqBlockFlags oqOutN; split <;> rfl

/-- **Block `k`'s `KECCAK`**: its thirteen state cells' words are `oqLeafI`'s, and it holds on its
read words and its outputs' words. -/
theorem oqBlock_keccak {s : Oq} {pk : ℕ → ℕ} {pr kL k : ℕ} (hk : k < s.B)
    (hA : ∀ a, Stmt.atom a ∈ oqLeafT s pk pr kL → a.Holds rd σ) :
    ∃ ins : List V, (∀ c : Fin 13, cells13 (ins.map σ) c = oqLeafI s pk pr kL σ k c) ∧
      KeccakHolds (oqBlockFlags s k) (ins.map σ)
        (((List.range (oqOutN s k)).map fun c ↦ V.n (oqOut s kL k c)).map σ) := by
  rcases k with _ | k
  · obtain ⟨-, -, hv⟩ := hA _ (mem_oqLeafT hk (by simp [oqBlockT] : Stmt.atom (.keccak
      (((List.range 9).map fun c ↦ V.n (pk c)) ++ [.n (pr + 1), .n (pr + 2), .n (pr + 3), .n (pr + 4)] ++
        oqZeroSlots pr)
      ((List.range (oqOutN s 0)).map fun c ↦ V.n (oqOut s kL 0 c)) (oqBlockFlags s 0)) ∈ _))
    refine ⟨_, fun c ↦ ?_, hv⟩
    fin_cases c <;> simp [cells13, oqZeroSlots, List.range_succ, oqLeafI]
  · obtain ⟨-, -, hv⟩ := hA _ (mem_oqLeafT hk (by simp [oqBlockT] : Stmt.atom (.keccak
      (((List.range 9).map fun c ↦ V.n (oqIn s kL (k + 1) c)) ++
        ((List.range 4).map fun c ↦ V.n (oqOut s kL k (9 + c))) ++ oqZeroSlots pr)
      ((List.range (oqOutN s (k + 1))).map fun c ↦ V.n (oqOut s kL (k + 1) c))
      (oqBlockFlags s (k + 1))) ∈ _))
    refine ⟨_, fun c ↦ ?_, hv⟩
    rw [cells13_block]
    simp only [oqLeafI]
    split
    · rfl
    · rename_i hc
      rw [show 9 + (c.val - 9) = c.val by omega]

theorem getD_map_range {f : ℕ → V} {N c : ℕ} (h : c < N) :
    (((List.range N).map f).map σ).getD c 0 = σ (f c) := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Block `k`'s state cells' top limbs are zero: its `KECCAK` reads them. -/
theorem oqBlock_tops {s : Oq} {pk : ℕ → ℕ} {pr kL k : ℕ} (hk : k < s.B)
    (hA : ∀ a, Stmt.atom a ∈ oqLeafT s pk pr kL → a.Holds rd σ) (c : Fin 13) :
    (oqLeafI s pk pr kL σ k c).limb 2 = 0 := by
  obtain ⟨ins, hc, hv⟩ := oqBlock_keccak hk hA
  rw [← hc c]
  exact ((keccakHolds_noVal (oqBlockFlags_val s k)).mp hv).1 ⟨c.val, by omega⟩

/-- A block before the last writes the state's thirteen cells, their top limbs zero. -/
theorem oqOut_tops {s : Oq} {pk : ℕ → ℕ} {pr kL k : ℕ} (hk : k + 1 < s.B)
    (hA : ∀ a, Stmt.atom a ∈ oqLeafT s pk pr kL → a.Holds rd σ) {c : ℕ} (hc : c < 13) :
    (σ (.n (oqOut s kL k c))).limb 2 = 0 := by
  obtain ⟨ins, -, hv⟩ := oqBlock_keccak (by omega : k < s.B) hA
  have hw := ((keccakHolds_noVal (oqBlockFlags_val s k)).mp hv).2.2
  have hN : oqOutN s k = 13 := by simp [oqOutN, show ¬ k + 1 = s.B by omega]
  simp only [KeccakWrites, oqBlockFlags_place] at hw
  have h := hw ⟨c, hc⟩ (by
    rw [show (oqBlockFlags s k).written = keccakOutCount (oqBlockFlags s k) from rfl,
      keccakOutCount_oqBlockFlags, hN]; exact hc)
  rw [getD_map_range (by rw [hN]; exact hc)] at h
  rw [h]
  rfl

/-- **The leaf's cells' top limbs are zero**: each is a read cell of a block's `KECCAK`, or one
added to a block's output to form one. -/
theorem oqLeaf_tops {s : Oq} (hs : s.RowShape) {pk : ℕ → ℕ} {pr kL : ℕ}
    (hA : ∀ a, Stmt.atom a ∈ oqLeafT s pk pr kL → a.Holds rd σ) :
    ∀ m < s.ncells, (σ (.n (pk m))).limb 2 = 0 := by
  intro m hm
  have key : (s.ncells = 32 ∧ s.B = 4) ∨ (s.ncells = 24 ∧ s.B = 3) := by
    rcases hs with ⟨hb, hI⟩ | ⟨hb, hI⟩
    · left; simp [Oq.B, Oq.ncells, Oq.I, hb, hI, rate]
    · right; simp [Oq.B, Oq.ncells, Oq.I, hb, hI, rate]
  by_cases h9 : m < 9
  · have := oqBlock_tops (k := 0) (by omega) hA ⟨m, by omega⟩
    simpa [oqLeafI, h9] using this
  · -- block `k + 1` reads cell `m` as its cell `c`
    obtain ⟨k, hk⟩ : ∃ k, 2 * m / 17 = k + 1 := ⟨2 * m / 17 - 1, by omega⟩
    have hlo : 17 * (k + 1) / 2 ≤ m := by omega
    have hhi : m < 17 * (k + 1) / 2 + 9 := by omega
    have hkB : k + 1 < s.B := by omega
    set c := m - 17 * (k + 1) / 2 with hc
    have hcm : 17 * (k + 1) / 2 + c = m := by omega
    have hxor : ∀ a, Stmt.atom a ∈ oqXorT s pk pr kL (k + 1) c → a.Holds rd σ :=
      fun a ha => hA a (mem_oqLeafT (k := k + 1) hkB (by
        simp only [oqBlockT, Nat.succ_ne_zero, ↓reduceIte, List.mem_append]
        exact Or.inl (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega),
          rfl⟩, ha⟩)))
    have hx := hxor _ (by simp [oqXorT, hcm, hm] : Stmt.atom (.add (.n (oqBs kL (k + 1) + c))
      (.n (oqOut s kL k c)) (.n (pk (17 * (k + 1) / 2 + c)))) ∈ _)
    simp only [Atom.Holds] at hx
    have h3 : oqTwo s (k + 1) c = false := by simp [oqTwo]; omega
    have ht := oqBlock_tops hkB hA ⟨c, by omega⟩
    simp only [oqLeafI, show c < 9 by omega, ↓reduceIte, oqIn, h3, Bool.false_eq_true] at ht
    rw [hx, limb_add, oqOut_tops (by omega) hA (by omega), zero_add, hcm] at ht
    exact ht

/-- The states of the leaf hash: block `k` absorbs the padded cells' block `k` into the state
before it. -/
def oqLeafS (P : List E) : ℕ → KeccakState
  | 0 => absorbBlock zeroState (blockBytes (Keccak.inLayout 0) P)
  | k + 1 => absorbBlock (oqLeafS P k) (blockBytes (Keccak.inLayout (k + 1)) (P.drop (17 * (k + 1) / 2)))

theorem oqLeafS_eq (P : List E) (k : ℕ) :
    oqLeafS P k = absorbBlock (chainPrev zeroState (oqLeafS P) k)
      (blockBytes (Keccak.inLayout k) (P.drop (17 * k / 2))) := by
  rcases k with _ | k
  · rfl
  · simp [oqLeafS, chainPrev]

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
`pr` and the leaf's cells `cs` whose bytes are the row's words' bytes, the last block's first two
cells are the digest of the row, `digestHalves (merkleLeafDigest row)` (the leaf of
`openOneWithHash`). -/
theorem oqLeaf_sound {s : Oq} (hs : s.RowShape) {pk : ℕ → ℕ} {pr kL : ℕ} {row : List K} {cs : List E}
    (hA : ∀ a, Stmt.atom a ∈ oqLeafT s pk pr kL → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hcl : cs.length = s.ncells) (hpk : ∀ j < s.ncells, σ (.n (pk j)) = cs.getD j 0)
    (hbytes : cellsBytes cs = row.flatMap K.toBytes) :
    (σ (.n (oqOut s kL (s.B - 1) 0)), σ (.n (oqOut s kL (s.B - 1) 1))) =
      digestHalves (merkleLeafDigest row) := by
  have hL := leafShape_of s hs
  have hB2 := hL.B2
  have hn9 : 9 ≤ s.ncells := by have := hL.mid 0 (by omega); omega
  have hB : 16 * s.ncells / rate + 1 = s.B := rfl
  set P := padCells cs (16 * s.ncells) with hP
  set O := oqLeafS P
  have hcg : ∀ m < s.ncells, cs.getD m 0 = σ (.n (pk m)) := fun m hm => (hpk m hm).symm
  -- the cell a block reads, by where it lies
  have hpos : ∀ k, k + 1 < s.B + 1 → ∀ c < 9, 17 * k / 2 + c < s.ncells ∨
      (17 * k / 2 + c = s.ncells ∧ c ≠ 8 ∧ 17 * k / 2 + c ≠ s.lc) ∨
      (17 * k / 2 + c = s.lc ∧ k + 1 = s.B ∧ c = 8 ∧ s.ncells ≤ s.lc) := by
    intro k hk c hc
    have hlast := hL.last
    have : k + 1 = s.B ∨ k + 1 < s.B := by omega
    rcases this with e | e
    · have : 17 * k / 2 + 8 = s.lc := by simp only [Oq.lc, ← e, Nat.add_sub_cancel]
      omega
    · have := hL.mid k e; omega
  -- the cells a block reads: the state's before it plus the padded cells' block
  have hin : ∀ k < s.B, ∀ c : Fin 13, oqLeafI s pk pr kL σ k c =
      oqLeafO s kL σ k c + if c.val < 9 then (P.drop (17 * k / 2)).getD c 0 else 0 := by
    intro k hk c
    by_cases hc : c.val < 9
    · rw [ite_eq_left hc, show (P.drop (17 * k / 2)).getD c.val 0 = P.getD (17 * k / 2 + c.val) 0 by
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop]]
      have hp := hpos k (by omega) c.val hc
      have hlast : 17 * k / 2 + c.val ≤ s.lc := by have := hL.last; omega
      rw [hP, getD_padCells_leaf hL cs hcl _ hlast]
      rcases k with _ | k
      · simp only [oqLeafI, oqLeafO, hc, ↓reduceIte, zero_add, Nat.mul_zero, Nat.zero_div,
          show c.val < s.ncells by omega, hcg c.val (by omega)]
      · have hxor : ∀ a, Stmt.atom a ∈ oqXorT s pk pr kL (k + 1) c.val → a.Holds rd σ :=
          fun a ha => hA a (mem_oqLeafT (k := k + 1) hk (by
            simp only [oqBlockT, Nat.succ_ne_zero, ↓reduceIte, List.mem_append]
            exact Or.inl (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c.val, List.mem_range.mpr hc,
              rfl⟩, ha⟩)))
        simp only [oqLeafI, oqLeafO, hc, ↓reduceIte]
        rcases hp with h1 | ⟨h2, h8, hl⟩ | ⟨hm, -, h8, hle⟩
        · have := hxor _ (by simp [oqXorT, h1] : Stmt.atom (.add (.n (oqBs kL (k + 1) + c.val))
            (.n (oqOut s kL k c.val)) (.n (pk (17 * (k + 1) / 2 + c.val)))) ∈ _)
          simp only [Atom.Holds] at this
          have h3 : oqTwo s (k + 1) c.val = false := by simp [oqTwo]; omega
          simp only [h1, ↓reduceIte, hcg _ h1, oqIn, h3, Bool.false_eq_true]
          exact this
        · have h3 : oqTwo s (k + 1) c.val = false := by simp [oqTwo]; omega
          have := hxor _ (by simp [oqXorT, h3, show ¬ 17 * (k + 1) / 2 + c.val < s.ncells by omega] :
            Stmt.atom (.add (.n (oqBs kL (k + 1) + c.val)) (.n (oqOut s kL k c.val)) (.n pr)) ∈ _)
          simp only [Atom.Holds] at this
          simp only [h2, lt_self_iff_false, ↓reduceIte, oqIn, h3, Bool.false_eq_true]
          have hne : ¬ s.ncells = s.lc := by omega
          simp only [hne, ↓reduceIte]
          rw [← hpad]
          exact this
        · have h1 : ¬ 17 * (k + 1) / 2 + c.val < s.ncells := by have := hL.last; omega
          have h3 : oqTwo s (k + 1) c.val = true := by
            simp only [oqTwo, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
            have := hL.last
            omega
          have e1 := hxor _ (by simp [oqXorT, h1, h3] :
            Stmt.atom (.const (.n (oqBs kL (k + 1) + c.val))
              (if 17 * (k + 1) / 2 + c.val = s.ncells then oqW81 s else oqW80 s)) ∈ _)
          have e2 := hxor _ (by simp [oqXorT, h1, h3] :
            Stmt.atom (.add (.n (oqBs kL (k + 1) + c.val + 1)) (.n (oqOut s kL k c.val))
              (.n (oqBs kL (k + 1) + c.val))) ∈ _)
          simp only [Atom.Holds] at e1 e2
          simp only [h1, ↓reduceIte, oqIn, h3]
          rw [e2, e1, hm]
          by_cases h5 : s.lc = s.ncells
          · simp [h5]
          · simp [h5]
    · rw [ite_eq_right hc, add_zero]
      rcases k with _ | k
      · simp only [oqLeafI, oqLeafO, hc, ↓reduceIte]
        have := hz (c.val - 9) (by omega)
        rwa [show pr + 1 + (c.val - 9) = pr + (c.val - 8) by omega] at this
      · simp [oqLeafI, oqLeafO, hc]
  -- block `k` absorbs its block into the state before it
  have hwrite : ∀ k < s.B, (∀ c : Fin 13, oqLeafO s kL σ k c =
        cellsOfState (chainPrev zeroState O k) (Keccak.inLayout k) c) →
      ∀ c : Fin 13, c.val < oqOutN s k →
        (((List.range (oqOutN s k)).map fun c ↦ V.n (oqOut s kL k c)).map σ).getD c.val 0 =
          cellsOfState (O k) (oqBlockFlags s k).outOdd c := by
    intro k hk hprev c hc
    obtain ⟨ins, hcells, hv⟩ := oqBlock_keccak hk hA
    have := (hv.out_block (oqBlockFlags_val s k) (S := chainPrev zeroState O k)
      (blk := P.drop (17 * k / 2)) (fun c ↦ by
        rw [hcells, oqBlockFlags_odd, ← hprev c]
        exact hin k hk c)).cell (oqBlockFlags_place s k) c
      (by rw [← keccakOutCount_oqBlockFlags] at hc; exact hc)
    rwa [oqBlockFlags_odd, ← oqLeafS_eq] at this
  -- the states the blocks before the last write
  have hstate : ∀ k, k + 1 < s.B → ∀ c : Fin 13,
      σ (.n (oqOut s kL k c)) = cellsOfState (O k) (Keccak.inLayout (k + 1)) c := by
    intro k
    induction k with
    | zero =>
      intro hk c
      have hN : oqOutN s 0 = 13 := by simp [oqOutN, show ¬ 0 + 1 = s.B by omega]
      have := hwrite 0 (by omega) (fun c ↦ by
        simp [oqLeafO, chainPrev, Value.Keccak.cellsOfState_zero]) c (by rw [hN]; exact c.isLt)
      rw [getD_map_range (by rw [hN]; exact c.isLt)] at this
      simpa [oqBlockFlags, show ¬ 0 + 1 = s.B by omega] using this
    | succ k ih =>
      intro hk c
      have hN : oqOutN s (k + 1) = 13 := by simp [oqOutN, show ¬ k + 1 + 1 = s.B by omega]
      have := hwrite (k + 1) (by omega) (fun c ↦ by
        simp only [oqLeafO, chainPrev, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact ih (by omega) c) c (by rw [hN]; exact c.isLt)
      rw [getD_map_range (by rw [hN]; exact c.isLt)] at this
      simpa [oqBlockFlags, show ¬ k + 1 + 1 = s.B by omega] using this
  -- the last block writes the digest's two cells
  have hlast := hwrite (s.B - 1) (by omega) (fun c ↦ by
    obtain ⟨k, hk⟩ : ∃ k, s.B - 1 = k + 1 := ⟨s.B - 2, by omega⟩
    rw [hk]
    simp only [oqLeafO, chainPrev, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact hstate k (by omega) c)
  have hfo : (oqBlockFlags s (s.B - 1)).outOdd = false := by
    simp [oqBlockFlags, show s.B - 1 + 1 = s.B by omega]
  have hON : oqOutN s (s.B - 1) = 2 := by simp [oqOutN, show s.B - 1 + 1 = s.B by omega]
  have h0 := hlast 0 (by rw [hON]; native_decide)
  have h1 := hlast 1 (by rw [hON]; native_decide)
  rw [getD_map_range (by rw [hON]; omega), hfo] at h0
  rw [getD_map_range (by rw [hON]; omega), hfo] at h1
  -- the chain is Keccak-256 of the row's bytes
  have key := final_chain (cells := cs) (len := 16 * s.ncells) (pre := []) (n := 0) (O := O) rfl
    (by rw [hcl]) (getD_cellsBytes_of_le (by rw [hcl])) (fun k _ ↦ oqLeafS_eq P k)
  simp only [List.nil_append] at key
  rw [List.take_of_length_le (by simp [hcl]), hbytes] at key
  have hBr : 16 * s.ncells / rate = s.B - 1 := by omega
  rw [hBr] at key
  rw [merkleLeafDigest, ← key.2, digestHalves_digestOf]
  exact Prod.ext h0 h1

/-! ## Atoms and the padding run -/

/-- A list literal of atoms. -/
theorem allAtoms_of_forall {ss : List Stmt} (h : ∀ s ∈ ss, ∃ a, s = .atom a) : AllAtoms ss := h

theorem oqPadT_atoms (pr : ℕ) : AllAtoms (oqPadT pr) :=
  allAtoms_of_forall fun x hx => by simp [oqPadT] at hx; rcases hx with h | h | h | h | h <;> exact ⟨_, h⟩

theorem oqXorT_atoms (s : Oq) (pk : ℕ → ℕ) (pr kL k c : ℕ) :
    AllAtoms (oqXorT s pk pr kL k c) := by
  unfold oqXorT
  dsimp only
  split
  · exact allAtoms_cons allAtoms_nil
  · split
    · exact allAtoms_cons (allAtoms_cons allAtoms_nil)
    · exact allAtoms_cons allAtoms_nil

theorem oqBlockT_atoms (s : Oq) (pk : ℕ → ℕ) (pr kL k : ℕ) :
    AllAtoms (oqBlockT s pk pr kL k) := by
  unfold oqBlockT
  split
  · exact allAtoms_cons allAtoms_nil
  · exact allAtoms_append (allAtoms_map_flatten fun _ _ => oqXorT_atoms _ _ _ _ _ _)
      (allAtoms_cons allAtoms_nil)

theorem oqLeafT_atoms (s : Oq) (pk : ℕ → ℕ) (pr kL : ℕ) : AllAtoms (oqLeafT s pk pr kL) :=
  allAtoms_map_flatten fun _ _ => oqBlockT_atoms _ _ _ _ _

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
