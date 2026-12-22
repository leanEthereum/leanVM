/-
  LeanVM.Guest.B1.Pcs.StatementBytes

  A statement's hashed message as cells: the tag, then the claims' hashes two lanes a cell.
-/

module

public import LeanVM.Guest.B1.Pcs.TaggedHash
public import LeanVM.Guest.B1.Pcs.Roles
import Common.Lanes
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# A statement's message cells

`pcs_statement` (`guests/lean_ethereum.py`) hashes the statement tag's two cells, then the `k`
claim hashes' `5 k` lanes, two a cell (`pcs_pack`), the last lane alone in its cell when `k` is
odd and a zero cell after them when `k` is even.

* `hashLanes hashes`: the lanes of `40`-byte hashes, in order (`hashLanes_bytes`: their bytes are
  the hashes'; `hashLanes_words`: as words, the hashes' `digestLanes`).
* `pairCell ls j`: lanes `2 j` and `2 j + 1` of `ls` as a cell, zero past the lanes.
* `statementCells hashes`: the message's cells; **`statement_holdsBytes`**: they hold the padded
  tag and the hashes' bytes.
* `slotCells_eq`: the three cells of a tagged hash and `8` zero bytes, from the cells of its two
  Keccak-256 states.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Digest
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanPcs (h40 tag32 digestOfBytes)

@[expose] public section

/-! ## The hashes' lanes -/

/-- **The lanes of `40`-byte hashes**, five a hash, in order. -/
def hashLanes (hashes : List Bytes) : List UInt64 :=
  hashes.flatMap fun x => (digestOfBytes x).toList

theorem length_hashLanes (hashes : List Bytes) : (hashLanes hashes).length = 5 * hashes.length := by
  induction hashes with
  | nil => rfl
  | cons x xs ih =>
    rw [hashLanes, List.flatMap_cons, List.length_append, Vector.length_toList, ← hashLanes, ih,
      List.length_cons]
    ring

/-- `40` bytes are the bytes of their five lanes. -/
theorem digestBytes_digestOfBytes {x : Bytes} (hx : x.length = 40) :
    (digestOfBytes x).toList.flatMap wordBytes = x := by
  have h := LeanVM.RpmVcv.lanesBytes_ofFn_leLane x 5 hx
  rwa [LeanVM.RpmVcv.lanesBytes, ← Vector.toList_ofFn] at h

/-- **The lanes' bytes are the hashes'.** -/
theorem hashLanes_bytes {hashes : List Bytes} (h : ∀ x ∈ hashes, x.length = 40) :
    (hashLanes hashes).flatMap wordBytes = hashes.flatten := by
  induction hashes with
  | nil => rfl
  | cons x xs ih =>
    rw [hashLanes, List.flatMap_cons, List.flatMap_append, ← hashLanes,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy),
      digestBytes_digestOfBytes (h x List.mem_cons_self), List.flatten_cons]

/-- **The lanes, as words, are the hashes' `digestLanes`**, in order. -/
theorem hashLanes_words (hashes : List Bytes) :
    (hashLanes hashes).map (fun w => ofK (K.ofLane w)) =
      hashes.flatMap fun x => digestLanes (digestOfBytes x) := by
  rw [hashLanes, List.map_flatMap]
  rfl

/-! ## Two lanes a cell -/

/-- **Lanes `2 j` and `2 j + 1` of `ls` as a cell**, a lane past the list zero. -/
def pairCell (ls : List UInt64) (j : ℕ) : E :=
  E.ofLimbs (K.ofLane (ls.getD (2 * j) 0)) (K.ofLane (ls.getD (2 * j + 1) 0)) 0

theorem limb2_pairCell (ls : List UInt64) (j : ℕ) : (pairCell ls j).limb 2 = 0 := rfl

/-- A cell of two lanes holds their bytes. -/
theorem cellBytes_pairCell (ls : List UInt64) (j : ℕ) :
    cellBytes (pairCell ls j) = wordBytes (ls.getD (2 * j) 0) ++
        wordBytes (ls.getD (2 * j + 1) 0) :=
  rfl

/-- The bytes of the first `m` pair cells are those of the first `2 m` lanes. -/
theorem cellsBytes_pairCells (ls : List UInt64) (m : ℕ) :
    cellsBytes ((List.range m).map (pairCell ls)) =
      ((List.range (2 * m)).map fun i => ls.getD i 0).flatMap wordBytes := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, cellsBytes_append, ih,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      List.range_succ, List.range_succ, List.map_append, List.map_append, List.flatMap_append,
      List.flatMap_append]
    simp only [List.map_cons, List.map_nil, cellsBytes_cons, cellsBytes_nil, List.append_nil,
      cellBytes_pairCell, List.flatMap_cons, List.flatMap_nil, List.append_assoc]

/-- The first `n` lanes of a list of at most `n`, a lane past it zero, are the list and zeros. -/
theorem range_getD (ls : List UInt64) {n : ℕ} (h : ls.length ≤ n) :
    ((List.range n).map fun i => ls.getD i 0) = ls ++ List.replicate (n - ls.length) 0 := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range]
  by_cases hi : i < ls.length
  · rw [List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
  · rw [List.getElem_append_right (by omega), List.getElem_replicate, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    rfl

/-! ## The message's cells -/

/-- `PCS_STATEMENT_TAG_0`, `PCS_STATEMENT_TAG_1`: the statement tag's two cells. -/
def statementTagCells : List E :=
  [litField (guest_const% PCS_STATEMENT_TAG_0), litField (guest_const% PCS_STATEMENT_TAG_1)]

/-- The statement tag's cells hold the tag padded to `32` bytes. -/
theorem statementTagCells_bytes : cellsBytes statementTagCells = tag32 statementTag := by
  decide +kernel

theorem statementTagCells_tops : ∀ c ∈ statementTagCells, c.limb 2 = 0 := by
  intro c hc
  simp only [statementTagCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- **The cells of a statement's hashed message**: the tag's two, then the hashes' lanes two a
cell, `5 k / 2 + 1` cells: the last holds the last lane alone when `k` is odd, and is zero when `k`
is even. -/
def statementCells (hashes : List Bytes) : List E :=
  statementTagCells ++ (List.range (5 * hashes.length / 2 + 1)).map (pairCell (hashLanes hashes))

theorem length_statementCells (hashes : List Bytes) :
    (statementCells hashes).length = 5 * hashes.length / 2 + 3 := by
  simp [statementCells, statementTagCells]

theorem statementCells_tops (hashes : List Bytes) : ∀ c ∈ statementCells hashes, c.limb 2 = 0 := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact statementTagCells_tops c h
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
    exact limb2_pairCell _ j

private theorem tag32_length : (tag32 statementTag).length = 32 := by decide +kernel

/-- **A statement's message cells hold the padded tag and the hashes' bytes.** -/
theorem statement_holdsBytes {hashes : List Bytes} (h : ∀ x ∈ hashes, x.length = 40) :
    HoldsBytes (statementCells hashes) (tag32 statementTag ++ hashes.flatten) := by
  have hl := length_hashLanes hashes
  have hfl : hashes.flatten.length = 40 * hashes.length := by
    rw [← hashLanes_bytes h, length_flatMap_wordBytes, hl]; ring
  have hD : (tag32 statementTag ++ hashes.flatten).length = 32 + 40 * hashes.length := by
    rw [List.length_append, tag32_length, hfl]
  rw [HoldsBytes, length_statementCells, hD, statementCells, cellsBytes_append,
    statementTagCells_bytes, cellsBytes_pairCells, range_getD _ (by rw [hl]; omega),
    List.flatMap_append, hashLanes_bytes h, flatMap_wordBytes_replicate_zero, hl, List.append_assoc,
    show 8 * (2 * (5 * hashes.length / 2 + 1) - 5 * hashes.length) =
      16 * (5 * hashes.length / 2 + 3) - (32 + 40 * hashes.length) by omega]

/-! ## The statement's three cells -/

/-- The cells of the bytes of six lanes. -/
theorem cellsOfBytes_lanes (w0 w1 w2 w3 w4 w5 : UInt64) :
    LeanVM.Guest.Prover.cellsOfBytes ([w0, w1, w2, w3, w4, w5].flatMap wordBytes) =
      [E.ofLimbs (K.ofLane w0) (K.ofLane w1) 0, E.ofLimbs (K.ofLane w2) (K.ofLane w3) 0,
        E.ofLimbs (K.ofLane w4) (K.ofLane w5) 0] := by
  have hl : ([w0, w1, w2, w3, w4, w5].flatMap wordBytes).length = 48 := by
    rw [length_flatMap_wordBytes]; rfl
  have hd : ∀ i, ([w0, w1, w2, w3, w4, w5].flatMap wordBytes).drop (16 * i) =
      ([w0, w1, w2, w3, w4, w5].drop (2 * i)).flatMap wordBytes := fun i => by
    rw [show 16 * i = 8 * (2 * i) by ring, drop_flatMap_wordBytes]
  simp only [LeanVM.Guest.Prover.cellsOfBytes, hl, List.range_succ, List.range_zero,
      List.nil_append,
    List.map_append, List.map_cons, List.map_nil, LeanVM.Guest.Prover.cellOfBytes, hd,
    littleEndianLane_flatMap_wordBytes]
  rfl

/-- **The three cells of a statement**, the tagged hash of `x` and `8` zero bytes, from the cells
of Keccak-256's states of the padded tag, `x` and each counter byte: the first's cells `0` and `1`,
and the low limb of the second's cell `0`. -/
theorem slotCells_eq (tag x : Bytes) :
    LeanVM.Guest.Prover.cellsOfBytes (h40 tag x ++ List.replicate 8 0) =
      [cellN (spongeState 0x01 (tag32 tag ++ x ++ [0])) false 0,
        cellN (spongeState 0x01 (tag32 tag ++ x ++ [0])) false 1,
        ofK ((cellN (spongeState 0x01 (tag32 tag ++ x ++ [1])) false 0).limb 0)] := by
  rw [LeanPcs.h40_eq, keccak256_eq_spongeState, keccak256_eq_spongeState,
    LeanPcs.digestBytes_digestOf, LeanPcs.digestBytes_digestOf, LeanPcs.take_flatMap_wordBytes]
  generalize spongeState 0x01 (tag32 tag ++ x ++ [0]) = A
  generalize spongeState 0x01 (tag32 tag ++ x ++ [1]) = B
  have e : [Keccak.lane A 0, Keccak.lane A 1, Keccak.lane A 2, Keccak.lane A 3].flatMap wordBytes ++
      wordBytes (Keccak.lane B 0) ++ List.replicate 8 0 = [Keccak.lane A 0, Keccak.lane A 1,
        Keccak.lane A 2, Keccak.lane A 3, Keccak.lane B 0, 0].flatMap wordBytes := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  rw [e, cellsOfBytes_lanes, ofK_eq_ofLimbs]
  rfl

end
end LeanVM.Guest.B1.Pcs
