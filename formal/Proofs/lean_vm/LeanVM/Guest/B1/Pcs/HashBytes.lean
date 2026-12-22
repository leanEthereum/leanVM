/-
  LeanVM.Guest.B1.Pcs.HashBytes

  The state a tail leaves is the sponge's: Keccak-256 of the message and a counter byte, and
  SHAKE256-320 of the message.
-/

module

public import LeanVM.Guest.B1.Pcs.TailRef
public import LeanVM.Guest.Pcs.ShakeChain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A tail's state, as a hash

`pcs_absorb` and a tail absorb the cells of a message in blocks, the padding added as words: the
caller's `pad` at the message's last cell and `0x80` at the last block's last byte. This module
reads the state they leave (`tailState`, `B1/Pcs/TailRef.lean`) as a sponge's.

* `padCellsWith sfx cells len`: `padCells` (`Value/KeccakSponge.lean`) with any byte `sfx` after
  the message, `0x1F` for SHAKE256; `padCellsWith_bytes`, `padCellsWith_getD`: its bytes are the
  padded message (`padBytesWith`), and its cells the message's plus the padding's words.
* `absorbBlock_congr`: a block's permutation reads its cells where its layout holds lanes.
* **`tailState_eq_absorbChunks`**: over cells that hold a message `M`, a tail with the pad
  `byteCell M.length sfx` leaves `absorbChunks` of the padded message.
* `tailState_counter`: a counter byte in the pad is a byte of the message.
* **`tail_keccak`**, **`tail_shake`**: after the pairs, a tail leaves the state of Keccak-256 of the
  cells' message and a counter byte `0` or `1`, or of SHAKE256 of the message (`spongeState`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1.Digest LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)

@[expose] public section

/-! ## The padded cells, with any suffix -/

/-- **The cells a sponge absorbs for a message of `len` bytes followed by the byte `sfx`**: the
cells zero-extended to the last block's, `sfx` XORed into byte `len` and `0x80` into the last
block's last byte. `padCells` is at `sfx = 1`. -/
def padCellsWith (sfx : ℕ) (cells : List E) (len : ℕ) : List E :=
  xorByte (xorByte (cells ++ List.replicate (padRead len - cells.length) 0) len sfx)
    (rate * (len / rate + 1) - 1) 0x80

/-- **A byte below `32`, or `0x80`, in a cell is where `byteCell` puts it**: the counter bytes, the
paddings' `0x01`, `0x1F` and `0x80`, and an out-of-domain coordinate's index. -/
theorem cellByte_byteCell {v : ℕ} (hv : v < 32 ∨ v = 0x80) {p b : ℕ} (hp : p < 16) (hb : b < 16) :
    cellByte (byteCell p v) b = if b = p then v.toUInt8 else 0 := by
  have h : ∀ v ∈ 0x80 :: List.range 32, ∀ p, p < 16 → ∀ b, b < 16 →
      cellByte (byteCell p v) b = if b = p then v.toUInt8 else 0 := by decide +kernel
  refine h v ?_ p hp b hb
  rcases hv with hv | rfl
  · exact List.mem_cons_of_mem _ (List.mem_range.mpr hv)
  · exact List.mem_cons_self

/-- `xorByte` of such a byte: byte `j` gains `v` exactly at `j = pos`. -/
theorem getD_xorByte_byte (cs : List E) {pos v : ℕ} (hv : v < 32 ∨ v = 0x80)
    (hpos : pos / 16 < cs.length) (j : ℕ) :
    (cellsBytes (xorByte cs pos v)).getD j 0 =
      (cellsBytes cs).getD j 0 ^^^ if j = pos then v.toUInt8 else 0 := by
  rw [getD_xorByte cs v hpos, ← byteCell_mod,
    cellByte_byteCell hv (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))]
  congr 1
  by_cases h : j = pos
  · simp [h]
  · have : ¬ (j / 16 = pos / 16 ∧ j % 16 = pos % 16) := fun ⟨h1, h2⟩ ↦ h (by omega)
    by_cases h1 : j / 16 = pos / 16
    · simp [h, h1, show ¬ j % 16 = pos % 16 from fun h2 ↦ this ⟨h1, h2⟩]
    · simp [h, h1]

/-- **The padded cells hold the padded message**: for `len ≤ 16 n` bytes of `n` cells whose bytes
past `len` are zero, the first `136 (len / 136 + 1)` bytes of `padCellsWith sfx cells len` are
`padBytesWith sfx` of the message. -/
theorem padCellsWith_bytes {sfx : ℕ} (hs : sfx = 1 ∨ sfx = 0x1F) (cells : List E) (len : ℕ)
    (hlen : len ≤ 16 * cells.length) (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0) :
    (cellsBytes (padCellsWith sfx cells len)).take (rate * (len / rate + 1)) =
      padBytesWith sfx.toUInt8 ((cellsBytes cells).take len) := by
  set ext := cells ++ List.replicate (padRead len - cells.length) 0 with hext
  have hextl : ext.length = max cells.length (padRead len) := by
    simp [hext]; omega
  have hread : rate * (len / rate + 1) ≤ 16 * padRead len := by
    simp only [padRead, rate]; omega
  have hlast : (rate * (len / rate + 1) - 1) / 16 < padRead len := by
    simp only [padRead, rate]; omega
  have hdata : ((cellsBytes cells).take len).length = len := by simp; omega
  have hextb : ∀ j, (cellsBytes ext).getD j 0 = ((cellsBytes cells).take len).getD j 0 := by
    intro j
    have h1 : (cellsBytes ext).getD j 0 = (cellsBytes cells).getD j 0 := by
      rw [hext, cellsBytes_append, cellsBytes_replicate_zero]
      by_cases hj' : j < 16 * cells.length
      · exact getD_append_left' (by simpa using hj')
      · rw [getD_append_right' (by simp; omega), getD_of_length_le (l := cellsBytes cells)
          (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
    rw [h1, List.getD_eq_getElem?_getD (l := List.take _ _), List.getElem?_take]
    by_cases hj : j < len
    · rw [ite_eq_left hj, List.getD_eq_getElem?_getD]
    · rw [ite_eq_right hj, Option.getD_none, hz j (by omega)]
  apply ext_getD
  · rw [length_padBytesWith, hdata, List.length_take, length_cellsBytes, padCellsWith,
      length_xorByte, length_xorByte, hextl]
    simp only [rate] at *
    omega
  · intro j hj
    rw [List.length_take] at hj
    have hj : j < rate * (len / rate + 1) := lt_of_lt_of_le hj (min_le_left _ _)
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj,
      ← List.getD_eq_getElem?_getD, getD_padBytesWith _ _ (by rw [hdata]; exact hj), hdata,
      padCellsWith,
      getD_xorByte_byte _ (Or.inr rfl) (by rw [length_xorByte, hextl]; omega),
      getD_xorByte_byte _ (Or.inl (by rcases hs with rfl | rfl <;> decide))
        (by rw [hextl]; simp only [padRead, rate] at *; omega), hextb]
    rfl

/-- Cell `i` of the padded cells: the cell, plus the padding bytes it holds. -/
theorem padCellsWith_getD (sfx : ℕ) (cells : List E) (len : ℕ) {i : ℕ} (hi : i < padRead len) :
    (padCellsWith sfx cells len).getD i 0 = cells.getD i 0 +
      (if i = len / 16 then byteCell len sfx else 0) +
      (if i = (rate * (len / rate + 1) - 1) / 16 then
        byteCell (rate * (len / rate + 1) - 1) 0x80 else 0) := by
  have hlen : i < (cells ++ List.replicate (padRead len - cells.length) 0).length := by
    rw [List.length_append, List.length_replicate]; omega
  have hbase : (cells ++ List.replicate (padRead len - cells.length) 0).getD i 0 =
      cells.getD i 0 := by
    rcases Nat.lt_or_ge i cells.length with h | h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getD_eq_getElem?_getD]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, List.getElem?_replicate,
        ite_pos' (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  unfold padCellsWith xorByte
  rw [getD_modify' _ _ _ _ _ (by rw [List.length_modify]; exact hlen),
    getD_modify' _ _ _ _ _ hlen, hbase]
  by_cases h1 : len / 16 = i <;> by_cases h2 : (rate * (len / rate + 1) - 1) / 16 = i
  · rw [ite_pos' h2, ite_pos' h1, ite_pos' h1.symm, ite_pos' h2.symm]
  · rw [ite_neg' h2, ite_pos' h1, ite_pos' h1.symm, ite_neg' (Ne.symm h2), add_zero]
  · rw [ite_pos' h2, ite_neg' h1, ite_neg' (Ne.symm h1), ite_pos' h2.symm, add_zero]
  · rw [ite_neg' h2, ite_neg' h1, ite_neg' (Ne.symm h1), ite_neg' (Ne.symm h2), add_zero,
      add_zero]

/-! ## A block reads its cells where its layout holds lanes -/

/-- **A block's permutation depends on its cells' limbs that hold lanes.** -/
theorem absorbBlock_congr (S : KeccakState) (odd : Bool) {blk blk' : List E}
    (h : ∀ l < 17, (blk.getD (laneCellIdx odd l) 0).limb (laneLimb odd l) =
      (blk'.getD (laneCellIdx odd l) 0).limb (laneLimb odd l)) :
    absorbBlock S (blockBytes odd blk) = absorbBlock S (blockBytes odd blk') := by
  rw [absorbBlock_eq, absorbBlock_eq]
  refine congrArg keccakF1600 (congrArg Vector.ofFn (funext fun i ↦ ?_))
  split
  · rename_i hi
    rw [leLane_blockBytes odd blk hi, leLane_blockBytes odd blk' hi, h i hi]
  · rfl

/-- A block's permutation depends on its nine cells. -/
theorem absorbBlock_congr_cells (S : KeccakState) (odd : Bool) {blk blk' : List E}
    (h : ∀ c < 9, blk.getD c 0 = blk'.getD c 0) :
    absorbBlock S (blockBytes odd blk) = absorbBlock S (blockBytes odd blk') :=
  absorbBlock_congr S odd fun l hl => by rw [h _ (laneCellIdx_lt_nine odd hl)]

/-- In the even layout, a block's permutation reads its cell `8` at its low limb. -/
theorem absorbBlock_congr_even (S : KeccakState) {blk blk' : List E}
    (h : ∀ c < 8, blk.getD c 0 = blk'.getD c 0)
    (h8 : (blk.getD 8 0).limb 0 = (blk'.getD 8 0).limb 0) :
    absorbBlock S (blockBytes false blk) = absorbBlock S (blockBytes false blk') :=
  absorbBlock_congr S false fun l hl => by
    by_cases h16 : l = 16
    · subst h16
      exact h8
    · have hc : laneCellIdx false l < 8 := by
        simp only [laneCellIdx, Bool.false_eq_true, false_or, show ¬ 17 ≤ l by omega, ↓reduceIte]
        omega
      rw [h _ hc]

/-! ## A tail's state is the sponge's -/

/-- The padding's last byte is `endWord`, in the last block's cell `8`. -/
theorem byteCell_end (odd : Bool) :
    byteCell (rate * ((if odd then 1 else 0) + 1) - 1) 0x80 = endWord odd := by
  cases odd <;> rfl

/-- `byteCell` of a position in a cell's high half has a zero low limb. -/
theorem limb0_byteCell {pos : ℕ} (v : ℕ) (h : 8 ≤ pos % 16) : (byteCell pos v).limb 0 = 0 := by
  rw [byteCell, ite_neg' (by omega)]
  rfl

/-- The bytes of the first `k` blocks of two absorptions agree when their first `136 k` bytes
do. -/
theorem absorbChunks_congr (n : ℕ) (S : KeccakState) {bs cs : List UInt8}
    (h : bs.take (rate * n) = cs.take (rate * n)) : absorbChunks n S bs = absorbChunks n S cs := by
  rw [← absorbChunks_take n S bs, h, absorbChunks_take]

/-- One block absorbed. -/
theorem absorbChunks_one (S : KeccakState) (bs : List UInt8) :
    absorbChunks 1 S bs = absorbBlock S bs := absorbBlock_take S bs

/-- Two blocks absorbed. -/
theorem absorbChunks_two (S : KeccakState) (bs : List UInt8) :
    absorbChunks 2 S bs = absorbBlock (absorbBlock S bs) (bs.drop rate) := by
  simp only [absorbChunks, absorbBlock_take]

/-- A tail's state from the state before its last block and the last block's nine cells. -/
theorem tailState_congr {S : KeccakState} {cs cs' : List E} {j : ℕ} {odd : Bool} {pad pad' : E}
    (hpre : preState S cs odd = preState S cs' odd)
    (hlast : ∀ i < 9, (lastCells (cs.drop (tailOff odd)) j odd pad).getD i 0 =
      (lastCells (cs'.drop (tailOff odd)) j odd pad').getD i 0) :
    tailState S cs j odd pad = tailState S cs' j odd pad' := by
  unfold tailState
  exact (absorbBlock_congr_cells (preState S cs odd) odd hlast).trans
    (congrArg (fun Q => absorbBlock Q
      (blockBytes odd (lastCells (cs'.drop (tailOff odd)) j odd pad'))) hpre)

/-- Entry `c` of a list past its first `k`. -/
theorem getD_drop' (l : List E) (k c : ℕ) : (l.drop k).getD c 0 = l.getD (k + c) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-- **Over cells that hold a message `M`, a tail with the pad `byteCell M.length sfx` leaves the
sponge's state**: `absorbChunks` of the message padded after the byte `sfx`. -/
theorem tailState_eq_absorbChunks {sfx : ℕ} (hs : sfx = 1 ∨ sfx = 0x1F) (S : KeccakState)
    {cs : List E} {M : Bytes} {j : ℕ} {odd : Bool} (hj : j ≤ 8)
    (hl : cs.length = tailOff odd + j + 1)
    (hM : cellsBytes cs = M ++ List.replicate (16 * cs.length - M.length) 0)
    (h16 : M.length / 16 = tailOff odd + j) (hB : M.length / rate = if odd then 1 else 0) :
    tailState S cs j odd (byteCell M.length sfx) =
      absorbChunks (M.length / rate + 1) S (padBytesWith sfx.toUInt8 M) := by
  have hMl : M.length ≤ 16 * cs.length := by omega
  have htake : (cellsBytes cs).take M.length = M := by rw [hM, List.take_left]
  have hz : ∀ i, M.length ≤ i → (cellsBytes cs).getD i 0 = 0 := fun i hi => by
    rw [hM, getD_append_right' hi, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  have hbytes := padCellsWith_bytes hs cs M.length hMl hz
  rw [htake] at hbytes
  have hread : padRead M.length = tailOff odd + 9 := by
    rw [padRead, hB]; cases odd <;> rfl
  -- The last block's nine cells are the padded cells'.
  have hlast : ∀ c < 9, (lastCells (cs.drop (tailOff odd)) j odd (byteCell M.length sfx)).getD c 0 =
      ((padCellsWith sfx cs M.length).drop (tailOff odd)).getD c 0 := fun c hc => by
    rw [getD_lastCells _ _ _ _ hc, getD_drop', getD_drop', padCellsWith_getD _ _ _ (by omega), h16,
      hB, byteCell_end]
    have e1 : (tailOff odd + c = tailOff odd + j) ↔ c = j := by omega
    have e2 :
        (tailOff odd + c = (rate * ((if odd = true then 1 else 0) + 1) - 1) / 16) ↔ c = 8 := by
      cases odd <;> first | (simp [tailOff, rate]; omega) | simp [tailOff, rate]
    simp only [e1, e2]
    by_cases hcj : c ≤ j
    · rw [ite_pos' hcj]
    · rw [ite_neg' hcj, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  unfold tailState
  rw [absorbBlock_congr_cells _ odd hlast, ← hbytes, absorbChunks_take]
  generalize hP : padCellsWith sfx cs M.length = P at hlast ⊢
  cases odd with
  | false =>
    have hB' : M.length / rate = 0 := by simpa using hB
    rw [hB', Nat.zero_add, absorbChunks_one]
    simp only [preState, tailOff, blockBytes, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
  | true =>
    have hB' : M.length / rate = 1 := by simpa using hB
    have h16' : M.length / 16 = 8 + j := by simpa [tailOff] using h16
    have hpre : preState S cs true = absorbBlock S (cellsBytes P) := by
      have h := absorbBlock_congr_even S (blk := cs) (blk' := P) (fun c hc => by
          rw [← hP, padCellsWith_getD _ _ _ (by rw [hread]; simp only [tailOff, ↓reduceIte]; omega),
            h16', hB', ite_neg' (by omega), ite_neg' (by simp only [rate]; omega), add_zero,
            add_zero]) (by
          rw [← hP, padCellsWith_getD _ _ _ (by rw [hread]; simp only [tailOff, ↓reduceIte]; omega),
            h16', hB', ite_neg' (show ¬ 8 = (rate * (1 + 1) - 1) / 16 by decide), add_zero,
            limb_add]
          by_cases h8 : 8 = 8 + j
          · rw [ite_pos' h8, limb0_byteCell _ (by simp only [rate] at hB'; omega), add_zero]
          · rw [ite_neg' h8, limb_zero, add_zero])
      simpa only [preState, blockBytes, Bool.false_eq_true, ↓reduceIte] using h
    have hb : blockBytes true (P.drop (tailOff true)) = (cellsBytes P).drop rate := by
      simp only [blockBytes, tailOff, ↓reduceIte, cellsBytes_drop, List.drop_drop]
      rfl
    rw [hB', hpre, hb, absorbChunks_two]

/-- **A counter byte in the pad is a byte of the message**: a tail with the pad
`byteCell D c + byteCell (D + 1) 1` leaves what it leaves over the cells with `c` at byte `D`, with
the pad `byteCell (D + 1) 1`. -/
theorem tailState_counter (S : KeccakState) {cs : List E} {j : ℕ} {odd : Bool} (c D : ℕ)
    (hl : cs.length = tailOff odd + j + 1) (hD : D / 16 = tailOff odd + j)
    (hodd : odd = true → 136 ≤ D) :
    tailState S cs j odd (byteCell D c + byteCell (D + 1) 1) =
      tailState S (xorByte cs D c) j odd (byteCell (D + 1) 1) := by
  have hget : ∀ i, (xorByte cs D c).getD i 0 =
      cs.getD i 0 + if i = tailOff odd + j then byteCell D c else 0 := fun i => by
    rw [xorByte, hD]
    by_cases hi : i < cs.length
    · rw [getD_modify' _ _ _ _ _ hi]
      by_cases h : tailOff odd + j = i
      · rw [ite_pos' h, ite_pos' h.symm]
      · rw [ite_neg' h, ite_neg' (Ne.symm h), add_zero]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        ite_neg' (by omega)]
      rfl
  refine tailState_congr ?_ fun i hi => ?_
  · cases odd with
    | false => simp only [preState]
    | true =>
      have h := absorbBlock_congr_even S (blk := cs) (blk' := xorByte cs D c) (fun i hi => by
          rw [hget, ite_neg' (by simp only [tailOff, ↓reduceIte]; omega), add_zero]) (by
          rw [hget, limb_add]
          by_cases h8 : 8 = tailOff true + j
          · have := hodd rfl
            rw [ite_pos' h8,
              limb0_byteCell _ (by simp only [tailOff, ↓reduceIte] at hD h8; omega), add_zero]
          · rw [ite_neg' h8, limb_zero, add_zero])
      simpa only [preState] using h
  · rw [getD_lastCells _ _ _ _ hi, getD_lastCells _ _ _ _ hi, getD_drop', getD_drop', hget]
    have e1 : (tailOff odd + i = tailOff odd + j) ↔ i = j := by omega
    simp only [e1]
    by_cases hij : i = j
    · subst hij
      simp only [le_refl, ↓reduceIte]
      ring
    · simp only [hij, ↓reduceIte, add_zero]

/-! ## After the pairs -/

/-- **The state of a sponge of rate `136`** after the message `data` followed by the byte `sfx`:
Keccak-256's at `0x01`, SHAKE256's at `0x1F`. -/
def spongeState (sfx : UInt8) (data : Bytes) : KeccakState :=
  absorbChunks (data.length / rate + 1) zeroState (padBytesWith sfx data)

/-- Keccak-256 is the digest of its sponge's state. -/
theorem keccak256_eq_spongeState (data : Bytes) :
    keccak256 data = digestOf (spongeState 0x01 data) :=
  keccak256_eq_absorbChunks data

/-- SHAKE256-320 is the first five lanes of its sponge's state. -/
theorem shake256_320_eq_spongeState (data : Bytes) :
    LeanPcs.shake256_320 data = LeanPcs.digest320Of (spongeState 0x1F data) :=
  LeanPcs.shake256_320_eq_absorbChunks data

/-- **A tail after `p` pairs of whole blocks `pre` leaves the sponge's state** of `pre` and the
message `M` its cells hold. -/
theorem tail_absorb {sfx : ℕ} (hs : sfx = 1 ∨ sfx = 0x1F) {pre : Bytes} {cs : List E} {M : Bytes}
    {p j : ℕ} {odd : Bool} (hj : j ≤ 8) (hpre : pre.length = rate * (2 * p))
    (hl : cs.length = tailOff odd + j + 1)
    (hM : cellsBytes cs = M ++ List.replicate (16 * cs.length - M.length) 0)
    (h16 : M.length / 16 = tailOff odd + j) (hB : M.length / rate = if odd then 1 else 0) :
    tailState (absorbChunks (2 * p) zeroState pre) cs j odd (byteCell M.length sfx) =
      spongeState sfx.toUInt8 (pre ++ M) := by
  have hlen : (pre ++ M).length / rate + 1 = 2 * p + (M.length / rate + 1) := by
    rw [List.length_append, hpre]
    simp only [rate]
    omega
  rw [tailState_eq_absorbChunks hs _ hj hl hM h16 hB, spongeState,
    padBytesWith_append _ pre M (2 * p) hpre, hlen, absorbChunks_append _ _ _ _ _ hpre]

/-- `byteCell` reads its position within its cell. -/
theorem byteCell_congr {a b : ℕ} (v : ℕ) (h : a % 16 = b % 16) : byteCell a v = byteCell b v := by
  rw [← byteCell_mod a, ← byteCell_mod b, h]

/-- **Cells that hold a message, with a byte below `32` after it**, hold the message and the
byte. -/
theorem cellsBytes_xorByte {cs : List E} {M : Bytes} {c : ℕ} (hc : c < 32)
    (hM : cellsBytes cs = M ++ List.replicate (16 * cs.length - M.length) 0)
    (hlt : M.length < 16 * cs.length) :
    cellsBytes (xorByte cs M.length c) =
      (M ++ [c.toUInt8]) ++ List.replicate (16 * cs.length - (M ++ [c.toUInt8]).length) 0 := by
  apply ext_getD
  · simp only [length_cellsBytes, length_xorByte, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  · intro i hi
    rw [getD_xorByte_byte cs (Or.inl hc) (by omega), hM]
    rcases Nat.lt_trichotomy i M.length with h | h | h
    · rw [getD_append_left' h, List.append_assoc, getD_append_left' h, ite_neg' (by omega),
        UInt8.xor_zero]
    · subst h
      rw [getD_append_right' le_rfl, getD_append_left' (by simp), getD_append_right' le_rfl,
        ite_pos' rfl, Nat.sub_self, List.getD_eq_getElem?_getD, List.getElem?_replicate,
        ite_pos' (by omega)]
      simp
    · rw [getD_append_right' h.le, getD_append_right' (by simp; omega), ite_neg' (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_replicate, List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      simp only [length_cellsBytes, length_xorByte] at hi
      rw [ite_pos' (by omega), ite_pos' (by simp; omega)]
      rfl

/-- The cells after the pairs hold the message after the pairs' bytes. -/
theorem cellsBytes_drop_pairs {cells : List E} {data : Bytes} {p : ℕ}
    (hdata : cellsBytes cells = data ++ List.replicate (16 * cells.length - data.length) 0)
    (hq : rate * (2 * p) ≤ data.length) (hle : data.length ≤ 16 * cells.length) :
    cellsBytes (cells.take (17 * p)) = data.take (rate * (2 * p)) ∧
      cellsBytes (cells.drop (17 * p)) = data.drop (rate * (2 * p)) ++
        List.replicate
            (16 * (cells.drop (17 * p)).length - (data.drop (rate * (2 * p))).length) 0 := by
  have e : 16 * (17 * p) = rate * (2 * p) := by simp only [rate]; ring
  refine ⟨by rw [cellsBytes_take, e, hdata, List.take_append_of_le_length hq], ?_⟩
  rw [cellsBytes_drop, e, hdata, List.drop_append_of_le_length hq, List.length_drop,
    List.length_drop]
  congr 2
  simp only [rate] at *
  omega

/-- **A tail's Keccak-256.** After `p` pairs, over cells that hold the message `data` then zeros,
a tail whose pad is the counter byte `c`, `0` or `1`, after the message and `0x01` after it leaves
the state of Keccak-256 of `data` and the byte `c`: where the counter is not the last byte of a
block, and it and the `0x01` are in the message's last cell. -/
theorem tail_keccak {cells : List E} {data : Bytes} {p j : ℕ} {odd : Bool} {c : ℕ}
    (hc : c = 0 ∨ c = 1) (hj : j ≤ 8) (hl : cells.length = 17 * p + tailOff odd + j + 1)
    (hdata : cellsBytes cells = data ++ List.replicate (16 * cells.length - data.length) 0)
    (hlo : 16 * (17 * p + tailOff odd + j) ≤ data.length)
    (h16 : (data.length + 1) / 16 = 17 * p + tailOff odd + j)
    (hB : data.length / rate = 2 * p + if odd then 1 else 0)
    (hB1 : (data.length + 1) / rate = 2 * p + if odd then 1 else 0) :
    tailState (absorbChunks (2 * p) zeroState (cellsBytes (cells.take (17 * p))))
      (cells.drop (17 * p)) j odd (byteCell data.length c + byteCell (data.length + 1) 1) =
        spongeState 0x01 (data ++ [c.toUInt8]) := by
  have hq : rate * (2 * p) ≤ data.length := by
    simp only [rate] at *
    omega
  have hD16 : data.length < 16 * cells.length := by omega
  obtain ⟨hpre, hcs⟩ := cellsBytes_drop_pairs hdata hq hD16.le
  set cs := cells.drop (17 * p) with hcsd
  set M0 := data.drop (rate * (2 * p)) with hM0
  have hcl : cs.length = tailOff odd + j + 1 := by rw [hcsd, List.length_drop, hl]; omega
  have hM0l : M0.length = data.length - rate * (2 * p) := by rw [hM0, List.length_drop]
  have hr : rate * (2 * p) = 16 * (17 * p) := by simp only [rate]; ring
  have hoddv : (if odd then 1 else 0) ≤ 1 := by cases odd <;> simp
  have hM16 : M0.length / 16 = tailOff odd + j := by
    rw [hM0l, hr]
    omega
  have hprel : (data.take (rate * (2 * p))).length = rate * (2 * p) := by
    rw [List.length_take]; exact min_eq_left hq
  have hodd : odd = true → 136 ≤ M0.length := fun ho => by
    rw [ho] at hB
    simp only [rate, ↓reduceIte] at *
    omega
  rw [byteCell_congr c (show data.length % 16 = M0.length % 16 by rw [hM0l, hr]; omega),
    byteCell_congr 1 (show (data.length + 1) % 16 = (M0.length + 1) % 16 by rw [hM0l, hr]; omega),
    tailState_counter _ c M0.length hcl hM16 hodd, hpre]
  have hx := cellsBytes_xorByte (c := c) (by rcases hc with rfl | rfl <;> decide) hcs
    (by rw [hcl]; omega)
  have hml : (M0 ++ [c.toUInt8]).length = M0.length + 1 := by simp
  rw [← length_xorByte cs M0.length c] at hx hcl
  have hBm : (M0 ++ [c.toUInt8]).length / rate = if odd then 1 else 0 := by
    rw [hml, hM0l]
    simp only [rate] at *
    omega
  have hm16 : (M0 ++ [c.toUInt8]).length / 16 = tailOff odd + j := by
    rw [hml, hM0l, hr]
    omega
  rw [← hml, tail_absorb (Or.inl rfl) hj hprel hcl hx hm16 hBm, ← List.append_assoc,
    List.take_append_drop]
  rfl

/-- **A tail's SHAKE256-320.** After `p` pairs, over cells that hold the message `data` then zeros,
a tail whose pad is `0x1F` after the message leaves the state of SHAKE256 of `data`. -/
theorem tail_shake {cells : List E} {data : Bytes} {p j : ℕ} {odd : Bool} (hj : j ≤ 8)
    (hl : cells.length = 17 * p + tailOff odd + j + 1)
    (hdata : cellsBytes cells = data ++ List.replicate (16 * cells.length - data.length) 0)
    (h16 : data.length / 16 = 17 * p + tailOff odd + j)
    (hB : data.length / rate = 2 * p + if odd then 1 else 0) :
    tailState (absorbChunks (2 * p) zeroState (cellsBytes (cells.take (17 * p))))
      (cells.drop (17 * p)) j odd (byteCell data.length 0x1F) = spongeState 0x1F data := by
  have hq : rate * (2 * p) ≤ data.length := by
    simp only [rate] at *
    omega
  obtain ⟨hpre, hcs⟩ := cellsBytes_drop_pairs hdata hq (by omega)
  set cs := cells.drop (17 * p) with hcsd
  set M0 := data.drop (rate * (2 * p)) with hM0
  have hcl : cs.length = tailOff odd + j + 1 := by rw [hcsd, List.length_drop, hl]; omega
  have hM0l : M0.length = data.length - rate * (2 * p) := by rw [hM0, List.length_drop]
  have hr : rate * (2 * p) = 16 * (17 * p) := by simp only [rate]; ring
  have hM16 : M0.length / 16 = tailOff odd + j := by
    rw [hM0l, hr]
    omega
  have hprel : (data.take (rate * (2 * p))).length = rate * (2 * p) := by
    rw [List.length_take]; exact min_eq_left hq
  have hBm : M0.length / rate = if odd then 1 else 0 := by
    rw [hM0l]
    simp only [rate] at *
    omega
  rw [byteCell_congr 0x1F (show data.length % 16 = M0.length % 16 by rw [hM0l, hr]; omega), hpre,
    tail_absorb (Or.inr rfl) hj hprel hcl hcs hM16 hBm, List.take_append_drop]
  rfl

end
end LeanVM.Guest.B1.Pcs
