/-
  LeanVM.Guest.B1.LeanPcs.HashBytes

  The state a tail leaves is the sponge's: SHAKE256's of the message.
-/

module

public import LeanVM.Guest.B1.LeanPcs.TailRef
public import LeanVM.Guest.LeanPcs.ShakeChain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# A tail's state, as a hash

`lean_pcs_absorb` and a tail absorb the cells of a message in blocks, the padding added as words:
the caller's `pad` at the message's last cell and `0x80` at the last block's last byte. The state
they leave (`tailState`, `B1/LeanPcs/TailRef.lean`) is a sponge's: over cells that hold a message, a
tail whose pad is `0x1F` after it leaves the state of SHAKE256 of the message (`tail_shake`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)

@[expose] public section

/-! ## The padded cells, with any suffix -/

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

/-! ## A tail's state is the sponge's -/

/-- The padding's last byte is `endWord`, in the last block's cell `8`. -/
theorem byteCell_end (odd : Bool) :
    byteCell (rate * ((if odd then 1 else 0) + 1) - 1) 0x80 = endWord odd := by
  cases odd <;> rfl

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
  have hcells : tailCells cs j odd (byteCell M.length sfx) = padCellsWith sfx cs M.length := by
    refine List.ext_getD 0 ?_ fun i hi => ?_
    · rw [padCellsWith, length_xorByte, length_xorByte, List.length_append, List.length_replicate, hread]
      simp only [tailCells, List.length_map, List.length_range]
      omega
    have hi : i < tailOff odd + 9 := by simpa [tailCells] using hi
    rw [getD_tailCells _ _ _ _ hi, padCellsWith_getD _ _ _ (by omega), h16, hB, byteCell_end]
    have e : (rate * ((if odd = true then 1 else 0) + 1) - 1) / 16 = tailOff odd + 8 := by cases odd <;> rfl
    rw [e]
    by_cases hij : i ≤ tailOff odd + j
    · rw [ite_pos' hij]
    · rw [ite_neg' hij, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  rw [tailState, hcells, ← hbytes, absorbChunks_take, hB]
  cases odd <;> rfl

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

/-- **Cells that hold a message, with a byte after it**, hold the message and the byte. -/
theorem cellsBytes_xorByte {cs : List E} {M : Bytes} {c : ℕ} (hc : c < 256)
    (hM : cellsBytes cs = M ++ List.replicate (16 * cs.length - M.length) 0)
    (hlt : M.length < 16 * cs.length) :
    cellsBytes (xorByte cs M.length c) =
      (M ++ [c.toUInt8]) ++ List.replicate (16 * cs.length - (M ++ [c.toUInt8]).length) 0 := by
  apply ext_getD
  · simp only [length_cellsBytes, length_xorByte, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  · intro i hi
    rw [getD_xorByte_byte cs (by omega) (by omega), hM]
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

/-- **A word added to a tail's last cell is a word of its pad.** -/
theorem tailCells_add_last {cs cs' : List E} {j : ℕ} {odd : Bool} {b : E} (pad : E)
    (h : ∀ i ≤ tailOff odd + j, cs'.getD i 0 = cs.getD i 0 + if i = tailOff odd + j then b else 0) :
    tailCells cs' j odd pad = tailCells cs j odd (b + pad) := by
  refine List.map_congr_left fun i _ => ?_
  by_cases hij : i ≤ tailOff odd + j
  · rw [ite_pos' hij, ite_pos' hij, h i hij]
    split
    · rw [add_assoc (cs.getD i 0)]
    · rw [add_zero]
  · rw [ite_neg' hij, ite_neg' hij, ite_neg' (by omega), ite_neg' (by omega)]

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
end LeanVM.Guest.B1.LeanPcs
