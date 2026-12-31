/-
  LeanVM.Guest.B1.LeanPcs.TaggedHash

  `lean_pcs_shake` on cells that hold a message: the SHAKE256 state of the message.
-/

module

public import LeanVM.Guest.B1.LeanPcs.HashFns
public import LeanVM.Guest.B1.LeanPcs.HashShape
public import LeanVM.Guest.LeanPcs.Hashes
import LeanVM.Core.Value.Tower
import LeanVM.Protocol.KeccakHash
import Mathlib.Data.List.GetD

/-!
# The hash of cells that hold a message

`lean_pcs_shake` hashes whatever cells it is given, with whatever pad. On cells that hold a message
then zeros (`HoldsBytes`), at a shape of the message's length (`ShakeShapeOk`) and with the pad of
that length, it returns the first three cells of SHAKE256's state of the message
(`lean_pcs_shake_sponge`), which hold the digest's five words (`shake256_320_cells`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Digest
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The cells hold the message `data`**, then zeros. -/
def HoldsBytes (cells : List E) (data : Bytes) : Prop :=
  cellsBytes cells = data ++ List.replicate (16 * cells.length - data.length) 0

/-- Cells after cells, each holding a message whole, hold the two messages. -/
theorem HoldsBytes.append {c1 c2 : List E} {d1 d2 : Bytes} (h1 : cellsBytes c1 = d1)
    (h2 : HoldsBytes c2 d2) (hl : d2.length ≤ 16 * c2.length) :
    HoldsBytes (c1 ++ c2) (d1 ++ d2) := by
  have e : 16 * (c1 ++ c2).length - (d1 ++ d2).length = 16 * c2.length - d2.length := by
    rw [List.length_append, List.length_append, ← h1, length_cellsBytes]
    omega
  rw [HoldsBytes, cellsBytes_append, h1, h2, e, List.append_assoc]

/-! ## Top limbs -/

/-- A byte's cell has a zero top limb. -/
theorem limb2_byteCell (pos v : ℕ) : (byteCell pos v).limb 2 = 0 := by
  unfold byteCell
  split <;> rfl

theorem limb2_endWord (odd : Bool) : (endWord odd).limb 2 = 0 := by cases odd <;> rfl

/-- **Cells and a pad with zero top limbs give a tail what it asks**, with zero high halves where the message ends in the
middle of the last block's cell `8`. -/
theorem tailTops_of {cs : List E} (hc : ∀ c ∈ cs, c.limb 2 = 0) {pad : E} (hp : pad.limb 2 = 0) {j : ℕ} (hj : j ≤ 8)
    {odd : Bool} (h8 : odd = false → j = 8 → (cs.getD 8 0).limb 1 = 0 ∧ pad.limb 1 = 0) : TailTops cs j odd pad := by
  have zero : ∀ {p : Prop} [Decidable p] {x : E} {l : Fin 3}, (p → x.limb l = 0) → (if p then x else 0).limb l = 0 := by
    intro p _ x l h
    split
    · exact h ‹_›
    · exact limb_zero l
  refine ⟨fun i => ?_, fun ho => ?_⟩
  · by_cases hi : i < tailOff odd + 9
    · rw [getD_tailCells _ _ _ _ hi, limb_add, limb_add, zero fun _ => limb2_getD hc i, zero fun _ => hp,
        zero fun _ => limb2_endWord odd, add_zero, add_zero]
    · rw [getD_tailCells_of_le _ _ _ _ (by omega)]
      exact limb_zero 2
  · subst ho
    have hj8 : ∀ {x : ℕ}, x = tailOff false + j → x = j := fun h => h.trans (Nat.zero_add j)
    rw [getD_tailCells _ _ _ _ (by decide), limb_add, limb_add,
      zero fun h => (h8 rfl (Nat.le_antisymm hj (by simpa [tailOff] using h))).1,
      zero fun h => (h8 rfl (hj8 h).symm).2, zero fun _ => rfl, add_zero, add_zero]

/-- `byteCell` of a position in a cell's low half has a zero high limb. -/
theorem limb1_byteCell {pos : ℕ} (v : ℕ) (h : pos % 16 < 8) : (byteCell pos v).limb 1 = 0 := by
  rw [byteCell, ite_pos' h]
  exact K.ofBits_zero

/-- `byteCell` of a position in a cell's high half has a zero low limb. -/
theorem limb0_byteCell {pos : ℕ} (v : ℕ) (h : 8 ≤ pos % 16) : (byteCell pos v).limb 0 = 0 := by
  rw [byteCell, ite_neg' (by omega)]
  exact K.ofBits_zero

/-- **A pad in a cell's high half**, times `y⁻¹`, holds `8` bytes. -/
theorem wordHolds_highPad {pad : E} (h0 : pad.limb 0 = 0) (h2 : pad.limb 2 = 0) : WordHolds 8 (pad * y⁻¹) := by
  rw [eq_ofLimbs pad, ofLimbs_mul_y_inv, h0, h2]
  exact wordHolds_eight_iff.mpr ⟨rfl, rfl⟩

/-- The tail `9` is the shape of a message that ends in the high half of the cell its last two blocks share. -/
theorem ShakeShapeOk.high {D p : ℕ} (h : ShakeShapeOk D p 9) : 8 ≤ D % 16 := by
  obtain ⟨-, -, h16, hB⟩ := h
  rw [show hashLast p 9 = 17 * p + 8 from rfl] at h16
  rw [show (if tailOdd 9 then 1 else 0) = 1 from rfl, rate] at hB
  omega

/-- **The high half of a cell past a message's end is zero.** -/
theorem HoldsBytes.limb1 {cells : List E} {data : Bytes} (h : HoldsBytes cells data) {i : ℕ}
    (hi : data.length ≤ 16 * i + 8) : (cells.getD i 0).limb 1 = 0 := by
  refine kBytes_injective (ext_getD (by simp) fun b hb => ?_)
  have hb : b < 8 := by simpa using hb
  have hz : (cellsBytes cells).getD (16 * i + (8 + b)) 0 = 0 := by
    rw [h, getD_append_right' (by omega), List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  rw [getD_cellsBytes, show (16 * i + (8 + b)) / 16 = i by omega, show (16 * i + (8 + b)) % 16 = 8 + b by omega, cellByte,
    show (⟨(8 + b) / 8 % 2, by omega⟩ : Fin 3) = 1 from Fin.ext (by simp only [Fin.val_one]; omega),
    show (8 + b) % 8 = b by omega] at hz
  rw [hz, kBytes_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-! ## SHAKE256 of a message -/

/-- The state `lean_pcs_shake` leaves, as SHAKE256's. -/
theorem hashState_shake {cells : List E} {data : Bytes} {p s : ℕ}
    (hok : ShakeShapeOk data.length p s) (hl : cells.length = hashLast p s + 1)
    (hdata : HoldsBytes cells data) :
    hashState cells p s (byteCell data.length 0x1F) = spongeState 0x1F data :=
  tail_shake (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) hl hdata hok.2.2.1 hok.2.2.2

/-- **A message's cells and its pad `0x1F` give its tail what it asks**, the pad after a byte that may be in the pad
too. -/
theorem hashTops_shake {cells : List E} {data : Bytes} {p s : ℕ} {pad : E} {n : ℕ} (hok : ShakeShapeOk n p s)
    (htop : ∀ c ∈ cells, c.limb 2 = 0) (hdata : HoldsBytes cells data) (hn : data.length ≤ n) (hp : pad.limb 2 = 0)
    (hp1 : n % 16 < 8 → pad.limb 1 = 0) : HashTops cells p s pad := by
  refine tailTops_of (fun c hm => htop c (List.mem_of_mem_drop hm)) hp (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
    fun ho hj => ?_
  obtain ⟨-, -, h16, hB⟩ := hok
  have hj : tailJ s = 8 := hj
  have h0 : tailOff (tailOdd s) = 0 := by rw [ho]; rfl
  have hB : n / rate = 2 * p := by rw [hB, ho]; rfl
  rw [hashLast, h0, hj] at h16
  simp only [rate, pairCells] at hB h16
  refine ⟨?_, hp1 (by omega)⟩
  rw [List.getD_drop]
  exact hdata.limb1 (by simp only [pairCells]; omega)

/-- The state `lean_pcs_shake` leaves when its pad adds a byte `v` after the message,
then `0x1F`: SHAKE256's of the message and the byte. No cell or block ends after the byte. -/
theorem hashState_shake_byte {cells : List E} {data : Bytes} {p s v : ℕ} (hv : v < 256)
    (hok : ShakeShapeOk (data.length + 1) p s) (hl : cells.length = hashLast p s + 1)
    (hdata : HoldsBytes cells data) (h8 : (data.length + 1) % 8 ≠ 0) :
    hashState cells p s (byteCell data.length v + byteCell (data.length + 1) 0x1F) =
      spongeState 0x1F (data ++ [v.toUInt8]) := by
  have hlen : (data ++ [v.toUInt8]).length = data.length + 1 := by
    rw [List.length_append, List.length_singleton]
  have hl' : cells.length = pairCells * p + tailOff (tailOdd s) + tailJ s + 1 := hl
  have hL : data.length / 16 = pairCells * p + tailOff (tailOdd s) + tailJ s := by
    have h16 : (data.length + 1) / 16 = pairCells * p + tailOff (tailOdd s) + tailJ s :=
      hok.2.2.1
    omega
  have hcells : HoldsBytes (xorByte cells data.length v) (data ++ [v.toUInt8]) := by
    rw [HoldsBytes, length_xorByte]
    exact cellsBytes_xorByte hv hdata (by omega)
  rw [← hashState_shake (by rw [hlen]; exact hok) (by rw [length_xorByte]; exact hl) hcells, hlen]
  unfold hashState
  rw [xorByte, List.take_modify,
    List.modify_eq_self (l := cells.take (pairCells * p)) (by rw [List.length_take]; omega)]
  refine congrArg (fun P => absorbChunks _ _ (cellsBytes P)) (tailCells_add_last _ fun i hi => ?_).symm
  rw [List.getD_drop, List.getD_drop, getD_modify' _ _ _ _ _ (by omega), hL]
  by_cases h : i = tailOff (tailOdd s) + tailJ s
  · rw [ite_pos' h, ite_pos'
      (show pairCells * p + tailOff (tailOdd s) + tailJ s = pairCells * p + i by omega)]
  · rw [ite_neg' h, ite_neg'
      (show ¬ pairCells * p + tailOff (tailOdd s) + tailJ s = pairCells * p + i by omega), add_zero]

/-- `lean_pcs_shake` on the cells at `msg`: the first three cells of the state its hash leaves. -/
theorem lean_pcs_shake_state {rd : Reader} {msg pad : E} {cells : List E} {p s : ℕ} (hp : p < 64)
    (hs : s < leanPcsTails) (hl : cells.length = hashLast p s + 1) (hrd : ReadsAt rd msg cells)
    {rets : List E}
    (h : coreProgram.Rel rd fn_idx% «lean_pcs_shake» [msg, gen ^ p, gen ^ s, pad] rets) :
    rets = [cellN (hashState cells p s pad) false 0, cellN (hashState cells p s pad) false 1,
      cellN (hashState cells p s pad) false 2] := by
  obtain ⟨cells', ⟨hl', hrd', -⟩, -, rfl⟩ := lean_pcs_shake_out (lt_of_lt_of_le hp (by decide)) hs h
  obtain rfl : cells' = cells := readsAt_unique hrd' hrd (hl'.trans hl.symm)
  rfl

/-- **`lean_pcs_shake` on cells that hold a message**, at a shape of its length and with the pad
`0x1F` after it: it returns the first three cells of SHAKE256's state of the message. -/
theorem lean_pcs_shake_sponge {rd : Reader} {msg : E} {cells : List E} {data : Bytes} {p s : ℕ}
    (hok : ShakeShapeOk data.length p s) (hl : cells.length = hashLast p s + 1)
    (hrd : ReadsAt rd msg cells) (hdata : HoldsBytes cells data) {rets : List E}
    (h : coreProgram.Rel rd fn_idx% «lean_pcs_shake»
      [msg, gen ^ p, gen ^ s, byteCell data.length 0x1F] rets) :
    rets = [cellN (spongeState 0x1F data) false 0, cellN (spongeState 0x1F data) false 1,
      cellN (spongeState 0x1F data) false 2] := by
  rw [← hashState_shake hok hl hdata]
  exact lean_pcs_shake_state hok.2.1 hok.1 hl hrd h

/-- **`lean_pcs_shake` on cells that hold a message, a byte after it in the pad**: at a shape of
the message and the byte, with the pad a byte `v` after the message, then `0x1F`, it
returns the first three cells of SHAKE256's state of the message and the byte. -/
theorem lean_pcs_shake_sponge_byte {rd : Reader} {msg : E} {cells : List E} {data : Bytes} {p s v : ℕ}
    (hv : v < 256) (hok : ShakeShapeOk (data.length + 1) p s)
    (hl : cells.length = hashLast p s + 1) (hrd : ReadsAt rd msg cells)
    (hdata : HoldsBytes cells data) (h8 : (data.length + 1) % 8 ≠ 0) {rets : List E}
    (h : coreProgram.Rel rd fn_idx% «lean_pcs_shake»
      [msg, gen ^ p, gen ^ s, byteCell data.length v + byteCell (data.length + 1) 0x1F] rets) :
    rets = [cellN (spongeState 0x1F (data ++ [v.toUInt8])) false 0,
      cellN (spongeState 0x1F (data ++ [v.toUInt8])) false 1,
      cellN (spongeState 0x1F (data ++ [v.toUInt8])) false 2] := by
  rw [← hashState_shake_byte hv hok hl hdata h8]
  exact lean_pcs_shake_state hok.2.1 hok.1 hl hrd h

/-! ## The digest in the state's cells -/

/-- **SHAKE256-320's five words** from the three cells `lean_pcs_shake` returns: the two limbs of
its state's cells `0` and `1`, and the low limb of its cell `2`. -/
theorem shake256_320_cells (data : Bytes) :
    LeanPcs.shake256_320 data =
      #v[((cellN (spongeState 0x1F data) false 0).limb 0).lane,
        ((cellN (spongeState 0x1F data) false 0).limb 1).lane,
        ((cellN (spongeState 0x1F data) false 1).limb 0).lane,
        ((cellN (spongeState 0x1F data) false 1).limb 1).lane,
        ((cellN (spongeState 0x1F data) false 2).limb 0).lane] := by
  rw [shake256_320_eq_spongeState]
  generalize spongeState 0x1F data = S
  rfl

end
end LeanVM.Guest.B1.LeanPcs
