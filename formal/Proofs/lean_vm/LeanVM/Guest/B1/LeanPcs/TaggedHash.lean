/-
  LeanVM.Guest.B1.LeanPcs.TaggedHash

  `lean_pcs_shake` on cells that hold a message: the SHAKE256 state of the message.
-/

module

public import LeanVM.Guest.B1.LeanPcs.HashFns
public import LeanVM.Guest.B1.LeanPcs.HashShape
public import LeanVM.Guest.LeanPcs.Hashes
import Mathlib.Data.List.GetD

/-!
# The hash of cells that hold a message

`lean_pcs_shake` hashes whatever cells it is given, with whatever pad. On cells that hold a message then
zeros, at a shape of the message's length (`ShakeShapeOk`) and with the pad of that length:

* **`lean_pcs_shake_sponge`**: `lean_pcs_shake` returns the first three cells of SHAKE256's state of the
  message.
* `lean_pcs_shake_sponge_byte`: with a pad that adds a byte after the message, then the pad, the state
  is that of the message and the byte.
* `shake256_320_cells`: the digest's five words in those cells, as a claim's seed, its hash and a
  statement's read them.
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

theorem limb2_byteCell (pos v : ℕ) : (byteCell pos v).limb 2 = 0 := by
  unfold byteCell
  split <;> rfl

theorem limb2_endWord (odd : Bool) : (endWord odd).limb 2 = 0 := by cases odd <;> rfl

/-- **Cells and a pad with zero top limbs give a tail what it asks.** -/
theorem tailTops_of {cs : List E} (hc : ∀ c ∈ cs, c.limb 2 = 0) {pad : E} (hp : pad.limb 2 = 0)
    (j : ℕ) (odd : Bool) : TailTops cs j odd pad := by
  refine ⟨fun _ i _ => limb2_getD hc i, fun i hi => ?_⟩
  rw [getD_lastCells _ _ _ _ hi, limb_add, limb_add]
  have h1 : (if i ≤ j then (cs.drop (tailOff odd)).getD i 0 else 0).limb 2 = 0 := by
    split
    · exact limb2_getD (fun c hm => hc c (List.mem_of_mem_drop hm)) i
    · exact limb_zero 2
  have h2 : (if i = j then pad else 0).limb 2 = 0 := by
    split
    · exact hp
    · exact limb_zero 2
  have h3 : (if i = 8 then endWord odd else 0).limb 2 = 0 := by
    split
    · exact limb2_endWord odd
    · exact limb_zero 2
  rw [h1, h2, h3, add_zero, add_zero]

/-! ## SHAKE256 of a message -/

/-- The state `lean_pcs_shake` leaves, as SHAKE256's. -/
theorem hashState_shake {cells : List E} {data : Bytes} {p s : ℕ}
    (hok : ShakeShapeOk data.length p s) (hl : cells.length = hashLast p s + 1)
    (hdata : HoldsBytes cells data) :
    hashState cells p s (byteCell data.length 0x1F) = spongeState 0x1F data :=
  tail_shake (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) hl hdata hok.2.2.1 hok.2.2.2

/-- The state `lean_pcs_shake` leaves when its pad adds a byte `v` below `32` after the message, then
`0x1F`: SHAKE256's of the message and the byte. No cell or block ends after the byte. -/
theorem hashState_shake_byte {cells : List E} {data : Bytes} {p s v : ℕ} (hv : v < 32)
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
  -- Where a whole block precedes a last block of the byte alone, the byte is past the block.
  have hbyte : tailOdd s = true → tailJ s = 0 → (byteCell data.length v).limb 0 = 0 :=
    fun ho hj => by
      have hB := hok.2.2.2
      have e8 : tailOff true = 8 := rfl
      rw [ho, ite_pos' rfl] at hB
      rw [ho, hj] at hL
      simp only [rate] at hB
      simp only [pairCells] at hL
      exact limb0_byteCell _ (by omega)
  rw [← hashState_shake (by rw [hlen]; exact hok) (by rw [length_xorByte]; exact hl) hcells, hlen]
  unfold hashState
  rw [xorByte, List.take_modify,
    List.modify_eq_self (l := cells.take (pairCells * p)) (by rw [List.length_take]; omega)]
  refine Eq.symm (tailState_add_last _ _ (fun i hi => ?_) hbyte)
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

/-- **`lean_pcs_shake` on cells that hold a message, a byte after it in the pad**: at a shape of the
message and the byte, with the pad a byte `v` below `32` after the message, then `0x1F`, it
returns the first three cells of SHAKE256's state of the message and the byte. -/
theorem lean_pcs_shake_sponge_byte {rd : Reader} {msg : E} {cells : List E} {data : Bytes} {p s v : ℕ}
    (hv : v < 32) (hok : ShakeShapeOk (data.length + 1) p s)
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

/-- **SHAKE256-320's five words** from the three cells `lean_pcs_shake` returns: the two limbs of its
state's cells `0` and `1`, and the low limb of its cell `2`. -/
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
