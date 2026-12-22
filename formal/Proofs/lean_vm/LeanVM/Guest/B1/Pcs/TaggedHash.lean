/-
  LeanVM.Guest.B1.Pcs.TaggedHash

  `pcs_keccak` and `pcs_shake` on cells that hold a message: the Keccak-256 hashes of the message
  and a counter byte, and the SHAKE256 state of the message.
-/

module

public import LeanVM.Guest.B1.Pcs.HashFns
public import LeanVM.Guest.B1.Pcs.HashShape
public import LeanVM.Guest.Pcs.Hashes
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The hashes of cells that hold a message

`pcs_keccak` and `pcs_shake` hash whatever cells they are given, with whatever pads. On cells that
hold a message then zeros, at a shape of the message's length (`KeccakShapeOk`, `ShakeShapeOk`) and
with the pads of that length:

* **`pcs_keccak_counter`**, `pcs_keccak_counter_of`: `pcs_keccak` returns the first two cells of
  the state of Keccak-256 of the message and the byte `0`, and the first of that of the message and
  the byte `1`, and conversely on a record chain that holds the pairs' states;
* **`pcs_shake_sponge`**, `pcs_shake_sponge_of`: `pcs_shake` returns the first three cells of
  SHAKE256's state of the message, and conversely.
* `digestOfBytes_h40`: the five words of a tagged hash from those cells; `shake_cells`: SHAKE256-320
  in its state's cells.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Digest
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The cells hold the message `data`**, then zeros. -/
def HoldsBytes (cells : List E) (data : Bytes) : Prop :=
  cellsBytes cells = data ++ List.replicate (16 * cells.length - data.length) 0

/-- Cells after cells, each holding a message whole, hold the two messages. -/
theorem HoldsBytes.append {c1 c2 : List E} {d1 d2 : Bytes} (h1 : cellsBytes c1 = d1)
    (h2 : HoldsBytes c2 d2) (hl : d2.length ≤ 16 * c2.length) : HoldsBytes (c1 ++ c2) (d1 ++ d2) := by
  have e : 16 * (c1 ++ c2).length - (d1 ++ d2).length = 16 * c2.length - d2.length := by
    rw [List.length_append, List.length_append, ← h1, length_cellsBytes]
    omega
  rw [HoldsBytes, cellsBytes_append, h1, h2, e, List.append_assoc]

/-! ## Top limbs -/

theorem limb2_byteCell (pos v : ℕ) : (byteCell pos v).limb 2 = 0 := by
  unfold byteCell
  split <;> rfl

theorem limb2_endWord (odd : Bool) : (endWord odd).limb 2 = 0 := by cases odd <;> rfl

theorem limb2_getD {cs : List E} (hc : ∀ c ∈ cs, c.limb 2 = 0) (i : ℕ) :
    (cs.getD i 0).limb 2 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : cs[i]? with
  | none => exact limb_zero 2
  | some a => exact hc a (List.mem_of_getElem? hx)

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

/-! ## Keccak-256 of a message and a counter byte -/

/-- The pad of a counter byte `c` after a message of `D` bytes: the byte, then `0x01`. -/
def counterPad (D c : ℕ) : E := byteCell D c + byteCell (D + 1) 1

theorem limb2_counterPad (D c : ℕ) : (counterPad D c).limb 2 = 0 := by
  rw [counterPad, limb_add, limb2_byteCell, limb2_byteCell, add_zero]

/-- The state `pcs_keccak` leaves with the counter byte `c`, as Keccak-256's. -/
private theorem hashState_counter {cells : List E} {data : Bytes} {p s : ℕ}
    (hok : KeccakShapeOk data.length p s) (hl : cells.length = hashLast p s + 1)
    (hdata : HoldsBytes cells data) {c : ℕ} (hc : c = 0 ∨ c = 1) :
    hashState cells p s (counterPad data.length c) = spongeState 0x01 (data ++ [c.toUInt8]) :=
  tail_keccak hc (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) hl hdata hok.2.2.1 hok.2.2.2.1
    hok.2.2.2.2.1 hok.2.2.2.2.2

private theorem list3_congr {X0 X1 Y0 Y1 : KeccakState} (h0 : X0 = Y0) (h1 : X1 = Y1) :
    [cellN X0 false 0, cellN X0 false 1, cellN X1 false 0] =
      [cellN Y0 false 0, cellN Y0 false 1, cellN Y1 false 0] := by
  subst h0 h1
  rfl

/-- **`pcs_keccak` on cells that hold a message**, at a shape of its length and with the two
counter pads: it returns the first two cells of the state of Keccak-256 of the message and the byte
`0`, and the first of that of the message and the byte `1`. -/
theorem pcs_keccak_counter {rd : Reader} {msg : E} {cells : List E} {data : Bytes} {p s : ℕ}
    (hok : KeccakShapeOk data.length p s) (hl : cells.length = hashLast p s + 1)
    (hrd : ReadsAt rd msg cells) (hdata : HoldsBytes cells data) {rets : List E}
    (h : coreProgram.Rel rd fn_idx% «pcs_keccak»
      [msg, gen ^ p, gen ^ s, counterPad data.length 0, counterPad data.length 1] rets) :
    rets = [cellN (spongeState 0x01 (data ++ [0])) false 0,
      cellN (spongeState 0x01 (data ++ [0])) false 1,
      cellN (spongeState 0x01 (data ++ [1])) false 0] := by
  obtain ⟨cells', ⟨hl', hrd', -⟩, -, -, rfl⟩ := pcs_keccak_out
    (lt_of_lt_of_le hok.2.1 (by decide)) hok.1 h
  obtain rfl : cells' = cells := readsAt_unique hrd' hrd (hl'.trans hl.symm)
  exact list3_congr (hashState_counter hok hl hdata (Or.inl rfl))
    (hashState_counter hok hl hdata (Or.inr rfl))

/-- **The honest `pcs_keccak`** on cells with zero top limbs that hold a message, on a record
chain that holds the pairs' states. -/
theorem pcs_keccak_counter_of {rd : Reader} {msg chain : E} {cells : List E} {data : Bytes}
    {p s : ℕ} (hok : KeccakShapeOk data.length p s) (hl : cells.length = hashLast p s + 1)
    (hrd : ReadsAt rd msg cells) (htop : ∀ c ∈ cells, c.limb 2 = 0) (hdata : HoldsBytes cells data)
    (hch : HashChainAt rd cells p s chain) :
    coreProgram.Rel rd fn_idx% «pcs_keccak»
      [msg, gen ^ p, gen ^ s, counterPad data.length 0, counterPad data.length 1]
      [cellN (spongeState 0x01 (data ++ [0])) false 0,
        cellN (spongeState 0x01 (data ++ [0])) false 1,
        cellN (spongeState 0x01 (data ++ [1])) false 0] := by
  have hd : ∀ c ∈ cells.drop (pairCells * p), c.limb 2 = 0 := fun c hm =>
    htop c (List.mem_of_mem_drop hm)
  have h := pcs_keccak_of_out (pad0 := counterPad data.length 0) (pad1 := counterPad data.length 1)
    (lt_of_lt_of_le hok.2.1 (by decide)) hok.1
    ⟨hl, hrd, fun c hm => htop c (List.mem_of_mem_take hm)⟩
    (tailTops_of hd (limb2_counterPad _ _) _ _) (tailTops_of hd (limb2_counterPad _ _) _ _) hch
  rwa [list3_congr (hashState_counter hok hl hdata (Or.inl rfl))
    (hashState_counter hok hl hdata (Or.inr rfl))] at h

/-! ## SHAKE256 of a message -/

/-- The state `pcs_shake` leaves, as SHAKE256's. -/
private theorem hashState_shake {cells : List E} {data : Bytes} {p s : ℕ}
    (hok : ShakeShapeOk data.length p s) (hl : cells.length = hashLast p s + 1)
    (hdata : HoldsBytes cells data) :
    hashState cells p s (byteCell data.length 0x1F) = spongeState 0x1F data :=
  tail_shake (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) hl hdata hok.2.2.1 hok.2.2.2

/-- **`pcs_shake` on cells that hold a message**, at a shape of its length and with the pad
`0x1F` after it: it returns the first three cells of SHAKE256's state of the message. -/
theorem pcs_shake_sponge {rd : Reader} {msg : E} {cells : List E} {data : Bytes} {p s : ℕ}
    (hok : ShakeShapeOk data.length p s) (hl : cells.length = hashLast p s + 1)
    (hrd : ReadsAt rd msg cells) (hdata : HoldsBytes cells data) {rets : List E}
    (h : coreProgram.Rel rd fn_idx% «pcs_shake»
      [msg, gen ^ p, gen ^ s, byteCell data.length 0x1F] rets) :
    rets = [cellN (spongeState 0x1F data) false 0, cellN (spongeState 0x1F data) false 1,
      cellN (spongeState 0x1F data) false 2] := by
  obtain ⟨cells', ⟨hl', hrd', -⟩, -, rfl⟩ := pcs_shake_out
    (lt_of_lt_of_le hok.2.1 (by decide)) hok.1 h
  obtain rfl : cells' = cells := readsAt_unique hrd' hrd (hl'.trans hl.symm)
  rw [hashState_shake hok hl hdata]

/-- **The honest `pcs_shake`** on cells with zero top limbs that hold a message, on a record chain
that holds the pairs' states. -/
theorem pcs_shake_sponge_of {rd : Reader} {msg chain : E} {cells : List E} {data : Bytes} {p s : ℕ}
    (hok : ShakeShapeOk data.length p s) (hl : cells.length = hashLast p s + 1)
    (hrd : ReadsAt rd msg cells) (htop : ∀ c ∈ cells, c.limb 2 = 0) (hdata : HoldsBytes cells data)
    (hch : HashChainAt rd cells p s chain) :
    coreProgram.Rel rd fn_idx% «pcs_shake» [msg, gen ^ p, gen ^ s, byteCell data.length 0x1F]
      [cellN (spongeState 0x1F data) false 0, cellN (spongeState 0x1F data) false 1,
        cellN (spongeState 0x1F data) false 2] := by
  have h := pcs_shake_of_out (pad := byteCell data.length 0x1F)
    (lt_of_lt_of_le hok.2.1 (by decide)) hok.1
    ⟨hl, hrd, fun c hm => htop c (List.mem_of_mem_take hm)⟩
    (tailTops_of (fun c hm => htop c (List.mem_of_mem_drop hm)) (limb2_byteCell _ _) _ _) hch
  rwa [hashState_shake hok hl hdata] at h

/-! ## Digests in a state's cells -/

/-- **A tagged hash's five words** from the cells of the two states: the two limbs of the first's
cells `0` and `1`, and the low limb of the second's cell `0`. -/
theorem digestOfBytes_states (A B : KeccakState) :
    LeanPcs.digestOfBytes (KeccakHash.digestBytes (digestOf A) ++
        (KeccakHash.digestBytes (digestOf B)).take 8) =
      #v[((cellN A false 0).limb 0).lane, ((cellN A false 0).limb 1).lane,
        ((cellN A false 1).limb 0).lane, ((cellN A false 1).limb 1).lane,
        ((cellN B false 0).limb 0).lane] := by
  rw [LeanPcs.digestBytes_digestOf, LeanPcs.digestBytes_digestOf, LeanPcs.take_flatMap_wordBytes]
  have e : [Keccak.lane A 0, Keccak.lane A 1, Keccak.lane A 2, Keccak.lane A 3].flatMap wordBytes ++
      wordBytes (Keccak.lane B 0) = [Keccak.lane A 0, Keccak.lane A 1, Keccak.lane A 2,
        Keccak.lane A 3, Keccak.lane B 0].flatMap wordBytes := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [e, LeanPcs.digestOfBytes]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn, littleEndianLane_flatMap_wordBytes]
  interval_cases i <;> rfl

/-- **The five words of the tagged hash of `x`**, from the cells of Keccak-256's states of the
padded tag, `x` and each counter byte. -/
theorem digestOfBytes_h40 (tag x : Bytes) :
    LeanPcs.digestOfBytes (LeanPcs.h40 tag x) =
      #v[((cellN (spongeState 0x01 (LeanPcs.tag32 tag ++ x ++ [0])) false 0).limb 0).lane,
        ((cellN (spongeState 0x01 (LeanPcs.tag32 tag ++ x ++ [0])) false 0).limb 1).lane,
        ((cellN (spongeState 0x01 (LeanPcs.tag32 tag ++ x ++ [0])) false 1).limb 0).lane,
        ((cellN (spongeState 0x01 (LeanPcs.tag32 tag ++ x ++ [0])) false 1).limb 1).lane,
        ((cellN (spongeState 0x01 (LeanPcs.tag32 tag ++ x ++ [1])) false 0).limb 0).lane] := by
  rw [LeanPcs.h40_eq, keccak256_eq_spongeState, keccak256_eq_spongeState, digestOfBytes_states]

/-- **SHAKE256-320 in its state's cells**: the digest's five words are the two limbs of cells `0`
and `1` and the low limb of cell `2`. -/
theorem shake_cells (S : KeccakState) :
    LeanPcs.digest320Of S =
      #v[((cellN S false 0).limb 0).lane, ((cellN S false 0).limb 1).lane,
        ((cellN S false 1).limb 0).lane, ((cellN S false 1).limb 1).lane,
        ((cellN S false 2).limb 0).lane] := rfl

end
end LeanVM.Guest.B1.Pcs
