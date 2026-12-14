/-
  LeanVM.Guest.B1.Sig.SpLayerKey

  `sp_layer`'s key: its blocks hash the prefix and the chain ends.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSpl
public import LeanVM.Guest.B1.Sig.KeyStream
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD
import LeanVM.ToMathlib.List

/-!
# `sp_layer`'s key

The key hashes `P ‖ ADRS ‖ values` (`values` the 40 chain ends, 20 bytes each) in seven blocks of
one `KECCAK` each (`stream_hash`). The stream's cells from cell `5` (`GRID0`) are the grid's, the
last cell `last_lo + y (last_w + x^16)` (the padding's `0x01` after the last value's last two
bytes), then zero cells and `CLOSE` in the last block's cell `8` (`slPad`): the bytes of the cells
the blocks read are the padded input (`slStream_bytes`), when the key's first row, which reads the
first two values from slots, holds. So the leaf slot holds the truncated hash of the input
(`sl_key`).
-/

set_option linter.unusedSimpArgs false

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The stream's bytes -/

/-- A padded message shorter than its last block's last byte: the message, `0x01`, zeros and
`0x80`. -/
theorem spl_padBytes_eq {d : List UInt8} (h : d.length % rate < 135) :
    padBytes d = d ++ 1 :: List.replicate (rate * (d.length / rate + 1) - d.length - 2) 0 ++ [0x80] := by
  have hq := Nat.mod_add_div d.length rate
  have hlen : (d.drop (rate * (d.length / rate))).length = d.length % rate := by
    rw [List.length_drop]; omega
  rw [padBytes, padBlock_short (by rw [hlen]; exact h), hlen,
    show rate * (d.length / rate + 1) - d.length - 2 = 134 - d.length % rate by
      simp only [rate] at *; omega]
  simp only [← List.append_assoc, List.take_append_drop]

theorem cellsBytes_take (L : List E) {n : ℕ} (h : n ≤ L.length) :
    cellsBytes (L.take n) = (cellsBytes L).take (16 * n) := by
  conv_rhs => rw [← List.take_append_drop n L, cellsBytes_append]
  rw [List.take_left' (by simp [List.length_take, Nat.min_eq_left h])]

/-- **A grid's value**: value `i ≥ 2` of the grid `st` is the 20 bytes at byte `20 i - 38` of its
first `N` cells, when they hold it. -/
theorem spl_gridValue_bytes (st : ℕ → E) {i N : ℕ} (hi : 2 ≤ i)
    (h : (42 + 20 * i) / 16 - gridStart + placedCells (gridPlace i) ≤ N) :
    gridValue st i = ((cellsBytes ((List.range N).map st)).drop (20 * i - 38)).take 20 := by
  set m := (42 + 20 * i) / 16 - gridStart with hm
  set n := placedCells (gridPlace i) with hn
  have hc : (gridPlace i).val = (42 + 20 * i) % 16 / 2 := rfl
  have hn' : 2 * (gridPlace i).val + 20 ≤ 16 * n := by
    rw [hn, placedCells, keccakValueBytes]; omega
  have hC : (List.range n).map (fun k => st (m + k)) = (((List.range N).map st).drop m).take n := by
    apply List.ext_getElem (by simp; omega)
    intro k h1 h2
    simp at h1
    simp [List.getElem_take, List.getElem_drop, h1]
  unfold gridValue
  rw [← hm, ← hn, hC, placedBytes_cellBytes, cellsBytes_take _ (by simp; omega), cellsBytes_drop]
  have e : 20 * i - 38 = 16 * m + 2 * (gridPlace i).val := by
    rw [hc, hm, gridStart]; omega
  rw [e, ← List.drop_drop]
  generalize (cellsBytes (List.map st (List.range N))).drop (16 * m) = L
  rw [keccakValueBytes, List.drop_take, List.take_take]
  congr 1
  omega

/-- The first `n` bytes of a list are its `n` values of `20` bytes. -/
theorem spl_take_flatMap (bs : List UInt8) (n : ℕ) :
    bs.take (20 * n) = (List.range n).flatMap fun i ↦ (bs.drop (20 * i)).take 20 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_singleton,
      show 20 * (n + 1) = 20 * n + 20 by omega, List.take_add]

/-- The padding cells of the key's stream: cells `53` to `59`, six zeros and `CLOSE`. -/
def slPad : List E := [word 0 0, word 0 0, word 0 0, word 0 0, word 0 0, word 0 0, word (2 ^ 63) 0]

/-- The stream's cells from cell `9`: the grid's from its cell `4`, then the padding. -/
def slRest (st : ℕ → E) : List E := (List.range' 4 44).map st ++ slPad

/-- The stream of cells the key's blocks read: the first block's nine message cells, merging the
first two values' slots, then the rest. -/
def slStream (c0 t a : E) (st : ℕ → E) (v0 v1 v2 v3 : E) : List E :=
  valBlock c0 t a (st 0) (st 1) (st 2) (st 3) v0 v1 v2 v3 ++ slRest st

theorem spl_range48 (st : ℕ → E) :
    (List.range 48).map st = [st 0, st 1, st 2, st 3] ++ (List.range' 4 44).map st := by
  rw [List.range_eq_range', show 48 = 4 + 44 from rfl, ← List.range'_append_1, List.map_append]
  rfl

theorem spl_cellsBytes_pad : cellsBytes slPad =
    List.replicate 96 0 ++ ([0, 0, 0, 0, 0, 0, 0, 0x80] ++ List.replicate 8 0) := by
  decide +kernel

/-- **The stream's bytes are the padded input**: the prefix, the two slots' values, the grid's
other values, when the first row reads the slots' tails and the grid's last cell ends with the
padding's `0x01`. -/
theorem slStream_bytes {c0 t a v0 v1 v2 v3 : E} {st : ℕ → E} (ha : (a.limb 1).lane >>> 16 = 0)
    (h5 : ((st 0).limb 0).lane &&& 0xFFFF = 0) (hs : SlotTail v1) (hu : SlotTail v3)
    (hlast : (cellBytes (st 47)).drop 10 = [1, 0, 0, 0, 0, 0]) :
    (cellsBytes (slStream c0 t a st v0 v1 v2 v3)).take (rate * spBlocks) =
      padBytes (thPre c0 t a ++ (slotValue v0 v1 ++ (slotValue v2 v3 ++
        (List.range 38).flatMap fun i => gridValue st (i + 2)))) := by
  have hb := blockBytes_valBlock (c0 := c0) (t := t) (a := a) (n1 := st 0) (n2 := st 1) (n3 := st 2)
    (n4 := st 3) (s0 := v0) (s1 := v1) (u0 := v2) (u1 := v3) ha h5 hs hu
  simp only [blockBytes, Bool.false_eq_true, ↓reduceIte] at hb
  have hG : cellsBytes ((List.range 48).map st ++ slPad) =
      cellsBytes [st 0, st 1, st 2, st 3] ++ cellsBytes (slRest st) := by
    rw [spl_range48, slRest, List.append_assoc, cellsBytes_append]
  have hcell : cellsBytes (slStream c0 t a st v0 v1 v2 v3) = thPre c0 t a ++ slotValue v0 v1 ++
      slotValue v2 v3 ++ (cellsBytes ((List.range 48).map st ++ slPad)).drop 2 := by
    rw [slStream, cellsBytes_append, hb, hG, thBlock]
    simp only [cellsBytes_cons, cellsBytes_nil, List.append_nil, List.append_assoc]
    rw [List.drop_append_of_le_length (by simp)]
    simp only [cellBytes, List.append_assoc]
    rw [List.drop_append_of_le_length (by simp [K.toBytes])]
    simp only [List.append_assoc]
  set V := (List.range 38).flatMap fun i => gridValue st (i + 2) with hVdef
  have hV : V = ((cellsBytes ((List.range 48).map st)).drop 2).take (20 * 38) := by
    rw [spl_take_flatMap, hVdef]
    refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [spl_gridValue_bytes st (N := 48) (by omega) (by
      have : (42 + 20 * (i + 2)) / 16 - gridStart + placedCells (gridPlace (i + 2)) ≤ 48 := by
        interval_cases i <;> decide
      exact this), List.drop_drop, show 20 * (i + 2) - 38 = 2 + 20 * i by omega]
  have hlen : (cellsBytes ((List.range 48).map st)).length = 768 := by simp
  have hD : (cellsBytes ((List.range 48).map st)).drop (2 + 20 * 38) = [1, 0, 0, 0, 0, 0] := by
    rw [show (List.range 48) = List.range 47 ++ [47] from by simp [List.range_succ],
      List.map_append, cellsBytes_append, show 2 + 20 * 38 = (cellsBytes ((List.range 47).map st)).length + 10 by simp,
      List.drop_length_add_append]
    simpa [cellsBytes_cons] using hlast
  have hrest : (cellsBytes ((List.range 48).map st ++ slPad)).drop 2 = V ++ ([1, 0, 0, 0, 0, 0] ++
      (List.replicate 96 0 ++ ([0, 0, 0, 0, 0, 0, 0, 0x80] ++ List.replicate 8 0))) := by
    rw [cellsBytes_append, List.drop_append_of_le_length (by omega), hV, spl_cellsBytes_pad, ← hD]
    conv_lhs => rw [← List.take_append_drop (20 * 38) ((cellsBytes ((List.range 48).map st)).drop 2)]
    rw [List.drop_drop]
    simp only [List.append_assoc]
  have hVlen : V.length = 760 := by rw [hV]; simp [hlen]
  have hdl : (thPre c0 t a ++ (slotValue v0 v1 ++ (slotValue v2 v3 ++ V))).length = 842 := by
    simp [hVlen]
  have hT : (([1, 0, 0, 0, 0, 0] : List UInt8) ++ (List.replicate 96 0 ++ ([0, 0, 0, 0, 0, 0, 0, 0x80] ++
      List.replicate 8 0))).take 110 = (1 :: List.replicate 108 0 ++ [0x80] : List UInt8) := by decide +kernel
  have h108 : rate * (842 / rate + 1) - 842 - 2 = 108 := by decide
  have h952 : rate * spBlocks = (thPre c0 t a ++ (slotValue v0 v1 ++ (slotValue v2 v3 ++ V))).length + 110 := by
    rw [hdl]; rfl
  rw [hcell, hrest, spl_padBytes_eq (by rw [hdl]; decide), hdl, h108,
    show thPre c0 t a ++ slotValue v0 v1 ++ slotValue v2 v3 ++ (V ++ ([1, 0, 0, 0, 0, 0] ++
      (List.replicate 96 0 ++ ([0, 0, 0, 0, 0, 0, 0, 0x80] ++ List.replicate 8 0)))) =
      (thPre c0 t a ++ (slotValue v0 v1 ++ (slotValue v2 v3 ++ V))) ++ ([1, 0, 0, 0, 0, 0] ++
      (List.replicate 96 0 ++ ([0, 0, 0, 0, 0, 0, 0, 0x80] ++ List.replicate 8 0))) by
      simp only [List.append_assoc],
    h952, List.take_length_add_append, hT]
  simp only [List.append_assoc, List.cons_append]

/-! ## The blocks -/

variable {rd : Reader} {ρ : LName → E}

/-- Chain `i`'s end as the key reads it: the first two chains' in the slot `vals`, the others' in
the grid (as the call computes its cells, `slSt`). -/
noncomputable def slEnd (ρ : LName → E) (i : ℕ) : List UInt8 :=
  if i / 2 = 0 then slotValue (ρ (.vals (2 * i))) (ρ (.vals (2 * i + 1)))
  else gridValue (fun k => (slSt k).eval ρ) i

theorem getD_map_range' (f : ℕ → E) {N k : ℕ} (hk : k < N) : ((List.range N).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- **The stream's cell `m`**, from cell `8` on: the grid's up to the last cell `52`, `CLOSE` at cell
`59`, else zero. -/
theorem slStream_getD (c0 t a : E) (st : ℕ → E) (v0 v1 v2 v3 : E) {m : ℕ} (h8 : 8 ≤ m) :
    (slStream c0 t a st v0 v1 v2 v3).getD m 0 =
      if m ≤ 52 then st (m - 5) else if m = 59 then word (2 ^ 63) 0 else 0 := by
  have e : (List.range' 4 44).map st = (List.range 44).map (fun k => st (4 + k)) := by
    rw [List.range'_eq_map_range, List.map_map]; rfl
  by_cases hm : m = 8
  · subst hm
    rw [slStream, List.getD_append _ _ _ _ (by simp [valBlock])]
    rfl
  · rw [slStream, List.getD_append_right _ _ _ _ (by simp [valBlock]; omega)]
    simp only [valBlock, List.length_cons, List.length_nil, slRest]
    by_cases h52 : m ≤ 52
    · rw [List.getD_append _ _ _ _ (by simp; omega), e, getD_map_range' (fun k => st (4 + k)) (by omega),
        ite_eq_left h52]
      congr 1; omega
    · rw [ite_eq_right h52, List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_map, List.length_range', slPad]
      by_cases h59 : m = 59
      · subst h59; rfl
      · rw [ite_eq_right h59]
        by_cases hl : m - (9 - 0) - 44 < 7
        · rcases (by omega : m - (9 - 0) - 44 = 0 ∨ m - (9 - 0) - 44 = 1 ∨ m - (9 - 0) - 44 = 2 ∨
              m - (9 - 0) - 44 = 3 ∨ m - (9 - 0) - 44 = 4 ∨ m - (9 - 0) - 44 = 5) with h | h | h | h | h | h <;>
            rw [h] <;> rfl
        · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- **Block `b`'s read cell `j`** is the stream's cell `17 b / 2 + j` plus the state cell the block
before wrote. -/
theorem slX_eval (c0 t a v0 v1 v2 v3 : E) {b j : ℕ} (hb1 : 1 ≤ b) (hb : b < spBlocks) (hj : j < 9) :
    (slX b j).eval ρ = (slStream c0 t a (fun k => (slSt k).eval ρ) v0 v1 v2 v3).getD (17 * b / 2 + j) 0 +
      ρ (.state (13 * (b - 1) + j)) := by
  have h7 : spBlocks = 7 := rfl
  have h52 : spLast = 52 := rfl
  rw [slStream_getD _ _ _ _ _ _ _ _ (by omega)]
  unfold slX
  by_cases h1 : 17 * b / 2 + j ≤ spLast
  · have h1' : 17 * b / 2 + j ≤ 52 := by omega
    rw [ite_eq_left h1, ite_eq_left h1']
    simp only [Tm.eval, gridStart]
  · have h1' : ¬ 17 * b / 2 + j ≤ 52 := by omega
    by_cases h2 : j = 8 ∧ b + 1 = spBlocks
    · have h59 : 17 * b / 2 + j = 59 := by omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1', ite_eq_left h59]
      simp only [Tm.eval, kClose, kn]
      rw [add_comm]
    · have h59 : ¬ 17 * b / 2 + j = 59 := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h59]
      simp [Tm.eval]

end
end LeanVM.Guest.B1.Sig
