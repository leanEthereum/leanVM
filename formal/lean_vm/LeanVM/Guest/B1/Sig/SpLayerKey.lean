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

/-- Block `k`'s flags. -/
def slFlags (k : ℕ) : KeccakFlags :=
  if k = 0 then .mk { val := true, state := true, outOdd := true } rfl
  else if k + 1 = spBlocks then .mk { odd := k % 2 == 1, place := some 0 } rfl
  else .mk { odd := k % 2 == 1, state := true, outOdd := (k + 1) % 2 == 1 } (by simp [KeccakFlagBits.valid])

/-- Block `0`'s reads: `EP0`, the T cell, the key pair's cell, the grid's first four cells and the two
slots. -/
def slIns0 : List (Tm LName) :=
  [lv .c0, slT spPkType, lv .kp, kn 0, kn 0] ++ (List.range 4).map slSt ++ zeroRun ++
    [lv (.vals 0), lv (.vals 1), lv (.vals 2), lv (.vals 3)]

/-- Block `k ≥ 1`'s reads. -/
def slIns (k : ℕ) : List (Tm LName) :=
  (List.range 9).map (slX k) ++ (List.range 4).map (fun j => slS (13 * (k - 1) + 9 + j)) ++ zeroRun

/-- Block `k ≥ 1`'s output cells: its state, the last block's leaf. -/
def slOuts (k : ℕ) : List (Tm LName) :=
  if k + 1 = spBlocks then [lv (.leaf 0), lv (.leaf 1)] else slStates (13 * k)

/-- **The key's rows**, as blocks. -/
theorem slKey_eq : slKey = .keccak slIns0 (slStates 0) (slFlags 0) ::
    (List.range' 1 (spBlocks - 1)).map fun k => .keccak (slIns k) (slOuts k) (slFlags k) := by
  rfl

theorem slIns_getD (f g : ℕ → Tm LName) (c : ℕ) :
    ((((List.range 9).map f ++ (List.range 4).map g ++ zeroRun).map (Tm.eval ρ))).getD c 0 =
      if c < 9 then (f c).eval ρ else if c < 13 then (g (c - 9)).eval ρ else 0 := by
  simp only [List.map_append, List.map_map]
  by_cases h1 : c < 9
  · rw [ite_eq_left h1, List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
    exact getD_map_range' (fun k => (f k).eval ρ) h1
  · rw [ite_eq_right h1]
    by_cases h2 : c < 13
    · rw [ite_eq_left h2, List.getD_append _ _ _ _ (by simp; omega),
        List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_map, List.length_range]
      exact getD_map_range' (fun k => (g k).eval ρ) (by omega)
    · rw [ite_eq_right h2, List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_append, List.length_map, List.length_range, zeroRun]
      by_cases h3 : c < 17
      · rcases (by omega : c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16) with h | h | h | h <;>
          subst h <;> rfl
      · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem absorbBlock_append_long (S : KeccakState) (A B : List UInt8) (h : rate ≤ A.length) :
    absorbBlock S (A ++ B) = absorbBlock S A := by
  rw [← absorbBlock_take S (A ++ B), ← absorbBlock_take S A, List.take_append_of_le_length h]

theorem slFlags_keyFlags : KeyFlags spBlocks slFlags := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2
    have : k < 7 := h2
    interval_cases k <;> rfl
  · intro k h1 h2
    have : k < 7 := h2
    interval_cases k <;> rfl
  · intro k h
    have : k < 6 := by have : k + 1 < 7 := h; omega
    interval_cases k <;> rfl
  · intro k h
    have : k < 6 := by have : k + 1 < 7 := h; omega
    interval_cases k <;> rfl
  · intro k h
    have : k < 6 := by have : k + 1 < 7 := h; omega
    interval_cases k <;> rfl
  · rfl

theorem slOuts_getD {k c : ℕ} (hk : k + 1 ≠ spBlocks) (hc : c < 13) :
    ((slOuts k).map (Tm.eval ρ)).getD c 0 = ρ (.state (13 * k + c)) := by
  simp only [slOuts, ite_eq_right hk, slStates, List.map_map]
  exact getD_map_range' (fun j => ρ (.state (13 * k + j))) hc

/-- **The key's rows are sound**: the leaf slot holds the truncated hash of the prefix and the chain
ends, when the grid's last cell ends with the padding's `0x01`. -/
theorem sl_key (hs : Cmd.SatList rd ρ slKey)
    (hlast : (cellBytes ((slSt 47).eval ρ)).drop 10 = [1, 0, 0, 0, 0, 0]) :
    slotValue (ρ (.leaf 0)) (ρ (.leaf 1)) =
      kHash (thPre (ρ .c0) ((slT spPkType).eval ρ) (ρ .kp) ++ (List.range spV).flatMap (slEnd ρ)) := by
  rw [slKey_eq, Cmd.satList_cons, spl_satList_map] at hs
  obtain ⟨h0, hb⟩ := hs
  set st : ℕ → E := fun k => (slSt k).eval ρ with hst
  set T := (slT spPkType).eval ρ with hT
  have h0' : KeccakHolds (slFlags 0) (valWords (ρ .c0) T (ρ .kp) (st 0) (st 1) (st 2) (st 3)
      (ρ (.vals 0)) (ρ (.vals 1)) (ρ (.vals 2)) (ρ (.vals 3))) ((slStates 0).map (Tm.eval ρ)) := h0.2.2
  obtain ⟨-, ⟨ha, h5, hs1, hu1⟩, hW⟩ := (valRow_iff (f := slFlags 0) rfl).mp h0'
  set v0 := ρ (.vals 0)
  set v1 := ρ (.vals 1)
  set v2 := ρ (.vals 2)
  set v3 := ρ (.vals 3)
  set P := slStream (ρ .c0) T (ρ .kp) st v0 v1 v2 v3 with hPdef
  have hv0 : cellsBytes (valBlock (ρ .c0) T (ρ .kp) (st 0) (st 1) (st 2) (st 3) v0 v1 v2 v3) =
      thBlock (ρ .c0) T (ρ .kp) (st 0) v0 v1 v2 v3 [st 1, st 2, st 3] := by
    simpa [blockBytes] using blockBytes_valBlock (c0 := ρ .c0) (t := T) (a := ρ .kp) (n1 := st 0) (n2 := st 1)
      (n3 := st 2) (n4 := st 3) (s0 := v0) (s1 := v1) (u0 := v2) (u1 := v3) ha h5 hs1 hu1
  have e0 : absorbBlock zeroState (blockBytes false P) =
      keccakF1600 (xorRate zeroState (thBlock (ρ .c0) T (ρ .kp) (st 0) v0 v1 v2 v3 [st 1, st 2, st 3])) := by
    simp only [blockBytes, Bool.false_eq_true, ↓reduceIte, hPdef, slStream, cellsBytes_append]
    rw [absorbBlock_append_long _ _ _ (by simp [valBlock, rate]), hv0, absorbBlock_eq]
  have h0w : KeccakWrites (slFlags 0) (absorbBlock zeroState (blockBytes false P))
      ((slOuts 0).map (Tm.eval ρ)) := by
    rw [e0]
    exact hW
  have hin : ∀ k, 1 ≤ k → k < spBlocks →
      KeyIns P (prevCells (fun k => (slOuts k).map (Tm.eval ρ)) k) k ((slIns k).map (Tm.eval ρ)) := by
    intro k hk1 hk2
    have hk7 : k < 7 := hk2
    refine ⟨fun c hc => ?_, fun c hc => ?_, fun j => ?_⟩
    · rw [cells13, slIns, slIns_getD, ite_eq_left hc, slX_eval (ρ := ρ) _ _ _ _ _ _ _ hk1 hk2 hc, prevCells,
        ite_eq_right (by omega), slOuts_getD (by omega) c.isLt, hPdef]
    · rw [cells13, slIns, slIns_getD, ite_eq_right (by omega), ite_eq_left (by omega), prevCells,
        ite_eq_right (by omega), slOuts_getD (by omega) c.isLt]
      simp only [Tm.eval]
      congr 2
      omega
    · rw [slIns, slIns_getD, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hrow : ∀ k, 1 ≤ k → k < spBlocks →
      KeccakHolds (slFlags k) ((slIns k).map (Tm.eval ρ)) ((slOuts k).map (Tm.eval ρ)) := by
    intro k hk1 hk2
    exact (hb k (List.mem_range'_1.mpr ⟨hk1, by omega⟩)).2.2
  have hsound := streamChain_sound (P := P) (B := spBlocks) (f := slFlags)
    (ins := fun k => (slIns k).map (Tm.eval ρ)) (outs := fun k => (slOuts k).map (Tm.eval ρ))
    (by decide) slFlags_keyFlags h0w rfl rfl rfl hin hrow
  have hbytes := slStream_bytes (c0 := ρ .c0) (t := T) (a := ρ .kp) (v0 := v0) (v1 := v1) (v2 := v2)
    (v3 := v3) (st := st) ha h5 hs1 hu1 hlast
  have hV : (List.range 38).flatMap (fun i => gridValue st (i + 2)) = _ := rfl
  have hlen : (thPre (ρ .c0) T (ρ .kp) ++ (slotValue v0 v1 ++ (slotValue v2 v3 ++
      (List.range 38).flatMap fun i => gridValue st (i + 2)))).length = 842 := by
    simp [length_gridValue, List.length_flatMap]
  rw [keyHash hbytes (by rw [hlen]; decide)] at hsound
  have hends : (List.range spV).flatMap (slEnd ρ) = slotValue v0 v1 ++ (slotValue v2 v3 ++
      (List.range 38).flatMap fun i => gridValue st (i + 2)) := by
    show (List.range (38 + 2)).flatMap (slEnd ρ) = _
    simp [List.range_succ_eq_map, List.flatMap_map, slEnd, Function.comp_def, hst, v0, v1, v2, v3]
  rw [hends]
  exact hsound

/-- **The grid's last cell** `last_lo + y (last_w + x^16)`, with both words in `K` and `last_w` below
`2^16`: its bytes from byte `10` are the padding's `0x01` and zeros. -/
theorem sl_lastCell (hlo : IsInK (ρ .lo)) (hlw : IsInK (ρ .lw)) (h : ((ρ .lw).limb 0).lane >>> 16 = 0) :
    (cellBytes ((slSt 47).eval ρ)).drop 10 = [1, 0, 0, 0, 0, 0] := by
  have e : (slSt 47).eval ρ = ρ .lo + word 0 1 * (ρ .lw + word (2 ^ 16) 0) := by
    simp only [slSt, show 47 + 1 = spLast + 1 - gridStart from rfl, ↓reduceIte, Tm.eval]
    rfl
  have hK : ∀ {x : E}, IsInK x → x = E.ofLimbs (x.limb 0) 0 0 := fun {x} hx => by
    have := Value.eq_ofLimbs x
    rwa [hx.1, hx.2] at this
  have hl : word 0 1 * (ρ .lw + word (2 ^ 16) 0) =
      E.ofLimbs 0 ((ρ .lw).limb 0 + K.ofBits (2 ^ 16)) 0 := by
    rw [hK hlw, show word (2 ^ 16) 0 = E.ofLimbs (K.ofBits (2 ^ 16)) 0 0 from rfl, add_limbs,
      show word 0 1 = y from rfl, mul_comm, Value.ofLimbs_mul_y]
    simp only [Value.ofLimbs_limb0, add_zero, zero_add]
  have hz : (K.toBytes ((ρ .lw).limb 0)).drop 2 = List.replicate 6 0 := by
    apply List.ext_getElem (by simp [K.toBytes])
    intro k h1 h2
    simp only [List.length_drop, K.toBytes, length_wordBytes] at h1
    simp only [List.getElem_drop, List.getElem_replicate, K.toBytes, wordBytes_eq_map, List.getElem_map,
      List.getElem_range]
    exact byteOf_of_shr16 h (by omega) (by omega)
  rw [e, hl]
  unfold cellBytes
  rw [show 10 = (K.toBytes ((ρ .lo + E.ofLimbs 0 ((ρ .lw).limb 0 + K.ofBits (2 ^ 16)) 0).limb 0)).length + 2 by
    simp [K.toBytes], List.drop_length_add_append, limb_add, hlo.1, Value.ofLimbs_limb1, zero_add, spl_toBytes_add,
    List.drop_zipWith, hz]
  decide +kernel

end
end LeanVM.Guest.B1.Sig
