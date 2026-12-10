/-
  LeanVM.Semantics.KeccakCells

  The thirteen cells of a `KECCAK` instruction as the table holds them: the cells a row's input
  lanes and input words give, the hinted value its lanes carry, the input `keccakInput` forms from
  them, and the cells a row writes.
-/

module

import LeanVM.Semantics.Lemmas
public import LeanVM.Semantics.KeccakBytes
public import Statement.Verifier.Layout
import LeanVM.Parameters.Field
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.CharP.Two
import LeanVM.KernelRfl
import LeanVM.Parameters.Generator
import Mathlib.Tactic.LinearCombination

/-!
# The cells of `KECCAK`

`KECCAK` reads thirteen cells, the rate lanes `0…16` two to a cell in one of two layouts and the
capacity lanes `17…24` in cells `9…12` (`cellLanes`), and forms its input from them, its immediate
and a hinted value (`keccakInput`, `Statement.LeanIsa`). The table holds the input lanes `L` and the
input words `W` (`inputWords`); a read cell's limb holding lane `l` is `L l`, a limb holding no lane
the column `fill0`, and the flags add single terms (`rowCells`, `flushesKeccak`). This module proves
the facts the arithmetization needs:

* `stateOfCells_eq_ofFn`: the state thirteen cells hold, lane by lane (`cellLane`);
* `keccakInput_rowCells`: the input `keccakInput` forms from `rowCellsU` of the lanes `L` and the
  hinted value `L` carries (`keccakHint`) is `L`;
* `rowCells_of_keccakInput`: conversely, cells that form an input are its `rowCellsU`;
* `writeCell_st`, `writeCell_first`: the cells a row writes (`writeCell`) are the output's;
* `streamWindow_writeCell`: a stream write's two cells hold the output's value at its byte;
* `readCells_eq_some_iff`: reading the thirteen cells succeeds exactly when each reads.
-/

namespace LeanVM.Semantics

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Arithmetization

@[expose] public section

/-- The state of the lanes `L`, each as a 64-bit lane. -/
def laneState (L : Fin 25 → K) : KeccakState := Vector.ofFn fun l ↦ (L l).lane

/-- The lanes of a state, as `K` words. -/
def stateLanes (S : KeccakState) (l : Fin 25) : K := K.ofLane (Keccak.lane S l)

theorem laneState_stateLanes (S : KeccakState) : laneState (stateLanes S) = S := by
  apply Vector.ext
  intro i hi
  simp [laneState, stateLanes, Keccak.lane, Array.getD_eq_getD_getElem?]

theorem stateLanes_laneState (L : Fin 25 → K) : stateLanes (laneState L) = L := by
  funext l
  simp [laneState, stateLanes, Keccak.lane, Array.getD_eq_getD_getElem?]

/-! ## Lanes and words -/

/-- Lane `l` of a state, as a `K` word. -/
def laneK (S : KeccakState) (l : ℕ) : K := K.ofLane (Keccak.lane S l)

/-- Two states with the same `25` lanes are equal. -/
theorem state_ext {a b : KeccakState} (h : ∀ l < 25, Keccak.lane a l = Keccak.lane b l) :
    a = b := by
  apply Vector.ext
  intro i hi
  have := h i hi
  simpa [Keccak.lane, Array.getD_eq_getD_getElem?, hi] using this

@[simp] theorem lane_set (s : KeccakState) (i : ℕ) (x : UInt64) (hi : i < 25) (j : ℕ) :
    Keccak.lane (s.set i x hi) j = if j = i then x else Keccak.lane s j := by
  simp only [Keccak.lane, Vector.toArray_set, Array.getD_eq_getD_getElem?, Array.getElem?_set]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem lane_ofFn (F : Fin 25 → UInt64) {j : ℕ} (hj : j < 25) :
    Keccak.lane (Vector.ofFn F) j = F ⟨j, hj⟩ := by
  simp [Keccak.lane, Array.getD_eq_getD_getElem?, hj]

/-- Output word `w` of a state (`outputWords`), as a `K` word. -/
def outputWordK (S : KeccakState) (w : ℕ) : K := K.ofLane ((outputWords S).getD w 0)

/-- Input word `v` (`inputWords`) of the lanes `L`, the flag word `F` and the fill limb
`fill1`. -/
def inputWordK (L : KeccakState) (F fill1 : K) (v : ℕ) : K :=
  K.ofLane ((inputWords L F.lane fill1.lane).getD v 0)

/-! ## Words as bytes -/

/-- The bytes of a value's window. -/
theorem byteOf_valueWindow (v : List UInt8) (s : ℤ) {k : ℕ} (hk : k < 8) :
    byteOf (valueWindow v s) k = if 0 ≤ s + k ∧ s + k < 18 then v.getD (s + k).toNat 0 else 0 := by
  unfold valueWindow
  rw [byteOf_littleEndianLane _ hk, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- The bytes of an output's value: its lanes' bytes. -/
theorem outputValue_getD (S : KeccakState) {i : ℕ} (hi : i < 18) :
    (outputValue S).getD i 0 = byteOf (Keccak.lane S (i / 8)) (i % 8) := by
  unfold outputValue
  interval_cases i <;> rfl

theorem outputValue_getElem?_getD (S : KeccakState) {i : ℕ} (hi : i < 18) :
    (outputValue S)[i]?.getD 0 = byteOf (Keccak.lane S (i / 8)) (i % 8) := by
  rw [← List.getD_eq_getElem?_getD, outputValue_getD S hi]

/-- An output word is its windows' word over the lanes. -/
theorem outputWordK_eq (S : KeccakState) {w : ℕ} (hw : w < 35) :
    outputWordK S w = K.ofLane (wordOf (outputWordWindows w) (Keccak.lane S)) := by
  unfold outputWordK outputWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by
    simpa [keccakOutputWords, windowOffsets] using hw)]
  rfl

/-- An output's words `0…24` are its lanes. -/
theorem outputWordK_lane (S : KeccakState) {w : ℕ} (hw : w < 25) : outputWordK S w = laneK S w := by
  rw [outputWordK_eq S (by omega)]
  simp [outputWordWindows, hw, wordOf, laneK]

/-- An output's word `25` is its piece, lane `2`'s low `16` bits. -/
theorem outputWordK_piece (S : KeccakState) :
    outputWordK S 25 = K.ofLane (Keccak.lane S 2 &&& 65535) := by
  rw [outputWordK_eq S (by omega)]
  simp [outputWordWindows, wordOf]

/-- The value windows at the offsets the table reads. -/
theorem valueWindows_table :
    valueWindows (-6) = [⟨0, 0, 16, 48⟩] ∧
    valueWindows (-4) = [⟨0, 0, 32, 32⟩] ∧
    valueWindows (-2) = [⟨0, 0, 48, 16⟩] ∧
    valueWindows (0) = [⟨0, 0, 64, 0⟩] ∧
    valueWindows (2) = [⟨0, 16, 48, 0⟩, ⟨1, 0, 16, 48⟩] ∧
    valueWindows (4) = [⟨0, 32, 32, 0⟩, ⟨1, 0, 32, 32⟩] ∧
    valueWindows (6) = [⟨0, 48, 16, 0⟩, ⟨1, 0, 48, 16⟩] ∧
    valueWindows (8) = [⟨1, 0, 64, 0⟩] ∧
    valueWindows (10) = [⟨1, 16, 48, 0⟩, ⟨2, 0, 16, 48⟩] ∧
    valueWindows (12) = [⟨1, 32, 32, 0⟩, ⟨2, 0, 16, 32⟩] ∧
    valueWindows (14) = [⟨1, 48, 16, 0⟩, ⟨2, 0, 16, 16⟩] ∧
    valueWindows (16) = [⟨2, 0, 16, 0⟩] := by
  decide

/-- A value window of an output, as its lanes' windows. -/
theorem valueWindow_outputValue (S : KeccakState) {s : ℤ}
    (hs : s ∈ ([-6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16] : List ℤ)) :
    valueWindow (outputValue S) s = wordOf (valueWindows s) (Keccak.lane S) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  apply eq_of_bytes
  intro k hk
  rw [byteOf_valueWindow _ _ hk]
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := valueWindows_table
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]
    interval_cases k <;> simp (disch := decide) [wordOf, byteOf_shiftLeft', byteOf_shiftRight',
      outputValue_getElem?_getD]

/-- An output's window words are its value's windows. -/
theorem outputWordK_window (S : KeccakState) {s : ℤ} (hs : s ∈ windowOffsets) :
    outputWordK S (windowWord s) = K.ofLane (valueWindow (outputValue S) s) := by
  have hw : windowWord s < 35 ∧ outputWordWindows (windowWord s) = valueWindows s := by
    simp only [windowOffsets, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [outputWordK_eq S hw.1, hw.2, valueWindow_outputValue S (by
    simp only [windowOffsets, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢; omega)]

/-- A value window of an output at a lane's offset, `0`, `8`, `16`: lanes `0`, `1` and the
piece. -/
theorem valueWindow_outputValue_lanes (S : KeccakState) :
    valueWindow (outputValue S) 0 = Keccak.lane S 0 ∧
      valueWindow (outputValue S) 8 = Keccak.lane S 1 ∧
      valueWindow (outputValue S) 16 = Keccak.lane S 2 &&& 65535 := by
  obtain ⟨-, -, -, t3, -, -, -, t7, -, -, -, t11⟩ := valueWindows_table
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [valueWindow_outputValue S (by decide)]
    simp [t3, t7, t11, wordOf]

theorem flagSlot_eq : flagSlot = 52 := by decide

theorem fillSlot_eq : fillSlot = 53 := by decide

/-- An input word is its windows' word over the lanes, the flag word and the fill limb. -/
theorem inputWordK_eq (L : KeccakState) (F fill1 : K) {v : ℕ} (hv : v < 41) :
    inputWordK L F fill1 v = K.ofLane (wordOf (inputWordWindows v) fun s ↦
      if s = flagSlot then F.lane else if s = fillSlot then fill1.lane else Keccak.lane L s) := by
  unfold inputWordK inputWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by
    simpa [keccakInputWords, keccakFlagCount] using hv)]
  rfl

/-- The input words of a row's lanes that its cells read. -/
theorem inputWordK_table (L : KeccakState) (F fill1 : K) :
    inputWordK L F fill1 iwLo16In2 = K.ofLane (Keccak.lane L 2 &&& 65535) ∧
      inputWordK L F fill1 iwLo16In7 = K.ofLane (Keccak.lane L 7 &&& 65535) ∧
      inputWordK L F fill1 iwLo32In9 = K.ofLane (Keccak.lane L 9 &&& 4294967295) ∧
      inputWordK L F fill1 iwUswIn3 = K.ofLane (byteSwap (Keccak.lane L 3)) ∧
      inputWordK L F fill1 iwVswIn4 = K.ofLane (byteSwap (Keccak.lane L 4)) ∧
      inputWordK L F fill1 iwMidIn7 = K.ofLane ((Keccak.lane L 7 >>> 16 &&& 4294967295) <<< 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [inputWordK_eq L F fill1 (by decide)]
  all_goals congr 1
  · simp [inputWordWindows, iwLo16In2, keccakFlagCount, flagSlot_eq, fillSlot_eq, wordOf]
  · simp [inputWordWindows, iwLo16In7, iwLo16In2, keccakFlagCount, flagSlot_eq, fillSlot_eq, wordOf]
  · simp [inputWordWindows, iwLo32In9, iwLo16In7, iwLo16In2, keccakFlagCount, flagSlot_eq, fillSlot_eq,
      wordOf]
  · apply eq_of_bytes
    intro k hk
    rw [byteOf_byteSwap _ hk]
    simp only [inputWordWindows, iwUswIn3, iwLo32In9, iwLo16In7, iwLo16In2, keccakFlagCount,
      swapWindows]
    interval_cases k <;> simp (disch := decide) [wordOf, flagSlot_eq, fillSlot_eq, List.range_succ,
      byteOf_shiftLeft', byteOf_shiftRight']
  · apply eq_of_bytes
    intro k hk
    rw [byteOf_byteSwap _ hk]
    simp only [inputWordWindows, iwVswIn4, iwUswIn3, iwLo32In9, iwLo16In7, iwLo16In2,
      keccakFlagCount, swapWindows]
    interval_cases k <;> simp (disch := decide) [wordOf, flagSlot_eq, fillSlot_eq, List.range_succ,
      byteOf_shiftLeft', byteOf_shiftRight']
  · simp [inputWordWindows, iwMidIn7, iwVswIn4, iwUswIn3, iwLo32In9, iwLo16In7, iwLo16In2,
      keccakFlagCount, flagSlot_eq, fillSlot_eq, wordOf]

/-- The input words a right node's cells read: the value at byte `58` as a truncated output's two
cells, `R0` (bits `16…63` of lane `7`, then bits `0…15` of lane `8`), `R1` and `R2`. -/
theorem inputWordK_r58 (L : KeccakState) (F fill1 : K) :
    inputWordK L F fill1 iwR58 = K.ofLane (Keccak.lane L 7 >>> 16 ^^^ Keccak.lane L 8 <<< 48) ∧
      inputWordK L F fill1 (iwR58 + 1) =
        K.ofLane (Keccak.lane L 8 >>> 16 ^^^ Keccak.lane L 9 <<< 48) ∧
      inputWordK L F fill1 (iwR58 + 2) = K.ofLane (Keccak.lane L 9 >>> 16 &&& 65535) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [inputWordK_eq L F fill1 (by decide)]
  all_goals congr 1
  all_goals
    apply eq_of_bytes
    intro k hk
    simp only [inputWordWindows, iwR58, iwMidIn7, iwVswIn4, iwUswIn3, iwLo32In9, iwLo16In7,
      iwLo16In2, keccakFlagCount]
    interval_cases k <;> simp (disch := decide) [wordOf, flagSlot_eq, fillSlot_eq, byteOf_shiftLeft',
      byteOf_shiftRight']

/-! ## The state thirteen cells hold -/

/-- The cell holding lane `l` in the layout `odd` (`cellLanes`): the capacity lanes `17…24` in
cells `9…12` in both layouts. -/
def laneCell (odd : Bool) (l : ℕ) : Fin 13 :=
  ⟨(if odd || 17 ≤ l then (l + 1) / 2 else l / 2) % 13, Nat.mod_lt _ (by decide)⟩

/-- The limb holding lane `l` in the layout `odd`. -/
def laneLimb (odd : Bool) (l : ℕ) : ℕ := if odd || 17 ≤ l then (l + 1) % 2 else l % 2

/-- Lane `l` of the state thirteen cells hold in the layout `odd`: limb `laneLimb odd l` of cell
`laneCell odd l`. -/
def cellLane (cells : Fin 13 → E) (odd : Bool) (l : Fin 25) : UInt64 :=
  (cells (laneCell odd l) |>.limb (if laneLimb odd l = 0 then 0 else 1)).lane

/-- **The state the cells hold, lane by lane.** -/
theorem stateOfCells_eq_ofFn (cells : Fin 13 → E) (odd : Bool) :
    stateOfCells cells odd = Vector.ofFn (cellLane cells odd) := by
  cases odd <;> kernel_rfl

/-- Lane `l` of the state the cells hold. -/
theorem lane_stateOfCells (cells : Fin 13 → E) (odd : Bool) {l : ℕ} (hl : l < 25) :
    Keccak.lane (stateOfCells cells odd) l =
      (cells (laneCell odd l) |>.limb (if laneLimb odd l = 0 then 0 else 1)).lane := by
  rw [stateOfCells_eq_ofFn, lane_ofFn _ hl]
  rfl

/-! ## A row's cells -/

/-- The limb of a row's cell holding lane `l?`: the input lane, `fill0` where it holds no lane. -/
def rowLimb (L : KeccakState) (fill0 : K) : Option ℕ → K
  | some l => laneK L l
  | none => fill0

/-- The terms the flags add to limb `h` of cell `c` (`flushesKeccak`): `fill0` under a stream
write; `lo16(in_2)` under `dig`; `in_3 + Usw(in_3)` under `kp`; `imm` and, under a shift `s`,
`in_4 + x^(8 − s)·Vsw(in_4)`; `in_5 + R0` and `in_6 + R1` under `nodeR`; on cell `4`'s low limb
`lo16(in_7)` under `start`, `x^16` under `chain`, `mid(in_7) + x^48` under `enc`,
`in_7 + lo16(in_7)` under `nodeL`, `in_7 + R2` under `nodeR`; `in_8` on its high limb under a
node; `lo32(in_9)` on cell `5`'s low limb under a node. -/
def cellExtra (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill0 imm : K) : ℕ → ℕ → K
  | 0, 0 => if f.sw.isSome then fill0 else 0
  | 1, 0 => if f.dig then W iwLo16In2 else 0
  | 2, 0 => if f.kp then laneK L 3 + W iwUswIn3 else 0
  | 2, 1 => imm + match f.shift with
    | some s => laneK L 4 + g ^ (8 - s.val) * W iwVswIn4
    | none => 0
  | 3, 0 => if f.nodeR then laneK L 5 + W iwR58 else 0
  | 3, 1 => if f.nodeR then laneK L 6 + W (iwR58 + 1) else 0
  | 4, 0 => (if f.start then W iwLo16In7 else 0) + (if f.chain then g ^ 16 else 0) +
    (if f.enc then W iwMidIn7 + g ^ 48 else 0) + (if f.nodeL then laneK L 7 + W iwLo16In7 else 0) +
    (if f.nodeR then laneK L 7 + W (iwR58 + 2) else 0)
  | 4, 1 => (if f.nodeL then laneK L 8 else 0) + (if f.nodeR then laneK L 8 else 0)
  | 5, 0 => (if f.nodeL then W iwLo32In9 else 0) + (if f.nodeR then W iwLo32In9 else 0)
  | _, _ => 0

/-- **The thirteen cells a row reads** under the flags `f`: of its input lanes `L`, its input
words `W`, its fill limb `fill0` and its immediate (`flushesKeccak`). -/
def rowCells (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill0 imm : K) (c : Fin 13) : E :=
  E.ofLimbs (rowLimb L fill0 (cellLanes f.odd c).1 + cellExtra f L W fill0 imm c 0)
    (rowLimb L fill0 (cellLanes f.odd c).2 + cellExtra f L W fill0 imm c 1)

/-- The cells a row's step reads: `rowCells`, a cell the flags leave unread `0`. -/
def rowCellsU (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill0 imm : K) (c : Fin 13) :
    E :=
  if f.unread c then 0 else rowCells f L W fill0 imm c

theorem rowCellsU_apply (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill0 imm : K)
    (c : Fin 13) :
    rowCellsU f L W fill0 imm c = if f.unread c then 0 else rowCells f L W fill0 imm c :=
  rfl

/-- The byte of the input state where a step's hinted value starts: `0` under `dig`, `40` under
`start` and `nodeR`, `58` otherwise (a left node's sibling, an encoding's counter). -/
def hintOffset (f : KeccakFlagBits) : ℕ := if f.dig then 0 else if f.start || f.nodeR then 40 else 58

/-- The `18` bytes of a state from byte `o`. -/
def stateBytesAt (o : ℕ) (L : KeccakState) : Vector UInt8 18 :=
  Vector.ofFn fun i ↦ byteOf (Keccak.lane L ((o + i) / 8)) ((o + i) % 8)

/-- **The hinted value an input state carries**: its `18` bytes from `hintOffset`. -/
def keccakHint (f : KeccakFlagBits) (L : KeccakState) : Vector UInt8 18 :=
  stateBytesAt (hintOffset f) L

theorem stateBytesAt_getElem?_getD (o : ℕ) (L : KeccakState) {i : ℕ} (hi : i < 18) :
    (stateBytesAt o L).toList[i]?.getD 0 = byteOf (Keccak.lane L ((o + i) / 8)) ((o + i) % 8) := by
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [stateBytesAt]

/-- The windows of the hinted values the input reads: at byte `0` (`dig`), `40` (`start`,
`nodeR`) and `58` (`nodeL`, an encoding's counter). -/
theorem stateBytesAt_windows (L : KeccakState) :
    valueWindow (stateBytesAt 0 L).toList 0 = Keccak.lane L 0 ∧
      valueWindow (stateBytesAt 0 L).toList 8 = Keccak.lane L 1 ∧
      valueWindow (stateBytesAt 0 L).toList 16 = Keccak.lane L 2 &&& 65535 ∧
      valueWindow (stateBytesAt 40 L).toList 0 = Keccak.lane L 5 ∧
      valueWindow (stateBytesAt 40 L).toList 8 = Keccak.lane L 6 ∧
      valueWindow (stateBytesAt 40 L).toList 16 = Keccak.lane L 7 &&& 65535 ∧
      valueWindow (stateBytesAt 58 L).toList (-2) = Keccak.lane L 7 ^^^ (Keccak.lane L 7 &&& 65535) ∧
      valueWindow (stateBytesAt 58 L).toList 6 = Keccak.lane L 8 ∧
      valueWindow (stateBytesAt 58 L).toList 14 = Keccak.lane L 9 &&& 4294967295 ∧
      (valueWindow (stateBytesAt 58 L).toList 0 &&& 4294967295 : UInt64) =
        (Keccak.lane L 7 >>> (16 : UInt64)) &&& 4294967295 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply eq_of_bytes
    intro k hk
    interval_cases k <;> simp (disch := decide) [byteOf_valueWindow, stateBytesAt,
      byteOf_shiftRight']

private theorem add_imm (a i t : K) : a + (i + t) + i = a + (0 + t) := by
  rw [zero_add, add_comm i t, ← add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem ite_limb (c : Prop) [Decidable c] (a b : E) (i : Fin 2) :
    (if c then a else b).limb i = if c then a.limb i else b.limb i := by
  split <;> rfl

private theorem ite_lane (c : Prop) [Decidable c] (a b : K) :
    (if c then a else b).lane = if c then a.lane else b.lane := by
  split <;> rfl

/-- **The state a row's cells hold, lane by lane**: the input lane plus what the flags add to its
limb (the immediate cancelled), zero in a cell left unread. -/
theorem lane_stateOfCells_rowCells (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K)
    (fill0 imm : K) {odd : Bool} (hodd : f.odd = odd) {l : ℕ} (hl : l < 25) :
    Keccak.lane (stateOfCells (withImmediate (rowCellsU f L W fill0 imm) imm) odd) l =
      (if f.unread (laneCell f.odd l) then 0 else
        (laneK L l + cellExtra f L W fill0 0 (laneCell f.odd l) (laneLimb f.odd l)).lane) := by
  subst hodd
  rw [lane_stateOfCells _ _ hl]
  obtain ⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩ := f
  cases odd <;> interval_cases l <;>
    simp [withImmediate, rowCells, cellLanes, rowLimb, laneCell, laneLimb,
      KeccakFlagBits.unread, cellExtra, add_imm, ite_limb, ite_lane, limb_zero, limb_add,
      rowCellsU_apply]

/-! ## The flag combinations a row's input sees -/

/-- The clauses of `KeccakFlagBits.valid` on the flags `keccakInput` reads. -/
def KeccakFlagBits.inputValid (f : KeccakFlagBits) : Bool :=
  let source := [f.start, f.chain, f.nodeL, f.nodeR, f.enc].count true
  let node := f.nodeL || f.nodeR
  source ≤ 1 && (source == 0 || f.odd) && (f.shift.isNone || node || f.start) &&
    (!f.kp || f.odd) && (!f.dig || (!f.odd && source == 0))

theorem KeccakFlagBits.inputValid_of_valid {f : KeccakFlagBits} (h : f.valid = true) :
    f.inputValid = true := by
  simp only [KeccakFlagBits.valid, KeccakFlagBits.inputValid, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hA⟩, hB⟩, hC⟩, -⟩, hD⟩, hE⟩ := h
  exact ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩

/-- A stream write is in the odd layout. -/
theorem KeccakFlagBits.sw_odd {f : KeccakFlagBits} (h : f.valid = true) :
    f.sw.isNone = true ∨ f.odd = true := by
  simp only [KeccakFlagBits.valid, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨-, hE | hE⟩, -⟩, -⟩ := h
  · exact Or.inl hE
  · exact Or.inr hE.2

/-- A stream write's second cell is whole. -/
theorem KeccakFlagBits.sw_trunc {f : KeccakFlagBits} (h : f.valid = true) :
    f.sw.isSome = true → f.trunc = false := by
  intro hs
  simp only [KeccakFlagBits.valid, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨-, hE | hE⟩, -⟩, -⟩ := h
  · cases hsw : f.sw <;> simp_all
  · simpa using hE.1.2

/-- The flags `keccakInput` reads, `(odd, kp, start, chain, nodeL, nodeR, dig, enc, shift)` with
the shift's presence. -/
def KeccakFlagBits.inputKey (f : KeccakFlagBits) :
    Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  (f.odd, f.kp, f.start, f.chain, f.nodeL, f.nodeR, f.dig, f.enc, f.shift.isSome)

/-- The twenty input forms of valid flags: a plain block (even, odd, odd with the key pair word),
the digest, and `start`, `nodeL`, `nodeR` with or without the key pair word and with or without a
shift, `chain` and `enc` with or without the key pair word. -/
def inputKeys : List (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  [(false, false, false, false, false, false, false, false, false),
   (true, false, false, false, false, false, false, false, false),
   (true, true, false, false, false, false, false, false, false),
   (false, false, false, false, false, false, true, false, false)] ++
  ([false, true].flatMap fun kp ↦
    [(true, kp, false, true, false, false, false, false, false),
     (true, kp, false, false, false, false, false, true, false)] ++
    [false, true].flatMap fun x ↦
      [(true, kp, true, false, false, false, false, false, x),
       (true, kp, false, false, true, false, false, false, x),
       (true, kp, false, false, false, true, false, false, x)])

theorem inputKey_mem {f : KeccakFlagBits} (h : f.inputValid = true) : f.inputKey ∈ inputKeys := by
  have key : ∀ odd kp start chain nodeL nodeR dig enc sh : Bool,
      (!(decide ([start, chain, nodeL, nodeR, enc].count true ≤ 1) &&
          ([start, chain, nodeL, nodeR, enc].count true == 0 || odd) &&
          (!sh || (nodeL || nodeR) || start) && (!kp || odd) &&
          (!dig || (!odd && [start, chain, nodeL, nodeR, enc].count true == 0))) ||
        inputKeys.contains (odd, kp, start, chain, nodeL, nodeR, dig, enc, sh)) = true := by
    decide
  have e : f.shift.isNone = !f.shift.isSome := by cases f.shift <;> rfl
  have hk := key f.odd f.kp f.start f.chain f.nodeL f.nodeR f.dig f.enc f.shift.isSome
  rw [← e] at hk
  simp only [KeccakFlagBits.inputValid] at h
  rw [h, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hk
  exact hk

/-! ## The input of a row -/

private theorem shift_word (a imm y c : K) (hc : c ≠ 0) :
    (a + (imm + (a + c * y)) + imm) * K.inv c = y := by
  have h : a + (imm + (a + c * y)) + imm = c * y := by
    linear_combination (a + imm) * CharTwo.two_eq_zero (R := K)
  rw [h, mul_comm c y]
  exact mul_inv_cancel_right₀ hc y

theorem guard_bind_eq_some {p : Prop} [Decidable p] {α : Type} (f : Unit → Option α) (x : α) :
    (guard p : Option Unit).bind f = some x ↔ p ∧ f () = some x := by
  by_cases h : p <;> simp [h]

/-- The lanes of `x^16` and `x^48`, the padding bytes `chain` and `enc` add: bits `16` and
`48`. -/
theorem lane_g_pow16 : (g ^ 16).lane = (1 : UInt64) <<< 16 := by decide +kernel

theorem lane_g_pow48 : (g ^ 48).lane = (1 : UInt64) <<< 48 := by decide +kernel

/-- `keccakInput_rowCells`'s statement for the flags `f`. -/
def InputFromCells (f : KeccakFlags) : Prop :=
  ∀ (L : KeccakState) (fill0 fill1 imm : K),
    keccakInput f (rowCellsU f.toKeccakFlagBits L (inputWordK L (keccakFlagWord f) fill1) fill0 imm)
      imm (keccakHint f.toKeccakFlagBits L).toList = some L

/-- A stream write's guard on cell `0`'s low limb, which its fill limb cancels. -/
theorem sw_guard_bind {α : Type} (c : Prop) [Decidable c] (a : K) (x : Option α) :
    (if c then (guard ((a + if c then a else 0) = 0) : Option Unit).bind (fun _ ↦ x) else x) = x := by
  by_cases hc : c <;> simp [hc, CharTwo.add_self_eq_zero]

/-- A guard under a condition. -/
theorem ite_guard_bind_eq_some {c p : Prop} [Decidable c] [Decidable p] {α : Type} (x : Option α)
    (y : α) :
    (if c then (guard p : Option Unit).bind (fun _ ↦ x) else x) = some y ↔ (c → p) ∧ x = some y := by
  by_cases hc : c <;> by_cases hp : p <;> simp [hc, hp]

set_option hygiene false in
/-- Proves `InputFromCells f` from the input key `h` of `f`: the input's lanes, lane by lane, and
its guards, byte by byte. -/
local macro "input_from_cells" : tactic => `(tactic| (
  intro L fill0 fill1 imm
  have hsw := KeccakFlagBits.sw_odd f.valid
  obtain ⟨w0', w1', w2', w3', w4', w5', w6', w7', w8', w9'⟩ := stateBytesAt_windows L
  obtain ⟨r0, r1, r2⟩ := inputWordK_r58 L (keccakFlagWord f) fill1
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [KeccakFlagBits.inputKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs⟩ := h
  try (simp only [Bool.false_eq_true, or_false, Option.isNone_iff_eq_none] at hsw
       subst hsw)
  rcases shift with _ | s <;> simp only [Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, reduceCtorEq] at hs
  all_goals
    simp only [keccakInput]
    simp (disch := first | rfl | decide) [guard_bind_eq_some, sw_guard_bind,
      lane_stateOfCells_rowCells, laneCell, rowCellsU_apply, rowCells, cellLanes, rowLimb, laneK,
      laneLimb, KeccakFlagBits.unread, cellExtra, keccakHint, hintOffset, w0', w1', w2',
      w3', w4', w5', w6', w7', w8', w9', r0, r1, r2, inputWordK_table, lane_g_pow16,
      lane_g_pow48, UInt64.xor_assoc]
    repeat' apply And.intro
    all_goals try
      (apply state_ext
       intro l hl
       interval_cases l <;> simp (disch := first | rfl | decide) [lane_set,
         lane_stateOfCells_rowCells, laneCell, laneLimb, laneK, KeccakFlagBits.unread, cellExtra,
         UInt64.xor_assoc])
    all_goals try simp only [shift_word _ _ _ _ (pow_ne_zero _ g_ne_zero), K.lane_ofLane,
      byteSwap_byteSwap]
    all_goals
      apply eq_of_bytes
      intro k hk
      interval_cases k <;> simp (disch := decide) [byteOf_shiftLeft', byteOf_shiftRight',
        byteOf_byteSwap, UInt8.xor_comm, UInt8.xor_left_comm', UInt8.xor_self,
        UInt8.xor_cancel_left]))

private theorem inputFromCells_0 (f : KeccakFlags)
    (h : f.inputKey = (false, false, false, false, false, false, false, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_1 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, false, false, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_2 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, false, false, false, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_3 (f : KeccakFlags)
    (h : f.inputKey = (false, false, false, false, false, false, true, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_4 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, true, false, false, false, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_5 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, false, false, true, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_6 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, false, false, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_7 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, true, false, false, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_8 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, true, false, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_9 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, false, false, false, true)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_10 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, true, false, false, false, true)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_11 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, true, false, false, true)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_12 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, true, false, false, false, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_13 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, false, false, false, true, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_14 (f : KeccakFlags)
    (h : f.inputKey = (true, true, true, false, false, false, false, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_15 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, true, false, false, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_16 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, false, true, false, false, false)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_17 (f : KeccakFlags)
    (h : f.inputKey = (true, true, true, false, false, false, false, false, true)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_18 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, true, false, false, false, true)) :
    InputFromCells f := by
  input_from_cells

private theorem inputFromCells_19 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, false, true, false, false, true)) :
    InputFromCells f := by
  input_from_cells

/-- **The input a row's cells form is its lanes**: `keccakInput` of the cells a row with lanes `L`
reads under valid flags `f` (`rowCellsU`) and the hinted value `L` carries is `L`. -/
theorem keccakInput_rowCells (f : KeccakFlags) (L : KeccakState) (fill0 fill1 imm : K) :
    keccakInput f (rowCellsU f.toKeccakFlagBits L (inputWordK L (keccakFlagWord f) fill1) fill0 imm)
      imm (keccakHint f.toKeccakFlagBits L).toList = some L := by
  have hk := inputKey_mem (KeccakFlagBits.inputValid_of_valid f.valid)
  simp only [inputKeys, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [inputFromCells_0 f h L fill0 fill1 imm, inputFromCells_1 f h L fill0 fill1 imm,
    inputFromCells_2 f h L fill0 fill1 imm, inputFromCells_3 f h L fill0 fill1 imm,
    inputFromCells_4 f h L fill0 fill1 imm, inputFromCells_5 f h L fill0 fill1 imm,
    inputFromCells_6 f h L fill0 fill1 imm, inputFromCells_7 f h L fill0 fill1 imm,
    inputFromCells_8 f h L fill0 fill1 imm, inputFromCells_9 f h L fill0 fill1 imm,
    inputFromCells_10 f h L fill0 fill1 imm, inputFromCells_11 f h L fill0 fill1 imm,
    inputFromCells_12 f h L fill0 fill1 imm, inputFromCells_13 f h L fill0 fill1 imm,
    inputFromCells_14 f h L fill0 fill1 imm, inputFromCells_15 f h L fill0 fill1 imm,
    inputFromCells_16 f h L fill0 fill1 imm, inputFromCells_17 f h L fill0 fill1 imm,
    inputFromCells_18 f h L fill0 fill1 imm, inputFromCells_19 f h L fill0 fill1 imm]

/-! ## The cells of an input -/

theorem K.ext_lane {a b : K} (h : a.lane = b.lane) : a = b := by
  cases a; cases b; simp_all

theorem mul_mul_inv_cancel {x : K} (hx : x ≠ 0) (y : K) : x * (y * K.inv x) = y := by
  show x * (y * x⁻¹) = y
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ hx, mul_one]

theorem UInt64.xor_left_comm' (a b c : UInt64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← UInt64.xor_assoc, UInt64.xor_comm a b, UInt64.xor_assoc]

theorem E.ext_limbs {x z : E} (h0 : x.limb 0 = z.limb 0) (h1 : x.limb 1 = z.limb 1) : x = z := by
  rw [← ofLimbs_limb x, ← ofLimbs_limb z, h0, h1]

/-- `rowCells_of_keccakInput`'s statement for the flags `f`. -/
def CellsFromInput (f : KeccakFlags) : Prop :=
  ∀ (cells : Fin 13 → E) (imm : K) (v : List UInt8) (input : KeccakState) (fill0 fill1 : K),
    (∀ c, f.unread c = true → cells c = 0) →
    (f.odd = true → (cells 0).limb 0 = fill0 + if f.sw.isSome then fill0 else 0) →
    (f.odd = false → (cells 8).limb 1 = fill0) →
    keccakInput f cells imm v = some input →
    ∀ c, cells c = rowCellsU f.toKeccakFlagBits input
      (inputWordK input (keccakFlagWord f) fill1) fill0 imm c

/-- A word is its eight bytes. -/
theorem UInt64.eq_iff_bytes (a b : UInt64) :
    a = b ↔ byteOf a 0 = byteOf b 0 ∧ byteOf a 1 = byteOf b 1 ∧ byteOf a 2 = byteOf b 2 ∧
      byteOf a 3 = byteOf b 3 ∧ byteOf a 4 = byteOf b 4 ∧ byteOf a 5 = byteOf b 5 ∧
      byteOf a 6 = byteOf b 6 ∧ byteOf a 7 = byteOf b 7 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ eq_of_bytes fun k hk ↦ ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  interval_cases k <;> assumption

set_option hygiene false in
/-- Proves a word identity byte by byte, with the input's guards `hg`, read byte by byte. -/
local macro "guard_bytes" : tactic => `(tactic| (
  first | clear * - hg | clear * -
  apply eq_of_bytes
  intro k hk
  interval_cases k <;> simp_all [byteOf_shiftLeft', byteOf_shiftRight',
    byteOf_byteSwap, byteOf_valueWindow, UInt8.xor_comm, UInt8.xor_left_comm', UInt8.xor_self,
    UInt8.xor_cancel_left]))

set_option hygiene false in
/-- Proves `CellsFromInput f` from the input key `h` of `f`: each read cell's limbs from the
input's lanes, byte by byte, its guards read byte by byte. -/
local macro "cells_from_input" : tactic => `(tactic| (
  intro cells imm v input fill0 fill1 hskip hfill0 hfill8 hin c
  have hsw := KeccakFlagBits.sw_odd f.valid
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [KeccakFlagBits.inputKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs⟩ := h
  try (simp only [Bool.false_eq_true, or_false, Option.isNone_iff_eq_none] at hsw
       subst hsw)
  rcases shift with _ | s <;> simp only [Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, reduceCtorEq] at hs
  all_goals
    simp only [keccakInput] at hin
    simp (disch := first | rfl | decide) [guard_bind_eq_some, ite_guard_bind_eq_some,
      lane_stateOfCells, laneCell, laneLimb, withImmediate, UInt64.xor_assoc] at hin
    try simp only [UInt64.eq_iff_bytes, ← and_assoc] at hin
    first | obtain ⟨hg, rfl⟩ : _ ∧ _ := hin | subst hin
    simp only [forall_const, Bool.false_eq_true, IsEmpty.forall_iff] at hfill0 hfill8
    fin_cases c
    all_goals
      rw [rowCellsU_apply]
      split_ifs with hc
      · exact hskip _ hc
      · first
          | exact absurd rfl hc
          | (refine E.ext_limbs ?_ ?_ <;> apply K.ext_lane <;>
              simp (disch := first | rfl | decide | exact pow_ne_zero _ g_ne_zero) [rowCells,
                cellLanes, rowLimb, cellExtra, laneK, lane_set, lane_stateOfCells, laneCell,
                laneLimb, withImmediate, inputWordK_table, inputWordK_r58, hfill0, hfill8,
                limb_add, byteSwap_byteSwap, mul_mul_inv_cancel, lane_g_pow16, lane_g_pow48,
                UInt64.xor_assoc, UInt64.xor_comm, UInt64.xor_left_comm', UInt64.xor_self,
                UInt64.xor_cancel_left'] <;>
              guard_bytes)))

private theorem cellsFromInput_0 (f : KeccakFlags)
    (h : f.inputKey = (false, false, false, false, false, false, false, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_1 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, false, false, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_2 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, false, false, false, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_3 (f : KeccakFlags)
    (h : f.inputKey = (false, false, false, false, false, false, true, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_4 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, true, false, false, false, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_5 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, false, false, true, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_6 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, false, false, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_7 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, true, false, false, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_8 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, true, false, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_9 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, false, false, false, true)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_10 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, true, false, false, false, true)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_11 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, true, false, false, true)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_12 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, true, false, false, false, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_13 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, false, false, false, true, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_14 (f : KeccakFlags)
    (h : f.inputKey = (true, true, true, false, false, false, false, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_15 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, true, false, false, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_16 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, false, true, false, false, false)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_17 (f : KeccakFlags)
    (h : f.inputKey = (true, true, true, false, false, false, false, false, true)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_18 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, true, false, false, false, true)) :
    CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_19 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, false, true, false, false, true)) :
    CellsFromInput f := by
  cells_from_input

/-- **Cells that form an input are its row's cells**: when `keccakInput` forms `input` from the
cells `cells` (an unread cell `0`) and a hinted value, each cell is `rowCellsU` of `input`, with the
fill limb `fill0` the limb holding no lane (`0` under a stream write, which reads it zero). -/
theorem rowCells_of_keccakInput (f : KeccakFlags) (cells : Fin 13 → E) (imm : K) (v : List UInt8)
    (input : KeccakState) (fill0 fill1 : K)
    (hskip : ∀ c, f.unread c = true → cells c = 0)
    (hfill0 : f.odd = true → (cells 0).limb 0 = fill0 + if f.sw.isSome then fill0 else 0)
    (hfill8 : f.odd = false → (cells 8).limb 1 = fill0)
    (h : keccakInput f cells imm v = some input) (c : Fin 13) :
    cells c = rowCellsU f.toKeccakFlagBits input (inputWordK input (keccakFlagWord f) fill1) fill0
      imm c := by
  have hk := inputKey_mem (KeccakFlagBits.inputValid_of_valid f.valid)
  simp only [inputKeys, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h'
  exacts [cellsFromInput_0 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_1 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_2 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_3 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_4 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_5 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_6 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_7 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_8 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_9 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_10 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_11 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_12 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_13 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_14 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_15 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_16 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_17 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_18 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c,
    cellsFromInput_19 f h' cells imm v input fill0 fill1 hskip hfill0 hfill8 h c]

/-! ## The cells a row writes -/

/-- Whether a row with the flags `f` writes cell `c` from `[o_out]`: all thirteen under `st`, the
first under `w0`, the second under `w1`. -/
def KeccakFlagBits.writes (f : KeccakFlagBits) (c : Fin 13) : Bool :=
  f.st || (c.val == 0 && f.w0) || (c.val == 1 && f.w1)

/-- The four limbs a stream write at byte `2·sc` writes to `[o_out]` and `[g · o_out]`, from the
output words `O`, the input words `W` (`fill1`'s low bytes) and the fill limbs. -/
def streamLimbs (O W : ℕ → K) (fill0 fill1 : K) : ℕ → Vector K 4
  | 0 => #v[O 0, O 1, O 25 + fill1 + W (iwFillLo + 0), fill0]
  | 1 => #v[O 28 + W (iwFillLo + 0), O 31, O 34 + fill1 + W (iwFillLo + 1), fill0]
  | 2 => #v[O 27 + W (iwFillLo + 1), O 30, O 33 + fill1 + W (iwFillLo + 2), fill0]
  | 3 => #v[O 26 + W (iwFillLo + 2), O 29, O 32, fill0]
  | 4 => #v[fill0, O 0, O 1, O 25 + fill1 + W (iwFillLo + 0)]
  | 5 => #v[fill0, O 28 + W (iwFillLo + 0), O 31, O 34 + fill1 + W (iwFillLo + 1)]
  | 6 => #v[fill0, O 27 + W (iwFillLo + 1), O 30, O 33 + fill1 + W (iwFillLo + 2)]
  | 7 => #v[fill0, O 26 + W (iwFillLo + 2), O 29, O 32]
  | _ => #v[0, 0, 0, 0]

/-- The limb of a written cell holding output lane `l?`, zero where it holds no lane. -/
def outLimb (O : ℕ → K) : Option ℕ → K
  | some l => O l
  | none => 0

/-- **The cell a row writes at `g^c · o_out`** under the flags `f`, from its output words `O`, its
input words `W` and its fill limbs (`flushesKeccak`): the output's lanes in the layout `outOdd`,
under `trunc` the second cell the piece then zero, the first two cells a stream write's limbs under
`sw`. -/
def writeCell (f : KeccakFlagBits) (O W : ℕ → K) (fill0 fill1 : K) (c : Fin 13) : E :=
  let lo := outLimb O (cellLanes f.outOdd c).1
  let hi := outLimb O (cellLanes f.outOdd c).2
  match f.sw, c.val with
  | some sc, 0 => E.ofLimbs (streamLimbs O W fill0 fill1 sc)[0] (streamLimbs O W fill0 fill1 sc)[1]
  | some sc, 1 => E.ofLimbs (streamLimbs O W fill0 fill1 sc)[2] (streamLimbs O W fill0 fill1 sc)[3]
  | none, 1 => if f.trunc then E.ofLimbs (O 25) 0 else E.ofLimbs lo hi
  | _, _ => E.ofLimbs lo hi

/-- Writing the state excludes a stream write and `trunc`. -/
theorem KeccakFlagBits.st_facts {f : KeccakFlagBits} (h : f.valid = true) (hst : f.st = true) :
    f.sw = none ∧ f.trunc = false := by
  obtain ⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩ := f
  simp only at hst
  subst hst
  cases w0 <;> cases w1 <;> cases trunc <;> rcases sw with _ | c <;> simp_all [KeccakFlagBits.valid]

/-- The odd output layout writes the state. -/
theorem KeccakFlagBits.outOdd_st {f : KeccakFlagBits} (h : f.valid = true) (ho : f.outOdd = true) :
    f.st = true := by
  obtain ⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩ := f
  simp only at ho ⊢
  subst ho
  cases st <;> simp_all [KeccakFlagBits.valid]

/-- **The state's cells, written under `st`**: the output's thirteen cells in the layout
`outOdd`. -/
theorem writeCell_st (f : KeccakFlags) (S : KeccakState) (W : ℕ → K) (fill0 fill1 : K)
    (hst : f.st = true) (c : Fin 13) :
    writeCell f.toKeccakFlagBits (outputWordK S) W fill0 fill1 c = cellsOfState S f.outOdd c := by
  obtain ⟨hsw, htr⟩ := KeccakFlagBits.st_facts f.valid hst
  unfold writeCell
  rw [hsw]
  cases f.outOdd <;> fin_cases c <;>
    simp [htr, cellsOfState, cellLanes, outLimb, outputWordK_lane, laneK]

/-- **The digest's cells**: without a stream write, the first cell is the output's first cell and
the second its second (`trunc` read off the flags), in the even layout. -/
theorem writeCell_first (f : KeccakFlags) (S : KeccakState) (W : ℕ → K) (fill0 fill1 : K)
    (hst : f.st = false) (hsw : f.sw = none) :
    writeCell f.toKeccakFlagBits (outputWordK S) W fill0 fill1 0 = firstOutputCell S ∧
      writeCell f.toKeccakFlagBits (outputWordK S) W fill0 fill1 1 =
        secondOutputCell f.trunc S := by
  have ho : f.outOdd = false := by
    cases h : f.outOdd
    · rfl
    · simp [KeccakFlagBits.outOdd_st f.valid h] at hst
  unfold writeCell
  rw [hsw, ho]
  refine ⟨?_, ?_⟩
  · simp [firstOutputCell, cellLanes, outLimb, outputWordK_lane, laneK]
  · cases f.trunc <;>
      simp [secondOutputCell, cellLanes, outLimb, outputWordK_lane, outputWordK_piece, laneK,
        ofK_eq_ofLimbs]

/-- The input words of `fill1`'s low bytes. -/
theorem inputWordK_fills (L : KeccakState) (F fill1 : K) :
    inputWordK L F fill1 iwFillLo = K.ofLane (fill1.lane &&& 65535) ∧
      inputWordK L F fill1 (iwFillLo + 1) = K.ofLane (fill1.lane &&& 4294967295) ∧
      inputWordK L F fill1 (iwFillLo + 2) = K.ofLane (fill1.lane &&& 281474976710655) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [inputWordK_eq L F fill1 (by decide)]
    congr 1
    simp [inputWordWindows, iwFillLo, iwLo16In2, iwLo16In7, iwLo32In9, iwUswIn3, iwVswIn4, iwMidIn7,
      iwR58, keccakFlagCount, flagSlot_eq, fillSlot_eq, wordOf]

/-- **A stream write's cells hold the output's value at its byte**: the two cells a row writes
under `sw` (`streamLimbs`), of the output's words and the fill limbs, put the output's `18` bytes
at bytes `2·sc` to `2·sc + 17` (`streamWindow`). -/
theorem streamWindow_writeCell (f : KeccakFlags) (S L : KeccakState) (F fill0 fill1 : K)
    {sc : Fin 8} (hsw : f.sw = some sc) :
    streamWindow sc (writeCell f.toKeccakFlagBits (outputWordK S) (inputWordK L F fill1) fill0 fill1 0)
      (writeCell f.toKeccakFlagBits (outputWordK S) (inputWordK L F fill1) fill0 fill1 1) =
      outputValue S := by
  unfold writeCell
  rw [hsw]
  clear hsw
  obtain ⟨f0, f1, f2⟩ := inputWordK_fills L F fill1
  have o0 := outputWordK_lane S (w := 0) (by decide)
  have o1 := outputWordK_lane S (w := 1) (by decide)
  have o25 := outputWordK_piece S
  have o26 : outputWordK S 26 = K.ofLane (valueWindow (outputValue S) (-6)) := by
    rw [show (26 : ℕ) = windowWord (-6) by decide]; exact outputWordK_window S (by decide)
  have o27 : outputWordK S 27 = K.ofLane (valueWindow (outputValue S) (-4)) := by
    rw [show (27 : ℕ) = windowWord (-4) by decide]; exact outputWordK_window S (by decide)
  have o28 : outputWordK S 28 = K.ofLane (valueWindow (outputValue S) (-2)) := by
    rw [show (28 : ℕ) = windowWord (-2) by decide]; exact outputWordK_window S (by decide)
  have o29 : outputWordK S 29 = K.ofLane (valueWindow (outputValue S) 2) := by
    rw [show (29 : ℕ) = windowWord 2 by decide]; exact outputWordK_window S (by decide)
  have o30 : outputWordK S 30 = K.ofLane (valueWindow (outputValue S) 4) := by
    rw [show (30 : ℕ) = windowWord 4 by decide]; exact outputWordK_window S (by decide)
  have o31 : outputWordK S 31 = K.ofLane (valueWindow (outputValue S) 6) := by
    rw [show (31 : ℕ) = windowWord 6 by decide]; exact outputWordK_window S (by decide)
  have o32 : outputWordK S 32 = K.ofLane (valueWindow (outputValue S) 10) := by
    rw [show (32 : ℕ) = windowWord 10 by decide]; exact outputWordK_window S (by decide)
  have o33 : outputWordK S 33 = K.ofLane (valueWindow (outputValue S) 12) := by
    rw [show (33 : ℕ) = windowWord 12 by decide]; exact outputWordK_window S (by decide)
  have o34 : outputWordK S 34 = K.ofLane (valueWindow (outputValue S) 14) := by
    rw [show (34 : ℕ) = windowWord 14 by decide]; exact outputWordK_window S (by decide)
  have hval : outputValue S = (List.range 18).map fun i ↦ byteOf (Keccak.lane S (i / 8)) (i % 8) := by
    apply List.ext_getElem (by simp [outputValue, Protocol.KeccakHash.wordBytes])
    intro i h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, outputValue_getD S (by simpa using h2)]
    simp
  rw [hval]
  simp only [streamWindow, E.toBytes, K.toBytes, wordBytes_eq_map]
  fin_cases sc <;>
    simp [streamLimbs, f0, f1, f2, o0, o1, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, laneK,
      List.range_succ, byteOf_valueWindow, outputValue_getElem?_getD, UInt8.xor_assoc,
      UInt8.xor_self, UInt8.xor_zero]

/-! ## Reading the cells -/

/-- **Reading the thirteen cells** at `fp · offset c`, those `unread` names `0` and not read,
succeeds with `f` exactly when each read cell reads its value and each unread one is `0`. -/
theorem readCells_eq_some_iff (read : K → Option E) (fp : K) (offset : Fin 13 → K)
    (unread : Fin 13 → Bool) (f : Fin 13 → E) :
    readCells read fp offset unread = some f ↔
      ∀ c, if unread c then f c = 0 else read (fp * offset c) = some (f c) := by
  have key : ∀ (R : Fin 13 → Option E) (cs : List (Fin 13)) (f : Fin 13 → E),
      cs.foldr (fun c (acc : Option (Fin 13 → E)) ↦ (do
          let v ← R c
          let rest ← acc
          pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 13 → E)))
          (some fun _ ↦ 0) = some f ↔
        (∀ c ∈ cs, R c = some (f c)) ∧ ∀ c, c ∉ cs → f c = 0 := by
    intro R cs
    induction cs with
    | nil =>
      intro f
      simp only [List.foldr_nil, Option.some.injEq, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, true_and, not_false_eq_true, forall_const]
      constructor
      · rintro rfl c; rfl
      · intro h; funext c; exact (h c).symm
    | cons c cs ih =>
      intro f
      rw [List.foldr_cons]
      constructor
      · intro h
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨v, hv, g, hg, rfl⟩ := h
        obtain ⟨hg1, hg2⟩ := (ih g).mp hg
        refine ⟨fun c' hc' ↦ ?_, fun c' hc' ↦ ?_⟩
        · by_cases hcc : c' = c
          · subst hcc; simpa using hv
          · simp only [hcc, ↓reduceIte]
            exact hg1 c' ((List.mem_cons.mp hc').resolve_left hcc)
        · have hne : c' ≠ c := fun h ↦ hc' (h ▸ List.mem_cons_self)
          simp only [hne, ↓reduceIte]
          exact hg2 c' fun h ↦ hc' (List.mem_cons_of_mem _ h)
      · rintro ⟨h1, h2⟩
        have hv := h1 c List.mem_cons_self
        have hrest : cs.foldr (fun c (acc : Option (Fin 13 → E)) ↦ (do
            let v ← R c
            let rest ← acc
            pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 13 → E)))
            (some fun _ ↦ 0) = some (fun c' ↦ if c' ∈ cs then f c' else 0) := by
          refine (ih _).mpr ⟨fun c' hc' ↦ ?_, fun c' hc' ↦ ?_⟩
          · simp only [hc', ↓reduceIte]; exact h1 c' (List.mem_cons_of_mem _ hc')
          · simp [hc']
        simp only [Option.bind_eq_bind, Option.pure_def] at hrest ⊢
        rw [hv, Option.bind_some, hrest, Option.bind_some, Option.some.injEq]
        funext c'
        by_cases hcc : c' = c
        · subst hcc; simp
        · by_cases hm : c' ∈ cs
          · simp [hcc, hm]
          · simp only [hcc, hm, ↓reduceIte]
            exact (h2 c' (by simp [hcc, hm])).symm
  have e : readCells read fp offset unread = (List.finRange 13).foldr
      (fun c (acc : Option (Fin 13 → E)) ↦ (do
        let v ← (if unread c then pure 0 else read (fp * offset c) : Option E)
        let rest ← acc
        pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 13 → E))) (some fun _ ↦ 0) := by
    unfold readCells
    congr 1
    funext c acc
    cases unread c <;> rfl
  rw [e]
  refine (key (fun c ↦ if unread c then pure 0 else read (fp * offset c)) (List.finRange 13) f).trans
    ?_
  simp only [List.mem_finRange, forall_const, not_true_eq_false, IsEmpty.forall_iff, and_true]
  refine forall_congr' fun c ↦ ?_
  cases unread c <;> simp [eq_comm]

/-! ## Segments of the permutation -/

/-- Segment `m` of Keccak-f[1600]: its rounds `12m` to `12m + 11` (the Keccak reduction's
`KECCAK_DEPTH = 12`, `crates/verifier/src/layout.rs`). -/
def keccakSegment (m : ℕ) (a : KeccakState) : KeccakState :=
  ((keccakRC.drop (12 * m)).take 12).foldl Keccak.round a

/-- **Keccak-f[1600] is its two segments.** -/
theorem keccakF_eq_segments (a : KeccakState) :
    keccakF1600 a = keccakSegment 1 (keccakSegment 0 a) := by
  unfold keccakF1600 keccakSegment
  rw [← List.foldl_append]
  rfl

end

end LeanVM.Semantics
