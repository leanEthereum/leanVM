/-
  LeanVM.Semantics.KeccakCells

  The nine message cells of a `KECCAK` instruction as the table holds them: the cells a row's input
  lanes, the previous row's words and its input words give, the hinted value its lanes carry, and
  the input `keccakInput` forms from them.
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

`KECCAK` reads nine message cells, the rate lanes `0…16` two to a cell in one of two layouts
(`cellLanes`), and forms its input from them, the previous step's output and a hinted value
(`keccakInput`, `Statement.LeanIsa`). The table holds the input lanes `L`, the previous row's words
`P` (`keccakPrevWords`) and the input words `W` (`inputWords`); a read cell's limb holding lane
`l` is `L l` plus, in a sponge block, `P l`, a limb holding no lane the column `fill0`, and the
flags add single terms (`rowCells`, `flushesKeccak`). This module proves the facts the
arithmetization needs:

* `messageState_eq_ofFn`: the state nine cells hold, lane by lane (`messageLane`);
* `keccakInput_rowCells`: the input `keccakInput` forms from `rowCells` of the lanes `L`, the
  previous state's words and the hinted value `L` carries (`keccakHint`) is `L`, when its capacity
  is carried and a left node's lane `7` is the previous piece;
* `rowCells_of_keccakInput`: conversely, cells that form an input are its `rowCells`;
* `readMessage_eq_some_iff`: reading the nine cells succeeds exactly when each reads.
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

theorem laneState_zero : laneState (fun _ ↦ 0) = zeroState := by
  apply Vector.ext
  intro i hi
  simp [laneState, zeroState]

/-! ## The message lanes -/

/-- Lane `l < 17` of the state nine cells hold in the layout `odd`: limb `l % 2` of cell `l / 2`
(even), limb `(l + 1) % 2` of cell `(l + 1) / 2` (odd); the capacity lanes zero. -/
def messageLane (cells : Fin 9 → E) (odd : Bool) (l : Fin 25) : UInt64 :=
  if h : l.val < 17 then
    if odd then (cells ⟨(l.val + 1) / 2, by omega⟩ |>.limb ⟨(l.val + 1) % 2, by omega⟩).lane
    else (cells ⟨l.val / 2, by omega⟩ |>.limb ⟨l.val % 2, by omega⟩).lane
  else 0

/-- **The state the cells hold, lane by lane.** -/
theorem messageState_eq_ofFn (cells : Fin 9 → E) (odd : Bool) :
    messageState cells odd = Vector.ofFn (messageLane cells odd) := by
  cases odd <;> kernel_rfl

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

@[simp] theorem lane_addStates (a b : KeccakState) {j : ℕ} (hj : j < 25) :
    Keccak.lane (addStates a b) j = Keccak.lane a j ^^^ Keccak.lane b j := by
  simp [Keccak.lane, addStates, Array.getD_eq_getD_getElem?, hj]

theorem lane_ofFn (F : Fin 25 → UInt64) {j : ℕ} (hj : j < 25) :
    Keccak.lane (Vector.ofFn F) j = F ⟨j, hj⟩ := by
  simp [Keccak.lane, Array.getD_eq_getD_getElem?, hj]

/-- Output word `w` of a state (`outputWords`), as a `K` word. -/
def outputWordK (S : KeccakState) (w : ℕ) : K := K.ofLane ((outputWords S).getD w 0)

/-- The previous row's word `j` a row reads (`keccakPrevWords`), of the state `S`. -/
def prevWordK (S : KeccakState) (j : ℕ) : K := outputWordK S (keccakPrevWords.getD j 0)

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

/-- The previous row's words a row reads: the previous state's lanes, its piece and its windows
`W_-2`, `W_6`, `W_14`. -/
theorem prevWordK_table (S : KeccakState) :
    (∀ j < 25, prevWordK S j = laneK S j) ∧
      prevWordK S 25 = K.ofLane (Keccak.lane S 2 &&& 65535) ∧
      prevWordK S 26 = K.ofLane (valueWindow (outputValue S) (-2)) ∧
      prevWordK S 27 = K.ofLane (valueWindow (outputValue S) 6) ∧
      prevWordK S 28 = K.ofLane (valueWindow (outputValue S) 14) := by
  refine ⟨fun j hj ↦ ?_, ?_, ?_, ?_, ?_⟩
  · unfold prevWordK
    rw [show keccakPrevWords.getD j 0 = j by
      rw [List.getD_eq_getElem?_getD, keccakPrevWords,
        List.getElem?_append_left (by simp only [List.length_range]; omega),
        List.getElem?_range (by omega)]
      rfl]
    exact outputWordK_lane S hj
  · exact outputWordK_piece S
  · rw [prevWordK, show keccakPrevWords.getD 26 0 = windowWord (-2) by decide]
    exact outputWordK_window S (by decide)
  · rw [prevWordK, show keccakPrevWords.getD 27 0 = windowWord 6 by decide]
    exact outputWordK_window S (by decide)
  · rw [prevWordK, show keccakPrevWords.getD 28 0 = windowWord 14 by decide]
    exact outputWordK_window S (by decide)

/-- An input word is its windows' word over the lanes, the flag word and the fill limb. -/
theorem inputWordK_eq (L : KeccakState) (F fill1 : K) {v : ℕ} (hv : v < 39) :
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
  · simp [inputWordWindows, iwLo16In2, keccakFlagCount, flagSlot, fillSlot, wordOf]
  · simp [inputWordWindows, iwLo16In7, iwLo16In2, keccakFlagCount, flagSlot, fillSlot, wordOf]
  · simp [inputWordWindows, iwLo32In9, iwLo16In7, iwLo16In2, keccakFlagCount, flagSlot, fillSlot,
      wordOf]
  · apply eq_of_bytes
    intro k hk
    rw [byteOf_byteSwap _ hk]
    simp only [inputWordWindows, iwUswIn3, iwLo32In9, iwLo16In7, iwLo16In2, keccakFlagCount,
      swapWindows]
    interval_cases k <;> simp (disch := decide) [wordOf, flagSlot, fillSlot, List.range_succ,
      byteOf_shiftLeft', byteOf_shiftRight']
  · apply eq_of_bytes
    intro k hk
    rw [byteOf_byteSwap _ hk]
    simp only [inputWordWindows, iwVswIn4, iwUswIn3, iwLo32In9, iwLo16In7, iwLo16In2,
      keccakFlagCount, swapWindows]
    interval_cases k <;> simp (disch := decide) [wordOf, flagSlot, fillSlot, List.range_succ,
      byteOf_shiftLeft', byteOf_shiftRight']
  · simp [inputWordWindows, iwMidIn7, iwVswIn4, iwUswIn3, iwLo32In9, iwLo16In7, iwLo16In2,
      keccakFlagCount, flagSlot, fillSlot, wordOf]

/-! ## A row's cells -/

/-- The limb of a row's cell holding lane `l?`: the input lane plus, in a sponge block, the
previous row's lane, `fill0` where it holds no lane. -/
def rowLimb (f : KeccakFlagBits) (L : KeccakState) (P : ℕ → K) (fill0 : K) : Option ℕ → K
  | some l => laneK L l + (if f.cont then P l else 0)
  | none => fill0

/-- The terms the flags add to limb `h` of cell `c` (`flushesKeccak`): `fill0` under a stream
write; `lo16(in_2)` under `dig`; `in_3 + Usw(in_3)` under `kp`; `imm` and, under a shift `s`,
`in_4 + x^(8 − s)·Vsw(in_4)`; the previous lanes `0` and `1` under `chain` and `nodeL`;
`lo16(in_7)` under `start`, the previous piece under `chain`, `lo16(in_7)` and the previous
`W_-2` under `nodeR`, the counter `mid(in_7)` under `enc`; the previous `W_6` under `nodeR`;
`lo32(in_9)` under `nodeL` and the previous `W_14` under `nodeR`. -/
def cellExtra (f : KeccakFlagBits) (L : KeccakState) (P W : ℕ → K) (fill0 imm : K) :
    ℕ → ℕ → K
  | 0, 0 => if f.sw.isSome then fill0 else 0
  | 1, 0 => if f.dig then W iwLo16In2 else 0
  | 2, 0 => if f.kp then laneK L 3 + W iwUswIn3 else 0
  | 2, 1 => imm + match f.shift with
    | some s => laneK L 4 + g ^ (8 - s.val) * W iwVswIn4
    | none => 0
  | 3, 0 => (if f.chain then P 0 else 0) + (if f.nodeL then P 0 else 0)
  | 3, 1 => (if f.chain then P 1 else 0) + (if f.nodeL then P 1 else 0)
  | 4, 0 => (if f.start then W iwLo16In7 else 0) + (if f.chain then P 25 else 0) +
    (if f.nodeR then W iwLo16In7 + P 26 else 0) + (if f.enc then W iwMidIn7 else 0)
  | 4, 1 => if f.nodeR then P 27 else 0
  | 5, 0 => (if f.nodeL then W iwLo32In9 else 0) + (if f.nodeR then P 28 else 0)
  | _, _ => 0

/-- **The nine cells a row reads** under the flags `f`: of its input lanes `L`, the previous row's
words `P`, its input words `W`, its fill limb `fill0` and its immediate (`flushesKeccak`). -/
def rowCells (f : KeccakFlagBits) (L : KeccakState) (P W : ℕ → K) (fill0 imm : K) (c : Fin 9) :
    E :=
  E.ofLimbs (rowLimb f L P fill0 (cellLanes f.odd c).1 + cellExtra f L P W fill0 imm c 0)
    (rowLimb f L P fill0 (cellLanes f.odd c).2 + cellExtra f L P W fill0 imm c 1)

/-- The cells a row's message reads: `rowCells`, a cell the flags skip `0`. -/
def rowCellsM (f : KeccakFlagBits) (L : KeccakState) (P W : ℕ → K) (fill0 imm : K) (c : Fin 9) :
    E :=
  if f.skips c then 0 else rowCells f L P W fill0 imm c

theorem rowCellsM_apply (f : KeccakFlagBits) (L : KeccakState) (P W : ℕ → K) (fill0 imm : K)
    (c : Fin 9) : rowCellsM f L P W fill0 imm c = if f.skips c then 0 else rowCells f L P W fill0 imm c :=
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

/-- The column of the cell holding lane `l` in the layout `odd` (`cellLanes`). -/
def laneCell (odd : Bool) (l : ℕ) : Fin 9 :=
  ⟨(if odd then (l + 1) / 2 else l / 2) % 9, Nat.mod_lt _ (by decide)⟩

/-- The limb holding lane `l` in the layout `odd`. -/
def laneLimb (odd : Bool) (l : ℕ) : ℕ := if odd then (l + 1) % 2 else l % 2

private theorem add_imm (a i t : K) : a + (i + t) + i = a + (0 + t) := by
  rw [zero_add, add_comm i t, ← add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem ite_limb (c : Prop) [Decidable c] (a b : E) (i : Fin 2) :
    (if c then a else b).limb i = if c then a.limb i else b.limb i := by
  split <;> rfl

private theorem ite_lane (c : Prop) [Decidable c] (a b : K) :
    (if c then a else b).lane = if c then a.lane else b.lane := by
  split <;> rfl

/-- **The state a row's cells hold, lane by lane**: the input lane plus, in a sponge block, the
previous lane, plus what the flags add to its limb (the immediate cancelled), zero in a skipped
cell and in the capacity. -/
theorem lane_messageState_rowCells (f : KeccakFlagBits) (L : KeccakState) (P W : ℕ → K)
    (fill0 imm : K) {odd : Bool} (hodd : f.odd = odd) {l : ℕ} (hl : l < 25) :
    Keccak.lane (messageState (withImmediate (rowCellsM f L P W fill0 imm) imm) odd) l =
      if l < 17 then
        (if f.skips (laneCell f.odd l) then 0 else
          (laneK L l + (if f.cont then P l else 0) +
            cellExtra f L P W fill0 0 (laneCell f.odd l) (laneLimb f.odd l)).lane)
      else 0 := by
  subst hodd
  rw [messageState_eq_ofFn, lane_ofFn _ hl]
  obtain ⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩ := f
  cases odd <;> interval_cases l <;>
    simp [messageLane, withImmediate, rowCells, cellLanes, rowLimb, laneCell, laneLimb,
      KeccakFlagBits.skips, cellExtra, add_imm, ite_limb, ite_lane, limb_zero, limb_add,
      rowCellsM_apply]

/-! ## The flag combinations a row's input sees -/

/-- The clauses of `KeccakFlagBits.valid` on the flags `keccakInput` reads. -/
def KeccakFlagBits.inputValid (f : KeccakFlagBits) : Bool :=
  let source := [f.start, f.chain, f.nodeL, f.nodeR].count true
  let node := f.nodeL || f.nodeR
  source ≤ 1 && (source == 0 || (f.odd && !f.cont)) && (f.shift.isNone || node || f.start) &&
    (!f.kp || (f.odd && !f.cont)) && (!f.enc || f.chain) &&
    (!f.dig || (!f.odd && !f.cont && source == 0))

theorem KeccakFlagBits.inputValid_of_valid {f : KeccakFlagBits} (h : f.valid = true) :
    f.inputValid = true := by
  simp only [KeccakFlagBits.valid, KeccakFlagBits.inputValid, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hB⟩, hC⟩, hD⟩, -⟩, hF⟩, hG⟩, hH⟩ := h
  exact ⟨⟨⟨⟨⟨hB, hC⟩, hD⟩, hF⟩, hG⟩, hH⟩

/-- A stream write is in the odd layout. -/
theorem KeccakFlagBits.sw_odd {f : KeccakFlagBits} (h : f.valid = true) :
    f.sw.isNone = true ∨ f.odd = true := by
  simp only [KeccakFlagBits.valid, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨-, hE | hE⟩, -⟩, -⟩, -⟩ := h
  · exact Or.inl hE
  · exact Or.inr hE.1.2

/-- A stream write's second cell is whole. -/
theorem KeccakFlagBits.sw_trunc {f : KeccakFlagBits} (h : f.valid = true) :
    f.sw.isSome = true → f.trunc = false := by
  intro hs
  simp only [KeccakFlagBits.valid, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨-, hE | hE⟩, -⟩, -⟩, -⟩ := h
  · cases hsw : f.sw <;> simp_all
  · simpa using hE.1.1.1.2

/-- The flags `keccakInput` reads, `(odd, cont, kp, start, chain, nodeL, nodeR, dig, enc, shift)`
with the shift's presence. -/
def KeccakFlagBits.inputKey (f : KeccakFlagBits) :
    Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  (f.odd, f.cont, f.kp, f.start, f.chain, f.nodeL, f.nodeR, f.dig, f.enc, f.shift.isSome)

/-- The twenty-two input forms of valid flags: a plain block (even, even sponge, odd, odd with the
key pair word, odd sponge), the digest, and `start`, `chain`, `nodeL`, `nodeR` with or without
the key pair word and with or without a shift (`chain`: an encoding's counter). -/
def inputKeys : List (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  [(false, false, false, false, false, false, false, false, false, false),
   (false, true, false, false, false, false, false, false, false, false),
   (true, false, false, false, false, false, false, false, false, false),
   (true, false, true, false, false, false, false, false, false, false),
   (true, true, false, false, false, false, false, false, false, false),
   (false, false, false, false, false, false, false, true, false, false)] ++
  ([false, true].flatMap fun kp ↦ [false, true].flatMap fun x ↦
    [(true, false, kp, true, false, false, false, false, false, x),
     (true, false, kp, false, true, false, false, false, x, false),
     (true, false, kp, false, false, true, false, false, false, x),
     (true, false, kp, false, false, false, true, false, false, x)])

theorem inputKey_mem {f : KeccakFlagBits} (h : f.inputValid = true) : f.inputKey ∈ inputKeys := by
  have key : ∀ odd cont kp start chain nodeL nodeR dig enc sh : Bool,
      (!(decide ([start, chain, nodeL, nodeR].count true ≤ 1) &&
          ([start, chain, nodeL, nodeR].count true == 0 || (odd && !cont)) &&
          (!sh || (nodeL || nodeR) || start) && (!kp || (odd && !cont)) && (!enc || chain) &&
          (!dig || (!odd && !cont && [start, chain, nodeL, nodeR].count true == 0))) ||
        inputKeys.contains (odd, cont, kp, start, chain, nodeL, nodeR, dig, enc, sh)) = true := by
    decide
  have e : f.shift.isNone = !f.shift.isSome := by cases f.shift <;> rfl
  have hk := key f.odd f.cont f.kp f.start f.chain f.nodeL f.nodeR f.dig f.enc f.shift.isSome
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

/-- `keccakInput_rowCells`'s statement for the flags `f`. -/
def InputFromCells (f : KeccakFlags) : Prop :=
  ∀ (L S : KeccakState) (fill0 fill1 imm : K),
    (∀ l, 17 ≤ l → l < 25 → Keccak.lane L l = if f.cont then Keccak.lane S l else 0) →
    (f.nodeL = true → Keccak.lane L 7 &&& 0xFFFF = Keccak.lane S 2 &&& 0xFFFF) →
    keccakInput f
        (rowCellsM f.toKeccakFlagBits L (prevWordK S) (inputWordK L (keccakFlagWord f) fill1) fill0
          imm)
      imm S (keccakHint f.toKeccakFlagBits L).toList = some L

set_option hygiene false in
/-- Proves `InputFromCells f` from the input key `h` of `f`: the input's lanes, lane by lane, and
its guards, byte by byte. -/
local macro "input_from_cells" : tactic => `(tactic| (
  intro L S fill0 fill1 imm hcap hnodeL
  have hsw := KeccakFlagBits.sw_odd f.valid
  obtain ⟨w0', w1', w2', w3', w4', w5', w6', w7', w8', w9'⟩ := stateBytesAt_windows L
  obtain ⟨p0, p1, p2⟩ := valueWindow_outputValue_lanes S
  obtain ⟨q0, q1, q2, q3, q4⟩ := prevWordK_table S
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [KeccakFlagBits.inputKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs⟩ := h
  try (simp only [Bool.false_eq_true, or_false, Option.isNone_iff_eq_none] at hsw
       subst hsw)
  rcases shift with _ | s <;> simp only [Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, reduceCtorEq] at hs
  all_goals
    simp only [keccakInput]
    simp (disch := first | rfl | decide) [guard_bind_eq_some, lane_messageState_rowCells,
      laneCell, rowCellsM_apply, rowCells, cellLanes, rowLimb, laneK, laneLimb,
      KeccakFlagBits.skips, cellExtra, keccakHint, hintOffset, w0', w1', w2', w3', w4', w5', w6',
      w7', w8', w9', p0, p1, p2, q0, q1, q2, q3, q4, inputWordK_table, UInt64.xor_assoc]
    repeat' apply And.intro
    all_goals try
      (apply state_ext
       intro l hl
       interval_cases l <;> simp (disch := first | rfl | decide) [lane_set, lane_addStates,
         lane_messageState_rowCells, laneCell, laneLimb, laneK, KeccakFlagBits.skips, cellExtra, q0,
         UInt64.xor_assoc, hcap])
    all_goals try rw [← hnodeL rfl]
    all_goals try simp only [shift_word _ _ _ _ (pow_ne_zero _ g_ne_zero), K.lane_ofLane,
      byteSwap_byteSwap]
    all_goals
      apply eq_of_bytes
      intro k hk
      interval_cases k <;> simp (disch := decide) [byteOf_shiftLeft', byteOf_shiftRight',
        byteOf_byteSwap, UInt8.xor_comm, UInt8.xor_left_comm', UInt8.xor_self,
        UInt8.xor_cancel_left]))

private theorem inputFromCells_0 (f : KeccakFlags)
    (h : f.inputKey = (false, false, false, false, false, false, false, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_1 (f : KeccakFlags)
    (h : f.inputKey = (false, true, false, false, false, false, false, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_2 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, false, false, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_3 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, false, false, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_4 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, false, false, false, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_5 (f : KeccakFlags)
    (h : f.inputKey = (false, false, false, false, false, false, false, true, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_6 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, true, false, false, false, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_7 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, true, false, false, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_8 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, true, false, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_9 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, false, true, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_10 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, true, false, false, false, false, false, true)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_11 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, true, false, false, false, true, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_12 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, true, false, false, false, true)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_13 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, false, true, false, false, true)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_14 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, true, false, false, false, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_15 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, true, false, false, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_16 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, true, false, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_17 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, false, true, false, false, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_18 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, true, false, false, false, false, false, true)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_19 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, true, false, false, false, true, false)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_20 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, true, false, false, false, true)) : InputFromCells f := by
  input_from_cells

private theorem inputFromCells_21 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, false, true, false, false, true)) : InputFromCells f := by
  input_from_cells

/-- **The input a row's cells form is its lanes**: `keccakInput` of the cells a row with lanes `L`
reads under valid flags `f` (`rowCellsM`), the previous state `S`'s words and the hinted value `L`
carries is `L`, when its capacity lanes are `S`'s in a sponge block and zero otherwise, and a left
node's lane `7` carries the previous piece. -/
theorem keccakInput_rowCells (f : KeccakFlags) (L S : KeccakState) (fill0 fill1 imm : K)
    (hcap : ∀ l, 17 ≤ l → l < 25 → Keccak.lane L l = if f.cont then Keccak.lane S l else 0)
    (hnodeL : f.nodeL = true → Keccak.lane L 7 &&& 0xFFFF = Keccak.lane S 2 &&& 0xFFFF) :
    keccakInput f
        (rowCellsM f.toKeccakFlagBits L (prevWordK S) (inputWordK L (keccakFlagWord f) fill1) fill0
          imm)
      imm S (keccakHint f.toKeccakFlagBits L).toList = some L := by
  have hk := inputKey_mem (KeccakFlagBits.inputValid_of_valid f.valid)
  simp only [inputKeys, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [inputFromCells_0 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_1 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_2 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_3 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_4 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_5 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_6 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_7 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_8 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_9 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_10 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_11 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_12 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_13 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_14 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_15 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_16 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_17 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_18 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_19 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_20 f h L S fill0 fill1 imm hcap hnodeL, inputFromCells_21 f h L S fill0 fill1 imm hcap hnodeL]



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

/-- The state nine cells hold, lane by lane: the limb holding the lane. -/
theorem lane_messageState (cells : Fin 9 → E) (imm : K) (odd : Bool) {l : ℕ} (hl : l < 25) :
    Keccak.lane (messageState (withImmediate cells imm) odd) l =
      if l < 17 then
        ((withImmediate cells imm (laneCell odd l)).limb (if laneLimb odd l = 0 then 0 else 1)).lane
      else 0 := by
  rw [messageState_eq_ofFn, lane_ofFn _ hl]
  cases odd <;> interval_cases l <;> simp [messageLane, laneCell, laneLimb]

/-- `rowCells_of_keccakInput`'s statement for the flags `f`. -/
def CellsFromInput (f : KeccakFlags) : Prop :=
  ∀ (cells : Fin 9 → E) (imm : K) (S : KeccakState) (v : List UInt8) (input : KeccakState)
    (fill0 fill1 : K),
    (∀ c, f.skips c = true → cells c = 0) →
    (f.odd = true → (cells 0).limb 0 = fill0 + if f.sw.isSome then fill0 else 0) →
    (f.odd = false → (cells 8).limb 1 = fill0) →
    keccakInput f cells imm S v = some input →
    (∀ c, cells c = rowCellsM f.toKeccakFlagBits input (prevWordK S)
      (inputWordK input (keccakFlagWord f) fill1) fill0 imm c) ∧
    (∀ l, 17 ≤ l → l < 25 → Keccak.lane input l = if f.cont then Keccak.lane S l else 0) ∧
    (f.nodeL = true → Keccak.lane input 7 &&& 0xFFFF = Keccak.lane S 2 &&& 0xFFFF)

set_option hygiene false in
/-- Proves a word identity byte by byte, with the input's guard `hg` read byte by byte. -/
local macro "guard_bytes" : tactic => `(tactic| (
  first | clear * - hg | clear * -
  try (have g0 := congrArg (fun x ↦ byteOf x 0) hg; have g1 := congrArg (fun x ↦ byteOf x 1) hg
       have g2 := congrArg (fun x ↦ byteOf x 2) hg; have g3 := congrArg (fun x ↦ byteOf x 3) hg
       have g4 := congrArg (fun x ↦ byteOf x 4) hg; have g5 := congrArg (fun x ↦ byteOf x 5) hg
       have g6 := congrArg (fun x ↦ byteOf x 6) hg; have g7 := congrArg (fun x ↦ byteOf x 7) hg
       clear hg)
  apply eq_of_bytes
  intro k hk
  interval_cases k <;> simp_all [byteOf_shiftLeft', byteOf_shiftRight',
    byteOf_byteSwap, byteOf_valueWindow, UInt8.xor_comm, UInt8.xor_left_comm', UInt8.xor_self,
    UInt8.xor_cancel_left]))

set_option hygiene false in
/-- Proves `CellsFromInput f` from the input key `h` of `f`: each read cell's limbs from the
input's lanes, byte by byte, its guard read byte by byte. -/
local macro "cells_from_input" : tactic => `(tactic| (
  intro cells imm S v input fill0 fill1 hskip hfill0 hfill8 hin
  have hsw := KeccakFlagBits.sw_odd f.valid
  obtain ⟨p0, p1, p2⟩ := valueWindow_outputValue_lanes S
  obtain ⟨q0, q1, q2, q3, q4⟩ := prevWordK_table S
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [KeccakFlagBits.inputKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs⟩ := h
  try (simp only [Bool.false_eq_true, or_false, Option.isNone_iff_eq_none] at hsw
       subst hsw)
  rcases shift with _ | s <;> simp only [Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, reduceCtorEq] at hs
  all_goals
    simp only [keccakInput] at hin
    simp (disch := first | rfl | decide) [guard_bind_eq_some, p0, p1, p2, UInt64.xor_assoc] at hin
    obtain ⟨hg, rfl⟩ : _ ∧ _ := (by first | exact hin | exact ⟨(rfl : (0 : UInt64) = 0), hin⟩)
    simp only [forall_const, Bool.false_eq_true, IsEmpty.forall_iff] at hfill0 hfill8
    try simp (disch := first | rfl | decide) [lane_messageState, laneCell, laneLimb, withImmediate]
      at hg
    refine ⟨fun c ↦ ?_, fun l hl1 hl2 ↦ ?_, fun hn ↦ ?_⟩
    · fin_cases c
      all_goals
        rw [rowCellsM_apply]
        split_ifs with hc
        · exact hskip _ hc
        · first
            | exact absurd rfl hc
            | (refine E.ext_limbs ?_ ?_ <;> apply K.ext_lane <;>
                simp (disch := first | rfl | decide | exact pow_ne_zero _ g_ne_zero) [rowCells,
                  cellLanes, rowLimb, cellExtra, laneK, lane_set, lane_addStates, lane_messageState,
                  laneCell, laneLimb, withImmediate, q0, q1, q2, q3, q4, inputWordK_table, hfill0,
                  hfill8, limb_add, byteSwap_byteSwap, mul_mul_inv_cancel, UInt64.xor_assoc,
                  UInt64.xor_comm, UInt64.xor_left_comm', UInt64.xor_self, UInt64.xor_cancel_left'] <;>
                guard_bytes)
    · interval_cases l <;> simp (disch := first | rfl | decide) [lane_set, lane_addStates,
        lane_messageState, laneCell, laneLimb]
    · first
        | (simp at hn; done)
        | (simp (disch := first | rfl | decide) [lane_set, p2] <;> guard_bytes)))

private theorem cellsFromInput_0 (f : KeccakFlags)
    (h : f.inputKey = (false, false, false, false, false, false, false, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_1 (f : KeccakFlags)
    (h : f.inputKey = (false, true, false, false, false, false, false, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_2 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, false, false, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_3 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, false, false, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_4 (f : KeccakFlags)
    (h : f.inputKey = (true, true, false, false, false, false, false, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_5 (f : KeccakFlags)
    (h : f.inputKey = (false, false, false, false, false, false, false, true, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_6 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, true, false, false, false, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_7 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, true, false, false, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_8 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, true, false, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_9 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, false, true, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_10 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, true, false, false, false, false, false, true)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_11 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, true, false, false, false, true, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_12 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, true, false, false, false, true)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_13 (f : KeccakFlags)
    (h : f.inputKey = (true, false, false, false, false, false, true, false, false, true)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_14 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, true, false, false, false, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_15 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, true, false, false, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_16 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, true, false, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_17 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, false, true, false, false, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_18 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, true, false, false, false, false, false, true)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_19 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, true, false, false, false, true, false)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_20 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, true, false, false, false, true)) : CellsFromInput f := by
  cells_from_input

private theorem cellsFromInput_21 (f : KeccakFlags)
    (h : f.inputKey = (true, false, true, false, false, false, true, false, false, true)) : CellsFromInput f := by
  cells_from_input

/-- **Cells that form an input are its row's cells**: when `keccakInput` forms `input` from the
cells `cells` (a skipped cell `0`), the previous state `S` and a hinted value, each cell is
`rowCellsM` of `input`, with the fill limb `fill0` the limb holding no lane (`0` under a stream
write, which reads it zero), and `input`'s capacity is carried and a left node's lane `7` carries
the previous piece. -/
theorem rowCells_of_keccakInput (f : KeccakFlags) (cells : Fin 9 → E) (imm : K) (S : KeccakState)
    (v : List UInt8) (input : KeccakState) (fill0 fill1 : K)
    (hskip : ∀ c, f.skips c = true → cells c = 0)
    (hfill0 : f.odd = true → (cells 0).limb 0 = fill0 + if f.sw.isSome then fill0 else 0)
    (hfill8 : f.odd = false → (cells 8).limb 1 = fill0)
    (h : keccakInput f cells imm S v = some input) :
    (∀ c, cells c = rowCellsM f.toKeccakFlagBits input (prevWordK S)
      (inputWordK input (keccakFlagWord f) fill1) fill0 imm c) ∧
    (∀ l, 17 ≤ l → l < 25 → Keccak.lane input l = if f.cont then Keccak.lane S l else 0) ∧
    (f.nodeL = true → Keccak.lane input 7 &&& 0xFFFF = Keccak.lane S 2 &&& 0xFFFF) := by
  have hk := inputKey_mem (KeccakFlagBits.inputValid_of_valid f.valid)
  simp only [inputKeys, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h'
  exacts [cellsFromInput_0 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_1 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_2 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_3 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_4 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_5 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_6 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_7 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_8 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_9 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_10 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_11 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_12 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_13 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_14 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_15 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_16 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_17 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_18 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_19 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_20 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h, cellsFromInput_21 f h' cells imm S v input fill0 fill1 hskip hfill0 hfill8 h]

/-! ## Reading the cells -/

/-- **Reading the nine cells** at `fp · offset c`, those `skip` names `0` and not read, succeeds
with `f` exactly when each read cell reads its value and each skipped one is `0`. -/
theorem readMessage_eq_some_iff (read : K → Option E) (fp : K) (offset : Fin 9 → K)
    (skip : Fin 9 → Bool) (f : Fin 9 → E) :
    readMessage read fp offset skip = some f ↔
      ∀ c, if skip c then f c = 0 else read (fp * offset c) = some (f c) := by
  have key : ∀ (R : Fin 9 → Option E) (cs : List (Fin 9)) (f : Fin 9 → E),
      cs.foldr (fun c (acc : Option (Fin 9 → E)) ↦ (do
          let v ← R c
          let rest ← acc
          pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 9 → E)))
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
        have hrest : cs.foldr (fun c (acc : Option (Fin 9 → E)) ↦ (do
            let v ← R c
            let rest ← acc
            pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 9 → E)))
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
  have e : readMessage read fp offset skip = (List.finRange 9).foldr
      (fun c (acc : Option (Fin 9 → E)) ↦ (do
        let v ← (if skip c then pure 0 else read (fp * offset c) : Option E)
        let rest ← acc
        pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 9 → E))) (some fun _ ↦ 0) := by
    unfold readMessage
    congr 1
    funext c acc
    cases skip c <;> rfl
  rw [e]
  refine (key (fun c ↦ if skip c then pure 0 else read (fp * offset c)) (List.finRange 9) f).trans
    ?_
  simp only [List.mem_finRange, forall_const, not_true_eq_false, IsEmpty.forall_iff, and_true]
  refine forall_congr' fun c ↦ ?_
  cases skip c <;> simp [eq_comm]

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
