/-
  LeanVM.Semantics.KeccakCells

  The seventeen cells of a `KECCAK` instruction as the table holds them: the cells a row's input
  lanes and input words give, the input `keccakInput` forms from them, and the cells a row writes.
-/

module

import LeanVM.Semantics.Lemmas
public import LeanVM.Semantics.KeccakBytes
public import Spec.Verifier.Layout
import LeanVM.Parameters.Field
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.CharP.Two
import LeanVM.KernelRfl
import LeanVM.Parameters.Generator
import Mathlib.Tactic.LinearCombination
public meta import Spec.Verifier.Layout

/-!
# The cells of `KECCAK`

`KECCAK` reads seventeen cells: thirteen state cells, the rate lanes `0…16` two to a cell in one of
two layouts and the capacity lanes `17…24` in cells `9…12` (`cellLanes`), then two value slots of
two cells each, and forms its input from them (`keccakInput`, `Spec.LeanIsa`). The table holds
the input lanes `L` and the input words `W` (`inputWords`); a state cell's limb holding lane `l` is
`L l`, a limb holding no lane the column `fill`, and under `val` the lanes `6…9` and the words
`W 13`, `W 14` are added to their limbs, so that memory holds zero at the values' bytes, while the
slots hold the values (`rowCells`, `flushesKeccak`). This module proves the facts the
arithmetization needs:

* `stateOfCells_eq_ofFn`: the state thirteen cells hold, lane by lane (`cellLane`);
* `keccakInput_rowCells`: the input `keccakInput` forms from `rowCells` of the lanes `L` is `L`;
* `rowCells_of_keccakInput`: conversely, cells that form an input are its `rowCells`;
* `writeCell_state`, `placedBytes_writeCell`: the cells a row writes (`writeCell`) are the
  output's, or hold its value at the placed write's byte;
* `readCells_eq_some_iff`: reading the seventeen cells succeeds exactly when each reads.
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

/-- Input word `v` (`inputWords`) of the lanes `L`, the flag word `F` and the partial fills `pb`
(`part_b`) and `pa` (`part_a`). -/
def inputWordK (L : KeccakState) (F pb pa : K) (v : ℕ) : K :=
  K.ofLane ((inputWords L F.lane pb.lane pa.lane).getD v 0)

/-! ## Words as bytes -/

/-- `W_s`, the window of the `20`-byte value `v` at `s`: the word whose byte `t` is byte `s + t`
of `v`, zero where `s + t` is outside `0…19`. -/
def valueWindow (v : List UInt8) (s : Int) : UInt64 :=
  Protocol.KeccakHash.littleEndianLane ((List.range 8).map fun (t : Nat) ↦
    let i := s + t
    if 0 ≤ i ∧ i < 20 then v.getD i.toNat 0 else 0) 0

/-- The bytes of a value's window. -/
theorem byteOf_valueWindow (v : List UInt8) (s : ℤ) {k : ℕ} (hk : k < 8) :
    byteOf (valueWindow v s) k = if 0 ≤ s + k ∧ s + k < 20 then v.getD (s + k).toNat 0 else 0 := by
  unfold valueWindow
  rw [byteOf_littleEndianLane _ hk, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- The bytes of an output's value: its lanes' bytes. -/
theorem outputValue_getD (S : KeccakState) {i : ℕ} (hi : i < 20) :
    (outputValue S).getD i 0 = byteOf (Keccak.lane S (i / 8)) (i % 8) := by
  unfold outputValue
  interval_cases i <;> rfl

theorem outputValue_getElem?_getD (S : KeccakState) {i : ℕ} (hi : i < 20) :
    (outputValue S)[i]?.getD 0 = byteOf (Keccak.lane S (i / 8)) (i % 8) := by
  rw [← List.getD_eq_getElem?_getD, outputValue_getD S hi]

/-- The offsets of a value's windows: every word `W_s` the output words hold, `W_0` and `W_8` its
lanes `0` and `1`, `W_16` its piece. -/
def valueOffsets : List ℤ := [-6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]

/-- An output word is its windows' word over the lanes. -/
theorem outputWordK_eq (S : KeccakState) {w : ℕ} (hw : w < keccakOutputWords) :
    outputWordK S w = K.ofLane (wordOf (outputWordWindows w) (Keccak.lane S)) := by
  unfold outputWordK outputWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw]
  rfl

/-- An output's words `0…24` are its lanes. -/
theorem outputWordK_lane (S : KeccakState) {w : ℕ} (hw : w < 25) : outputWordK S w = laneK S w := by
  rw [outputWordK_eq S (by simp [keccakOutputWords]; omega)]
  simp [outputWordWindows, hw, wordOf, laneK]

/-- An output's word `25` is its piece, lane `2`'s low `32` bits. -/
theorem outputWordK_piece (S : KeccakState) :
    outputWordK S 25 = K.ofLane (Keccak.lane S 2 &&& 4294967295) := by
  rw [outputWordK_eq S (by native_decide)]
  simp [outputWordWindows, wordOf, keccakValueBytes]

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
    valueWindows (12) = [⟨1, 32, 32, 0⟩, ⟨2, 0, 32, 32⟩] ∧
    valueWindows (14) = [⟨1, 48, 16, 0⟩, ⟨2, 0, 32, 16⟩] ∧
    valueWindows (16) = [⟨2, 0, 32, 0⟩] ∧
    valueWindows (18) = [⟨2, 16, 16, 0⟩] := by
  native_decide

/-- A value window of an output, as its lanes' windows. -/
theorem valueWindow_outputValue (S : KeccakState) {s : ℤ} (hs : s ∈ valueOffsets) :
    valueWindow (outputValue S) s = wordOf (valueWindows s) (Keccak.lane S) := by
  simp only [valueOffsets, List.mem_cons, List.not_mem_nil, or_false] at hs
  apply eq_of_bytes
  intro k hk
  rw [byteOf_valueWindow _ _ hk]
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := valueWindows_table
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
    interval_cases k <;> simp (disch := native_decide) [wordOf, byteOf_shiftLeft', byteOf_shiftRight',
      outputValue_getElem?_getD]

/-- An output's window words are its value's windows, those of lanes `0` and `1` and the piece
included. -/
theorem outputWordK_window (S : KeccakState) {s : ℤ} (hs : s ∈ valueOffsets) :
    outputWordK S (windowWord s) = K.ofLane (valueWindow (outputValue S) s) := by
  have hw : windowWord s < keccakOutputWords ∧ outputWordWindows (windowWord s) = valueWindows s := by
    simp only [valueOffsets, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      native_decide
  rw [outputWordK_eq S hw.1, hw.2, valueWindow_outputValue S hs]

theorem flagSlot_eq : flagSlot = 52 := by native_decide

theorem partBSlot_eq : partBSlot = 53 := by native_decide

theorem partASlot_eq : partASlot = 54 := by native_decide

/-- An input word is its windows' word over the lanes, the flag word and the partial fills. -/
theorem inputWordK_eq (L : KeccakState) (F pb pa : K) {v : ℕ} (hv : v < keccakInputWords) :
    inputWordK L F pb pa v = K.ofLane (wordOf (inputWordWindows v) fun s ↦
      if s = flagSlot then F.lane else if s = partBSlot then pb.lane
      else if s = partASlot then pa.lane else Keccak.lane L s) := by
  unfold inputWordK inputWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
  rfl

/-- The windows of the input words the rows read. -/
theorem inputWordWindows_table :
    inputWordWindows 13 = [⟨5, 16, 48, 16⟩] ∧ inputWordWindows 14 = [⟨10, 0, 16, 0⟩] ∧
    inputWordWindows 15 = [⟨5, 16, 48, 0⟩, ⟨6, 0, 16, 48⟩] ∧
    inputWordWindows 16 = [⟨6, 16, 48, 0⟩, ⟨7, 0, 16, 48⟩] ∧
    inputWordWindows 17 = [⟨7, 16, 32, 0⟩] ∧
    inputWordWindows 18 = [⟨7, 48, 16, 0⟩, ⟨8, 0, 48, 16⟩] ∧
    inputWordWindows 19 = [⟨8, 48, 16, 0⟩, ⟨9, 0, 48, 16⟩] ∧
    inputWordWindows 20 = [⟨9, 48, 16, 0⟩, ⟨10, 0, 16, 16⟩] ∧
    inputWordWindows iwPartLo = [⟨partBSlot, 0, 16, 0⟩] ∧
    inputWordWindows (iwPartLo + 1) = [⟨partBSlot, 0, 32, 0⟩] ∧
    inputWordWindows (iwPartLo + 2) = [⟨partBSlot, 0, 48, 0⟩] ∧
    inputWordWindows (iwPartLo + 3) = [⟨partASlot, 0, 16, 0⟩] ∧
    inputWordWindows (iwPartLo + 4) = [⟨partASlot, 0, 32, 0⟩] ∧
    inputWordWindows (iwPartLo + 5) = [⟨partASlot, 0, 48, 0⟩] := by
  native_decide

/-- The input words the rows read: `W 13` is lane `5` with its low `16` bits cleared, `W 14` lane
`10`'s low `16` bits, `W 15` and `W 16` the first `16` bytes of the first value, `W 17` its last
`4`, `W 18` and `W 19` the first `16` bytes of the second, `W 20` its last `4`. -/
theorem inputWordK_table (L : KeccakState) (F pb pa : K) :
    inputWordK L F pb pa 13 = K.ofLane (Keccak.lane L 5 >>> 16 <<< 16) ∧
      inputWordK L F pb pa 14 = K.ofLane (Keccak.lane L 10 &&& 65535) ∧
      inputWordK L F pb pa 15 = K.ofLane (Keccak.lane L 5 >>> 16 ^^^ Keccak.lane L 6 <<< 48) ∧
      inputWordK L F pb pa 16 = K.ofLane (Keccak.lane L 6 >>> 16 ^^^ Keccak.lane L 7 <<< 48) ∧
      inputWordK L F pb pa 17 = K.ofLane (Keccak.lane L 7 >>> 16 &&& 4294967295) ∧
      inputWordK L F pb pa 18 = K.ofLane (Keccak.lane L 7 >>> 48 ^^^ Keccak.lane L 8 <<< 16) ∧
      inputWordK L F pb pa 19 = K.ofLane (Keccak.lane L 8 >>> 48 ^^^ Keccak.lane L 9 <<< 16) ∧
      inputWordK L F pb pa 20 = K.ofLane (Keccak.lane L 9 >>> 48 ^^^
        (Keccak.lane L 10 &&& 65535) <<< 16) := by
  obtain ⟨t13, t14, t15, t16, t17, t18, t19, t20, -⟩ := inputWordWindows_table
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [inputWordK_eq L F pb pa (by native_decide)]
  all_goals congr 1
  all_goals
    first | rw [t13] | rw [t14] | rw [t15] | rw [t16] | rw [t17] | rw [t18] | rw [t19] | rw [t20]
  all_goals
    apply eq_of_bytes
    intro k hk
    interval_cases k <;> simp (disch := native_decide) [wordOf, flagSlot_eq, partBSlot_eq, partASlot_eq,
      byteOf_shiftLeft', byteOf_shiftRight']

/-- The input words of `part_b`'s and `part_a`'s low bytes (`iwPartLo`). -/
theorem inputWordK_parts (L : KeccakState) (F pb pa : K) :
    inputWordK L F pb pa iwPartLo = K.ofLane (pb.lane &&& 65535) ∧
      inputWordK L F pb pa (iwPartLo + 1) = K.ofLane (pb.lane &&& 4294967295) ∧
      inputWordK L F pb pa (iwPartLo + 2) = K.ofLane (pb.lane &&& 281474976710655) ∧
      inputWordK L F pb pa (iwPartLo + 3) = K.ofLane (pa.lane &&& 65535) ∧
      inputWordK L F pb pa (iwPartLo + 4) = K.ofLane (pa.lane &&& 4294967295) ∧
      inputWordK L F pb pa (iwPartLo + 5) = K.ofLane (pa.lane &&& 281474976710655) := by
  obtain ⟨-, -, -, -, -, -, -, -, t1, t2, t3, t4, t5, t6⟩ := inputWordWindows_table
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [inputWordK_eq L F pb pa (by native_decide)]
    congr 1
  · rw [t1]; simp [wordOf, flagSlot_eq, partBSlot_eq, partASlot_eq]
  · rw [t2]; simp [wordOf, flagSlot_eq, partBSlot_eq, partASlot_eq]
  · rw [t3]; simp [wordOf, flagSlot_eq, partBSlot_eq, partASlot_eq]
  · rw [t4]; simp [wordOf, flagSlot_eq, partBSlot_eq, partASlot_eq]
  · rw [t5]; simp [wordOf, flagSlot_eq, partBSlot_eq, partASlot_eq]
  · rw [t6]; simp [wordOf, flagSlot_eq, partBSlot_eq, partASlot_eq]

/-! ## The state thirteen cells hold -/

/-- The cell holding lane `l` in the layout `odd` (`cellLanes`): the capacity lanes `17…24` in
cells `9…12` in both layouts. -/
def laneCell (odd : Bool) (l : ℕ) : Fin 13 :=
  ⟨(if odd || 17 ≤ l then (l + 1) / 2 else l / 2) % 13, Nat.mod_lt _ (by native_decide)⟩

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

/-- The limb of a row's cell holding lane `l?`: the input lane, `fill` where it holds no lane. -/
def rowLimb (L : KeccakState) (fill : K) : Option ℕ → K
  | some l => laneK L l
  | none => fill

/-- The terms `val` adds to limb `h` of state cell `c` (`keccakLimbTerms`): the lanes `6…9` the
even layout puts in cells `3` and `4`, and the words `13` and `14` for the lanes `5` and `10`, which
the values' bytes share with the parameter and the next input byte, so that memory holds zero at
the values' bytes. -/
def cellExtra (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) : ℕ → ℕ → K
  | 2, 1 => if f.val then W 13 else 0
  | 3, 0 => if f.val then laneK L 6 else 0
  | 3, 1 => if f.val then laneK L 7 else 0
  | 4, 0 => if f.val then laneK L 8 else 0
  | 4, 1 => if f.val then laneK L 9 else 0
  | 5, 0 => if f.val then W 14 else 0
  | _, _ => 0

/-- Value-slot cell `k`'s limbs (`keccakSlotLimbs`): the first slot's cells the input words `15`,
`16` and `17`, the second slot's `18`, `19` and `20`, each slot's last cell's second limb zero. -/
def slotValue (W : ℕ → K) (k : Fin 4) : E :=
  if k.val = 0 then E.ofLimbs (W 15) (W 16) 0
  else if k.val = 1 then E.ofLimbs (W 17) 0 0
  else if k.val = 2 then E.ofLimbs (W 18) (W 19) 0
  else E.ofLimbs (W 20) 0 0

/-- **The seventeen cells a row reads** under the flags `f`: of its input lanes `L`, its input
words `W` and its fill limb `fill` (`flushesKeccak`): the state cells, then the value slots, zero
without `val`. -/
def rowCells (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill : K) (c : Fin 17) : E :=
  if c.val < 13 then
    E.ofLimbs (rowLimb L fill (cellLanes f.odd c).1 + cellExtra f L W c 0)
      (rowLimb L fill (cellLanes f.odd c).2 + cellExtra f L W c 1) 0
  else if f.val then slotValue W ⟨c.val - 13, by omega⟩ else 0

/-- A state cell of a row. -/
theorem rowCells_castLE (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill : K)
    (c : Fin 13) :
    rowCells f L W fill (c.castLE (by native_decide)) =
      E.ofLimbs (rowLimb L fill (cellLanes f.odd c).1 + cellExtra f L W c 0)
        (rowLimb L fill (cellLanes f.odd c).2 + cellExtra f L W c 1) 0 := by
  simp [rowCells, c.isLt]

/-- A row's cells have a zero limb `2`. -/
@[simp] theorem rowCells_limb_two (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill : K)
    (c : Fin 17) : (rowCells f L W fill c).limb 2 = 0 := by
  unfold rowCells slotValue
  split_ifs <;> rfl

/-- A value-slot cell of a row. -/
theorem rowCells_natAdd (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill : K)
    (k : Fin 4) :
    rowCells f L W fill (Fin.natAdd 13 k) = if f.val then slotValue W k else 0 := by
  simp [rowCells]

private theorem ite_lane (c : Prop) [Decidable c] (a b : K) :
    (if c then a else b).lane = if c then a.lane else b.lane := by
  split <;> rfl

/-- **The state a row's state cells hold, lane by lane**: the input lane plus what `val` adds to
its limb. -/
theorem lane_stateOfCells_rowCells (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill : K)
    {l : ℕ} (hl : l < 25) :
    Keccak.lane (stateOfCells (fun c ↦ rowCells f L W fill (c.castLE (by native_decide))) f.odd) l =
      (laneK L l + cellExtra f L W (laneCell f.odd l) (laneLimb f.odd l)).lane := by
  rw [lane_stateOfCells _ _ hl]
  simp only [rowCells_castLE]
  cases f.odd <;> interval_cases l <;>
    simp [cellLanes, rowLimb, laneCell, laneLimb, cellExtra, limb_ofLimbs]

/-- `val` is only on an even block. -/
theorem KeccakFlagBits.val_odd {f : KeccakFlagBits} (h : f.valid = true) (hv : f.val = true) :
    f.odd = false := by
  obtain ⟨odd, outOdd, val, state, two, place⟩ := f
  simp only at hv
  subst hv
  cases odd <;> simp_all [KeccakFlagBits.valid]

/-- A placed write writes no state and is in the even layout. -/
theorem KeccakFlagBits.place_facts {f : KeccakFlagBits} (h : f.valid = true) {c : Fin 8}
    (hp : f.place = some c) : f.state = false ∧ f.two = false ∧ f.outOdd = false := by
  obtain ⟨odd, outOdd, val, state, two, place⟩ := f
  simp only at hp
  subst hp
  cases state <;> cases two <;> cases outOdd <;> simp_all [KeccakFlagBits.valid]

/-! ## The input of a row -/

theorem guard_bind_eq_some {p : Prop} [Decidable p] {α : Type} (f : Unit → Option α) (x : α) :
    (guard p : Option Unit).bind f = some x ↔ p ∧ f () = some x := by
  by_cases h : p <;> simp [h]

/-- **The input a row's cells form is its lanes**: `keccakInput` of the cells a row with lanes `L`
reads under valid flags `f` (`rowCells`) is `L`. -/
theorem keccakInput_rowCells (f : KeccakFlags) (L : KeccakState) (fill pb pa : K) :
    keccakInput f (rowCells f.toKeccakFlagBits L (inputWordK L (keccakFlagWord f) pb pa) fill) =
      some L := by
  have hvo := KeccakFlagBits.val_odd f.valid
  generalize keccakFlagWord f = F
  obtain ⟨w13, w14, w15, w16, w17, w18, w19, w20⟩ := inputWordK_table L F pb pa
  have hlane := fun {l : ℕ} (hl : l < 25) ↦
    lane_stateOfCells_rowCells f.toKeccakFlagBits L (inputWordK L F pb pa) fill hl
  obtain ⟨⟨odd, outOdd, val, state, two, place⟩, hv⟩ := f
  simp only at hvo hlane
  unfold keccakInput
  simp only [rowCells_natAdd]
  cases val
  · have hs : stateOfCells (fun c ↦ rowCells ⟨odd, outOdd, false, state, two, place⟩ L
        (inputWordK L F pb pa) fill (c.castLE (by native_decide))) odd = L := by
      refine state_ext fun l hl ↦ ?_
      rw [hlane hl]
      cases odd <;> interval_cases l <;> simp [laneCell, laneLimb, cellExtra, laneK]
    simp [hs]
  · obtain rfl := hvo rfl
    have hs := fun {l : ℕ} (hl : l < 25) ↦ hlane hl
    simp only [↓reduceIte, slotValue, Fin.isValue]
    simp (disch := native_decide) [guard_bind_eq_some, rowCells_limb_two, hs, laneCell, laneLimb, cellExtra,
      laneK, w13, w14, w15, w16, w17, w18, w19, w20, limb_ofLimbs, CharTwo.add_self_eq_zero]
    repeat' apply And.intro
    all_goals first
      | (refine state_ext fun l hl ↦ ?_
         interval_cases l <;> simp (disch := native_decide) [lane_set, hs, laneCell, laneLimb, cellExtra,
           laneK]
         all_goals
           apply eq_of_bytes
           intro k hk
           interval_cases k <;> simp (disch := native_decide) [byteOf_shiftLeft', byteOf_shiftRight'])
      | (apply eq_of_bytes
         intro k hk
         interval_cases k <;> simp (disch := native_decide) [byteOf_shiftLeft', byteOf_shiftRight'])

/-! ## The cells of an input -/

theorem K.ext_lane {a b : K} (h : a.lane = b.lane) : a = b := by
  cases a; cases b; simp_all

theorem E.ext_limbs {x z : E} (h0 : x.limb 0 = z.limb 0) (h1 : x.limb 1 = z.limb 1)
    (h2 : x.limb 2 = z.limb 2) : x = z := by
  rw [← ofLimbs_limb x, ← ofLimbs_limb z, h0, h1, h2]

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
  interval_cases k <;> simp_all [byteOf_shiftLeft', byteOf_shiftRight', UInt8.xor_comm,
    UInt8.xor_left_comm', UInt8.xor_self, UInt8.xor_cancel_left]))

set_option maxHeartbeats 400000 in
/-- **Cells that form an input are its row's cells**: when `keccakInput` forms `input` from the
cells `cells`, each cell is `rowCells` of `input`, with the fill limb `fill` the limb holding no
lane. -/
theorem rowCells_of_keccakInput (f : KeccakFlags) (cells : Fin 17 → E) (input : KeccakState)
    (fill pb pa : K) (hfill0 : f.odd = true → (cells 0).limb 0 = fill)
    (hfill8 : f.odd = false → (cells 8).limb 1 = fill)
    (hin : keccakInput f cells = some input) (c : Fin 17) :
    cells c = rowCells f.toKeccakFlagBits input (inputWordK input (keccakFlagWord f) pb pa) fill
      c := by
  have hvo := KeccakFlagBits.val_odd f.valid
  generalize keccakFlagWord f = F
  obtain ⟨⟨odd, outOdd, val, state, two, place⟩, hv⟩ := f
  simp only at hvo hfill0 hfill8 ⊢
  unfold keccakInput at hin
  have e13 : Fin.natAdd 13 (0 : Fin 4) = (13 : Fin 17) := rfl
  have e14 : Fin.natAdd 13 (1 : Fin 4) = (14 : Fin 17) := rfl
  have e15 : Fin.natAdd 13 (2 : Fin 4) = (15 : Fin 17) := rfl
  have e16 : Fin.natAdd 13 (3 : Fin 4) = (16 : Fin 17) := rfl
  cases val
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, guard_bind_eq_some,
      Option.pure_def, Option.some.injEq] at hin
    obtain ⟨ht, hz, rfl⟩ := hin
    have h13 := hz 0
    have h14 := hz 1
    have h15 := hz 2
    have h16 := hz 3
    rw [e13] at h13
    rw [e14] at h14
    rw [e15] at h15
    rw [e16] at h16
    clear hz
    cases odd <;> fin_cases c
    all_goals
      refine E.ext_limbs ?_ ?_ (by rw [ht, rowCells_limb_two]) <;> apply K.ext_lane <;>
        simp (disch := native_decide) [rowCells, cellLanes, rowLimb, cellExtra, laneK,
          lane_stateOfCells, laneCell, laneLimb, hfill0, hfill8, h13, h14, h15, h16, limb_zero]
  · obtain rfl := hvo rfl
    simp only [ite_true, Option.bind_eq_bind, guard_bind_eq_some, Option.pure_def,
      Option.some.injEq, e13, e14, e15, e16] at hin
    simp (disch := native_decide) only [lane_stateOfCells, laneCell, laneLimb] at hin
    obtain ⟨ht, hl, hg1, hinp⟩ := hin
    have lane_in := fun (l : ℕ) ↦ (congrArg (Keccak.lane · l) hinp).symm
    simp only [lane_set] at lane_in
    have l5 := lane_in 5
    have l6 := lane_in 6
    have l7 := lane_in 7
    have l8 := lane_in 8
    have l9 := lane_in 9
    have l10 := lane_in 10
    simp at hl l5 l6 l7 l8 l9 l10
    have hrest : ∀ l, l < 25 → l < 5 ∨ 10 < l →
        Keccak.lane input l = Keccak.lane (stateOfCells (fun c ↦ cells (c.castLE (by native_decide))) false) l :=
      fun l hl h ↦ by
        rw [lane_in l]
        simp only [show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega,
          show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, ↓reduceIte]
    clear lane_in hinp
    obtain ⟨h5, h6, h7, h8, h9, h10⟩ := hl
    have hg := And.intro h5 (And.intro h10 hg1)
    simp only [UInt64.eq_iff_bytes] at hg
    fin_cases c
    all_goals
      refine E.ext_limbs ?_ ?_ (by rw [ht, rowCells_limb_two]) <;> apply K.ext_lane <;>
        simp (disch := first | native_decide | omega) [rowCells, slotValue, cellLanes, rowLimb, cellExtra,
          laneK, hrest, l5, l6, l7, l8, l9, l10, lane_stateOfCells, laneCell, laneLimb, hfill8,
          limb_ofLimbs, inputWordK_table, h6, h7, h8, h9]
    all_goals guard_bytes

/-! ## The cells a row writes -/

/-- Whether a row with the flags `f` writes cell `c` from `[o_out]`: the first two always, the third
under `state` or the placed write at byte `14`, the rest under `state`. -/
def KeccakFlagBits.writes (f : KeccakFlagBits) (c : Fin 13) : Bool :=
  c.val < 2 || f.state || (f.place == some 7 && c.val == 2)

/-- A row with valid flags writes its first `written` cells. -/
theorem KeccakFlagBits.writes_iff {f : KeccakFlagBits} (hf : f.valid = true) (c : Fin 13) :
    f.writes c = true ↔ c.val < f.written := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨odd, outOdd, val, state, two, place⟩ := f
  cases place with
  | none =>
    cases state <;> cases two <;>
      simp_all [KeccakFlagBits.valid, KeccakFlagBits.writes, KeccakFlagBits.written]
  | some p =>
    have hs : state = false := by
      cases state <;> simp_all [KeccakFlagBits.valid]
    subst hs
    have key : placedCells p = if p = 7 then 3 else 2 := by fin_cases p <;> rfl
    simp only [KeccakFlagBits.writes, KeccakFlagBits.written, key]
    by_cases hp7 : p = 7 <;> simp [hp7]; omega

/-- Limb `k` of a placed write at byte `o`, from the output words `O`, the input words `W` and the
fill limbs `fb` (`fill_b`), `fa` (`fill_a`) and `pa` (`part_a`): the limb `keccakPlaceLimb` sums
(`o = 2c`). -/
def placeLimb (O W : ℕ → K) (fb fa pa : K) (o k : ℕ) : K :=
  if 8 * k + 8 ≤ o then fb
  else if o + keccakValueBytes ≤ 8 * k then fa
  else O (windowWord ((8 * k : ℤ) - o)) +
    (if o ≤ 8 * k then 0 else W (iwPartLo + (o - 8 * k) / 2 - 1)) +
    (if 8 * k + 8 ≤ o + keccakValueBytes then 0
      else pa + W (iwPartLo + 3 + (o + keccakValueBytes - 8 * k) / 2 - 1))

/-- The limb of a written cell holding output lane `l?`, zero where it holds no lane. -/
def outLimb (O : ℕ → K) : Option ℕ → K
  | some l => O l
  | none => 0

/-- **The cell a row writes at `g^c · o_out`** under the flags `f`, from its output words `O`, its
input words `W` and its fill limbs (`flushesKeccak`): the output's lanes in the layout `outOdd`;
under `place` the `placedCells` first cells' limbs `placeLimb`. -/
def writeCell (f : KeccakFlagBits) (O W : ℕ → K) (fb fa pa : K) (c : ℕ) : E :=
  match f.place with
  | some pc =>
    if c < placedCells pc then
      E.ofLimbs (placeLimb O W fb fa pa (2 * pc) (2 * c)) (placeLimb O W fb fa pa (2 * pc) (2 * c + 1)) 0
    else E.ofLimbs (outLimb O (cellLanes f.outOdd c).1) (outLimb O (cellLanes f.outOdd c).2) 0
  | none => E.ofLimbs (outLimb O (cellLanes f.outOdd c).1) (outLimb O (cellLanes f.outOdd c).2) 0

/-- Past the third cell no placed write writes: the cell is the output's, in the layout `outOdd`. -/
theorem writeCell_default (f : KeccakFlagBits) (O W : ℕ → K) (fb fa pa : K) {c : ℕ}
    (hc : 3 ≤ c) :
    writeCell f O W fb fa pa c =
      E.ofLimbs (outLimb O (cellLanes f.outOdd c).1) (outLimb O (cellLanes f.outOdd c).2) 0 := by
  unfold writeCell
  split
  · rename_i pc _
    have : placedCells pc ≤ 3 := by
      have := pc.isLt
      simp only [placedCells, placedCellsAt, keccakValueBytes]
      omega
    simp only [show ¬ c < placedCells pc by omega, ↓reduceIte]
  · rfl

/-- A written cell has a zero limb `2`. -/
@[simp] theorem writeCell_limb_two (f : KeccakFlagBits) (O W : ℕ → K) (fb fa pa : K) (c : ℕ) :
    (writeCell f O W fb fa pa c).limb 2 = 0 := by
  simp only [writeCell]
  split <;> (try split) <;> simp

/-- **The state's cells, written without a placed write**: the output's cells in the layout
`outOdd`. -/
theorem writeCell_state (f : KeccakFlagBits) (S : KeccakState) (W : ℕ → K) (fb fa pa : K)
    (hp : f.place = none) (c : Fin 13) :
    writeCell f (outputWordK S) W fb fa pa c = cellsOfState S f.outOdd c := by
  unfold writeCell
  rw [hp]
  cases f.outOdd <;> fin_cases c <;>
    simp [cellsOfState, cellLanes, outLimb, outputWordK_lane, laneK]

/-- The mask of a part's low bytes zero from byte `b` on. -/
theorem byteOf_part_lo (x : UInt64) {j : ℕ} (hj : j < 8) :
    (2 ≤ j → byteOf (x &&& 65535) j = 0) ∧ (4 ≤ j → byteOf (x &&& 4294967295) j = 0) ∧
      (6 ≤ j → byteOf (x &&& 281474976710655) j = 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    interval_cases j <;> simp_all [byteOf_and]

/-- A part less its low bytes: those bytes cancel. -/
theorem byteOf_part_hi (x : UInt64) {j : ℕ} (hj : j < 8) :
    (j < 2 → byteOf (x ^^^ (x &&& 65535)) j = 0) ∧
    (j < 4 → byteOf (x ^^^ (x &&& 4294967295)) j = 0) ∧
    (j < 6 → byteOf (x ^^^ (x &&& 281474976710655)) j = 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    interval_cases j <;> simp_all [byteOf_and]

/-- **A placed write's limb holds the output's value** at the bytes the value covers: byte `j` of
limb `k` of a write at the even byte `o`, when `8k + j` is in `o` to `o + 19`, is the output's
value byte `8k + j - o`. -/
theorem byteOf_placeLimb (S L : KeccakState) (F pb pa fb fa : K) {o k j : ℕ} (he : o % 2 = 0)
    (hj : j < 8) (h1 : o ≤ 8 * k + j) (h2 : 8 * k + j < o + keccakValueBytes) :
    byteOf (placeLimb (outputWordK S) (inputWordK L F pb pa) fb fa pa o k).lane j =
      (outputValue S).getD (8 * k + j - o) 0 := by
  simp only [keccakValueBytes] at h2
  unfold placeLimb
  have n1 : ¬ 8 * k + 8 ≤ o := by omega
  have n2 : ¬ o + keccakValueBytes ≤ 8 * k := by simp only [keccakValueBytes]; omega
  simp only [n1, n2, ↓reduceIte]
  have hs : ((8 * k : ℤ) - o) ∈ valueOffsets := by
    simp only [valueOffsets, List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [K.lane_add, K.lane_add, byteOf_xor, byteOf_xor, outputWordK_window S hs, K.lane_ofLane,
    byteOf_valueWindow _ _ hj]
  have e : ((8 * k : ℤ) - o + j).toNat = 8 * k + j - o := by omega
  have hc : 0 ≤ (8 * k : ℤ) - o + j ∧ (8 * k : ℤ) - o + j < 20 := by omega
  simp only [hc, and_self, ↓reduceIte, e]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := inputWordK_parts L F pb pa
  have hb : byteOf (if o ≤ 8 * k then (0 : K) else
      inputWordK L F pb pa (iwPartLo + (o - 8 * k) / 2 - 1)).lane j = 0 := by
    split_ifs with h
    · simp
    · have : o - 8 * k = 2 ∨ o - 8 * k = 4 ∨ o - 8 * k = 6 := by omega
      obtain ⟨m1, m2, m3⟩ := byteOf_part_lo pb.lane hj
      rcases this with e | e | e <;> rw [e]
      · rw [show iwPartLo + 2 / 2 - 1 = iwPartLo by omega, p1, K.lane_ofLane]; exact m1 (by omega)
      · rw [show iwPartLo + 4 / 2 - 1 = iwPartLo + 1 by omega, p2, K.lane_ofLane]
        exact m2 (by omega)
      · rw [show iwPartLo + 6 / 2 - 1 = iwPartLo + 2 by omega, p3, K.lane_ofLane]
        exact m3 (by omega)
  have hd : byteOf (if 8 * k + 8 ≤ o + keccakValueBytes then (0 : K) else
      pa + inputWordK L F pb pa (iwPartLo + 3 + (o + keccakValueBytes - 8 * k) / 2 - 1)).lane j =
      0 := by
    split_ifs with h
    · simp
    · simp only [keccakValueBytes] at h ⊢
      have : o + 20 - 8 * k = 2 ∨ o + 20 - 8 * k = 4 ∨ o + 20 - 8 * k = 6 := by omega
      obtain ⟨m1, m2, m3⟩ := byteOf_part_hi pa.lane hj
      rcases this with e | e | e <;> rw [e]
      · rw [show iwPartLo + 3 + 2 / 2 - 1 = iwPartLo + 3 by omega, p4, K.lane_add, K.lane_ofLane]
        exact m1 (by omega)
      · rw [show iwPartLo + 3 + 4 / 2 - 1 = iwPartLo + 4 by omega, p5, K.lane_add, K.lane_ofLane]
        exact m2 (by omega)
      · rw [show iwPartLo + 3 + 6 / 2 - 1 = iwPartLo + 5 by omega, p6, K.lane_add, K.lane_ofLane]
        exact m3 (by omega)
  rw [hb, hd]
  simp

/-- The bytes of a list of cells' limbs `0` and `1`, byte by byte. -/
theorem getElem?_flatMap_limbs (cells : List E) (i : ℕ) (hi : i < 16 * cells.length) :
    (cells.flatMap fun x ↦ K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1))[i]? =
      some (byteOf (if i % 16 < 8 then (cells[i / 16]'(by omega)).limb 0
        else (cells[i / 16]'(by omega)).limb 1).lane (i % 8)) := by
  induction cells generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.flatMap_cons]
    have hl : (K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)).length = 16 := by
      simp [K.toBytes, wordBytes_eq_map]
    by_cases h16 : i < 16
    · rw [List.getElem?_append_left (by omega)]
      have hq : i / 16 = 0 := by omega
      simp only [hq, List.getElem_cons_zero]
      by_cases h8 : i < 8
      · rw [List.getElem?_append_left (by simp [K.toBytes, wordBytes_eq_map]; omega)]
        simp [K.toBytes, wordBytes_eq_map, h8, show i % 16 = i by omega, show i % 8 = i by omega]
      · rw [List.getElem?_append_right (by simp [K.toBytes, wordBytes_eq_map]; omega)]
        simp [K.toBytes, wordBytes_eq_map, h8, show i % 16 = i by omega, show i - 8 = i % 8 by omega]
        exact ⟨i % 8, by simp [List.getElem?_range (show i % 8 < 8 by omega)], rfl⟩
    · rw [List.getElem?_append_right (by omega), hl, ih (i - 16) (by simp at hi; omega)]
      simp only [List.getElem_cons, show i / 16 = (i - 16) / 16 + 1 by omega,
        show i % 16 = (i - 16) % 16 by omega, show i % 8 = (i - 16) % 8 by omega]
      simp

/-- **A placed write's cells hold the output's value at its byte**: the cells a row writes under
`place` (`placeLimb`), of the output's words and the fill limbs, hold the output's `20` bytes at
bytes `2·pc` to `2·pc + 19` (`placedBytes`). -/
theorem placedBytes_writeCell (f : KeccakFlagBits) (S L : KeccakState) (F pb pa fb fa : K)
    {pc : Fin 8} (hp : f.place = some pc) :
    placedBytes pc ((List.range (placedCells pc)).map
      (writeCell f (outputWordK S) (inputWordK L F pb pa) fb fa pa)) = outputValue S := by
  have hlen : (outputValue S).length = 20 := by
    simp [outputValue, Protocol.KeccakHash.wordBytes, keccakValueBytes]
  have hpc : placedCells pc = (2 * pc.val + 35) / 16 := rfl
  have hpl := pc.isLt
  apply List.ext_getElem?
  intro i
  unfold placedBytes
  rw [List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < 20
  · have hlt : 2 * pc.val + i <
        16 * ((List.range (placedCells pc)).map
          (writeCell f (outputWordK S) (inputWordK L F pb pa) fb fa pa)).length := by
      rw [List.length_map, List.length_range, hpc]; omega
    have hi' : i < (outputValue S).length := by omega
    simp only [keccakValueBytes, hi, ↓reduceIte]
    rw [getElem?_flatMap_limbs _ _ hlt, List.getElem?_eq_getElem hi',
      ← List.getD_eq_getElem _ 0 hi', outputValue_getD S hi, Option.some.injEq]
    simp only [List.getElem_map, List.getElem_range, writeCell, hp]
    have hm : (2 * pc.val + i) / 16 < placedCells pc := by rw [hpc]; omega
    simp only [hm, ↓reduceIte, limb_ofLimbs, Fin.isValue]
    split_ifs with hlo
    · simp only [Fin.isValue, Matrix.cons_val_zero]
      rw [byteOf_placeLimb S L F pb pa fb fa (by omega) (by omega) (by omega)
        (by simp only [keccakValueBytes]; omega)]
      rw [show 8 * (2 * ((2 * pc.val + i) / 16)) + (2 * pc.val + i) % 8 - 2 * pc.val = i by omega,
        outputValue_getD S hi]
    · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [byteOf_placeLimb S L F pb pa fb fa (by omega) (by omega) (by omega)
        (by simp only [keccakValueBytes]; omega)]
      rw [show 8 * (2 * ((2 * pc.val + i) / 16) + 1) + (2 * pc.val + i) % 8 - 2 * pc.val = i by omega,
        outputValue_getD S hi]
  · simp only [keccakValueBytes, hi, ↓reduceIte]
    rw [List.getElem?_eq_none (by omega)]

/-! ## Reading the cells -/

/-- **Reading the seventeen cells** at `fp · offset c` succeeds with `f` exactly when each cell
reads its value. -/
theorem readCells_eq_some_iff (read : K → Option E) (fp : K) (offset : Fin 17 → K)
    (f : Fin 17 → E) :
    readCells read fp offset = some f ↔ ∀ c, read (fp * offset c) = some (f c) := by
  have key : ∀ (cs : List (Fin 17)) (f : Fin 17 → E),
      cs.foldr (fun c (acc : Option (Fin 17 → E)) ↦ (do
          let v ← read (fp * offset c)
          let rest ← acc
          pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 17 → E)))
          (some fun _ ↦ 0) = some f ↔
        (∀ c ∈ cs, read (fp * offset c) = some (f c)) ∧ ∀ c, c ∉ cs → f c = 0 := by
    intro cs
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
        have hrest : cs.foldr (fun c (acc : Option (Fin 17 → E)) ↦ (do
            let v ← read (fp * offset c)
            let rest ← acc
            pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 17 → E)))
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
  unfold readCells
  refine (key (List.finRange 17) f).trans ?_
  simp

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
