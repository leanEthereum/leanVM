/-
  LeanVM.Semantics.KeccakCells

  The seventeen cells of a `KECCAK` instruction as the table holds them: the cells a row's input
  lanes and input words give, the input `keccakInput` forms from them, and the cells a row writes.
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

`KECCAK` reads seventeen cells: thirteen state cells, the rate lanes `0…16` two to a cell in one of
two layouts and the capacity lanes `17…24` in cells `9…12` (`cellLanes`), then two value slots of
two cells each, and forms its input from them (`keccakInput`, `Statement.LeanIsa`). The table holds
the input lanes `L` and the input words `W` (`inputWords`); a state cell's limb holding lane `l` is
`L l`, a limb holding no lane the column `fill`, and under `val` the lanes `5…8` and lane `9`'s low
`32` bits are added to their limbs, so that memory holds zero there, while the slots hold the
values (`rowCells`, `flushesKeccak`). This module proves the facts the arithmetization needs:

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

/-- `W_s`, the window of the `18`-byte value `v` at `s`: the word whose byte `t` is byte `s + t`
of `v`, zero where `s + t` is outside `0…17`. -/
def valueWindow (v : List UInt8) (s : Int) : UInt64 :=
  Protocol.KeccakHash.littleEndianLane ((List.range 8).map fun (t : Nat) ↦
    let i := s + t
    if 0 ≤ i ∧ i < 18 then v.getD i.toNat 0 else 0) 0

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
theorem inputWordK_eq (L : KeccakState) (F fill1 : K) {v : ℕ} (hv : v < 21) :
    inputWordK L F fill1 v = K.ofLane (wordOf (inputWordWindows v) fun s ↦
      if s = flagSlot then F.lane else if s = fillSlot then fill1.lane else Keccak.lane L s) := by
  unfold inputWordK inputWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by
    simpa [keccakInputWords, keccakFlagCount] using hv)]
  rfl

/-- The input words of a row's lanes: `lo16(in_7)`, `lo32(in_9)`, and the value at byte `58` as a
slot's limbs, `W58` (bits `16…63` of lane `7`, then bits `0…15` of lane `8`), `W66` and `W74`. -/
theorem inputWordK_table (L : KeccakState) (F fill1 : K) :
    inputWordK L F fill1 iwLo16In7 = K.ofLane (Keccak.lane L 7 &&& 65535) ∧
      inputWordK L F fill1 iwLo32In9 = K.ofLane (Keccak.lane L 9 &&& 4294967295) ∧
      inputWordK L F fill1 iwW58 = K.ofLane (Keccak.lane L 7 >>> 16 ^^^ Keccak.lane L 8 <<< 48) ∧
      inputWordK L F fill1 iwW66 = K.ofLane (Keccak.lane L 8 >>> 16 ^^^ Keccak.lane L 9 <<< 48) ∧
      inputWordK L F fill1 iwW74 = K.ofLane (Keccak.lane L 9 >>> 16 &&& 65535) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [inputWordK_eq L F fill1 (by decide)]
  all_goals congr 1
  all_goals
    apply eq_of_bytes
    intro k hk
    simp only [inputWordWindows, iwLo16In7, iwLo32In9, iwW58, iwW66, iwW74, keccakFlagCount]
    interval_cases k <;> simp (disch := decide) [wordOf, flagSlot_eq, fillSlot_eq,
      byteOf_shiftLeft', byteOf_shiftRight']

/-- The input words of `fill1`'s low bytes. -/
theorem inputWordK_fills (L : KeccakState) (F fill1 : K) :
    inputWordK L F fill1 iwFillLo = K.ofLane (fill1.lane &&& 65535) ∧
      inputWordK L F fill1 (iwFillLo + 1) = K.ofLane (fill1.lane &&& 4294967295) ∧
      inputWordK L F fill1 (iwFillLo + 2) = K.ofLane (fill1.lane &&& 281474976710655) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [inputWordK_eq L F fill1 (by decide)]
    congr 1
    simp [inputWordWindows, iwFillLo, iwLo16In7, iwLo32In9, iwW58, iwW66, iwW74, keccakFlagCount,
      flagSlot_eq, fillSlot_eq, wordOf]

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

/-- The limb of a row's cell holding lane `l?`: the input lane, `fill` where it holds no lane. -/
def rowLimb (L : KeccakState) (fill : K) : Option ℕ → K
  | some l => laneK L l
  | none => fill

/-- The terms `val` adds to limb `h` of state cell `c` (`keccakLimbTerms`): the lanes `5…8` the
even layout puts in cells `2…4`, and lane `9`'s low `32` bits, so that memory holds zero at the
values' bytes. -/
def cellExtra (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) : ℕ → ℕ → K
  | 2, 1 => if f.val then laneK L 5 else 0
  | 3, 0 => if f.val then laneK L 6 else 0
  | 3, 1 => if f.val then laneK L 7 else 0
  | 4, 0 => if f.val then laneK L 8 else 0
  | 4, 1 => if f.val then W iwLo32In9 else 0
  | _, _ => 0

/-- Value-slot cell `k`'s limbs (`keccakSlotLimbs`): slot `x0` the input's bytes `40…57` (lanes
`5`, `6`, `lo16(in_7)`), slot `x1` its bytes `58…75` (`W58`, `W66`, `W74`). -/
def slotValue (L : KeccakState) (W : ℕ → K) (k : Fin 4) : E :=
  if k.val = 0 then E.ofLimbs (laneK L 5) (laneK L 6) 0
  else if k.val = 1 then E.ofLimbs (W iwLo16In7) 0 0
  else if k.val = 2 then E.ofLimbs (W iwW58) (W iwW66) 0
  else E.ofLimbs (W iwW74) 0 0

/-- **The seventeen cells a row reads** under the flags `f`: of its input lanes `L`, its input
words `W` and its fill limb `fill` (`flushesKeccak`): the state cells, then the value slots, zero
without `val`. -/
def rowCells (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill : K) (c : Fin 17) : E :=
  if c.val < 13 then
    E.ofLimbs (rowLimb L fill (cellLanes f.odd c).1 + cellExtra f L W c 0)
      (rowLimb L fill (cellLanes f.odd c).2 + cellExtra f L W c 1) 0
  else if f.val then slotValue L W ⟨c.val - 13, by omega⟩ else 0

/-- A state cell of a row. -/
theorem rowCells_castLE (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill : K)
    (c : Fin 13) :
    rowCells f L W fill (c.castLE (by decide)) =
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
    rowCells f L W fill (Fin.natAdd 13 k) = if f.val then slotValue L W k else 0 := by
  simp [rowCells]

private theorem ite_lane (c : Prop) [Decidable c] (a b : K) :
    (if c then a else b).lane = if c then a.lane else b.lane := by
  split <;> rfl

/-- **The state a row's state cells hold, lane by lane**: the input lane plus what `val` adds to
its limb. -/
theorem lane_stateOfCells_rowCells (f : KeccakFlagBits) (L : KeccakState) (W : ℕ → K) (fill : K)
    {l : ℕ} (hl : l < 25) :
    Keccak.lane (stateOfCells (fun c ↦ rowCells f L W fill (c.castLE (by decide))) f.odd) l =
      (laneK L l + cellExtra f L W (laneCell f.odd l) (laneLimb f.odd l)).lane := by
  rw [lane_stateOfCells _ _ hl]
  simp only [rowCells_castLE]
  cases f.odd <;> interval_cases l <;>
    simp [cellLanes, rowLimb, laneCell, laneLimb, cellExtra, limb_ofLimbs]

/-- `val` is only on an even block. -/
theorem KeccakFlagBits.val_odd {f : KeccakFlagBits} (h : f.valid = true) (hv : f.val = true) :
    f.odd = false := by
  obtain ⟨odd, outOdd, outTwo, outAll, val, place⟩ := f
  simp only at hv
  subst hv
  cases odd <;> simp_all [KeccakFlagBits.valid]

/-- A placed write is a two-cell write in the even layout. -/
theorem KeccakFlagBits.place_facts {f : KeccakFlagBits} (h : f.valid = true) {c : Fin 8}
    (hp : f.place = some c) : f.outTwo = true ∧ f.outOdd = false ∧ f.outAll = false := by
  obtain ⟨odd, outOdd, outTwo, outAll, val, place⟩ := f
  simp only at hp
  subst hp
  cases outTwo <;> cases outOdd <;> cases outAll <;> simp_all [KeccakFlagBits.valid]

/-! ## The input of a row -/

theorem guard_bind_eq_some {p : Prop} [Decidable p] {α : Type} (f : Unit → Option α) (x : α) :
    (guard p : Option Unit).bind f = some x ↔ p ∧ f () = some x := by
  by_cases h : p <;> simp [h]

/-- **The input a row's cells form is its lanes**: `keccakInput` of the cells a row with lanes `L`
reads under valid flags `f` (`rowCells`) is `L`. -/
theorem keccakInput_rowCells (f : KeccakFlags) (L : KeccakState) (fill fill1 : K) :
    keccakInput f (rowCells f.toKeccakFlagBits L (inputWordK L (keccakFlagWord f) fill1) fill) =
      some L := by
  have hvo := KeccakFlagBits.val_odd f.valid
  generalize keccakFlagWord f = F
  obtain ⟨w7, w9, w58, w66, w74⟩ := inputWordK_table L F fill1
  have hlane := fun {l : ℕ} (hl : l < 25) ↦
    lane_stateOfCells_rowCells f.toKeccakFlagBits L (inputWordK L F fill1) fill hl
  obtain ⟨⟨odd, outOdd, outTwo, outAll, val, place⟩, hv⟩ := f
  simp only at hvo hlane
  unfold keccakInput
  simp only [rowCells_natAdd]
  cases val
  · have hs : stateOfCells (fun c ↦ rowCells ⟨odd, outOdd, outTwo, outAll, false, place⟩ L
        (inputWordK L F fill1) fill (c.castLE (by decide))) odd = L := by
      refine state_ext fun l hl ↦ ?_
      rw [hlane hl]
      cases odd <;> interval_cases l <;> simp [laneCell, laneLimb, cellExtra, laneK]
    simp [hs]
  · obtain rfl := hvo rfl
    have hs := fun {l : ℕ} (hl : l < 25) ↦ hlane hl
    simp only [↓reduceIte, slotValue, Fin.isValue]
    simp (disch := decide) [guard_bind_eq_some, rowCells_limb_two, hs, laneCell, laneLimb, cellExtra, laneK, w7, w9,
      w58, w66, w74, limb_ofLimbs, CharTwo.add_self_eq_zero]
    repeat' apply And.intro
    all_goals first
      | (refine state_ext fun l hl ↦ ?_
         interval_cases l <;> simp (disch := decide) [lane_set, hs, laneCell, laneLimb, cellExtra,
           laneK]
         all_goals
           apply eq_of_bytes
           intro k hk
           interval_cases k <;> simp (disch := decide) [byteOf_shiftLeft', byteOf_shiftRight'])
      | (apply eq_of_bytes
         intro k hk
         interval_cases k <;> simp (disch := decide) [byteOf_shiftRight'])

/-! ## The cells of an input -/

theorem K.ext_lane {a b : K} (h : a.lane = b.lane) : a = b := by
  cases a; cases b; simp_all

theorem UInt64.xor_left_comm' (a b c : UInt64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← UInt64.xor_assoc, UInt64.xor_comm a b, UInt64.xor_assoc]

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

/-- **Cells that form an input are its row's cells**: when `keccakInput` forms `input` from the
cells `cells`, each cell is `rowCells` of `input`, with the fill limb `fill` the limb holding no
lane. -/
theorem rowCells_of_keccakInput (f : KeccakFlags) (cells : Fin 17 → E) (input : KeccakState)
    (fill fill1 : K) (hfill0 : f.odd = true → (cells 0).limb 0 = fill)
    (hfill8 : f.odd = false → (cells 8).limb 1 = fill)
    (hin : keccakInput f cells = some input) (c : Fin 17) :
    cells c = rowCells f.toKeccakFlagBits input (inputWordK input (keccakFlagWord f) fill1) fill
      c := by
  have hvo := KeccakFlagBits.val_odd f.valid
  generalize keccakFlagWord f = F
  obtain ⟨⟨odd, outOdd, outTwo, outAll, val, place⟩, hv⟩ := f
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
        simp (disch := decide) [rowCells, cellLanes, rowLimb, cellExtra, laneK,
          lane_stateOfCells, laneCell, laneLimb, hfill0, hfill8, h13, h14, h15, h16, limb_zero]
  · obtain rfl := hvo rfl
    simp only [ite_true, Option.bind_eq_bind, guard_bind_eq_some, Option.pure_def,
      Option.some.injEq, e13, e14, e15, e16] at hin
    simp (disch := decide) only [lane_stateOfCells, laneCell, laneLimb] at hin
    obtain ⟨ht, hl, hg1, hinp⟩ := hin
    have lane_in := fun (l : ℕ) ↦ (congrArg (Keccak.lane · l) hinp).symm
    simp only [lane_set] at lane_in
    have l5 := lane_in 5
    have l6 := lane_in 6
    have l7 := lane_in 7
    have l8 := lane_in 8
    have l9 := lane_in 9
    simp at hl l5 l6 l7 l8 l9
    have hrest : ∀ l, l < 25 → l < 5 ∨ 9 < l →
        Keccak.lane input l = Keccak.lane (stateOfCells (fun c ↦ cells (c.castLE (by decide))) false) l :=
      fun l hl h ↦ by
        rw [lane_in l]
        simp only [show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega,
          show l ≠ 8 by omega, show l ≠ 9 by omega, ↓reduceIte]
    clear lane_in hinp
    obtain ⟨h5, h6, h7, h8, h9⟩ := hl
    have hg := And.intro h9 hg1
    simp only [UInt64.eq_iff_bytes] at hg
    fin_cases c
    all_goals
      refine E.ext_limbs ?_ ?_ (by rw [ht, rowCells_limb_two]) <;> apply K.ext_lane <;>
        simp (disch := first | decide | omega) [rowCells, slotValue, cellLanes, rowLimb, cellExtra,
          laneK, hrest, l5, l6, l7, l8, l9, lane_stateOfCells, laneCell, laneLimb, hfill8,
          limb_ofLimbs, inputWordK_table, h5, h6, h7, h8]
    all_goals guard_bytes

/-! ## The cells a row writes -/

/-- Whether a row with the flags `f` writes cell `c` from `[o_out]`: the first always, the second
under `outTwo` or `outAll`, the rest under `outAll`. -/
def KeccakFlagBits.writes (f : KeccakFlagBits) (c : Fin 13) : Bool :=
  c.val == 0 || (c.val == 1 && (f.outTwo || f.outAll)) || f.outAll

/-- A row writes its first `written` cells. -/
theorem KeccakFlagBits.writes_iff (f : KeccakFlagBits) (c : Fin 13) :
    f.writes c = true ↔ c.val < f.written := by
  obtain ⟨c, hc⟩ := c
  cases ho : f.outTwo <;> cases ha : f.outAll <;>
    simp [KeccakFlagBits.writes, KeccakFlagBits.written, ho, ha] <;> omega

/-- The four limbs a placed write at byte `2·pc` writes to `[o_out]` and `[g · o_out]`, from the
output words `O`, the input words `W` (`fill1`'s low bytes) and the fill limbs
(`keccakPlaceLimb`). -/
def placeLimbs (O W : ℕ → K) (fill0 fill1 : K) : ℕ → Vector K 4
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
the first two cells a placed write's limbs under `place`. -/
def writeCell (f : KeccakFlagBits) (O W : ℕ → K) (fill0 fill1 : K) (c : Fin 13) : E :=
  let lo := outLimb O (cellLanes f.outOdd c).1
  let hi := outLimb O (cellLanes f.outOdd c).2
  match f.place, c.val with
  | some pc, 0 => E.ofLimbs (placeLimbs O W fill0 fill1 pc)[0] (placeLimbs O W fill0 fill1 pc)[1] 0
  | some pc, 1 => E.ofLimbs (placeLimbs O W fill0 fill1 pc)[2] (placeLimbs O W fill0 fill1 pc)[3] 0
  | _, _ => E.ofLimbs lo hi 0

/-- A written cell has a zero limb `2`. -/
@[simp] theorem writeCell_limb_two (f : KeccakFlagBits) (O W : ℕ → K) (fill0 fill1 : K)
    (c : Fin 13) : (writeCell f O W fill0 fill1 c).limb 2 = 0 := by
  unfold writeCell
  split <;> rfl

/-- **The state's cells, written without a placed write**: the output's cells in the layout
`outOdd`. -/
theorem writeCell_state (f : KeccakFlagBits) (S : KeccakState) (W : ℕ → K) (fill0 fill1 : K)
    (hp : f.place = none) (c : Fin 13) :
    writeCell f (outputWordK S) W fill0 fill1 c = cellsOfState S f.outOdd c := by
  unfold writeCell
  rw [hp]
  cases f.outOdd <;> fin_cases c <;>
    simp [cellsOfState, cellLanes, outLimb, outputWordK_lane, laneK]

/-- **A placed write's cells hold the output's value at its byte**: the two cells a row writes
under `place` (`placeLimbs`), of the output's words and the fill limbs, put the output's `18`
bytes at bytes `2·pc` to `2·pc + 17` (`placedBytes`). -/
theorem placedBytes_writeCell (f : KeccakFlagBits) (S L : KeccakState) (F fill0 fill1 : K)
    {pc : Fin 8} (hp : f.place = some pc) :
    placedBytes pc (writeCell f (outputWordK S) (inputWordK L F fill1) fill0 fill1 0)
      (writeCell f (outputWordK S) (inputWordK L F fill1) fill0 fill1 1) =
      outputValue S := by
  unfold writeCell
  rw [hp]
  clear hp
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
  simp only [placedBytes, K.toBytes, wordBytes_eq_map]
  fin_cases pc <;>
    simp [placeLimbs, f0, f1, f2, o0, o1, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, laneK,
      List.range_succ, byteOf_valueWindow, outputValue_getElem?_getD, UInt8.xor_assoc,
      UInt8.xor_self, UInt8.xor_zero]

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
