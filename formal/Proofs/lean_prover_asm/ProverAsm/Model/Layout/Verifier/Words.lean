module

public import Spec.Verifier.Layout

/-!
# The `KECCAK` table's words, as the verifier's Rust computes them

`verifier::keccak` (`crates/verifier/src/keccak.rs`): the windows of the output words and of the
input words over the lanes and `q_keccak`'s slots (the statics `OUTPUT_WINDOWS` and
`INPUT_WINDOWS`, built by `const` loops), a word's value (`word_of`), a step's output and input
words (`output_words`, `input_words`); `keccak::Window` is the specification's `Window`, field
for field, and the constants and lookups the tables use
(`window_word`, `value_word`). The prover calls `output_words` and `input_words` (`tables.rs`) and
`layout::tables`, whose `KECCAK` padding row is `output_words` of the zero state permuted.

The equivalences (`Equiv.lean`) prove each the specification's: `outputWordWindows`,
`inputWordWindows`, `wordOf`, `outputWords`, `inputWords`, `windowWord`, `valueWord`.
-/

@[expose] public section

namespace ProverAsm.Model.Layout.Verifier

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `hash::STATE_LANES`. -/
def stateLanesRs : Nat := 25

/-- `layout::KECCAK_FLAGS`. -/
def keccakFlagsRs : Nat := 13

/-- `VALUE_BYTES`. -/
def valueBytesRs : Nat := 20

/-- `PIECE_LANE`, `PIECE_BITS`. -/
def pieceLaneRs : Nat := 2
def pieceBitsRs : Nat := 8 * (valueBytesRs - 16)

/-- `VALUE_AT`. -/
def valueAtRs : List Nat := [42, 42 + valueBytesRs]

/-- `byte_windows`: the `while b < to` loop writing `out[k]`, at most two windows (a third would
index past `out`, which no call reaches: `Equiv.lean` checks every call). -/
def byteWindowsRs (fromByte toByte atByte : Nat) : List (Option Window) :=
  let step := fun (acc : List (Option Window) × Nat) (_ : Nat) ↦
    let (out, b) := acc
    if b < toByte then
      let laneEnd := (b / 8 + 1) * 8
      let stop := if laneEnd < toByte then laneEnd else toByte
      (out ++ [some ⟨b / 8, 8 * (b % 8), 8 * (stop - b), 8 * (atByte + b - fromByte)⟩], stop)
    else (out, b)
  let (out, _) := (List.range 2).foldl step ([], fromByte)
  out ++ List.replicate (2 - out.length) none

/-- `value_windows` on an `isize`. -/
def valueWindowsRs (s : Int) : List (Option Window) :=
  let fromByte := if s > 0 then s else 0
  let toByte := if s + 8 < (valueBytesRs : Int) then s + 8 else valueBytesRs
  byteWindowsRs fromByte.toNat toByte.toNat (fromByte - s).toNat

/-- `WINDOW_OFFSETS`. -/
def windowOffsetsRs : List Int := [-6, -4, -2, 2, 4, 6, 10, 12, 14, 18]

/-- `OUTPUT_WORDS`. -/
def outputWordsCountRs : Nat := stateLanesRs + 1 + windowOffsetsRs.length

/-- `window_word`: the loop `while WINDOW_OFFSETS[k] != s`. -/
def windowWordRs (s : Int) : Nat :=
  if s = 0 then 0
  else if s = 8 then 1
  else if s = 16 then stateLanesRs
  else stateLanesRs + 1 + windowOffsetsRs.findIdx (· == s)

/-- `OUTPUT_WINDOWS`: word `w`'s windows, the `Some` of `push_all`'s. -/
def outputWindowsRs : List (List Window) :=
  (List.range outputWordsCountRs).map fun w ↦
    if w < stateLanesRs then [⟨w, 0, 64, 0⟩]
    else if w = stateLanesRs then [⟨pieceLaneRs, 0, pieceBitsRs, 0⟩]
    else (valueWindowsRs (windowOffsetsRs.getD (w - stateLanesRs - 1) 0)).filterMap id

/-- `output_word_windows`. -/
def outputWordWindowsRs (w : Nat) : List Window := outputWindowsRs.getD w []

/-- `word_of`. -/
def wordOfRs (windows : List Window) (slots : Nat → UInt64) : UInt64 :=
  windows.foldl (fun acc w ↦
    let bits := slots w.slot >>> w.fromBit.toUInt64
    let bits := if w.len < 64 then bits &&& (((1 : UInt64) <<< w.len.toUInt64) - 1) else bits
    acc ^^^ (bits <<< w.toBit.toUInt64)) 0

/-- `output_words`: `std::array::from_fn` over the words, lane `l` read as `output[l]`. -/
def outputWordsRs (output : Vector UInt64 25) : List UInt64 :=
  (List.range outputWordsCountRs).map fun w ↦
    wordOfRs (outputWordWindowsRs w) fun l ↦ output[l]?.getD 0

/-- `VALUE_WORDS`. -/
def valueWordsRs : List (Nat × Nat × Nat) :=
  let x0 := valueAtRs.getD 0 0
  let x1 := valueAtRs.getD 1 0
  let stop := x1 + valueBytesRs
  [(x0, x0 / 8 * 8 + 8, x0 % 8), (stop / 8 * 8, stop, 0), (x0, x0 + 8, 0), (x0 + 8, x0 + 16, 0),
    (x0 + 16, x1, 0), (x1, x1 + 8, 0), (x1 + 8, x1 + 16, 0), (x1 + 16, stop, 0)]

/-- `IW_PART_LO`, `INPUT_WORDS`. -/
def iwPartLoRs : Nat := keccakFlagsRs + valueWordsRs.length
def inputWordsCountRs : Nat := iwPartLoRs + 6

/-- `value_word`: the loop over `VALUE_WORDS` to the run. -/
def valueWordRs (fromByte toByte atByte : Nat) : Nat :=
  keccakFlagsRs + valueWordsRs.findIdx (· == (fromByte, toByte, atByte))

/-- The `KECCAK` head's columns and their indices (`col_index`), which `FLAG_SLOT`, `PART_B_SLOT`
and `PART_A_SLOT` read. -/
def keccakHeadRs : List String :=
  ["pc", "fp", "F", "part_b", "part_a", "o_m0", "o_m1", "o_m2", "o_m3", "o_tail", "o_b8", "o_cap",
    "o_out", "o_x0", "o_x1", "fill", "fill_b", "fill_a"]

/-- `col_index`: the first column named `name`. -/
def colIndex (columns : List String) (name : String) : Nat := columns.findIdx (· == name)

/-- `QKECCAK_SLOTS`: `STATE_LANES * (ROUNDS / KECCAK_DEPTH)`. -/
def qkeccakSlotsRs : Nat := stateLanesRs * (24 / 12)

/-- `FLAG_SLOT`, `PART_B_SLOT`, `PART_A_SLOT`. -/
def flagSlotRs : Nat := qkeccakSlotsRs + colIndex keccakHeadRs "F"
def partBSlotRs : Nat := qkeccakSlotsRs + colIndex keccakHeadRs "part_b"
def partASlotRs : Nat := qkeccakSlotsRs + colIndex keccakHeadRs "part_a"

/-- `INPUT_WINDOWS`: word `v`'s windows. -/
def inputWindowsRs : List (List Window) :=
  (List.range inputWordsCountRs).map fun v ↦
    if v < keccakFlagsRs then [⟨flagSlotRs, v, 1, 0⟩]
    else if v < iwPartLoRs then
      let (fromByte, toByte, atByte) := valueWordsRs.getD (v - keccakFlagsRs) (0, 0, 0)
      (byteWindowsRs fromByte toByte atByte).filterMap id
    else
      let (slot, b) :=
        if v < iwPartLoRs + 3 then (partBSlotRs, v - iwPartLoRs + 1) else (partASlotRs, v - iwPartLoRs - 2)
      [⟨slot, 0, 16 * b, 0⟩]

/-- `input_word_windows`. -/
def inputWordWindowsRs (v : Nat) : List Window := inputWindowsRs.getD v []

/-- `input_words`: slot `s` the flag word, a partial fill, or lane `s`. -/
def inputWordsRs (lanes : Vector UInt64 25) (flags partB partA : UInt64) : List UInt64 :=
  let slot := fun s : Nat ↦
    if s = flagSlotRs then flags else if s = partBSlotRs then partB
    else if s = partASlotRs then partA else lanes[s]?.getD 0
  (List.range inputWordsCountRs).map fun v ↦ wordOfRs (inputWordWindowsRs v) slot

end ProverAsm.Model.Layout.Verifier

end
