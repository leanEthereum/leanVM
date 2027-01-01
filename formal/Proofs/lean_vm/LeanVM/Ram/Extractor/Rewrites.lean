module

public import LeanVM.Ram.Lang.Encoding
import LeanVM.Facts.Layout
public import LeanVM.Arithmetization.Bytecode
import all LeanVM.Protocol.Extraction.Fast.SortedMap
import all LeanVM.Protocol.Extraction.Fast.Lookup
import all LeanVM.Protocol.Extraction.Fast.Replay
public import LeanVM.Protocol.Extraction.Fast.Replay
public import LeanVM.Protocol.Extraction.Fast.Lookup

/-!
# The fast extractor's data and rewrites

The encodings of the fast extractor's types, and the equal forms the compiler compiles some of its
library's functions through (decisions of equalities, constants the layout derives from the tables'
descriptors as literals, the proof's bytes taken in one walk of what is taken, not of the whole
proof for its length), registered in `Ram/Extractor/Lib.lean`.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Ram.Lang LeanVM.Extraction.Fast LeanVM.Parameters

@[expose] public section

instance : MachineEncoding Hits where
  encodeValue | .none => .constructor 0 [] | .one x => .constructor 1 [encodeValue x] | .many => .constructor 2 []

instance {α β : Type} [Ord α] [MachineEncoding α] [MachineEncoding β] : MachineEncoding (Level α β) :=
  ⟨fun l ↦ .constructor 0 [encodeValue l.weight, encodeValue l.entries]⟩

instance {α β : Type} [Ord α] [MachineEncoding α] [MachineEncoding β] : MachineEncoding (SortedMap α β) :=
  ⟨fun m ↦ .constructor 0 [encodeValue m.levels]⟩

instance : MachineEncoding ReplayFast := ⟨fun τ ↦ .constructor 0 [encodeValue τ.fwd, encodeValue τ.inv, encodeValue τ.caps, encodeValue τ.paths]⟩

/-- Equality of registers: of both fields. -/
theorem decideEqRegisters {F : Type} [DecidableEq F] (x y : LeanVM.Semantics.Registers F)
    {inst : Decidable (x = y)} : @decide (x = y) inst = (decide (x.pc = y.pc) && decide (x.fp = y.fp)) := by
  obtain ⟨_, _⟩ := x; obtain ⟨_, _⟩ := y; simp

/-- Whether `o` is `some x`. -/
def eqSomeB {α : Type} [DecidableEq α] (o : Option α) (x : α) : Bool :=
  match o with
  | some v => decide (v = x)
  | none => false

/-- Equality with `some x`: a match, then equality of the values. -/
theorem decideEqSome {α : Type} [DecidableEq α] (o : Option α) (x : α)
    {inst : Decidable (o = some x)} : @decide (o = some x) inst = eqSomeB o x := by
  cases o <;> simp [eqSomeB]

/-- Membership in `K`: the upper limbs zero. -/
theorem decideIsInK (x : E) {inst : Decidable (IsInK x)} :
    @decide (IsInK x) inst = decide (x.limb 1 = 0 ∧ x.limb 2 = 0) :=
  decide_eq_decide.2 Iff.rfl

/-! ### A `KECCAK`'s flag word -/

open LeanVM.Semantics LeanVM.Arithmetization

/-- An input layout's flag, as a number. -/
def inputFlagNat (l : KeccakInputLayout) : ℕ := 1 <<< l.val

/-- An output layout's flag, as a number. -/
def outputFlagNat (m : KeccakOutputLayout) : ℕ := 256 <<< m.val

/-- The number of a `KECCAK` flag word (`keccakFlagWord`). -/
def flagsNat (f : KeccakFlags) : ℕ := inputFlagNat f.input + outputFlagNat f.output

theorem inputFlagNat_lt (l : KeccakInputLayout) : inputFlagNat l < 2 ^ 8 := by revert l; decide

theorem outputFlagNat_lt (m : KeccakOutputLayout) : outputFlagNat m < 2 ^ 23 := by revert m; decide

theorem flagsNat_lt (f : KeccakFlags) : flagsNat f < 2 ^ 24 := by
  have := inputFlagNat_lt f.input
  have := outputFlagNat_lt f.output
  unfold flagsNat
  omega

/-- `KECCAK`'s flag word, its flags as literals. -/
theorem keccakFlagWord_eq_flagsNat (f : KeccakFlags) :
    keccakFlagWord f = K.ofBits (flagsNat f) := by
  rw [keccakFlagWord, flagsNat, inputFlagNat, outputFlagNat, Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.pow_add]

/-- The input layout of the flag `b`. -/
def inputOfFlagC (b : ℕ) : Option KeccakInputLayout :=
  if b = 1 then some 0 else if b = 2 then some 1 else if b = 4 then some 2
  else if b = 8 then some 3 else if b = 16 then some 4 else if b = 32 then some 5
  else if b = 64 then some 6 else if b = 128 then some 7 else none

/-- The output layout of the flag `256 · b`, `b < 256`: one of the input layouts. -/
def stateOfFlagC (b : ℕ) : Option KeccakOutputLayout :=
  if b = 1 then some 0 else if b = 2 then some 1 else if b = 4 then some 2
  else if b = 8 then some 3 else if b = 16 then some 4 else if b = 32 then some 5
  else if b = 64 then some 6 else if b = 128 then some 7 else none

/-- The output layout of the flag `256 · b`, `256 ≤ b`. -/
def valueOfFlagC (b : ℕ) : Option KeccakOutputLayout :=
  if b = 256 then some 8 else if b = 512 then some 9 else if b = 1024 then some 10
  else if b = 2048 then some 11 else if b = 4096 then some 12 else if b = 8192 then some 13
  else if b = 16384 then some 14 else none

/-- The output layout of the flag `256 · b`. -/
def outputOfFlagC (b : ℕ) : Option KeccakOutputLayout := if b < 256 then stateOfFlagC b else valueOfFlagC b

theorem inputOfFlagC_iff {b : ℕ} {l : KeccakInputLayout} :
    inputOfFlagC b = some l ↔ b = inputFlagNat l := by
  constructor
  · intro h
    unfold inputOfFlagC at h
    split_ifs at h <;> cases h <;> assumption
  · rintro rfl
    revert l; decide

theorem outputOfFlagC_iff {b : ℕ} {m : KeccakOutputLayout} :
    outputOfFlagC b = some m ↔ 256 * b = outputFlagNat m := by
  constructor
  · intro h
    unfold outputOfFlagC at h
    split at h
    · unfold stateOfFlagC at h
      split_ifs at h <;> cases h <;> subst b <;> rfl
    · unfold valueOfFlagC at h
      split_ifs at h <;> cases h <;> subst b <;> rfl
  · intro h
    have key : ∀ m, outputOfFlagC (outputFlagNat m / 256) = some m := by decide
    rw [← key m, ← h, Nat.mul_div_cancel_left _ (by norm_num)]

/-- `keccakFlags?` written out: the word's low byte is an input layout's flag, and the rest a write
mode's. -/
def keccakFlagsC (w : K) : Option KeccakFlags :=
  match inputOfFlagC (w.lane.toNat % 256), outputOfFlagC (w.lane.toNat / 256) with
  | some input, some output => some ⟨input, output⟩
  | _, _ => none

theorem keccakFlagsC_iff {w : K} {f : KeccakFlags} :
    keccakFlagsC w = some f ↔ w.lane.toNat = flagsNat f := by
  obtain ⟨input, output⟩ := f
  have h8 := inputFlagNat_lt input
  have hw : 256 ∣ outputFlagNat output := by
    rw [outputFlagNat, Nat.shiftLeft_eq]
    exact Nat.dvd_mul_right ..
  have h : keccakFlagsC w = some ⟨input, output⟩ ↔
      inputOfFlagC (w.lane.toNat % 256) = some input ∧
        outputOfFlagC (w.lane.toNat / 256) = some output := by
    unfold keccakFlagsC
    cases inputOfFlagC (w.lane.toNat % 256) <;> cases outputOfFlagC (w.lane.toNat / 256) <;> simp
  rw [h, inputOfFlagC_iff, outputOfFlagC_iff]
  change _ ↔ _ = inputFlagNat input + outputFlagNat output
  omega

theorem keccakFlagsWritten (w : K) : keccakFlags? w = keccakFlagsC w := by
  refine Option.ext fun f ↦ ?_
  rw [keccakFlags?_eq_some_iff, keccakFlagsC_iff, keccakFlagWord_eq_flagsNat]
  constructor
  · rintro rfl
    exact UInt64.toNat_ofNat_of_lt' ((flagsNat_lt f).trans (by norm_num))
  · intro h
    show w = K.ofLane (UInt64.ofNat _)
    rw [← h, UInt64.ofNat_toNat]

/-! ### The bytes of a `KECCAK`'s words, without the tables -/

/-- `KeccakInputLayout.range`, by arithmetic on the row `l` of the table: from `l = 3` on, word `0` holds `4 l - 10`
bytes. -/
def rangeC (l : KeccakInputLayout) (c : ℕ) : ℕ × ℕ :=
  if 9 ≤ c then (min (16 * c - 8) 200, min (16 * c + 8) 200)
  else if l.val = 0 then (16 * c, min (16 * c + 16) 136)
  else if l.val = 1 then (16 * c - 8, 16 * c + 8)
  else if l.val = 2 then
    if c = 0 then (0, 16) else if c = 1 then (16, 34) else if c = 2 then (34, 42)
    else (min (20 * c - 18) 136, min (20 * c + 2) 136)
  else if c = 0 then (0, 4 * l.val - 10)
  else (min (4 * l.val + 20 * c - 30) 136, min (4 * l.val + 20 * c - 10) 136)

theorem range_eq_rangeC (l : KeccakInputLayout) (c : ℕ) : l.range c = rangeC l c := by
  by_cases hc : c < 13
  · have key : ∀ l : KeccakInputLayout, ∀ c < 13, l.range c = rangeC l c := by decide
    exact key l c hc
  · have hl : l.sizes.length = 13 ∧ l.sizes.sum = 200 := by revert l; decide
    rw [KeccakInputLayout.range, wordRun, List.take_of_length_le (by omega), List.take_of_length_le (by omega), hl.2,
      rangeC, ite_eq_left (by omega), min_eq_right (by omega), min_eq_right (by omega)]

/-- `KeccakOutputLayout.ranges`, by arithmetic on the row `w` of the table: the state in input layout `w < 8`, and from
`w = 10` on twenty bytes cut at byte `4 w - 38`. -/
def rangesC (w : KeccakOutputLayout) : List (ℕ × ℕ) :=
  if h : w.val < 8 then (List.range 13).map (rangeC ⟨w.val, h⟩)
  else if w.val = 8 then [(0, 16), (16, 32)]
  else if w.val = 9 then [(0, 20)]
  else [(0, 4 * w.val - 38), (4 * w.val - 38, 20)]

theorem ranges_eq_rangesC (w : KeccakOutputLayout) : w.ranges = rangesC w := by revert w; decide

/-- `kToNat`: the word's number. -/
theorem kToNatLane (a : K) : LeanVM.Protocol.Verifier.kToNat a = (K.lane a).toNat := rfl

/-- The number of tables (their descriptors hold functions: not data). -/
theorem tablesLength : LeanVM.Protocol.Verifier.tables.length = 6 := by decide +kernel

/-! The constants the layout derives from the tables' descriptors (which hold functions), as
literals. -/

open LeanVM.Protocol.Verifier in
theorem tableWidthsLit : tableWidths = [15, 15, 8, 13, 14, 191] := by decide +kernel

open LeanVM.Protocol.Verifier in
theorem globalColumnBasesLit : globalColumnBases = [6, 21, 36, 44, 57, 71] := by
  decide +kernel

open LeanVM.Protocol.Verifier in
theorem columnKappasLit (logMemory logBytecode : ℕ) (tableLogHeights : List ℕ) :
    columnKappas logMemory logBytecode tableLogHeights =
      [logMemory, logMemory, logMemory, logMemory, logBytecode,
          tableLogHeights.getD opKeccak 0 + qkeccakSlotBits] ++
        [(15, 0), (15, 1), (8, 2), (13, 3), (14, 4), (191, 5)].flatMap fun p ↦
          List.replicate p.1 (tableLogHeights.getD p.2 0) := by
  have e : tables.flatMap (fun t ↦ List.replicate t.width (tableLogHeights.getD t.opcode 0)) =
      (tables.map fun t ↦ (t.width, t.opcode)).flatMap
        fun p ↦ List.replicate p.1 (tableLogHeights.getD p.2 0) := by
    rw [List.flatMap_map]
  unfold columnKappas
  rw [e, tables_shape]

open LeanVM.Semantics in
/-- The opcodes' bus codes `g^0, …, g^5` as words. -/
theorem opcodeCodeLit (o : Opcode) : Opcode.busCode o = K.ofLane (match o with
    | .xor => 1 | .mulNative => 2 | .setConstant => 4 | .deref => 8 | .jump => 16
    | .keccak => 32) := by
  cases o <;> decide +kernel

/-! ## The proof's bytes -/

open LeanVM.Protocol.Compile

/-- The first `n` bytes and the rest, in one walk of `n` bytes. -/
def takeBytesWalk : ℕ → Bytes → Option (Bytes × Bytes)
  | 0, bytes => some ([], bytes)
  | _ + 1, [] => none
  | n + 1, b :: bytes =>
    match takeBytesWalk n bytes with
    | some r => some (b :: r.1, r.2)
    | none => none

theorem takeBytes_eq_walk : ∀ (n : ℕ) (bytes : Bytes), takeBytes n bytes = takeBytesWalk n bytes
  | 0, bytes => by simp [takeBytes, takeBytesWalk]
  | n + 1, [] => by simp [takeBytes, takeBytesWalk]
  | n + 1, b :: bytes => by
    rw [takeBytesWalk, ← takeBytes_eq_walk n bytes]
    unfold takeBytes
    by_cases h : n ≤ bytes.length <;> simp [h]

end

end LeanVM.Ram.Extractor
