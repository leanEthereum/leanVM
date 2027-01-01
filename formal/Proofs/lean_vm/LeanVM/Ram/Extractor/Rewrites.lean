module

public import LeanVM.Ram.Lang.Encoding
import LeanVM.Facts.Layout
import LeanVM.Facts.LayoutNumbers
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

/-- The `i < n` whose flag, `2 ^ i`, is `b`. -/
def flagIndex? : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | n + 1, b => if b = 2 ^ n then some n else flagIndex? n b

theorem flagIndex?_iff : ∀ {n b i : ℕ}, flagIndex? n b = some i ↔ i < n ∧ b = 2 ^ i
  | 0, _, _ => by simp [flagIndex?]
  | n + 1, b, i => by
    rw [flagIndex?]
    split_ifs with h
    · rw [h, Option.some.injEq, Nat.pow_right_inj (by norm_num)]
      omega
    · rw [flagIndex?_iff]
      refine and_congr_left fun hb ↦ ⟨fun hi ↦ by omega, fun hi ↦ ?_⟩
      have : i ≠ n := fun e ↦ h (e ▸ hb)
      omega

/-- `keccakFlags?` written out: the word's low byte is an input layout's flag, and the rest an
output layout's. -/
def keccakFlagsC (w : K) : Option KeccakFlags :=
  match flagIndex? 8 (w.lane.toNat % 256), flagIndex? 14 (w.lane.toNat / 256) with
  | some i, some j => if h : i < 8 ∧ j < 14 then some ⟨⟨i, h.1⟩, ⟨j, h.2⟩⟩ else none
  | _, _ => none

/-- A flag word's number: its two flags. -/
theorem keccakFlagWord_lt (f : KeccakFlags) : 2 ^ f.input.val + 2 ^ (8 + f.output.val) < 2 ^ 23 := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show f.input.val ≤ 7 by omega)
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 8 + f.output.val ≤ 21 by omega)
  omega

theorem keccakFlagsC_iff {w : K} {f : KeccakFlags} :
    keccakFlagsC w = some f ↔ w.lane.toNat = 2 ^ f.input.val + 2 ^ (8 + f.output.val) := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := f
  have h : keccakFlagsC w = some ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↔
      flagIndex? 8 (w.lane.toNat % 256) = some i ∧ flagIndex? 14 (w.lane.toNat / 256) = some j := by
    unfold keccakFlagsC
    cases flagIndex? 8 (w.lane.toNat % 256) <;> cases flagIndex? 14 (w.lane.toNat / 256) <;>
      simp only [reduceCtorEq, false_and, and_false, Option.some.injEq]
    split_ifs with h
    · simp
    · simp only [false_iff]
      rintro ⟨rfl, rfl⟩
      exact h ⟨hi, hj⟩
  have h0 := Nat.two_pow_pos i
  have h8 : 2 ^ i < 2 ^ 8 := Nat.pow_lt_pow_right (by norm_num) hi
  rw [h, flagIndex?_iff, flagIndex?_iff, Nat.pow_add]
  dsimp only
  omega

theorem keccakFlagsWritten (w : K) : keccakFlags? w = keccakFlagsC w := by
  refine Option.ext fun f ↦ ?_
  rw [keccakFlags?_eq_some_iff, keccakFlagsC_iff, keccakFlagWord]
  constructor
  · rintro rfl
    exact UInt64.toNat_ofNat_of_lt' ((keccakFlagWord_lt f).trans (by norm_num))
  · intro h
    show w = K.ofLane (UInt64.ofNat _)
    rw [← h, UInt64.ofNat_toNat]

/-! ### The bytes of a `KECCAK`'s words, without the tables -/

/-- `KeccakInputLayout.range`, by arithmetic on the row `l` of the table: word `0` of row `l`,
`2 ≤ l ≤ 6`, holds `4 l - 6` bytes. -/
def rangeC (l : KeccakInputLayout) (c : ℕ) : ℕ × ℕ :=
  if 9 ≤ c then (min (24 * c - 80) 200, min (24 * c - 56) 200)
  else if l.val = 0 then (16 * c, min (16 * c + 16) 136)
  else if l.val = 1 then (16 * c - 8, 16 * c + 8)
  else if l.val = 7 then
    if c = 0 then (0, 16) else if c = 1 then (16, 34) else if c = 2 then (34, 42)
    else (min (20 * c - 18) 136, min (20 * c + 2) 136)
  else if c = 0 then (0, 4 * l.val - 6)
  else (min (4 * l.val + 20 * c - 26) 136, min (4 * l.val + 20 * c - 6) 136)

theorem range_eq_rangeC (l : KeccakInputLayout) (c : ℕ) : l.range c = rangeC l c := by
  by_cases hc : c < 12
  · have key : ∀ l : KeccakInputLayout, ∀ c < 12, l.range c = rangeC l c := by decide
    exact key l c hc
  · have hl : l.sizes.length = 12 ∧ l.sizes.sum = 200 := by revert l; decide
    rw [KeccakInputLayout.range, wordRun, List.take_of_length_le (by omega), List.take_of_length_le (by omega), hl.2,
      rangeC, ite_eq_left (by omega), min_eq_right (by omega), min_eq_right (by omega)]

/-- `KeccakOutputLayout.ranges`, by arithmetic on the row `w` of the table: the state in input
layout `w < 7`, and from `w = 9` on twenty bytes cut at byte `4 w - 34`. -/
def rangesC (w : KeccakOutputLayout) : List (ℕ × ℕ) :=
  if h : w.val < 7 then (List.range 12).map (rangeC ⟨w.val, by omega⟩)
  else if w.val = 7 then [(0, 16), (16, 32)]
  else if w.val = 8 then [(0, 20)]
  else [(0, 4 * w.val - 34), (4 * w.val - 34, 20)]

theorem ranges_eq_rangesC (w : KeccakOutputLayout) : w.ranges = rangesC w := by revert w; decide

/-- `kToNat`: the word's number. -/
theorem kToNatLane (a : K) : LeanVM.Protocol.Verifier.kToNat a = (K.lane a).toNat := rfl

/-- The number of tables (their descriptors hold functions: not data). -/
theorem tablesLength : LeanVM.Protocol.Verifier.tables.length = 6 := by decide +kernel

/-! The constants the layout derives from the tables' descriptors (which hold functions), as
literals. -/

open LeanVM.Protocol.Verifier in
theorem tableWidthsLit : tableWidths = [15, 15, 8, 13, 14, lit% nKeccakCols] := by decide +kernel

open LeanVM.Protocol.Verifier in
theorem globalColumnBasesLit : globalColumnBases = [6, 21, 36, 44, 57, 71] := by
  decide +kernel

open LeanVM.Protocol.Verifier in
theorem columnKappasLit (logMemory logBytecode : ℕ) (tableLogHeights : List ℕ) :
    columnKappas logMemory logBytecode tableLogHeights =
      [logMemory, logMemory, logMemory, logMemory, logBytecode,
          tableLogHeights.getD opKeccak 0 + qkeccakSlotBits] ++
        [(15, 0), (15, 1), (8, 2), (13, 3), (14, 4), (lit% nKeccakCols, 5)].flatMap fun p ↦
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
