module

public import LeanVM.Ram.Lang.Encoding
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

/-- Membership in `K`: the upper limb zero. -/
theorem decideIsInK (x : E) {inst : Decidable (IsInK x)} :
    @decide (IsInK x) inst = decide (x.limb 1 = 0) :=
  decide_eq_decide.2 Iff.rfl

open LeanVM.Semantics in
/-- The Keccak relation: each cell past those written, or the written cells'. -/
theorem decideKeccakCells (input output : Fin 13 → E) (mode : KeccakMode)
    {inst : Decidable (KeccakCellsRelation input output mode)} :
    @decide (KeccakCellsRelation input output mode) inst =
      decide (∀ c : Fin 13, mode.cellCount ≤ c.val ∨ output c = keccakWrittenCells mode input c) :=
  decide_eq_decide.2 (forall_congr' fun _ ↦ by rw [imp_iff_not_or, Nat.not_lt])

open LeanVM.Semantics LeanVM.Arithmetization in
/-- `KECCAK`'s flag word by cases on the mode, its bits' sum (the derived equality of
`KeccakOutputCells` has no machine encoding). -/
theorem keccakFlagWordCases (mode : KeccakMode) :
    keccakFlagWord mode = K.ofBits (match mode with
      | .cells i o n => (if i then 1 else 0) + (if o then 2 else 0) +
          (match n with | .one => 0 | .two => 4 | .all => 12)
      | .window i wd w => (if i then 1 else 0) + 4 + (if wd then 8 else 0) + 2 ^ (5 + w.k.val) +
          (if w.pad then 8192 else 0)
      | .place wd w => 20 + (if wd then 8 else 0) + 2 ^ (5 + w.k.val) +
          (if w.pad then 8192 else 0)) := by
  cases mode with
  | cells i o n => cases i <;> cases o <;> cases n <;> rfl
  | window i wd w => rcases w with k | k <;> cases i <;> cases wd <;> fin_cases k <;> rfl
  | place wd w => rcases w with k | k <;> cases wd <;> fin_cases k <;> rfl

/-- `kToNat`: the word's number. -/
theorem kToNatLane (a : K) : LeanVM.Protocol.Verifier.kToNat a = (K.lane a).toNat := rfl

/-- The number of tables (their descriptors hold functions: not data). -/
theorem tablesLength : LeanVM.Protocol.Verifier.tables.length = 6 := rfl

/-! The constants the layout derives from the tables' descriptors (which hold functions), as
literals. -/

open LeanVM.Protocol.Verifier in
theorem tableWidthsLit : tableWidths = [13, 13, 7, 14, 14, 156] := by decide +kernel

open LeanVM.Protocol.Verifier in
theorem globalColumnBasesLit : globalColumnBases = [5, 18, 31, 38, 52, 66] := by decide +kernel

open LeanVM.Protocol.Verifier in
theorem keccakOutputColumnsLit : keccakOutputColumns = (List.range 79).map (116 + ·) := by
  decide +kernel

open LeanVM.Protocol.Verifier in
theorem columnKappasLit (logMemory logBytecode : ℕ) (tableLogHeights : List ℕ) :
    columnKappas logMemory logBytecode tableLogHeights =
      [logMemory, logMemory, logMemory, logBytecode,
          tableLogHeights.getD opKeccak 0 + 5] ++
        [(13, 0), (13, 1), (7, 2), (14, 3), (14, 4), (156, 5)].flatMap fun p ↦
          List.replicate p.1 (tableLogHeights.getD p.2 0) := by
  have e : tables.flatMap (fun t ↦ List.replicate t.width (tableLogHeights.getD t.opcode 0)) =
      (tables.map fun t ↦ (t.width, t.opcode)).flatMap
        fun p ↦ List.replicate p.1 (tableLogHeights.getD p.2 0) := by
    rw [List.flatMap_map]
  unfold columnKappas
  rw [e, show tables.map (fun t ↦ (t.width, t.opcode)) =
      [(13, 0), (13, 1), (7, 2), (14, 3), (14, 4), (156, 5)] by decide +kernel]
  rfl

open LeanVM.Protocol.Verifier in
theorem keccakSlotOfLit (l : ℕ) : keccakSlotOf l =
    if 25 ≤ l ∧ l < 25 + 25 then some (l - 25)
    else ([0, 1, 2, 3, 4, 5, 6].idxOf? l).map (25 + ·) := by
  unfold keccakSlotOf
  rw [show keccakIn = 25 by decide +kernel,
    show keccakCommitted.take qkeccakSpare = [0, 1, 2, 3, 4, 5, 6] by decide +kernel]
  rfl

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
