module

public import LeanVM.Ram.Lang.Encoding
public import LeanVM.Protocol.Extraction.Fast.Transcript
public import LeanVM.Protocol.Extraction.Fast.Address
import all LeanVM.Protocol.Extraction.Fast.SortedMap
import all LeanVM.Protocol.Extraction.Fast.Lookup
import all LeanVM.Protocol.Extraction.Fast.Replay

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-!
# The fast extractor's data and rewrites

The encodings of the fast extractor's types, and the equal forms the compiler compiles some of its
library's functions through (decisions of equalities, constants the layout derives from the tables'
descriptors as literals), registered in `Ram/Extractor/Lib.lean`.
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
/-- The Keccak relation: each cell past those written, or the permuted state's. -/
theorem decideKeccakCells (input : Fin 13 → E) (inOdd : Bool) (output : Fin 13 → E) (outOdd : Bool)
    (outCells : KeccakOutputCells)
    {inst : Decidable (KeccakCellsRelation input inOdd output outOdd outCells)} :
    @decide (KeccakCellsRelation input inOdd output outOdd outCells) inst =
      decide (∀ c : Fin 13, outCells.cellCount ≤ c.val ∨
          output c = cellsOfState (keccakF (stateOfCells input inOdd)) outOdd c) :=
  decide_eq_decide.2 (forall_congr' fun _ ↦ by rw [imp_iff_not_or, Nat.not_lt])

open LeanVM.Semantics LeanVM.Arithmetization in
/-- `KECCAK`'s output flags by cases on the cells written (the derived equality of
`KeccakOutputCells` has no machine encoding). -/
theorem keccakOutputFlagsCases (outCells : KeccakOutputCells) :
    keccakOutputFlags outCells = match outCells with
      | .one => (layoutFlagWord false, layoutFlagWord false)
      | .two => (layoutFlagWord true, layoutFlagWord false)
      | .all => (layoutFlagWord true, layoutFlagWord true) := by
  cases outCells <;> rfl

/-- `kToNat`: the word's number. -/
theorem kToNatLane (a : K) : LeanVM.Protocol.Verifier.kToNat a = (K.lane a).toNat := rfl

/-- The number of tables (their descriptors hold functions: not data). -/
theorem tablesLength : LeanVM.Protocol.Verifier.tables.length = 6 := rfl

/-! The constants the layout derives from the tables' descriptors (which hold functions), as
literals. -/

open LeanVM.Protocol.Verifier in
theorem tableWidthsLit : tableWidths = [13, 13, 7, 14, 14, 92] := rfl

open LeanVM.Protocol.Verifier in
theorem globalColumnBasesLit : globalColumnBases = [5, 18, 31, 38, 52, 66] := rfl

open LeanVM.Protocol.Verifier in
theorem keccakOutputColumnsLit : keccakOutputColumns = (List.range 25).map (106 + ·) := rfl

open LeanVM.Protocol.Verifier in
theorem columnKappasLit (logMemory logBytecode : ℕ) (tableLogHeights : List ℕ) :
    columnKappas logMemory logBytecode tableLogHeights =
      [logMemory, logMemory, logMemory, logBytecode,
          tableLogHeights.getD opKeccak 0 + qkeccakSlotBits] ++
        [(13, 0), (13, 1), (7, 2), (14, 3), (14, 4), (92, 5)].flatMap fun p ↦
          List.replicate p.1 (tableLogHeights.getD p.2 0) := rfl

open LeanVM.Protocol.Verifier in
theorem keccakSlotOfLit (l : ℕ) : keccakSlotOf l =
    if 15 ≤ l ∧ l < 15 + 25 then some (l - 15)
    else ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].idxOf? l).map (50 + ·) := rfl

open LeanVM.Semantics in
/-- The opcodes' bus codes `g^0, …, g^5` as words. -/
theorem opcodeCodeLit (o : Opcode) : Opcode.busCode o = K.ofLane (match o with
    | .xor => 1 | .mulNative => 2 | .setConstant => 4 | .deref => 8 | .jump => 16
    | .keccak => 32) := by
  cases o <;> decide +kernel

end

end LeanVM.Ram.Extractor
