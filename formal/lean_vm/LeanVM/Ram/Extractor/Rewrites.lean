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

/-- Membership in `K`: the upper limb zero. -/
theorem decideIsInK (x : E) {inst : Decidable (IsInK x)} :
    @decide (IsInK x) inst = decide (x.limb 1 = 0) :=
  decide_eq_decide.2 Iff.rfl

/-- The number of a `KECCAK` flag word (`keccakFlagWord`), one term per flag. -/
def flagBitsNat (f : LeanVM.Semantics.KeccakFlagBits) : ℕ :=
  (if f.odd then 1 else 0) + (if f.w0 then 2 else 0) + (if f.w1 then 4 else 0) +
    (if f.trunc then 8 else 0) + (if f.st then 16 else 0) + (if f.outOdd then 32 else 0) +
    (if f.kp then 64 else 0) + (if f.start then 128 else 0) + (if f.chain then 256 else 0) +
    (if f.nodeL then 512 else 0) + (if f.nodeR then 1024 else 0) +
    (match f.shift with | some s => 2048 <<< s.val | none => 0) + (if f.dig then 524288 else 0) +
    (match f.sw with | some s => 1048576 <<< s.val | none => 0) + (if f.enc then 268435456 else 0)

open LeanVM.Semantics in
/-- `KECCAK`'s flag word, its terms as literals. -/
theorem keccakFlagWordBits (flags : KeccakFlags) :
    LeanVM.Arithmetization.keccakFlagWord flags = K.ofBits (flagBitsNat flags.toKeccakFlagBits) := by
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    -⟩ := flags
  simp only [LeanVM.Arithmetization.keccakFlagWord, flagBitsNat]
  congr 1
  rcases shift with _ | s <;> rcases sw with _ | s' <;> simp [Nat.shiftLeft_eq, pow_add]

/-- Bit `k` of a number. -/
theorem wordBitShift (n k : ℕ) :
    LeanVM.Arithmetization.wordBit n k = decide ((n >>> k) % 2 = 1) := by
  simp only [LeanVM.Arithmetization.wordBit, Nat.shiftRight_eq_div_pow]

/-- The one of eight bits from bit `k` of `n` set alone, written out. -/
def oneOfC (n k : ℕ) : Option (Option (Fin 8)) :=
  let b := (n >>> k) % 256
  if b = 0 then some none else if b = 1 then some (some 0) else if b = 2 then some (some 1)
  else if b = 4 then some (some 2) else if b = 8 then some (some 3)
  else if b = 16 then some (some 4) else if b = 32 then some (some 5)
  else if b = 64 then some (some 6) else if b = 128 then some (some 7) else none

theorem findPow2 (b : ℕ) : ((List.finRange 8).find? fun s : Fin 8 ↦ decide (b = 2 ^ s.val)) =
    if b = 1 then some 0 else if b = 2 then some 1 else if b = 4 then some 2 else if b = 8 then some 3
    else if b = 16 then some 4 else if b = 32 then some 5 else if b = 64 then some 6
    else if b = 128 then some 7 else none := by
  rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.find?_cons, List.find?_nil, Fin.val_zero, Fin.isValue]
  norm_num
  split_ifs <;> simp_all

theorem oneOfWritten (n k : ℕ) : LeanVM.Arithmetization.oneOf? n k = oneOfC n k := by
  simp only [LeanVM.Arithmetization.oneOf?, oneOfC, ← Nat.shiftRight_eq_div_pow, findPow2]
  split_ifs <;> rfl

open LeanVM.Semantics in
/-- A combination's validity (`KeccakFlagBits.valid`), its source count a sum. -/
def validC (f : KeccakFlagBits) : Bool :=
  let source := (if f.start then 1 else 0) + (if f.chain then 1 else 0) +
    (if f.nodeL then 1 else 0) + (if f.nodeR then 1 else 0) + (if f.enc then 1 else 0)
  (!f.trunc || f.w1) && (!f.st || !(f.w0 || f.w1)) && (!f.outOdd || f.st) &&
    decide (source ≤ 1) && (source == 0 || f.odd) &&
    (f.shift.isNone || (f.nodeL || f.nodeR) || f.start) &&
    (f.sw.isNone || (f.w0 && f.w1 && !f.trunc && f.odd)) && (!f.kp || f.odd) &&
    (!f.dig || (!f.odd && source == 0))

open LeanVM.Semantics in
theorem keccakFlagsValidSum (f : KeccakFlagBits) : f.valid = validC f := by
  have h : [f.start, f.chain, f.nodeL, f.nodeR, f.enc].count true = (if f.start then 1 else 0) +
      (if f.chain then 1 else 0) + (if f.nodeL then 1 else 0) + (if f.nodeR then 1 else 0) +
      (if f.enc then 1 else 0) := by
    cases f.start <;> cases f.chain <;> cases f.nodeL <;> cases f.nodeR <;> cases f.enc <;> rfl
  simp only [KeccakFlagBits.valid, validC, h]

/-- Bit `k` of `n`. -/
def natBitC (n k : ℕ) : Bool := decide ((n >>> k) % 2 = 1)

open LeanVM.Semantics in
/-- `flagBitsOf?` written out: the bits of the number `n`, both one-of-eight fields. -/
def flagBitsOfC (n : ℕ) : Option KeccakFlagBits :=
  let bit (k : ℕ) : Bool := natBitC n k
  match oneOfC n 11, oneOfC n 20 with
  | some shift, some sw =>
    some ⟨bit 0, bit 1, bit 2, bit 3, bit 4, bit 5, bit 6, bit 7, bit 8, bit 9, bit 10, shift,
      bit 19, sw, bit 28⟩
  | _, _ => none

open LeanVM.Semantics in
/-- `keccakFlags?` written out: the bits, the validity, the word. -/
def keccakFlagsC (w : K) : Option KeccakFlags :=
  match flagBitsOfC w.lane.toNat with
  | some bits =>
    if h : bits.valid = true then
      if flagBitsNat bits = w.lane.toNat then some ⟨bits, h⟩ else none
    else none
  | none => none

theorem flagBitsNat_lt (f : LeanVM.Semantics.KeccakFlagBits) : flagBitsNat f < 2 ^ 64 := by
  have hs : ∀ (o : Option (Fin 8)) (c : ℕ), c ≤ 2 ^ 21 →
      (match o with | some s => c <<< s.val | none => 0) ≤ 2 ^ 28 := by
    intro o c hc
    rcases o with _ | s
    · exact Nat.zero_le _
    · show c <<< s.val ≤ _
      rw [Nat.shiftLeft_eq]
      calc c * 2 ^ s.val ≤ 2 ^ 21 * 2 ^ 7 :=
            Nat.mul_le_mul hc (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 2 ^ 28 := by norm_num
  have hb : ∀ (b : Bool) (c : ℕ), (if b then c else 0) ≤ c := fun b c ↦ by cases b <;> simp
  have := hs f.shift 2048 (by norm_num); have := hs f.sw 1048576 (by norm_num)
  have := hb f.odd 1; have := hb f.w0 2; have := hb f.w1 4; have := hb f.trunc 8
  have := hb f.st 16; have := hb f.outOdd 32; have := hb f.kp 64; have := hb f.start 128
  have := hb f.chain 256; have := hb f.nodeL 512; have := hb f.nodeR 1024
  have := hb f.dig 524288; have := hb f.enc 268435456
  unfold flagBitsNat
  omega

open LeanVM.Semantics in
theorem keccakFlagsWritten (w : K) : LeanVM.Arithmetization.keccakFlags? w = keccakFlagsC w := by
  have hw : ∀ bits h, (LeanVM.Arithmetization.keccakFlagWord ⟨bits, h⟩ = w) =
      (flagBitsNat bits = w.lane.toNat) := fun bits h ↦ by
    rw [keccakFlagWordBits]
    refine propext ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · rw [← e]
      exact (UInt64.toNat_ofNat_of_lt' (flagBitsNat_lt bits)).symm
    · show K.ofLane (UInt64.ofNat _) = w
      rw [e, UInt64.ofNat_toNat]
  simp only [LeanVM.Arithmetization.keccakFlags?, LeanVM.Arithmetization.flagBitsOf?, keccakFlagsC,
    flagBitsOfC, natBitC, oneOfWritten, wordBitShift, hw]
  cases oneOfC w.lane.toNat 11 <;> cases oneOfC w.lane.toNat 20 <;> rfl

/-- `kToNat`: the word's number. -/
theorem kToNatLane (a : K) : LeanVM.Protocol.Verifier.kToNat a = (K.lane a).toNat := rfl

/-- The number of tables (their descriptors hold functions: not data). -/
theorem tablesLength : LeanVM.Protocol.Verifier.tables.length = 6 := by decide +kernel

/-! The constants the layout derives from the tables' descriptors (which hold functions), as
literals. -/

open LeanVM.Protocol.Verifier in
theorem tableWidthsLit : tableWidths = [13, 13, 7, 14, 14, 144] := by decide +kernel

open LeanVM.Protocol.Verifier in
theorem globalColumnBasesLit : globalColumnBases = [5, 18, 31, 38, 52, 66] := by
  decide +kernel

open LeanVM.Protocol.Verifier in
theorem keccakVirtualColumnsLit : keccakVirtualColumns = (List.range 76).map (107 + ·) := by
  decide +kernel

open LeanVM.Protocol.Verifier in
theorem columnKappasLit (logMemory logBytecode : ℕ) (tableLogHeights : List ℕ) :
    columnKappas logMemory logBytecode tableLogHeights =
      [logMemory, logMemory, logMemory, logBytecode,
          tableLogHeights.getD opKeccak 0 + qkeccakSlotBits] ++
        [(13, 0), (13, 1), (7, 2), (14, 3), (14, 4), (144, 5)].flatMap fun p ↦
          List.replicate p.1 (tableLogHeights.getD p.2 0) := by
  have e : tables.flatMap (fun t ↦ List.replicate t.width (tableLogHeights.getD t.opcode 0)) =
      (tables.map fun t ↦ (t.width, t.opcode)).flatMap
        fun p ↦ List.replicate p.1 (tableLogHeights.getD p.2 0) := by
    rw [List.flatMap_map]
  unfold columnKappas
  rw [e, tables_shape]

open LeanVM.Protocol.Verifier in
theorem keccakInLit : keccakIn = 16 := by decide +kernel

open LeanVM.Protocol.Verifier in
theorem keccakFlagColumnLit : keccakFlagColumn = 2 := by decide +kernel

open LeanVM.Protocol.Verifier in
theorem keccakSlotOfLit (l : ℕ) : keccakSlotOf l =
    if 16 ≤ l ∧ l < 16 + 25 then some (l - 16)
    else ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].idxOf? l).map (50 + ·) := by
  unfold keccakSlotOf
  rw [show keccakIn = 16 by decide +kernel, show qkeccakSlots = 50 by decide +kernel,
    show keccakCommitted.take qkeccakSpare = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] by
      decide +kernel]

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
