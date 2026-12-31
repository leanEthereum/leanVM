/-
  LeanVM.Arithmetization.Bytecode

  The sixteen-slot bytecode encoding of an instruction, its thirteen-coordinate bus entry, and the
  decoder for canonical thirteen-coordinate entries.
-/

module

public import Spec.LeanIsa
public import Spec.Verifier.Layout
import LeanVM.Parameters.Isa
import LeanVM.Parameters.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The bytecode encoding

Transcribed from:

* specification §8.1 (`doc/leanvm/body/08-end-to-end-protocol.tex`): instruction `z` is sixteen
  `K` slots, the opcode in slot 3, the operands, immediate lanes and flags after it, zero
  elsewhere;
* `crates/isa/src/program.rs` (`encode`): the thirteen public program columns, the opcode then
  twelve operand slots (`BYTECODE_OPERANDS = 12`), offsets as g-powers, a `SET` immediate as its
  three limbs, `KECCAK`'s eleven offsets and flag word, unused slots zero; `Program::from` stacks
  them at slots `3..16` (`OPCODE_SLOT = 3`);
* `crates/verifier/src/layout.rs` (`keccak_flag_word`): `KECCAK`'s read layout and write mode as
  the bits of one word (`keccakFlagWord`).

`entry i` is the bus entry of an instruction, the row `encode` gives; `instructionSlots i` is
its sixteen-slot row, the entry at slots 3 to 15. Both are defined in `Spec.LeanIsa`, since
the verifier receives a program through them; `decode`, here, consumes a thirteen-coordinate
entry. It is exact: `decode v = some i ↔ v = entry i` (`decode_eq_some_iff`). Unknown opcodes,
`KECCAK` flag words that name no read layout and write mode (`keccakFlags?`), and nonzero spare
entry coordinates decode to `none`. These results establish the canonical entry boundary.

`Program` already contains typed `LeanIsaInstruction` values, and `LeanIsaProgram.fetch` looks them
up by address; it does not invoke this decoder. `instructionSlots` constructs sixteen-slot vectors,
but this module does not decode arbitrary sixteen-slot vectors or prove a raw-bytecode-to-`Program`
loading/correspondence theorem. Those interfaces require separate coverage or rejection proofs.

## Wrong readings excluded

* `SET_CONSTANT`'s three limbs ride slots 5, 6 and 7, coordinates 2, 3 and 4 of the entry;
  `KECCAK`'s eleven offsets and flag word ride slots 4 to 15 (`decode_entry` on every
  constructor).
* A `KECCAK` flag word sets two bits, one of a read layout and one of a write mode: any other word
  decodes to nothing (`keccakFlags?`).
* A nonzero spare entry coordinate is not ignored. Each opcode table's bytecode tuple carries
  literal zeros in its spare coordinates (`flushes_*`, `crates/verifier/src/layout.rs`),
  and `decode` rejects a tuple that violates that opcode's canonical entry shape. This is a
  thirteen-coordinate entry claim, not rejection by the typed program's address lookup.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier (keccakLayouts keccakWrites)

@[expose] public section

/-! ## The decoder -/

/-- The opcode of a code, if it is one of the six. -/
def opcode? (a : K) : Option Opcode :=
  if a = Opcode.xor.busCode then some .xor
  else if a = Opcode.mulNative.busCode then some .mulNative
  else if a = Opcode.setConstant.busCode then some .setConstant
  else if a = Opcode.deref.busCode then some .deref
  else if a = Opcode.jump.busCode then some .jump
  else if a = Opcode.keccak.busCode then some .keccak
  else none

/-- A flag word's bits: bit `k` of the word's number `n`. -/
def wordBit (n k : ℕ) : Bool := n / 2 ^ k % 2 = 1

/-- The `KECCAK` flags whose word `w` is, if any (`keccakFlagWord`): the first read layout and the
first write mode whose bits are set, if their word is `w`. -/
def keccakFlags? (w : K) : Option KeccakFlags := do
  let read ← keccakLayouts.find? fun l ↦ wordBit w.lane.toNat (flagBitOfRead l)
  let write ← keccakWrites.find? fun m ↦ wordBit w.lane.toNat (flagBitOfWrite m)
  if keccakFlagWord ⟨read, write⟩ = w then some ⟨read, write⟩ else none

/-- The spare coordinates `5..12` of an entry are zero. -/
def Spare5 (v : Vector K 13) : Prop :=
  v[5] = 0 ∧ v[6] = 0 ∧ v[7] = 0 ∧ v[8] = 0 ∧ v[9] = 0 ∧ v[10] = 0 ∧ v[11] = 0 ∧ v[12] = 0

instance (v : Vector K 13) : Decidable (Spare5 v) := by unfold Spare5; infer_instance

/-- Read an entry back as an instruction: the exact inverse of `entry` (`decode_eq_some_iff`);
`none` on an unknown opcode, on a word that is no flags' word, or on a nonzero spare slot. -/
def decode (v : Vector K 13) : Option LeanIsaInstruction :=
  match opcode? v[0] with
  | some .xor => if v[4] = 0 ∧ Spare5 v then some (.xor v[1] v[2] v[3]) else none
  | some .mulNative => if v[4] = 0 ∧ Spare5 v then some (.mulNative v[1] v[2] v[3]) else none
  | some .setConstant =>
      if Spare5 v then some (.setConstant v[1] (E.ofLimbs v[2] v[3] v[4])) else none
  | some .deref => if v[4] = 0 ∧ Spare5 v then some (.deref v[1] v[2] v[3]) else none
  | some .jump => if v[4] = 0 ∧ Spare5 v then some (.jump v[1] v[2] v[3]) else none
  | some .keccak =>
      (keccakFlags? v[12]).map fun flags ↦
        .keccak (nine v[1] v[2] v[3] v[4] v[5] v[6] v[7] v[8] v[9]) v[10] v[11] flags
  | none => none

/-! ## Proof helpers -/

/-- A nine-vector is its nine entries. -/
private theorem nine_self (om : Fin 9 → K) :
    nine (om 0) (om 1) (om 2) (om 3) (om 4) (om 5) (om 6) (om 7) (om 8) = om := by
  funext i
  fin_cases i <;> rfl

/-! ## Load-bearing lemmas -/

/-- The code of an opcode decodes to that opcode. -/
theorem opcode?_code (o : Opcode) : opcode? o.busCode = some o := by
  cases o <;> simp [opcode?, Opcode.code_injective.eq_iff]

/-- A word decodes to an opcode exactly when it is that opcode's code. -/
theorem opcode?_eq_some_iff {a : K} {o : Opcode} : opcode? a = some o ↔ a = o.busCode := by
  constructor
  · intro h
    unfold opcode? at h
    split_ifs at h <;> cases h <;> assumption
  · rintro rfl
    exact opcode?_code o

/-- Slot 3 is the opcode. -/
theorem entry_getElem_zero (i : LeanIsaInstruction) : (busEntry i)[0] = i.opcode.busCode := by
  cases i <;> rfl

/-! ### The flag word -/

theorem mem_keccakLayouts (l : KeccakLayout) : l ∈ keccakLayouts := by
  cases l <;> simp [keccakLayouts]

theorem mem_keccakWrites (m : KeccakWrite) : m ∈ keccakWrites := by
  rcases m with (_ | _ | _) | _ | _ | _ <;> simp [keccakWrites]

theorem flagBitOfRead_lt (l : KeccakLayout) : flagBitOfRead l < 8 := by
  cases l <;> simp only [flagBitOfRead] <;> omega

theorem flagBitOfWrite_mem (m : KeccakWrite) : 8 ≤ flagBitOfWrite m ∧ flagBitOfWrite m < 22 := by
  rcases m with (_ | _ | _) | _ | _ | _ <;> simp only [flagBitOfWrite] <;> omega

theorem flagBitOfRead_injective : Function.Injective flagBitOfRead := by
  intro a b h
  cases a <;> cases b <;> simp only [flagBitOfRead] at h <;>
    first | rfl | omega | exact congrArg _ (Fin.ext (by omega))

theorem flagBitOfWrite_injective : Function.Injective flagBitOfWrite := by
  intro a b h
  rcases a with (_ | _ | _) | _ | _ | _ <;> rcases b with (_ | _ | _) | _ | _ | _ <;>
    simp only [flagBitOfWrite] at h <;>
    first
      | rfl | omega | exact congrArg _ (Fin.ext (by omega))
      | exact congrArg (KeccakWrite.state <| KeccakOutLayout.packed ·) (Fin.ext (by omega))

/-- Bit `k` of the flag word of the flags `f`: set for their read layout's bit and their write
mode's. -/
def keccakFlagBit (f : KeccakFlags) (k : ℕ) : Bool :=
  k = flagBitOfRead f.read || k = flagBitOfWrite f.write

/-- **The bits of a flag word** are its read layout's and its write mode's. -/
theorem wordBit_keccakFlagWord (f : KeccakFlags) (k : ℕ) :
    wordBit (keccakFlagWord f).lane.toNat k = keccakFlagBit f k := by
  have hr := flagBitOfRead_lt f.read
  have hw := flagBitOfWrite_mem f.write
  have hlt : 2 ^ flagBitOfRead f.read < 2 ^ flagBitOfWrite f.write :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hn : (keccakFlagWord f).lane.toNat =
      2 ^ flagBitOfWrite f.write ||| 2 ^ flagBitOfRead f.read := by
    have h22 : 2 ^ flagBitOfWrite f.write ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) (by omega)
    have h := Nat.two_pow_add_eq_or_of_lt hlt 1
    rw [mul_one] at h
    rw [← h, Nat.add_comm]
    exact UInt64.toNat_ofNat_of_lt' (lt_of_lt_of_le (b := 2 ^ 22) (by omega) (by decide))
  rw [wordBit, hn, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_or, Nat.testBit_two_pow,
    Nat.testBit_two_pow, keccakFlagBit, Bool.or_comm]
  simp only [eq_comm]

/-- The bit of a read layout is set for it alone. -/
theorem keccakFlagBit_read (f : KeccakFlags) (l : KeccakLayout) :
    keccakFlagBit f (flagBitOfRead l) = decide (l = f.read) := by
  have := flagBitOfRead_lt l
  have := flagBitOfWrite_mem f.write
  rw [keccakFlagBit, show decide (flagBitOfRead l = flagBitOfWrite f.write) = false by simp; omega,
    Bool.or_false, decide_eq_decide]
  exact flagBitOfRead_injective.eq_iff

/-- The bit of a write mode is set for it alone. -/
theorem keccakFlagBit_write (f : KeccakFlags) (m : KeccakWrite) :
    keccakFlagBit f (flagBitOfWrite m) = decide (m = f.write) := by
  have := flagBitOfWrite_mem m
  have := flagBitOfRead_lt f.read
  rw [keccakFlagBit, show decide (flagBitOfWrite m = flagBitOfRead f.read) = false by simp; omega,
    Bool.false_or, decide_eq_decide]
  exact flagBitOfWrite_injective.eq_iff

/-- In a list that holds `a`, the first element equal to `a` is `a`. -/
private theorem find?_decide_eq {α : Type} [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    xs.find? (fun x ↦ decide (x = a)) = some a := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨a, h, decide_eq_true rfl⟩ :
      (xs.find? fun x ↦ decide (x = a)).isSome = true)
  have hba : b = a := by simpa using List.find?_some hb
  rw [hb, hba]

/-- The word of flags decodes to them. -/
theorem keccakFlags?_word (f : KeccakFlags) : keccakFlags? (keccakFlagWord f) = some f := by
  simp only [keccakFlags?, wordBit_keccakFlagWord, keccakFlagBit_read, keccakFlagBit_write]
  rw [find?_decide_eq (mem_keccakLayouts _), Option.bind_eq_bind, Option.bind_some,
    find?_decide_eq (mem_keccakWrites _), Option.bind_eq_bind, Option.bind_some, ite_eq_left rfl]

/-- A word decodes to flags exactly when it is their word. -/
theorem keccakFlags?_eq_some_iff {w : K} {f : KeccakFlags} :
    keccakFlags? w = some f ↔ w = keccakFlagWord f := by
  constructor
  · intro h
    simp only [keccakFlags?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨read, -, write, -, h⟩ := h
    split_ifs at h with hw
    cases h
    exact hw.symm
  · rintro rfl
    exact keccakFlags?_word f

/-- Every instruction's entry decodes to it. -/
theorem decode_entry (i : LeanIsaInstruction) : decode (busEntry i) = some i := by
  cases i with
  | keccak om ocap oout flags =>
    simp [decode, busEntry, opcode?_code, nine_self, keccakFlags?_word]
  | _ => simp [decode, busEntry, opcode?_code, ofLimbs_limb, Spare5]

/-- `decode` is the exact inverse of `entry`: a vector decodes to an instruction only when it is
that instruction's entry. -/
theorem decode_eq_some_iff {v : Vector K 13} {i : LeanIsaInstruction} : decode v = some i ↔ v =
    busEntry i := by
  constructor
  · intro h
    unfold decode at h
    rcases hop : opcode? v[0] with _ | op
    · rw [hop] at h
      cases h
    · rw [hop] at h
      rw [opcode?_eq_some_iff] at hop
      cases op <;> dsimp only at h
      case keccak =>
        obtain ⟨flags, hf, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [keccakFlags?_eq_some_iff] at hf
        refine Vector.ext fun j hj ↦ ?_
        interval_cases j <;> simp [busEntry, hop, hf, nine]
      all_goals
        split_ifs at h with hz
        cases h
        simp only [Spare5] at hz
        refine Vector.ext fun j hj ↦ ?_
        interval_cases j <;> simp [busEntry, hop, hz]
  · rintro rfl
    exact decode_entry i

/-- A vector decodes to nothing exactly when it is no instruction's entry. -/
theorem decode_eq_none_iff {v : Vector K 13} : decode v = none ↔ ∀ i, v ≠ busEntry i := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, decode_eq_some_iff]

/-- Distinct instructions have distinct entries. -/
theorem entry_injective : Function.Injective busEntry := by
  intro i j h
  have hi := decode_entry i
  rw [h, decode_entry] at hi
  exact (Option.some.inj hi).symm

/-- The sixteen slots: the entry at slots 3 to 15, zero elsewhere (specification §8.1). -/
theorem encodeSlots_getElem (i : LeanIsaInstruction) (j : ℕ) (hj : j < 16) :
    (instructionSlots i)[j] = if h : 3 ≤ j ∧ j < 16 then (busEntry i)[j - 3] else 0 := by
  interval_cases j <;> simp [instructionSlots]

end
end LeanVM.Arithmetization
