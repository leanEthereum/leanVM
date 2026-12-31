module

public import LeanVM.Arithmetization.Bytecode
meta import LeanVM.Arithmetization.Bytecode
public import LeanVM.Parameters.Isa
import Fast.FieldCopy
meta import Fast.FieldCopy

/-!
# Tests: the bytecode encoding

One instruction per constructor, laid out by `entry` and read back by `decode` under compiled
evaluation. The slot positions are
pinned against the table of specification §8.1 (`08-end-to-end-protocol.tex`):
`SET_CONSTANT`'s `k₁` at slot 6, `k₂` at slot 7, slot 8 spare, `KECCAK`'s eleven offsets at slots 4 to
14 (`o_0, …, o_8, o_cap, o_out`) and its flag word at slot 15. The flag word's bits and the opcode words are pinned against the specification's tables.
The mutations at the end reject a `KECCAK` flag word of no valid combination, an unknown opcode,
and a nonzero spare slot; `DEREF`'s slot 7 is also derived
from `decode_eq_none_iff`, so the rejection is a theorem and not only an evaluation.

Vector equalities are stated on word lists (`Vector.toList`), because core's `DecidableEq` for
`Vector` is not exposed to module-system importers.
-/

namespace LeanVMTests.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Verifier

public section

/-! ## One instruction per constructor -/

def xorI : LeanIsaInstruction := .xor (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 4)
def mulI : LeanIsaInstruction := .mulNative (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 4)
def setI : LeanIsaInstruction :=
  .setConstant (addressOfIndex 2) (E.ofLimbs (K.ofBits 7) (K.ofBits 8) (K.ofBits 9))
def derefI : LeanIsaInstruction := .deref (addressOfIndex 4) 1 (addressOfIndex 5)
def jumpI : LeanIsaInstruction := .jump (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 4)
def keccakI : LeanIsaInstruction :=
  .keccak (.ofFn fun c ↦ addressOfIndex (6 + c.val)) (addressOfIndex 15) (addressOfIndex 19) ⟨.head, .cut 3⟩

/-! ## The codes -/

-- The six codes are the words `1, 2, 4, 8, 16, 32`; `0x40` and `0` are no opcode.
#guard opcode? 0x01 = some .xor
#guard opcode? (K.ofBits 0x02) = some .mulNative
#guard opcode? (K.ofBits 0x04) = some .setConstant
#guard opcode? (K.ofBits 0x08) = some .deref
#guard opcode? (K.ofBits 0x10) = some .jump
#guard opcode? (K.ofBits 0x20) = some .keccak
#guard opcode? (K.ofBits 0x40) = none
#guard opcode? 0 = none

/-! ## Slots 3 to 15 (specification §8.1) -/

#guard (busEntry xorI).toList = [Opcode.xor.busCode, addressOfIndex 2, addressOfIndex 3,
    addressOfIndex 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard (busEntry mulI).toList = [Opcode.mulNative.busCode, addressOfIndex 2, addressOfIndex 3,
    addressOfIndex 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard (busEntry setI).toList =
  [Opcode.setConstant.busCode, addressOfIndex 2, K.ofBits 7, K.ofBits 8, K.ofBits 9, 0, 0, 0,
      0, 0, 0, 0, 0]
#guard (busEntry derefI).toList = [Opcode.deref.busCode, addressOfIndex 4, 1, addressOfIndex 5,
    0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard (busEntry jumpI).toList = [Opcode.jump.busCode, addressOfIndex 2, addressOfIndex 3,
    addressOfIndex 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
-- `head` is bit `2`, the write cut at byte `2 + 4 · 3 = 14` bit `18 + 3`.
#guard (busEntry keccakI).toList =
  [Opcode.keccak.busCode, addressOfIndex 6, addressOfIndex 7, addressOfIndex 8, addressOfIndex 9,
      addressOfIndex 10, addressOfIndex 11, addressOfIndex 12, addressOfIndex 13, addressOfIndex 14,
      addressOfIndex 15, addressOfIndex 19, K.ofBits (2 ^ 2 + 2 ^ 21)]
-- The flags' bits, in the specification's order: `even` `0`, `odd` `1`, `head` `2`, `packed_s` `3` to `7`; `state` in
-- each layout, `8` to `15`; `two` `16`, `value` `17`, `cut_t` `18` to `22`.
#guard ([.even, .odd, .head, .packed 0, .packed 1, .packed 2, .packed 3, .packed 4].map fun read ↦
    keccakFlagWord ⟨read, .two⟩) = (List.range 8).map fun k ↦ K.ofBits (2 ^ k + 2 ^ 16)
#guard ([.state .even, .state .odd, .state .head, .state (.packed 0), .state (.packed 1), .state (.packed 2),
    .state (.packed 3), .state (.packed 4), .two, .value, .cut 0, .cut 1, .cut 2, .cut 3, .cut 4].map fun write ↦
    keccakFlagWord ⟨.even, write⟩) = (List.range' 8 15).map fun k ↦ K.ofBits (1 + 2 ^ k)

-- The sixteen slots: the opcode at 3, the operands at 4 to 15, zero at 0 to 2.
#guard (instructionSlots setI).toList =
  [0, 0, 0, Opcode.setConstant.busCode, addressOfIndex 2, K.ofBits 7, K.ofBits 8, K.ofBits 9, 0, 0,
      0, 0, 0, 0, 0, 0]
#guard (instructionSlots keccakI).toList =
  [0, 0, 0, Opcode.keccak.busCode, addressOfIndex 6, addressOfIndex 7, addressOfIndex 8, addressOfIndex 9,
      addressOfIndex 10, addressOfIndex 11, addressOfIndex 12, addressOfIndex 13, addressOfIndex 14,
      addressOfIndex 15, addressOfIndex 19, K.ofBits (2 ^ 2 + 2 ^ 21)]

/-- Slot 3 is the opcode, through `encodeSlots_getElem` and `entry_getElem_zero`. -/
example : (instructionSlots setI)[3] = Opcode.setConstant.busCode := by
  simp [encodeSlots_getElem, entry_getElem_zero, setI, LeanIsaInstruction.opcode]

/-- `k₁` rides slot 6, `k₂` slot 7 and slot 8 is a spare zero, checked in the kernel. -/
example : (instructionSlots setI)[6] = K.ofBits 8 ∧ (instructionSlots setI)[7] = K.ofBits 9 ∧
    (instructionSlots setI)[8] = 0 := by
  decide +kernel

/-! ## Round trips -/

#guard decode (busEntry xorI) = some xorI
#guard decode (busEntry mulI) = some mulI
#guard decode (busEntry setI) = some setI
#guard decode (busEntry derefI) = some derefI
#guard decode (busEntry jumpI) = some jumpI
#guard decode (busEntry keccakI) = some keccakI
-- Every layout with every write mode round-trips through its word.
#guard KeccakLayout.all.length = 8 ∧ KeccakWrite.all.length = 15
#guard KeccakLayout.all.all fun read ↦ KeccakWrite.all.all fun write ↦
  keccakFlags? (keccakFlagWord ⟨read, write⟩) == some ⟨read, write⟩

/-- The literal entry of `SET_CONSTANT` decodes to it: `decode` is exact. -/
example : decode #v[Opcode.setConstant.busCode, addressOfIndex 2, K.ofBits 7, K.ofBits 8, K.ofBits 9,
    0, 0, 0, 0, 0, 0, 0, 0] = some setI :=
  decode_eq_some_iff.mpr rfl

/-! ## Nearby false statements -/

-- An unknown opcode is not an instruction.
#guard decode #v[addressOfIndex 7, addressOfIndex 2, addressOfIndex 3, addressOfIndex 4, 0, 0, 0, 0,
    0, 0, 0, 0, 0] = none
#guard decode #v[0, addressOfIndex 2, addressOfIndex 3, addressOfIndex 4, 0, 0, 0, 0, 0, 0,
    0, 0, 0] = none
-- A nonzero spare entry coordinate is outside the canonical typed-program encoding.
#guard decode #v[Opcode.xor.busCode, addressOfIndex 2, addressOfIndex 3, addressOfIndex 4, 1, 0, 0,
    0, 0, 0, 0, 0, 0] = none
#guard decode #v[Opcode.setConstant.busCode, addressOfIndex 2, K.ofBits 7, K.ofBits 8, K.ofBits 9, 1, 0,
    0, 0, 0, 0, 0, 0] = none
#guard decode #v[Opcode.setConstant.busCode, addressOfIndex 2, K.ofBits 7, K.ofBits 8, K.ofBits 9, 0, 0,
    0, 0, 0, 0, 0, 1] = none
#guard decode #v[Opcode.deref.busCode, addressOfIndex 4, 1, addressOfIndex 5, 1, 0, 0, 0, 0, 0,
    0, 0, 0] = none
#guard decode #v[Opcode.deref.busCode, addressOfIndex 4, 1, addressOfIndex 5, 0, 1, 0, 0, 0, 0,
    0, 0, 0] = none
#guard decode #v[Opcode.deref.busCode, addressOfIndex 4, 1, addressOfIndex 5, 0, 0, 0, 1, 0, 0,
    0, 0, 0] = none
#guard decode #v[Opcode.jump.busCode, addressOfIndex 2, addressOfIndex 3, addressOfIndex 4, 0, 0, 0,
    1, 0, 0, 0, 0, 0] = none
#guard decode #v[Opcode.jump.busCode, addressOfIndex 2, addressOfIndex 3, addressOfIndex 4, 0, 0, 0,
    0, 0, 0, 1, 0, 0] = none
-- A `KECCAK` flag word names one read layout and one write mode, no more: none, no write mode, no
-- layout, two layouts, two write modes, and a bit past the flags are no flags' word.
#guard keccakFlags? 0 = none
#guard keccakFlags? (K.ofBits (2 ^ 2)) = none
#guard keccakFlags? (K.ofBits (2 ^ 15)) = none
#guard keccakFlags? (K.ofBits (2 ^ 0 + 2 ^ 1 + 2 ^ 15)) = none
#guard keccakFlags? (K.ofBits (2 ^ 0 + 2 ^ 8 + 2 ^ 15)) = none
#guard keccakFlags? (K.ofBits (2 ^ 0 + 2 ^ 15 + 2 ^ 22)) = none
#guard decode ((busEntry keccakI).set 12 (K.ofBits (2 ^ 2 + 2 ^ 3 + 2 ^ 20))) = none

/-- As a theorem: a `DEREF` entry's slot 7 is a spare zero, so the vector is no instruction's
entry. -/
example : decode #v[Opcode.deref.busCode, addressOfIndex 4, 1, addressOfIndex 5, 1, 0, 0, 0, 0, 0,
    0, 0, 0] = none := by
  refine decode_eq_none_iff.mpr fun i h ↦ ?_
  have h0 := congrArg (fun v : Vector K 13 ↦ v[0]) h
  have h4 := congrArg (fun v : Vector K 13 ↦ v[4]) h
  cases i <;> simp [busEntry, Opcode.code_injective.eq_iff] at h0 h4
  exact absurd h4 (by decide)

/-- The same, decided by the kernel. -/
example : decode #v[Opcode.deref.busCode, addressOfIndex 4, 1, addressOfIndex 5, 1, 0, 0, 0, 0, 0,
    0, 0, 0] = none := by
  decide +kernel

end
end LeanVMTests.Arithmetization
