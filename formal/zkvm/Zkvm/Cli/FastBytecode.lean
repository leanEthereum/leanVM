/-
  Zkvm.Cli.FastBytecode

  The bytecode's words (`bytecodeWords`) compiled with the opcodes' bus codes computed once, for the
  drivers of `cli/`. No proof imports it.
-/

module

public import Zkvm.Statement.Encoding
public import Isa.Parameters.GPow

/-!
# The bytecode's words, compiled

`bytecodeWords` reads an instruction's sixteen slots once per slot, and each read builds its bus
entry, whose opcode's code `Opcode.busCode` is a power of `g` compiled with bit-vector products
(`Isa.Parameters.GPow`): for the guest's `2^19` instructions, eight million powers.
`busCodeFast` reads the six codes from a table computed once (`busCode_eq_busCodeFast`);
`busEntryFast` and `instructionSlotsFast` are the definitions restated so that they compile with
it; `bytecodeWordsFast` builds each instruction's slots once. Each compiles the original by
`@[csimp]` where this module is visible, `deployedIv` (an abbreviation of
`fiatShamirIv (bytecodeWords guest)`) included.
-/

@[expose] public section

namespace LeanVM.Cli.FastBytecode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Guest.Fast Common.Parameters

/-- The six bus codes, `g^0, …, g^5`, computed once. -/
def busCodeTable : Array K := #[gpowFast 0, gpowFast 1, gpowFast 2, gpowFast 3, gpowFast 4, gpowFast 5]

/-- `Opcode.busCode`, from the table. -/
def busCodeFast : Opcode → K
  | .xor => busCodeTable.getD 0 0
  | .mulNative => busCodeTable.getD 1 0
  | .setConstant => busCodeTable.getD 2 0
  | .deref => busCodeTable.getD 3 0
  | .jump => busCodeTable.getD 4 0
  | .keccak => busCodeTable.getD 5 0

/-- `Opcode.busCode` compiles as `busCodeFast`. -/
@[csimp] theorem busCode_eq_busCodeFast : @Opcode.busCode = @busCodeFast := by
  funext op
  cases op <;> simp only [Opcode.busCode, busCodeFast, busCodeTable, gpowFast_eq] <;> rfl

/-- `busEntry`, restated to compile with `busCodeFast`. -/
def busEntryFast : LeanIsaInstruction → Vector K 13
  | .xor oA oB oC => #v[Opcode.xor.busCode, oA, oB, oC, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .mulNative oA oB oC => #v[Opcode.mulNative.busCode, oA, oB, oC, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .setConstant o k =>
      #v[Opcode.setConstant.busCode, o, k.limb 0, k.limb 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .deref o1 o2 o3 mode =>
      #v[Opcode.deref.busCode, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2, 0, 0, 0, 0,
        0, 0, 0]
  | .jump oc od of => #v[Opcode.jump.busCode, oc, od, of, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .keccak om otail ob8 ocap oout inOdd outOdd outCells =>
      #v[Opcode.keccak.busCode, om 0, om 1, om 2, om 3, otail, ob8, ocap, oout,
        layoutFlagWord inOdd, layoutFlagWord outOdd, (keccakOutputFlags outCells).1,
        (keccakOutputFlags outCells).2]

/-- `busEntry` compiles as `busEntryFast`. -/
@[csimp] theorem busEntry_eq_busEntryFast : @busEntry = @busEntryFast := by
  funext i
  cases i <;> rfl

/-- `instructionSlots`, restated to compile with `busEntryFast`. -/
def instructionSlotsFast (i : LeanIsaInstruction) : Vector K 16 :=
  let e := busEntry i
  #v[0, 0, 0, e[0], e[1], e[2], e[3], e[4], e[5], e[6], e[7], e[8], e[9], e[10], e[11], e[12]]

/-- `instructionSlots` compiles as `instructionSlotsFast`. -/
@[csimp] theorem instructionSlots_eq_instructionSlotsFast :
    @instructionSlots = @instructionSlotsFast := rfl

/-- `bytecodeWords`, each instruction's slots built once. -/
def bytecodeWordsFast (program : LeanIsaProgram) : List K :=
  let slots : Array (Vector K 16) :=
    Array.ofFn fun i : Fin (2 ^ program.logSize) ↦ instructionSlots (program.instructions i)
  (List.finRange 16).flatMap fun s ↦
    (List.finRange (2 ^ program.logSize)).map fun i ↦ (slots[i.val]'(by simp [slots]))[s]

/-- `bytecodeWords` compiles as `bytecodeWordsFast`. -/
@[csimp] theorem bytecodeWords_eq_bytecodeWordsFast : @LeanVM.bytecodeWords = @bytecodeWordsFast := by
  funext program
  simp [LeanVM.bytecodeWords, bytecodeWordsFast]

end LeanVM.Cli.FastBytecode
