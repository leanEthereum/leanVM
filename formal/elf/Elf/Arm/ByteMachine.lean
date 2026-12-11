module

public import Elf.Binary.DecodeArm
public import Kraken.AArch64.OmniSemantics
public import Elf.Arm.Host

/-!
# A byte-level AArch64 machine (statement)

Kraken's AArch64 machine runs a `Program`: a list of instruction syntax trees placed by a `Layout`.
Its state holds no code. The machine here holds code as bytes: a step fetches the four bytes at the
program counter, decodes them and runs the decoded instruction with Kraken's `Instr.interp`.

This file is a statement: it imports no proof, and every definition in it is trusted by the
theorems that mention the byte machine (`Elf.Arm.ByteMachine.{Match,Sim,Loaded}`). What is trusted:

- `decodeArmWord` (`Elf.Binary.DecodeArm`) is the decode specification of the machine. Nothing here
  proves that it agrees with the Arm architecture's encoding. `Elf.Arm.EncMachine` is this machine
  with the encoding relation `Encodes` (`Elf.Arm.Encoding`) in place of `decodeArmWord`, and
  `Elf.Arm.EncMachine.Sim` carries the theorems about this machine to that one, so a statement on
  `EncMachine` does not trust `decodeArmWord`.
- `relativize`: `decodeArmWord` writes the target of a PC-relative instruction as the absolute
  address `.int64 a`, and Kraken reads a literal target `.int64 r` as the offset `r` from the
  instruction's address. `relativize pc` turns the first into the second.
- `Instr.interp`, Kraken's semantics of one instruction, with its treatment of memory, flags and
  undefined values.
- Code and data are separate: `State.code` is never written, and loads and stores of an instruction
  act on Kraken's `MachineData.dmem`. A program that reads or writes its own code is outside the
  model, as it is outside Kraken's.
- A step whose fetch or decode fails is `Effects.unimplemented`, which satisfies no postcondition.

The file also holds the definitions that the statements of the theorems use: `symbolicTargets`
(a condition on programs), `LabelsAgree`, `instrRange`, `codeOffset`, `IsCode`, `LabelIndep`,
`Agrees`, `tableLookup`, `Holds` and `Loaded`.
-/

namespace NativeRustcArm.ByteMachine

open NativeRustc.Binary.Arm

@[expose] public section

/-- Code memory: the byte at an address, or `none` where no code is mapped. -/
abbrev CodeMem := Nat → Option UInt8

/-- The little-endian 32-bit word at address `a` of the code memory. -/
def fetch (code : CodeMem) (a : Nat) : Option UInt32 := do
  let b0 ← code a
  let b1 ← code (a + 1)
  let b2 ← code (a + 2)
  let b3 ← code (a + 3)
  pure (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))

/-- A literal PC-relative operand, from the absolute address `decodeArmWord` writes to the offset
from `pc` that Kraken reads. Other operands are unchanged. -/
def relTarget (pc : Nat) : ConstExpr → ConstExpr
  | .int64 a => .int64 (a - Int64.ofNat pc)
  | e => e

/-- `relTarget` on the operand of each PC-relative operation (`ADR`, `ADRP`, `B`, `BL`, `B.cond`,
`CBZ`, `CBNZ`, `TBZ`, `TBNZ`); every other operation is unchanged. -/
def relOp (pc : Nat) {w : RegWidth} : Operation w → Operation w
  | .ADR d t => .ADR d (relTarget pc t)
  | .ADRP d t => .ADRP d (relTarget pc t)
  | .B t => .B (relTarget pc t)
  | .BL t => .BL (relTarget pc t)
  | .B_cond c t => .B_cond c (relTarget pc t)
  | .CBZ r t => .CBZ r (relTarget pc t)
  | .CBNZ r t => .CBNZ r (relTarget pc t)
  | .TBZ r b t => .TBZ r b (relTarget pc t)
  | .TBNZ r b t => .TBNZ r b (relTarget pc t)
  | op => op

/-- An instruction as `decodeArmWord` returns it at address `pc`, in the form Kraken runs: the
target of a PC-relative instruction as an offset from `pc`. -/
def relativize (pc : Nat) (i : Instr) : Instr := ⟨i.operation_size, relOp pc i.operation⟩

/-- The operand of a PC-relative operation is not a literal: it names its target by a label, so
Kraken and `decodeArmWord` cannot read it differently. -/
def symbolicOp {w : RegWidth} : Operation w → Bool
  | .ADR _ t | .ADRP _ t | .B t | .BL t | .B_cond _ t | .CBZ _ t | .CBNZ _ t | .TBZ _ _ t
  | .TBNZ _ _ t => match t with | .int64 _ => false | _ => true
  | _ => true

/-- No PC-relative instruction of the program has a literal operand. -/
def symbolicTargets (prog : Program) : Bool :=
  prog.all fun d => match d with | .instr i => symbolicOp i.operation | _ => true

/-- The labels of the byte machine: none. Machine code holds no label, and the instructions that
`decodeArmWord` returns mention none (`relativize_decodeArmWord_labelIndep`), so the value given
here is never read. -/
@[instance_reducible]
def noLabels : Labels := ⟨fun _ => 0⟩

/-- The address a program counter names: its 64 bits read as an unsigned number. -/
def pcAddr (pc : Int64) : Nat := pc.toBitVec.toNat

/-- The state of the byte machine: the code bytes, and Kraken's registers, flags, data memory and
program counter. -/
structure State where
  /-- The code memory. No step changes it. -/
  code : CodeMem
  /-- Registers, flags, data memory and program counter. -/
  cpu : MachineState

/-- One step of the byte machine from `s`: fetch the word at the program counter, decode it with
`decodeArmWord`, and run it with Kraken's `Instr.interp` over the four bytes it occupies. -/
def step (s : State) (ret : MachineState → Effects) : Effects :=
  match fetch s.code (pcAddr s.cpu.pc) with
  | none => .unimplemented "byte machine: no code at the program counter"
  | some w =>
    match decodeArmWord (pcAddr s.cpu.pc) w with
    | .error e => .unimplemented e
    | .ok i =>
      @Instr.interp noLabels (relativize (pcAddr s.cpu.pc) i) s.cpu.data ⟨s.cpu.pc, s.cpu.pc + 4⟩
        (fun d => ret ⟨d, s.cpu.pc + 4⟩) (fun a d => ret ⟨d, a⟩)

/-- Every outcome of one step from `s` satisfies `post`, over the same code memory. -/
def step1 (s : State) (post : @Post State) : Prop :=
  (step s .done).All (fun m => post ⟨s.code, m⟩)

/-- Every run of the byte machine from `s` reaches a state in `post`. -/
def Run (post : @Post State) (s : State) : Prop := Eventually step1 post s

/-- The code memory holds `bytes` at address `vaddr`. -/
def Holds (code : CodeMem) (vaddr : Nat) (bytes : ByteArray) : Prop :=
  ∀ i (h : i < bytes.size), code (vaddr + i) = some (bytes.get i h)

/-- An instruction whose semantics reads no label. -/
def LabelIndep (i : Instr) : Prop :=
  ∀ (L1 L2 : Labels) s p next jmp,
    @Instr.interp L1 i s p next jmp = @Instr.interp L2 i s p next jmp

/-- The labels `L` give each label the address `lookup` gives it. -/
def LabelsAgree (L : Labels) (lookup : Label → Option Nat) : Prop :=
  ∀ l a, lookup l = some a → L.label l = Int64.ofNat a

/-- The address range of the instruction at `pc`, as Kraken's semantics takes it. -/
def instrRange (pc : Nat) : Std.Rco Int64 := ⟨.ofNat pc, .ofNat pc + 4⟩

/-- The number of code bytes before directive `j` of a program: four for each instruction. -/
def codeOffset (prog : Program) (j : Nat) : Nat := countArmInstrs (prog.take j) * 4

/-- A directive of a code section: a label or an instruction. -/
def IsCode (d : Directive) : Prop := (∃ l, d = .label l) ∨ ∃ i, d = .instr i

/-- The code memory `code` agrees with the host's program: each instruction of the program is four
bytes in the layout, and at its address `code` holds a word that `decodeArmWord` decodes to an
instruction which the byte machine runs with the semantics the program's instruction has under the
host's labels. -/
structure Agrees [Host] (code : CodeMem) : Prop where
  /-- Each instruction is four bytes in the layout. -/
  size : ∀ k i, Host.prog[k]? = some (.instr i) → Host.layout.size (.instr i) k = 4
  /-- The word at an instruction's address decodes to an instruction of the same semantics. -/
  instr : ∀ k i, Host.prog[k]? = some (.instr i) →
    ∃ w dec, fetch code (pcAddr (Host.addrOf k)) = some w ∧
      decodeArmWord (pcAddr (Host.addrOf k)) w = .ok dec ∧
      ∀ s next jmp, Instr.interp i s ⟨Host.addrOf k, Host.addrOf k + 4⟩ next jmp =
        @Instr.interp noLabels (relativize (pcAddr (Host.addrOf k)) dec) s
          ⟨Host.addrOf k, Host.addrOf k + 4⟩ next jmp

/-- The address a label table gives a label: that of the table's first entry for it. This is the
lookup `verifyArmElfBytes` hands to `matchArmProgram`. -/
def tableLookup (table : List (Label × Nat)) (l : Label) : Option Nat :=
  (table.find? (fun p => p.1 == l)).map (·.2)

/-- The code memory holds, at the address of each function of `fns`, bytes that `matchArmProgram`
accepts for that function under `lookup`, with no label left unresolved and no relaxed `ADRP`
pair. -/
def Loaded (code : CodeMem) (lookup : Label → Option Nat) (fns : List (Nat × Program)) : Prop :=
  ∀ f ∈ fns, ∃ bytes, Holds code f.1 bytes ∧
    matchArmProgram bytes f.1 f.2 lookup (fun _ => false) false = .ok ()

end

end NativeRustcArm.ByteMachine
