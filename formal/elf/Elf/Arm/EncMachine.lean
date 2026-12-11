module

public import Elf.Arm.Encoding
public import Elf.Arm.ByteMachine

/-!
# A byte-level AArch64 machine that decodes by the A64 encoding (statement)

The byte machine of `Elf.Arm.ByteMachine` decodes the word at the program counter with
`decodeArmWord`, the decoder of the linked-ELF checker, so its theorems trust that decoder as the
decode specification. The machine here decodes with `Encodes` (`Elf.Arm.Encoding`), the A64
encoding as a relation stated from the Arm Architecture Reference Manual: a step fetches the word
at the program counter and runs, with Kraken's `Instr.interp`, every instruction that word encodes.

This file is a statement: it imports no proof. `step1` and `Run` do not mention `decodeArmWord`;
from `Elf.Arm.ByteMachine` they use the state, `fetch`, `pcAddr`, `noLabels` and `relativize`.
What is trusted by the theorems that mention this machine:

- `Encodes`, as the decode specification (see `Elf.Arm.Encoding`).
- `relativize`: `Encodes` writes the target of a PC-relative instruction as the absolute address
  `.int64 a`, and Kraken reads a literal target `.int64 r` as the offset `r` from the instruction's
  address. `relativize pc` turns the first into the second.
- `Instr.interp`, Kraken's semantics of one instruction.
- Code and data are separate, as in `Elf.Arm.ByteMachine`.

`Encodes` is a relation, so a step is stated over every instruction the word encodes. A step also
needs the word to encode an instruction: a state whose word encodes none has no step, and a run
from it reaches a postcondition only if it is already there.
-/

namespace NativeRustcArm.EncMachine

open NativeRustcArm.Encoding NativeRustcArm.ByteMachine

@[expose] public section

/-- One step of the machine from `s` reaches `post`: there is a word at the program counter, it
encodes an instruction, and every outcome of every instruction it encodes, run with Kraken's
`Instr.interp` over the four bytes it occupies, satisfies `post` over the same code memory. -/
def step1 (s : State) (post : @Post State) : Prop :=
  ∃ w, fetch s.code (pcAddr s.cpu.pc) = some w ∧
    (∃ i, Encodes (pcAddr s.cpu.pc) w i) ∧
    ∀ i, Encodes (pcAddr s.cpu.pc) w i →
      (@Instr.interp noLabels (relativize (pcAddr s.cpu.pc) i) s.cpu.data
        ⟨s.cpu.pc, s.cpu.pc + 4⟩ (fun d => .done ⟨d, s.cpu.pc + 4⟩) (fun a d => .done ⟨d, a⟩)).All
        (fun m => post ⟨s.code, m⟩)

/-- Every run of the machine from `s` reaches a state in `post`. -/
def Run (post : @Post State) (s : State) : Prop := Eventually step1 post s

end

end NativeRustcArm.EncMachine
