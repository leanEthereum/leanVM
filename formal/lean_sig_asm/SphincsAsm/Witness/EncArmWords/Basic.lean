module

public import Elf.Arm.Encoding
public import Elf.Arm.ByteMachine
public import SphincsAsm.Witness.BytesArm.Layout

/-!
# Each instruction word of the linked file against a constructor of `Encodes`

`SphincsAsm.Witness.EncArm` gets the instruction each word encodes from the decoder and
`decodeArmWord_sound`. The files `F<n>P<m>` beside this one do not use the decoder: for every
instruction word of the nine functions they name the constructor of `Encodes` and its parameters,
and the Lean kernel checks, for each word (`WordOk`),

- that it is the word the file has at that place (`readU32LE`),
- the constructor's hypotheses on it, which gives the instruction it encodes, and
- that `armInstrMatches` accepts that instruction for the instruction the proved program has there.

The constructor and its parameters come from `enc-dump` through `run/enc_objdump_arm.py`; they are
a hint, and the kernel checks what they claim.
-/

@[expose] public section

namespace SphincsAsm.Witness.EncArmWords

open NativeRustc.Binary.Elf64 NativeRustc.Binary.Arm
open NativeRustc NativeRustcArm NativeRustcArm.Encoding
open SphincsAsm.Witness.BytesArm

/-- The instructions of a program, in order. -/
def instrs (prog : Program) : List Instr :=
  prog.filterMap fun d => match d with
    | .instr e => some e
    | _ => none

/-- `armInstrMatches` accepts `dec`, at `pc`, for instruction `k` of `prog`, under the label table
of the layout, with no label left unresolved. -/
def matchesAt (prog : Program) (k : Nat) (dec : Instr) (pc : Nat) : Bool :=
  match (instrs prog)[k]? with
  | some e => armInstrMatches e dec pc lk (fun _ => false)
  | none => false

/-- Word `k` of `bytes` is `w`, and `w` at `pc` encodes an instruction that `armInstrMatches`
accepts for instruction `k` of `prog`. -/
def WordOk (bytes : ByteArray) (prog : Program) (k pc : Nat) (w : UInt32) : Prop :=
  readU32LE bytes (4 * k) = some w ∧ ∃ dec, Encodes pc w dec ∧ matchesAt prog k dec pc = true

/-- A hypothesis of a constructor of `Encodes` on a literal word: decided by evaluation, with the
value of a logical immediate read off the fourth part of `LogicalImm`. -/
macro "enc_check" : tactic =>
  `(tactic| first | decide | exact ⟨by decide, by decide, by decide, rfl⟩)

/-- `WordOk` from the constructor of `Encodes` that `c` applies. -/
macro "word_ok " "(" c:tactic ")" : tactic =>
  `(tactic| exact ⟨by decide +kernel, _, by ($c:tactic) <;> enc_check, by decide +kernel⟩)

end SphincsAsm.Witness.EncArmWords
