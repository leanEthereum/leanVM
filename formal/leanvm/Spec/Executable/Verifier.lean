module

public import Zkvm.Statement.LeanVmSpec
public import Zkvm.Statement.Wire

/-!
# The deployed verifier on a proof's bytes

`verifyWire` is what `lake exe leanvm-verify` runs on a proof's three files (`cli/LeanvmVerify.lean`): the bytecode, the public input and the proof's wire encoding. It decodes the bytecode into the program it encodes (`decodeBytecode`: the words, `decodeWords`, then the program they are the table of, `decodeProgram`, `zkvm/Zkvm/Statement/Encoding.lean`, which accepts the tables the Rust verifier accepts, the encodings of a program), the public input into its four lanes (`decodeInput`), and the proof from its wire encoding over Keccak-f[1600] (`Proof.fromBytes`, `zkvm/Zkvm/Statement/Wire.lean`); anything that does not decode is rejected. Then it runs leanVM's verifier, the argument's over Keccak-f[1600] (`leanVmArgument.verifier`, `zkvm/Zkvm/Statement/LeanVm.lean`), on the decoded program, public input and proof.

`Executable.Statement.Theorems.verifyWire_sound` (`Theorems.lean`) states that its acceptance is that verifier's on what the files decode to. The driver runs it compiled from proved substitutions (`@[csimp]`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Semantics LeanVM.Protocol.Verifier Common Iop

/-- The program a bytecode file encodes: its words (`decodeWords`), then the program whose table
they are (`decodeProgram`); `none` if either does not decode. -/
def decodeBytecode (bytes : List UInt8) : Option LeanIsaProgram :=
  (decodeWords bytes).bind fun words ↦ (decodeProgram words.toArray).toOption

/-- The public input of a public input file: its 32 bytes, four little-endian lanes
(`decodeDigest`). -/
def decodeInput (bytes : List UInt8) : Option PublicInput :=
  (decodeDigest bytes).map PublicInput.ofDigest

/-- **The deployed verifier on a proof's files**: the program, the public input and the proof they
decode to (`decodeBytecode`, `decodeInput`, `Proof.fromBytes` over Keccak-f[1600]), then leanVM's
verifier over Keccak-f[1600] on them; `false` if a file does not decode. -/
def verifyWire (bytecode publicInput proof : List UInt8) : Bool :=
  match decodeBytecode bytecode, decodeInput publicInput,
      Id.run (Proof.fromBytes (m := Id) keccakF1600 proof) with
  | some program, some input, some proof =>
    Id.run (leanVmArgument.verifier (m := Id) keccakF1600 (program, input) proof)
  | _, _, _ => false

end LeanVM

end
