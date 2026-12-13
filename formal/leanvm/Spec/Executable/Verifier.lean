module

public import Spec.Zkvm.LeanVm

/-!
# The deployed verifier on a proof's files

`verifyFiles` is what `lake exe leanvm-verify` runs on a proof's three files (`cli/LeanvmVerify.lean`): the bytecode, the public input and the proof. It decodes the bytecode into the program it encodes (`decodeBytecode`: the words, `decodeWords`, then the program they are the table of, `decodeProgram`, `leanvm/Spec/Zkvm/Encoding.lean`, which accepts the tables the Rust verifier accepts, the encodings of a program) and the public input into its four lanes (`decodeInput`); anything that does not decode is rejected. The proof is its file's bytes (`Iop.Proof`). Then it runs leanVM's verifier, the argument's over Keccak-f[1600] (`leanVmArgument.verifier`, `leanvm/Spec/Zkvm/LeanVm.lean`), on them.

`Executable.Statement.Theorems.verifyFiles_sound` (`Theory/Executable/Theorems.lean`) states that its acceptance is that verifier's on what the files decode to. The driver runs it compiled from proved substitutions (`@[csimp]`).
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

/-- **The deployed verifier on a proof's files**: the program and the public input they decode to
(`decodeBytecode`, `decodeInput`), then leanVM's verifier over Keccak-f[1600] on them and the
proof's bytes; `false` if a file does not decode. -/
def verifyFiles (bytecode publicInput proof : List UInt8) : Bool :=
  match decodeBytecode bytecode, decodeInput publicInput with
  | some program, some input =>
    Id.run (leanVmArgument.verifier (m := Id) keccakF1600 (program, input) proof)
  | _, _ => false

end LeanVM

end
