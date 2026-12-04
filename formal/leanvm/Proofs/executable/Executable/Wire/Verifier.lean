module

public import Executable.Statement.ExecutableVerifier
public import Zkvm.Facts.Verifier
public import Zkvm.FiatShamir.WithHashBridge

/-!
# The deployed verifier on a proof's files

`verifyWire_sound_holds` proves `Executable.Statement.Theorems.verifyWire_sound`: what
`LeanVM.verifyWire` (`Executable/Statement/ExecutableVerifier.lean`) accepts decodes, and leanVM's
verifier accepts it, by the definition's cases.

`verifyWire_eq` is the form `leanvm-verify` compiles (`cli/LeanvmVerify.lean`, `@[csimp]`): the
bytecode's words and the public input's digest as read, the program decoded only to check that it
is one, and the deployed verifier `verify` (`Zkvm/Facts/Verifier.lean`) on the words, which are the
program's (`bytecodeWords_of_decodeProgram`), and on the digest, which is the public input's
(`publicInputDigest_ofDigest`): leanVM's verifier over Keccak-f[1600] is `verify`
(`leanVmVerifier_keccakF1600`, by the hash bridges of `Zkvm/FiatShamir/WithHashBridge.lean`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol LeanVM.Protocol.Verifier Common
  Common.Parameters Common.KeccakHash Iop

/-- What `verifyWire` accepts decodes to a program, a public input and a proof that leanVM's
verifier over Keccak-f[1600] accepts. -/
theorem verifyWire_sound_holds (bytecode publicInput proofBytes : List UInt8)
    (h : verifyWire bytecode publicInput proofBytes = true) :
    ∃ (program : LeanIsaProgram) (input : PublicInput) (proof : Proof),
      decodeBytecode bytecode = some program ∧ decodeInput publicInput = some input ∧
      Id.run (Proof.fromBytes (m := Id) keccakF1600 proofBytes) = some proof ∧
      Id.run (leanVmArgument.verifier (m := Id) keccakF1600 (program, input) proof) = true := by
  revert h
  unfold verifyWire
  cases decodeBytecode bytecode with
  | none => exact fun h ↦ absurd h Bool.false_ne_true
  | some program =>
    cases decodeInput publicInput with
    | none => exact fun h ↦ absurd h Bool.false_ne_true
    | some input =>
      cases Id.run (Proof.fromBytes (m := Id) keccakF1600 proofBytes) with
      | none => exact fun h ↦ absurd h Bool.false_ne_true
      | some proof => exact fun h ↦ ⟨program, input, proof, rfl, rfl, rfl, h⟩

/-- The public input's digest of the public input of a digest is the digest. -/
theorem publicInputDigest_ofDigest (d : Digest256) :
    publicInputDigest (PublicInput.ofDigest d) = d := by
  refine Vector.ext fun i hi ↦ ?_
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, h => exact absurd h (by omega)

/-- A program decoded from a table is the program whose table it is. -/
theorem bytecodeWords_of_decodeProgram {words : Array K} {program : LeanIsaProgram}
    (h : decodeProgram words = .ok program) : bytecodeWords program = words.toList := by
  unfold decodeProgram at h
  split at h
  · split at h
    · cases h
      simpa using congrArg Array.toList ‹(bytecodeWords _).toArray = words›
    · cases h
  · cases h

/-- **leanVM's verifier over Keccak-f[1600] is the deployed verifier** `verify` on the program's
words and the public input's digest. -/
theorem leanVmVerifier_keccakF1600 (program : LeanIsaProgram) (input : PublicInput)
    (proof : Proof) :
    Id.run (leanVmArgument.verifier (m := Id) keccakF1600 (program, input) proof) =
      verify (bytecodeWords program) (publicInputDigest input) proof := by
  show Id.run (verifyWith (m := Id) keccakF1600 (bytecodeWords program) (publicInputDigest input)
    proof) = _
  rw [verifyWith_eq_withHash, Snark.keccak256With_keccakF1600]
  rfl

/-- **`verifyWire`, as `leanvm-verify` compiles it**: the files' words, digest and proof as read,
the words checked to be a program's table, and `verify` on them. -/
theorem verifyWire_eq (bytecode publicInput proof : List UInt8) :
    verifyWire bytecode publicInput proof =
      match decodeWords bytecode, decodeDigest publicInput,
          Id.run (Proof.fromBytes (m := Id) keccakF1600 proof) with
      | some words, some digest, some π =>
        match decodeProgram words.toArray with
        | .ok _ => verify words digest π
        | .error _ => false
      | _, _, _ => false := by
  unfold verifyWire decodeBytecode decodeInput
  cases decodeWords bytecode with
  | none => rfl
  | some words =>
    dsimp only [Option.bind]
    cases decodeDigest publicInput with
    | none => cases decodeProgram words.toArray <;> rfl
    | some digest =>
      cases Id.run (Proof.fromBytes (m := Id) keccakF1600 proof) with
      | none => cases decodeProgram words.toArray <;> rfl
      | some π =>
        show (match (decodeProgram words.toArray).toOption, some (PublicInput.ofDigest digest),
            some π with
          | some program, some input, some proof =>
            Id.run (leanVmArgument.verifier (m := Id) keccakF1600 (program, input) proof)
          | _, _, _ => false) =
          match decodeProgram words.toArray with
          | .ok _ => verify words digest π
          | .error _ => false
        cases hp : decodeProgram words.toArray with
        | error e => rfl
        | ok p =>
          show Id.run (leanVmArgument.verifier (m := Id) keccakF1600
            (p, PublicInput.ofDigest digest) π) = verify words digest π
          rw [leanVmVerifier_keccakF1600, publicInputDigest_ofDigest,
            bytecodeWords_of_decodeProgram hp]

end LeanVM

end
