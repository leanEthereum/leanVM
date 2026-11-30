/-
  Zkvm.EndToEnd.Argument

  leanVM as a Fiat-Shamir argument (`Snark/Statement/Compiler/Snark.lean`): its statements, the
  seeding of the sponge from a statement, and its verifier program.
-/

module

public import Snark.Compiler.FiatShamir.Defs
public import Zkvm.Statement.LeanVm
public import Zkvm.Verifier.Cost
public import Zkvm.EndToEnd.Front.LayoutInstance
public import Zkvm.EndToEnd.Complete.Public
public import Snark.FiatShamir.Compile.Rom.Encoding
public import Zkvm.FiatShamir.Rpm.Cost
public import Zkvm.Extraction.Defs

/-!
# leanVM as a Fiat-Shamir argument

A statement is a program and a public input (`ProgramAndInput`). Its seeding (`leanVmSeeding`)
hashes the version tag then the bytecode's words to the IV and absorbs the public input's digest
beside it; the two name the statement, the bytecode's words naming the program
(`bytecodeWords_injective`) and the digest the public input (`publicDigest_injective`), and the
preimage has at most `9 + 2^37` bytes (`versionTag_length`, `bytecode_length`). Its program is
leanVM's verifier program (`leanVmArgument`).

The argument's verifier, seeding and completeness experiment are the statement's
(`leanVmArgument_verifier`, `leanVmSeeding_toSeed`, `leanVmArgument_completenessExperiment`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compiler LeanVM.Protocol.KeccakHash

/-- **The seeding of leanVM's sponge**: the IV's preimage is the version tag then the bytecode's
words, the public digest the public input's. -/
def leanVmSeeding : Seeding ProgramAndInput where
  ivPreimage x := versionTag ++ (bytecodeWords x.1).flatMap K.toBytes
  publicDigest x := publicInputDigest x.2
  injective x x' hb hpd := by
    have hb' := List.append_cancel_left hb
    have hlen : (bytecodeWords x.1).length = (bytecodeWords x'.1).length := by
      have := congrArg List.length hb'
      rw [Rpm.flatMap_kBytes_length, Rpm.flatMap_kBytes_length] at this
      omega
    exact Prod.ext (EndToEnd.Front.bytecodeWords_injective (Rom.flatMap_kBytes_inj hlen hb'))
      (EndToEnd.Complete.publicDigest_injective hpd)
  short x := by
    rw [List.length_append, Rpm.versionTag_length]
    have := Rpm.bytecode_length x.1
    omega

/-- **leanVM as a Fiat-Shamir argument**: its statements, its seeding, and leanVM's verifier
program of the statement's bytecode and public digest. -/
def leanVmArgument : Argument :=
  ⟨ProgramAndInput, leanVmSeeding, fun x ↦
    leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2)⟩

/-- The argument's verifier is leanVM's. -/
theorem leanVmArgument_verifier {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    leanVmArgument.verifier π (prog, input) proof = leanVmVerifier π prog input proof :=
  rfl

/-- The argument's seeding is leanVM's seed of the random-oracle theorem. -/
theorem leanVmSeeding_toSeed (prog : LeanIsaProgram) (input : PublicInput) :
    leanVmSeeding.toSeed (prog, input) =
      leanVmSeed (bytecodeWords prog) (publicInputDigest input) :=
  rfl

/-- The argument's completeness experiment for a prover's script is the statement's. -/
theorem leanVmArgument_completenessExperiment (P : ProverScript) (prog : LeanIsaProgram)
    (input : PublicInput) (t : Execution prog) (ρ fuel : ℕ) :
    leanVmArgument.completenessExperiment (P prog input t ρ) (prog, input) fuel =
      completenessExperiment prog input (runProver P Common.queryPermutation prog input t ρ fuel) :=
  rfl

end LeanVM

end
