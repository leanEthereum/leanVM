/-
  Zkvm.EndToEnd.Argument

  leanVM's seeding (`Zkvm/Statement/LeanVm.lean`) is valid, as the generic Fiat-Shamir theorems
  assume (`Snark.Seeding.Valid`).
-/

module

public import Snark.Compiler.Bcs.Defs
public import Zkvm.Statement.LeanVmSpec
public import Zkvm.Statement.LeanVm
public import Zkvm.Statement.CostMachine
public import Zkvm.Statement.CompletenessChoice
public import Zkvm.Verifier.Cost
public import Zkvm.EndToEnd.Front.LayoutInstance
public import Zkvm.EndToEnd.Complete.Public
public import Snark.Rom.Encoding
public import Zkvm.FiatShamir.Rpm.Cost
public import Zkvm.Extraction.Defs

/-!
# leanVM's seeding is valid

leanVM's argument (`leanVmArgument`, `Zkvm/Statement/LeanVm.lean`) seeds its sponge by hashing the
version tag then the bytecode's words to the IV and absorbing the public input's digest beside it
(`leanVmSeeding`). The two name the statement, the bytecode's words naming the program
(`bytecodeWords_injective`) and the digest the public input (`publicDigest_injective`), and the
preimage has at most `9 + 2^37` bytes (`versionTag_length`, `bytecode_length`):
`leanVmSeeding_valid`.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Snark
  Common.Parameters
open LeanVM.Protocol.Verifier Common.KeccakHash

/-- **leanVM's seeding is valid**: the IV's preimage and the public digest name the statement, and
the preimage has at most `2^37 + 9` bytes. -/
theorem leanVmSeeding_valid : leanVmSeeding.Valid where
  injective x x' hb hpd := by
    change versionTag ++ _ = versionTag ++ _ at hb
    change publicInputDigest x.2 = publicInputDigest x'.2 at hpd
    have hb' := List.append_cancel_left hb
    have hlen : (bytecodeWords x.1).length = (bytecodeWords x'.1).length := by
      have := congrArg List.length hb'
      rw [Rpm.flatMap_kBytes_length, Rpm.flatMap_kBytes_length] at this
      omega
    exact Prod.ext (EndToEnd.Front.bytecodeWords_injective (Rom.flatMap_kBytes_inj hlen hb'))
      (EndToEnd.Complete.publicDigest_injective hpd)
  short x := by
    show (versionTag ++ (bytecodeWords x.1).flatMap K.toBytes).length ≤ _
    rw [List.length_append, Rpm.versionTag_length]
    have := Rpm.bytecode_length x.1
    omega

/-- The argument's seeding is leanVM's seed of the random-oracle theorem. -/
theorem leanVmSeeding_toSeed (prog : LeanIsaProgram) (input : PublicInput) :
    leanVmSeeding.toSeed (prog, input) =
      leanVmSeed (bytecodeWords prog) (publicInputDigest input) :=
  rfl

end LeanVM

end
