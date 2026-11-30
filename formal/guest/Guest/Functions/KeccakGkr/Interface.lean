/-
  Guest.Functions.KeccakGkr.Interface

  `InterfaceP.lean`'s statements at the guest's `coreProgram`.
-/

module

public import Guest.CoreData
public import Guest.Functions.KeccakGkr.InterfaceP

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `keccak_plain_rounds_SpecP` at the guest's `coreProgram`. -/
abbrev keccak_plain_rounds_Spec : Prop := keccak_plain_rounds_SpecP coreProgram

/-- `keccak_layer_SpecP` at the guest's `coreProgram`. -/
abbrev keccak_layer_Spec (rd : Reader) : Prop := keccak_layer_SpecP coreProgram rd

/-- `verify_keccak_SpecP` at the guest's `coreProgram`. -/
abbrev verify_keccak_Spec (rd : Reader) : Prop := verify_keccak_SpecP coreProgram rd

end
end LeanVM.Guest.Functions.VerifySub
