/-
  Guest.Functions.Tables.Interface

  `InterfaceP.lean`'s statements at the guest's `coreProgram`.
-/

module

public import Guest.CoreData
public import Guest.Functions.Tables.InterfaceP

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `padding_weight_SpecP` at the guest's `coreProgram`. -/
abbrev padding_weight_Spec : Prop := padding_weight_SpecP coreProgram

/-- `padding_weight_complete_SpecP` at the guest's `coreProgram`. -/
abbrev padding_weight_complete_Spec : Prop := padding_weight_complete_SpecP coreProgram

/-- `verify_tables_SpecP` at the guest's `coreProgram`. -/
abbrev verify_tables_Spec (bytecode : List K) (rd : Reader) : Prop := verify_tables_SpecP coreProgram bytecode rd

end
end LeanVM.Guest.Functions.Tables
