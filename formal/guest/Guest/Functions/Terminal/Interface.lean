/-
  Guest.Functions.Terminal.Interface

  `InterfaceP.lean`'s statements at the guest's `coreProgram`.
-/

module

public import Guest.CoreData
public import Guest.Functions.Terminal.InterfaceP

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `check_opening_terminal_SpecP` at the guest's `coreProgram`. -/
abbrev check_opening_terminal_Spec (rd : Reader) : Prop := check_opening_terminal_SpecP coreProgram rd

end
end LeanVM.Guest.Functions.VerifySub
