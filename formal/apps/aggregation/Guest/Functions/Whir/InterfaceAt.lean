/-
  Guest.Functions.Whir.InterfaceAt

  `open_stacked`'s statements at the guest's `coreProgram`.
-/

module

public import Guest.Functions.Whir.InterfaceW
public import Guest.Functions.Main.Frames
public import Guest.CoreData

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript

@[expose] public section

/-- **`open_stacked` is sound with its witness `osW`** (`InterfaceW.lean`), in the guest's
`coreProgram`. -/
abbrev open_stacked_sound_w_Spec
    (osW : Reader → ℕ → ℕ → Val → FrameMap → List E × List (List Opening)) : Prop :=
  open_stacked_sound_w_SpecP coreProgram osW

end
end LeanVM.Guest.Functions.Whir
