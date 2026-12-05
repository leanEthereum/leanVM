/-
  LeanVM.Guest.B1.Fs.EchoRound

  B1 for `opening_echo_round` at the guest's `coreProgram`: `EchoRoundP.lean` instantiated.
-/

module

public import LeanVM.Guest.B1.Fs.EchoRoundP
public import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.Data.NameStrings

namespace LeanVM.Guest.B1

open LeanVM.Guest.Core

@[expose] public section

/-- `opening_echo_round`'s core IR is its meaning. -/
abbrev opening_echo_round_Spec : Prop := opening_echo_round_SpecP coreProgram

theorem find_opening_echo_round : coreProgram.find? fn_idx% «opening_echo_round» = some
    fn% «opening_echo_round» :=
  coreProgram_find?_at (j := idx% «opening_echo_round») rfl

instance finds_opening_echo_round :
    Finds coreProgram fn_idx% «opening_echo_round» Fn.«opening_echo_round».core :=
  ⟨find_opening_echo_round⟩

/-- **`opening_echo_round`'s core IR is its meaning.** -/
theorem opening_echo_round_holds : opening_echo_round_Spec := opening_echo_round_holdsP coreProgram

end
end LeanVM.Guest.B1
