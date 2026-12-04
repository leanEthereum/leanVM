/-
  Guest.Functions.FiatShamir.TailRound

  The function level for `opening_tail_round` at the guest's `coreProgram`: `TailRoundP.lean` instantiated.
-/

module

public import Guest.Functions.FiatShamir.TailRoundP
public import Guest.Functions.Common.Find
public import Guest.Data.NameStrings

namespace LeanVM.Guest.Functions

open LeanVM.Guest.Core

@[expose] public section

/-- `opening_tail_round`'s core IR is its meaning. -/
abbrev opening_tail_round_Spec : Prop := opening_tail_round_SpecP coreProgram

theorem find_opening_tail_round : coreProgram.find? fn_idx% «opening_tail_round» = some
    fn% «opening_tail_round» :=
  coreProgram_find?_at (j := idx% «opening_tail_round») rfl

instance finds_opening_tail_round : Finds coreProgram fn_idx% «opening_tail_round» Fn.«opening_tail_round».core :=
  ⟨find_opening_tail_round⟩

/-- **`opening_tail_round`'s core IR is its meaning.** -/
theorem opening_tail_round_holds : opening_tail_round_Spec := opening_tail_round_holdsP coreProgram

end
end LeanVM.Guest.Functions
