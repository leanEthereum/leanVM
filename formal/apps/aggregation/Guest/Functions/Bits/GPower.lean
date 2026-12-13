/-
  Guest.Functions.Bits.GPower

  The function level for `g_power_of_word` at the guest's `coreProgram`: `GPowerP.lean`'s proof, instantiated.
-/

module

public import Guest.CoreRef
public import Guest.Functions.Bits.Meaning
import Guest.Functions.Bits.GPowerP
import Guest.Functions.Common.Find
public import Guest.Data.NameStrings
public import Guest.CoreFind

namespace LeanVM.Guest.Functions

open LeanVM.Guest.Core

@[expose] public section

theorem find_g_power_of_word : coreProgram.find? fn_idx% «g_power_of_word» = some fn% «g_power_of_word» :=
  coreProgram_find?_at (j := idx% «g_power_of_word») rfl

instance finds_g_power_of_word : Finds coreProgram fn_idx% «g_power_of_word» Fn.«g_power_of_word».core := ⟨find_g_power_of_word⟩

/-- **`g_power_of_word`'s core IR is its meaning.** -/
theorem g_power_of_word_holds : g_power_of_word_Spec := g_power_of_word_holdsP coreProgram

end
end LeanVM.Guest.Functions
