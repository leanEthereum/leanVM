/-
  LeanVM.Guest.Compiled.Cpl.DataFacts

  What the kernel reads off the statement's data alone: the offsets of the bytecode, and the shape of the advice.
-/

module

public import LeanVM.Guest.Compiled.Cpl.HintsAt
public import Spec.Data.AdviceHints
import all Spec.Data.AdviceHints
import all Spec.Data.AdviceHints00
public import LeanVM.Guest.Data.Functions
import all LeanVM.Guest.Data.Functions
import all Spec.Data.Bytecode
import all Spec.Data.Bytecode00
import all Spec.Data.Bytecode01
import all Spec.Data.Bytecode02
import all Spec.Data.Bytecode03
import all Spec.Data.Bytecode04
import all Spec.Data.Bytecode05
import all Spec.Data.Bytecode06
import all Spec.Data.Bytecode07
import all Spec.Data.Bytecode08
import all Spec.Data.Bytecode09
import all Spec.Data.Bytecode10
import all Spec.Data.Bytecode11
import all Spec.Data.Bytecode12
import all Spec.Data.Bytecode13
import all Spec.Data.Bytecode14
import all Spec.Data.Bytecode15
import all Spec.Data.Bytecode16
import all Spec.Data.Bytecode17
import all Spec.Data.Bytecode18
import all Spec.Data.Bytecode19
import all Spec.Data.Bytecode20
import all Spec.Data.Bytecode21
import all Spec.Data.Bytecode22
import all Spec.Data.Bytecode23
import all Spec.Data.Bytecode24
import all Spec.Data.Bytecode25
import all Spec.Data.Bytecode26

/-!
# Facts of the statement's data

`guest_offsetsAll`: every frame offset of the statement's bytecode fits an instruction's field. `advice_mainFrame`,
`advice_tables`, `advice_length`: the advice's main frame is the layout's, `__jump_tables` holds no hint, and the advice
has an entry for each function. None of them speaks of a placed function.
-/

set_option Elab.async false

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled.GuestPiece

@[expose] public section

set_option maxRecDepth 100000 in
/-- **The bytecode's frame offsets fit.** -/
theorem guest_offsetsAll : OffsetsAll := by
  unfold OffsetsAll
  decide +kernel

theorem advice_mainFrame : layG.frame.getD 1 0 = Data.adviceMainFrame := by decide +kernel

/-- The jump tables hold no hint. -/
theorem advice_tables : (Data.adviceFns.getD 0 default).2.2.isEmpty = true := by decide +kernel

theorem advice_length : Data.adviceFns.length = guestTraced.length + 1 := by decide +kernel

end
end LeanVM.Guest.Compiled.Cpl
