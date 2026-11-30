/-
  Rv64mc.Final.MainSpecW

  The contract of the guest's `main(len)` that the hybrid route's end theorems take (`campaign/scope-mainspec.md`
  2.4): `MainSpec` with `Windows` at the stack pointer added to the precondition, which `_start` gives `main` at
  `stackTop` on a loaded image (`Final/StartW.lean`). It lets `main`'s partial proof use its callees' total contracts
  (`HoldsT.holds_abort_code`, `HoldsT.holds_and`). The postcondition is `MainPost`: a return with `a0 = 0` read an
  input that decodes to an accepted proof, on every input up to `MainPre`'s `inputCapacity`. `main`'s functional proof
  establishes it only for inputs of fewer than `maxInputWords` words (`walk`'s functional contract asks the heap
  budget `CtxB`, which `main` provides only there), as `MainSpecWR` (`Final/MainSpecWR.lean`), which the headline
  theorems need.

  ## Main definitions

  * `MainSpecW`

  ## Main results

  * `MainSpec.mainSpecW`
-/

import Rv64mc.Final.MainSpec
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **`main`'s windowed contract**, for every input: `MainSpec`'s, with `Windows` at the stack pointer. -/
def MainSpecW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ words, Holds env p i need (fun regs m => MainPre env words regs m ∧ Windows env (regs .x2) m) (MainPost words)

/-- `MainSpec` implies `MainSpecW`: its precondition is weaker. -/
theorem MainSpec.mainSpecW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MainSpec env p i need) :
    MainSpecW env p i need :=
  fun words => (h words).windowed

end Rv64mc

/-- info: 'Rv64mc.MainSpec.mainSpecW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainSpec.mainSpecW
