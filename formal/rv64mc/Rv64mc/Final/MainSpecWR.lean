/-
  Rv64mc.Final.MainSpecWR

  `main`'s windowed contract restricted to the inputs the headline theorems quantify over: `MainSpecW` for every
  input of fewer than `maxInputWords` words only. `SafeVerdict` and `BoolVerdict` (`EndStatement.lean`) say nothing of
  longer inputs, and `main`'s functional proof calls `verify_execution` through a contract that asks `walk`'s heap
  budget `CtxB`, which `main` provides only under `MainB`'s budget for such inputs. `MainSpecW` implies it.

  ## Main definitions

  * `MainSpecWR`

  ## Main results

  * `MainSpecW.mainSpecWR`
-/

import Rv64mc.Final.MainSpecW

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **`main`'s windowed contract on the headline's inputs**: `MainSpecW`'s, for inputs of fewer than
    `maxInputWords` words. -/
def MainSpecWR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ words, words.length < maxInputWords →
    Holds env p i need (fun regs m => MainPre env words regs m ∧ Windows env (regs .x2) m) (MainPost words)

/-- `MainSpecW` implies `MainSpecWR`. -/
theorem MainSpecW.mainSpecWR {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MainSpecW env p i need) :
    MainSpecWR env p i need :=
  fun words _ => h words

end Rv64mc

/-- info: 'Rv64mc.MainSpecW.mainSpecWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainSpecW.mainSpecWR
