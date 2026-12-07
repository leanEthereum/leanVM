/-
  Rv64mc.Final.BoolObligations

  **What `BoolVerdict` and `CompleteVerdict` need of `walk` at the faithful image, closed.** `walk` does not panic on
  a bytecode `Bytecode::new` made (`NoFail.walkNoFail`) and needs at most `verifyBound` (`walkBudget`, the owners'
  bounds `vbbPLe`, `tsPLe`, `vkPLe`, `ringPLe`, `vsoPLe` and E's `walkOwnPLe`, `walkShapes`), so on an input of fewer
  than `2^24` words `walk`'s stop (`WalkStopAt`) cannot fire, and `main`'s own stop (`MainStopH`) is an abort on an
  input that does not decode (`mainStopC_bool`).

  A `BoolVerdict` obligation module: `Bool.lean` and `Complete.lean` import it; no `SafeVerdict` module does, and it
  imports no `CompleteVerdict` module.

  ## Main results

  * `walkBudget`: `walk`'s budget obligation
  * `mainStopC_bool`: on an input below `2^24` words, `main` stops only with `a0 = 2` on an input that does not decode
-/

import Rv64mc.Final.Env
import Rv64mc.Proof.Walk.Obligations.Bool
import Rv64mc.Proof.Walk.Obligations.NoFail
import Rv64mc.Proof.Walk.Obligations.WalkBudget
import Rv64mc.Proof.Bus.VerifyBusBalance.Obligations.VbbPLe
import Rv64mc.Proof.Bus.TableSumcheck.Obligations.TsPLe
import Rv64mc.Proof.Keccak.VerifyKeccak.Obligations.VkPLe
import Rv64mc.Proof.Keccak.VerifyKeccak.Obligations.RingPLe
import Rv64mc.Proof.Whir.StackedOpening.Obligations.VsoPLe

namespace Rv64mc.Final

open RiscvZkvm.Rv64 Rv64mc.Proof.Main Rv64mc.Proof.Walk.Obligations

/-- **`walk`'s budget obligation**: every owed bound of `walkP`, from its owners' proofs. -/
theorem walkBudget : WalkBudgetObligation :=
  ⟨Rv64mc.Proof.Bus.VerifyBusBalance.Obligations.vbbPLe, Rv64mc.Proof.Bus.TableSumcheck.Obligations.tsPLe,
    Rv64mc.Proof.Keccak.VerifyKeccak.Obligations.vkPLe, Rv64mc.Proof.Keccak.VerifyKeccak.Obligations.ringPLe,
    Rv64mc.Proof.Whir.StackedOpening.Obligations.vsoPLe, Rv64mc.Proof.Walk.walkOwnPLe,
    Rv64mc.Proof.Walk.walkShapes⟩

/-- **`main` stops only on an input that does not decode**, with `a0 = 2`, on an input of fewer than `2^24` words. -/
theorem mainStopC_bool {words : List Word} (hlen : words.length < 2 ^ 24) {regs : Reg → Word} {m : MachineState}
    {r' : Reg → Word} {m' : MachineState} (h : MainStopC envF words regs m r' m') :
    r' .x10 = 2 ∧ decodeInput words = none := by
  rcases h with h | h
  · exact mainStopH_stopB (envF_alloc ▸ AllocEnv.image_guest) hlen h
  · exact absurd h (not_walkStopAt NoFail.walkNoFail walkBudget hlen)

end Rv64mc.Final

/-- info: 'Rv64mc.Final.walkBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.Final.walkBudget

/-- info: 'Rv64mc.Final.mainStopC_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.Final.mainStopC_bool
