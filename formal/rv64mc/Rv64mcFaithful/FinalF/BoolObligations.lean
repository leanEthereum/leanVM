/-
  Rv64mcFaithful.FinalF.BoolObligations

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

import Rv64mcFaithful.FinalF.Env
import Rv64mcFaithful.ProofF.Walk.Obligations.Bool
import Rv64mcFaithful.ProofF.Walk.Obligations.NoFail
import Rv64mcFaithful.ProofF.Walk.Obligations.WalkBudget
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Obligations.VbbPLe
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Obligations.TsPLe
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Obligations.VkPLe
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Obligations.RingPLe
import Rv64mcFaithful.ProofF.Whir.StackedOpening.Obligations.VsoPLe

namespace Rv64mc.FinalF

open RiscvZkvm.Rv64 Rv64mc.ProofF.Main Rv64mc.ProofF.Walk.Obligations

/-- **`walk`'s budget obligation**: every owed bound of `walkP`, from its owners' proofs. -/
theorem walkBudget : WalkBudgetObligation :=
  ⟨Rv64mc.ProofF.Bus.VerifyBusBalance.Obligations.vbbPLe, Rv64mc.ProofF.Bus.TableSumcheck.Obligations.tsPLe,
    Rv64mc.ProofF.Keccak.VerifyKeccak.Obligations.vkPLe, Rv64mc.ProofF.Keccak.VerifyKeccak.Obligations.ringPLe,
    Rv64mc.ProofF.Whir.StackedOpening.Obligations.vsoPLe, Rv64mc.ProofF.Walk.walkOwnPLe,
    Rv64mc.ProofF.Walk.walkShapes⟩

/-- **`main` stops only on an input that does not decode**, with `a0 = 2`, on an input of fewer than `2^24` words. -/
theorem mainStopC_bool {words : List Word} (hlen : words.length < 2 ^ 24) {regs : Reg → Word} {m : MachineState}
    {r' : Reg → Word} {m' : MachineState} (h : MainStopC envF words regs m r' m') :
    r' .x10 = 2 ∧ decodeInput words = none := by
  rcases h with h | h
  · exact mainStopH_stopB (envF_alloc ▸ AllocEnv.image_guest) hlen h
  · exact absurd h (not_walkStopAt NoFail.walkNoFail walkBudget hlen)

end Rv64mc.FinalF

/-- info: 'Rv64mc.FinalF.walkBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.walkBudget

/-- info: 'Rv64mc.FinalF.mainStopC_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.mainStopC_bool
