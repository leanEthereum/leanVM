/-
  Rv64mcFaithful.FinalF.Run

  **The loaded faithful image halts at a verdict `main`'s contract allows.** `main`'s contract at the image's
  environment (`mainC_envF`) and `_start`'s totality (`halts_of_mainH`) give, on every input of fewer than `2^24`
  words loaded beside `GenF.image`, a run of the statement's `step` to the halting `ECALL` whose `a0` is a return of
  `main` (`0` or `1`, and `0` exactly where `MainAcc`) or one of its stops (`MainStopC`). Neutral: each verdict
  (`Safe.lean`, `Bool.lean`, `Complete.lean`) chooses what it reads of the stop. Every stop has `a0 = 2`
  (`mainStopC_two`).

  ## Main results

  * `maxInputWords_le`: the trusted statement's bound is at most `2^24`
  * `mainStopC_two`: every stop of `main` has `a0 = 2`
  * `halts_of_mainC`: a halting run with `a0` in any `V` that `main`'s returns and stops meet
-/

import Rv64mcFaithful.FinalF.EnvFacts
import Rv64mcFaithful.FinalF.Start

namespace Rv64mc.FinalF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.ProofF.Main

/-- The trusted statement's bound is within the faithful theorems' `2^24`. -/
theorem maxInputWords_le : maxInputWords ≤ 2 ^ 24 := by
  unfold maxInputWords; decide

/-- **Every stop of `main` has `a0 = 2`.** -/
theorem mainStopC_two {env : EnvH} {words : List Word} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} (h : MainStopC env words regs m r' m') : r' .x10 = 2 := by
  rcases h with (h | h) | h
  · exact h.1
  · exact h.1
  · exact h.1

/-- **The loaded faithful image halts with `a0` in `V`** on an input of fewer than `2^24` words, where `V` holds of
`main`'s returns (`0` or `1`, `0` exactly where `MainAcc`) and of `a0` at each of its stops. -/
theorem halts_of_mainC {words : List Word} {s : MachineState} (hlen : words.length < 2 ^ 24)
    (hl : Loaded GenF.image words s) {V : Word → Prop}
    (hPV : ∀ v : Word, (v = 0 ∨ v = 1) → (v = 0 ↔ MainAcc words) → V v)
    (hSV : ∀ regs m r' m', MainStopC envF words regs m r' m' → V (r' .x10)) :
    ∃ n v, Halts s n v ∧ V v :=
  halts_of_mainH (fun _ h => envF_static h) (fun _ hc => envF_windows hc) envF_stack
    (fun _ _ _ _ hp => hPV _ hp.1 hp.2) hSV (mainC_envF envF_alloc words hlen) hl

/-- info: 'Rv64mc.FinalF.halts_of_mainC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms halts_of_mainC

end Rv64mc.FinalF
