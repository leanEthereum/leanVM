/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInGoal

  **Part B33 of `verify_bus_balance` as `TotalOfParts`' goal** (wave B2), labels 2930 to 3013: the head and the
  block's form allocated (`Vx.in_head`), the coordinate loop building it (`Vx.in_block`), the exit to `AsForm`
  (`Vx.in_exit`), the callees' contracts taken from `Callees`.

  ## Main results

  * `goalB33`: `GoalB33`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TotalOfParts
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInExit

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn

open Rv64mc.ProofF.Bus.VerifyBusBalance

/-- **Part B33** (labels 2930 to 3013): from `BInv j` to `AsForm`, with the callees' contracts from `Callees`. -/
theorem goalB33 : GoalB33 := by
  intro env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 V hC _ bL wb bp bm bk bb B tb fp0 fp1 bfs bt k fs
    ts S j live regs m bfm fj pr h hk
  obtain ⟨_, hAS, hnA⟩ := hC.addScaled
  exact Vx.in_head V hC.aff hC.halt hC.panicBoundsCheck j live regs m bfm fj pr h fun live' regs' m' bfb b hb =>
    Vx.in_block V hAS hnA hC.panicBoundsCheck hb fun live'' regs'' m'' bfb' hf =>
      Vx.in_exit V hf (hk · · · · · ·)

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn.goalB33' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms goalB33

end Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn
