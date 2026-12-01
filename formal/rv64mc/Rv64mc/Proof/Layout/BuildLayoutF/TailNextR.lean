/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailNextR

  The contract of `next` the placements loop uses (`NextR`) from `PlacementNextF`'s functional one: `FunF` already
  keeps the residual at the end and wherever `Model.placementRust` gives a value, which is `RKeep`.

  ## Main results

  * `rkeep_of`, `nextR_of`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailDefs
import Rv64mc.Proof.Layout.PlacementNextF

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.PlacementNextF (FunF)

/-- `FunF` keeps the residual where `RKeep` asks. -/
theorem rkeep_of {offs : List (Option (BitVec 64))} {regs : Reg → Word} {m m' : MachineState}
    (hF : FunF offs regs m m') : RKeep offs regs m m' := by
  unfold FunF at hF
  intro h
  by_cases hc : m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64)
  · exact (hF.1 hc).2.2
  · exact (hF.2 hc).2.2 (h.resolve_left hc)

/-- **`NextR` from `PlacementNextF.SpecF`.** -/
theorem nextR_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PlacementNextF.SpecF env p i need) :
    NextR env p i need :=
  fun offs => Isa.TContract.mono (h offs) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, hP, rkeep_of hP.2⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.BuildLayoutF

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutF.nextR_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutF.nextR_of
