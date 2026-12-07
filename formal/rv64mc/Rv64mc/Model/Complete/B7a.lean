module

public import Rv64mc.Model.Complete.Goals

/-!
# Completeness, step 7a: the ring switch

`ring_switch`'s mirror returns wherever the statement's `ringSwitch` runs: a grind, sixteen
samples and pure arithmetic, with no Rust-only failure point.

* `ringSwitchComp : RingSwitchCompGoal`.
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

@[expose] public section

/-- **Step 7a is complete**: `ring_switch` returns wherever `ringSwitch` runs. -/
theorem ringSwitchComp : RingSwitchCompGoal := fun point s ↦ by
  unfold ringSwitchRust LeanVM.Protocol.Verifier.ringSwitch
  exact Comp.bindEq (Comp.grindCheck _) (Sim.grindCheck _) fun _ ↦
    Comp.bindEq (Comp.samples _) (Sim.samples _) fun _ ↦ Comp.pure _ _

end

/-- info: 'Rv64mc.Model.ringSwitchComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ringSwitchComp

end Rv64mc.Model
