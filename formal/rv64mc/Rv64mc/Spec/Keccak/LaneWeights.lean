/-
  Rv64mc.Spec.Keccak.LaneWeights

  The contract of `core::array::try_from_fn` as the image has it: `verify_layer`'s
  `std::array::from_fn(|lane| eq_lane[lane] + beta * (shifted(4) + beta * shifted(3)))`, the 25 lane weights of
  `Model.nextWeightsRust` (`laneWeights`; `nextWeightsRust_eq` splits the model's step 5 at it). The array's slot
  (`sret`, 400 bytes) in `a0`, `eq_lane` as a slice `(a1, a2)` (pointer, length), `beta`'s limbs in `a3`, `a4`. Where
  it returns, the slot holds the weights; it panics where a lane or a shifted lane is past the slice (none is at the
  image, whose `eq_lane` has 32 elements), so the contract asks nothing of the length. `eq_lane` is owned (below
  `NEXT` or in a caller's frame): the prologue and the loop write the callee's own frame before reading it.
-/

import Rv64mc.Core.Repr
import Rv64mc.Model.KeccakGkr

namespace Rv64mc.Spec.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

/-- The 25 lane weights: `eq_lane[lane] + beta * (eq_lane[along(64 lane, 4) / 64] + beta * eq_lane[along(64 lane, 3)
    / 64])`. -/
def laneWeights (eqLane : List E) (beta : E) : List E :=
  (List.range 25).map fun lane =>
    eqLane.getD lane 0 + beta * (eqLane.getD (Model.alongRust (64 * lane) 4 / 64) 0 +
      beta * eqLane.getD (Model.alongRust (64 * lane) 3 / 64) 0)

/-- **The model's step 5 at the lane weights.** -/
theorem nextWeightsRust_eq (eqZ eqLane : List E) (beta : E) :
    Model.nextWeightsRust eqZ eqLane beta =
      (List.range 1600).map fun j => (laneWeights eqLane beta).getD (j / 64) 0 * eqZ.getD (j % 64) 0 := rfl

def Pre (env : Env) (eqLane : List E) (beta : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  env.Owned m (regs .x2) (regs .x10) 400 ∧ EListAt m (regs .x11) (eqLane.map Model.limbs) ∧
    env.Owned m (regs .x2) (regs .x11) (16 * eqLane.length) ∧
    regs .x12 = BitVec.ofNat 64 eqLane.length ∧ regs .x13 = (Model.limbs beta).1 ∧ regs .x14 = (Model.limbs beta).2

def Post (eqLane : List E) (beta : E) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) :
    Prop :=
  EListAt m' (regs .x10) ((laneWeights eqLane beta).map Model.limbs)

/-- What it writes besides its stack: the array at `sret`. -/
def Out (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop := InRange (regs .x10) 400 b

/-- **The contract of `verify_layer`'s `try_from_fn`**, function `i` of `p` with `need` bytes of stack, for every
    `eq_lane` and `beta`. -/
def spec (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ eqLane beta, Holds env p i need (Pre env eqLane beta) (Post eqLane beta) Out

end Rv64mc.Spec.Keccak.LaneWeights
