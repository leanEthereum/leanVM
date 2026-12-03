/-
  Rv64mcFaithful.ProofF.Keccak.LaneWeights.Defs

  **The contract of `try_from_fn` with `verify_layer`'s closure 4**
  (`GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d`, 228 instructions):
  `core::array::from_fn(|lane| eq_lane[lane] + beta * (shifted(4) + beta * shifted(3)))`, the 25 lane weights of
  `Model.nextWeightsRust` (the legacy `Spec.Keccak.LaneWeights.laneWeights`, reused). The array's slot (`sret`, 400
  bytes) in `a0`, `eq_lane` as a slice `(a1, a2)`, `beta`'s limbs in `a3`, `a4`.

  The Rust panics (`panic_bounds_check`) where a lane or a shifted lane is past the slice, that is where it has fewer
  than 25 elements. `Pre` excludes that (`25 ≤ eqLane.length`): `verify_layer`'s `eq_lane` is `eq_kernel` of 5
  coordinates, 32 elements. So the contract has no stop. The slot is 8-aligned and writable by the callee (`DstOk`:
  the caller's stack or the heap); the slice is `ESliceH` (track F's, `Shared/Contracts/Multilinear.lean`). The slice
  may overlap the slot: every element is read before the slot is written (the weights are built in the callee's frame
  and copied by `memcpy` last).

  ## Main definitions

  * `LaneWeightsPre`, `LaneWeightsPost`, `LaneWeightsOut`, `LaneWeightsC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mc.Spec.Keccak.LaneWeights

namespace Rv64mc.ProofF.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (ESliceH)
open Rv64mc.ProofF.Shared (DstOk)
open Rv64mc.Spec.Keccak.LaneWeights (laneWeights)

/-- The slot (`a0`) 8-aligned and writable, `eq_lane` at `(a1, a2)` with at least 25 elements, `beta` in `a3`, `a4`. -/
def LaneWeightsPre (env : EnvH) (eqLane : List E) (beta : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ DstOk env (regs .x2) (regs .x10) 400 ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) eqLane m ∧ 25 ≤ eqLane.length ∧
    regs .x13 = (Model.limbs beta).1 ∧ regs .x14 = (Model.limbs beta).2

/-- The slot holds the 25 lane weights' limbs. -/
def LaneWeightsPost (eqLane : List E) (beta : E) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  EListAt m' (regs .x10) ((laneWeights eqLane beta).map Model.limbs)

/-- What it writes besides its stack: the slot's 400 bytes. -/
def LaneWeightsOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 400

/-- **`try_from_fn` with `verify_layer`'s closure 4**: from `LaneWeightsPre`, the slot holds the lane weights; it
writes its stack and the slot, and never stops. -/
def LaneWeightsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ eqLane beta, HoldsTH env p i need (LaneWeightsPre env eqLane beta) (LaneWeightsPost eqLane beta)
    (fun regs m a => StackW env (regs .x2) (LaneWeightsOut regs m) a)

end Rv64mc.ProofF.Keccak.LaneWeights
