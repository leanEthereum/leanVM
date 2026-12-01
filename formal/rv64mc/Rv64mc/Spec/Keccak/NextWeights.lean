/-
  Rv64mc.Spec.Keccak.NextWeights

  The contract of `<Vec<E> as SpecFromIterNested>::from_iter` as the image has it: `verify_layer`'s
  `(s..e).map(|i| lane_weights[i / 64] * eq_z[i % 64])`. The result's slot (`sret`) in `a0`; the iterator at `a1`:
  the array's pointer (`25` elements), the `Vec<E>`'s address, `s`, `e`. Where it returns, the slot holds a new
  vector of the products (`NewVecE`); it panics where an index reaches `25 * 64` or `i % 64` is past the vector, so
  the contract asks nothing of them. At the image (`s = 0`, `e = 1600`, the array `LaneWeights.laneWeights`) the
  products are `Model.nextWeightsRust` (`products_eq`).
-/

import Rv64mc.Spec.Keccak.LaneWeights
import Rv64mc.Spec.Runtime.Vec

namespace Rv64mc.Spec.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime

/-- The products over `[s, e)`. -/
def products (ws zs : List E) (s e : Nat) : List E :=
  (List.range' s (e - s)).map fun i => ws.getD (i / 64) 0 * zs.getD (i % 64) 0

/-- **At the image's range they are the model's next weights.** -/
theorem products_eq (eqZ eqLane : List E) (beta : E) :
    products (LaneWeights.laneWeights eqLane beta) eqZ 0 1600 = Model.nextWeightsRust eqZ eqLane beta := by
  rw [LaneWeights.nextWeightsRust_eq, products, Nat.sub_zero, ← List.range_eq_range']

/-- The iterator at `it`: the array of `ws` (owned by a caller), the `Vec<E>` of `zs` (owned), `s`, `e`. -/
def IterAt (env : Env) (m : MachineState) (sp it : Word) (ws zs : List E) (s e : Nat) : Prop :=
  env.Owned m sp it 32 ∧ ws.length = 25 ∧ EListAt m (m.getMem it) (ws.map Model.limbs) ∧
    env.Owned m sp (m.getMem it) (Layouts.E.byteSize * 25) ∧
    (∃ ptr cap, VecAt EListAt m (m.getMem (it + 8#64)) ptr cap (zs.map Model.limbs) ∧
      env.Owned m sp ptr (Layouts.E.byteSize * zs.length)) ∧
    env.Owned m sp (m.getMem (it + 8#64)) Layouts.Vec.byteSize ∧
    m.getMem (it + 16#64) = BitVec.ofNat 64 s ∧ m.getMem (it + 24#64) = BitVec.ofNat 64 e ∧ s < 2 ^ 64 ∧ e < 2 ^ 64

def Pre (env : Env) (ws zs : List E) (s e : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  SretPre env regs m ∧ IterAt env m (regs .x2) (regs .x11) ws zs s e

def Post (env : Env) (ws zs : List E) (s e : Nat) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  NewVecE env m m' (regs .x10) ((products ws zs s e).map Model.limbs)

/-- **The contract of `verify_layer`'s `from_iter`**, function `i` of `p` with `need` bytes of stack, for every
    array, vector and range. -/
def spec (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws zs s e, Holds env p i need (Pre env ws zs s e) (Post env ws zs s e) SretVecOut

end Rv64mc.Spec.Keccak.NextWeights
