/-
  Rv64mc.Proof.Keccak.LaneWeightsImage

  **`try_from_fn` with `verify_layer`'s closure 4 of the faithful image meets `LaneWeightsC`**, for every `need` at
  least its own `Gen.Needs` value, from environment facts only: its callees `clmul` and `memcpy` are proved at the
  image on the faithful base (`Field.Clmul.total_image`, `Mem.Closure.memcpy_image`), from `clmul`'s class mask
  (`ClassMaskData`); the division's constant `⌈2^64 / 5⌉` in the static data (`DivFiveData`).

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Keccak.Data
import Rv64mc.Proof.Keccak.LaneWeights
import Rv64mc.Gen.Needs
import Rv64mc.Proof.Field.Clmul
import Rv64mc.Proof.Mem.Closure

namespace Rv64mc.Proof.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift

/-- **`try_from_fn` with `verify_layer`'s closure 4 of the faithful image meets `LaneWeightsC`.** -/
theorem total_image (env : EnvH) (hcm : ClassMaskData env) (hd : DivFiveData env)
    {need : Nat} (hn : Gen.Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d ≤ need) :
    LaneWeightsC env (liftProg Gen.fns) Gen.Idx.Core.Array.TryFromFnNeverShortCircuHc949fc7d need :=
  total Gen.Core.Array.TryFromFnNeverShortCircuHc949fc7d.tmpl_eq Gen.Core.Array.TryFromFnNeverShortCircuHc949fc7d.wf
    (Field.Clmul.total_image env hcm le_rfl) (Mem.Closure.memcpy_image env le_rfl) hd
    (by simp only [Gen.Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d] at hn; omega)
    (by simp only [Gen.Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d] at hn; omega)

end Rv64mc.Proof.Keccak.LaneWeights

/--
info: 'Rv64mc.Proof.Keccak.LaneWeights.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.LaneWeights.total_image
