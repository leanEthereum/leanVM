/-
  Rv64mcFaithful.ProofF.Keccak.LaneWeightsImage

  **`try_from_fn` with `verify_layer`'s closure 4 of the faithful image meets `LaneWeightsC`**, for every `need` at
  least its own `GenF.Needs` value, from environment facts only: its callees `clmul` and `memcpy` are proved at the
  image on the faithful base (`Field.Clmul.total_image`, `Mem.Closure.memcpy_image`), from `clmul`'s class mask
  (`ClassMaskData`); the division's constant `⌈2^64 / 5⌉` in the static data (`DivFiveData`).

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Keccak.Data
import Rv64mcFaithful.ProofF.Keccak.LaneWeights
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mcFaithful.ProofF.Mem.Closure

namespace Rv64mc.ProofF.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift

/-- **`try_from_fn` with `verify_layer`'s closure 4 of the faithful image meets `LaneWeightsC`.** -/
theorem total_image (env : EnvH) (hcm : ClassMaskData env) (hd : DivFiveData env)
    {need : Nat} (hn : GenF.Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d ≤ need) :
    LaneWeightsC env (liftProg GenF.fns) GenF.Idx.Core.Array.TryFromFnNeverShortCircuHc949fc7d need :=
  total GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d.tmpl_eq GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d.wf
    (Field.Clmul.total_image env hcm le_rfl) (Mem.Closure.memcpy_image env le_rfl) hd
    (by simp only [GenF.Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d] at hn; omega)
    (by simp only [GenF.Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d] at hn; omega)

end Rv64mc.ProofF.Keccak.LaneWeights

/--
info: 'Rv64mc.ProofF.Keccak.LaneWeights.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.LaneWeights.total_image
