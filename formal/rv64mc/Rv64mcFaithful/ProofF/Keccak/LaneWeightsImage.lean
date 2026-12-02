/-
  Rv64mcFaithful.ProofF.Keccak.LaneWeightsImage

  **`try_from_fn` with `verify_layer`'s closure 4 of the faithful image meets `LaneWeightsC`**, for every `need` at
  least its own `GenF.Needs` value, from the contracts of its callees at the image, `clmul` (`ClmulC`, track F's) and
  `memcpy` (`MemcpyGH`, track T's), each at its `GenF.Needs` stack, and the division's constant `⌈2^64 / 5⌉` in the
  static data (`DivFiveData`).

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Keccak.Data
import Rv64mcFaithful.ProofF.Keccak.LaneWeights
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Keccak.Callees (ClmulC)
open Rv64mc.ProofF.BytecodeNew (MemcpyGH)

/-- **`try_from_fn` with `verify_layer`'s closure 4 of the faithful image meets `LaneWeightsC`.** -/
theorem total_image (env : EnvH)
    (hC : ClmulC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.Clmul GenF.Needs.Verifier.Field.Clmul)
    (hM : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy GenF.Needs.Memcpy) (hd : DivFiveData env)
    {need : Nat} (hn : GenF.Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d ≤ need) :
    LaneWeightsC env (liftProg GenF.fns) GenF.Idx.Core.Array.TryFromFnNeverShortCircuHc949fc7d need :=
  total GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d.tmpl_eq GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d.wf
    hC hM hd
    (by simp only [GenF.Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d, GenF.Needs.Verifier.Field.Clmul] at hn ⊢
        omega)
    (by simp only [GenF.Needs.Core.Array.TryFromFnNeverShortCircuHc949fc7d, GenF.Needs.Memcpy] at hn ⊢; omega)

end Rv64mc.ProofF.Keccak.LaneWeights

/--
info: 'Rv64mc.ProofF.Keccak.LaneWeights.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.LaneWeights.total_image
