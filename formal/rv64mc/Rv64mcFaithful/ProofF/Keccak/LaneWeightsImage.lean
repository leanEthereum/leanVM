/-
  Rv64mcFaithful.ProofF.Keccak.LaneWeightsImage

  **`try_from_fn` with `verify_layer`'s closure 4 of the faithful image meets `LaneWeightsC`**, for every `need` at
  least its own (`GenF.Needs`' 752), from the contracts of its callees at the image, `clmul` (`ClmulC`, track F's,
  160 bytes of stack) and `memcpy` (`MemcpyGH`, track T's, 16 bytes), and the division's constant `⌈2^64 / 5⌉` at
  `0xa0000338` in `env.data`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Keccak.LaneWeights

namespace Rv64mc.ProofF.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Keccak.Callees (ClmulC)
open Rv64mc.ProofF.BytecodeNew (MemcpyGH)

/-- **`try_from_fn` with `verify_layer`'s closure 4 of the faithful image meets `LaneWeightsC`.** -/
theorem total_image (env : EnvH) (hC : ClmulC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.Clmul 160)
    (hM : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy 16) (hd : (0xa0000338#64, magic) ∈ env.data)
    {need : Nat} (hn : 752 ≤ need) :
    LaneWeightsC env (liftProg GenF.fns) GenF.Idx.Core.Array.TryFromFnNeverShortCircuHc949fc7d need :=
  total GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d.tmpl_eq GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d.wf
    hC hM hd (by omega) (by omega)

end Rv64mc.ProofF.Keccak.LaneWeights

/--
info: 'Rv64mc.ProofF.Keccak.LaneWeights.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.LaneWeights.total_image
