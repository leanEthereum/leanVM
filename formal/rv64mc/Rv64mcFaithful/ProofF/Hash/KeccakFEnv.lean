/-
  Rv64mcFaithful.ProofF.Hash.KeccakFEnv

  **Wave T1's environment facts hold of a concrete environment** (review wt1 R1-7): `BytecodeNew/Total.lean`'s
  `envT`, the image's allocator with `keccak_f`'s tables and the tag in its static data, satisfies `KeccakFData`, the
  stack limit's and the heap end's alignment (`hsl`, `htop`), so the image theorems that take them are not vacuous.

  ## Main results

  * `envT_t1`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Hash
import Rv64mcFaithful.ProofF.BytecodeNew.Total

namespace Rv64mc.ProofF.Hash

open Rv64mc.ProofF.Shared (KeccakFData DataWords)
open Rv64mc.ProofF.BytecodeNew (envT)

/-- **`envT` meets wave T1's environment facts.** -/
theorem envT_t1 : KeccakFData envT ∧ envT.stackLimit.toNat % 8 = 0 ∧ envT.alloc.top % 8 = 0 := by
  refine ⟨?_, by decide, by decide⟩
  unfold KeccakFData DataWords
  decide

end Rv64mc.ProofF.Hash

/-- info: 'Rv64mc.ProofF.Hash.envT_t1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Hash.envT_t1
