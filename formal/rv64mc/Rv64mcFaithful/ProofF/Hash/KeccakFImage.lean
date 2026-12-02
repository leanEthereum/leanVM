/-
  Rv64mcFaithful.ProofF.Hash.KeccakFImage

  `keccak_f`'s contract at the faithful image: its function in `liftProg GenF.fns` is the template at the image's
  link (`tmpl_eq`, `wf`), so `total` applies, with the tables in the static data (`KeccakFData`), an 8-aligned stack
  limit and the contracts of `memcpy` and `memset`.

  ## Main results

  * `keccakF_image`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakF

namespace Rv64mc.ProofF.Hash.KeccakF

open MachineChecked.RiscV.Lift
open Rv64mc.ProofF.BytecodeNew (MemcpyGH)
open Rv64mc.ProofF.Mem (MemsetGH)

/-- **`keccak_f` of the faithful image keeps its contract**, with `640` bytes of frame above the more `memcpy` or
`memset` needs. -/
theorem keccakF_image {env : EnvH} (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    {needC needS need : Nat} (hcpy : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy needC)
    (hset : MemsetGH env (liftProg GenF.fns) GenF.Idx.Memset needS) (hneed : 640 + max needC needS ≤ need) :
    KeccakFC env (liftProg GenF.fns) GenF.Idx.Verifier.Hash.KeccakF need :=
  total GenF.Verifier.Hash.KeccakF.tmpl_eq GenF.Verifier.Hash.KeccakF.wf hdata hsl hcpy hset hneed

end Rv64mc.ProofF.Hash.KeccakF

/--
info: 'Rv64mc.ProofF.Hash.KeccakF.keccakF_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Hash.KeccakF.keccakF_image
