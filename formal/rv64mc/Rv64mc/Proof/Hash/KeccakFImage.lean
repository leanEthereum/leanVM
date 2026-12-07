/-
  Rv64mc.Proof.Hash.KeccakFImage

  `keccak_f`'s contract at the faithful image: its function in `liftProg Gen.fns` is the template at the image's
  link (`tmpl_eq`, `wf`), so `total` applies, with the tables in the static data (`KeccakFData`), an 8-aligned stack
  limit and the contracts of `memcpy` and `memset`.

  ## Main results

  * `keccakF_image`
-/

import Rv64mc.Proof.Hash.KeccakF

namespace Rv64mc.Proof.Hash.KeccakF

open MachineChecked.RiscV.Lift
open Rv64mc.Proof.Shared (MemcpyGH)
open Rv64mc.Proof.Mem (MemsetGH)

/-- **`keccak_f` of the faithful image keeps its contract**, with `640` bytes of frame above the more `memcpy` or
`memset` needs. -/
theorem keccakF_image {env : EnvH} (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    {needC needS need : Nat} (hcpy : MemcpyGH env (liftProg Gen.fns) Gen.Idx.Memcpy needC)
    (hset : MemsetGH env (liftProg Gen.fns) Gen.Idx.Memset needS) (hneed : 640 + max needC needS ≤ need) :
    KeccakFC env (liftProg Gen.fns) Gen.Idx.Verifier.Hash.KeccakF need :=
  total Gen.Verifier.Hash.KeccakF.tmpl_eq Gen.Verifier.Hash.KeccakF.wf hdata hsl hcpy hset hneed

end Rv64mc.Proof.Hash.KeccakF

/--
info: 'Rv64mc.Proof.Hash.KeccakF.keccakF_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Hash.KeccakF.keccakF_image
