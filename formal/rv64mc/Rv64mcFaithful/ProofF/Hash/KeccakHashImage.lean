/-
  Rv64mcFaithful.ProofF.Hash.KeccakHashImage

  `keccak_hash`'s contract at the faithful image: its function in `liftProg GenF.fns` is the template at the image's
  link (`tmpl_eq`, `wf`), so `total` applies with `keccak_f`'s contract from environment facts only
  (`Mem.Closure.keccakF_closed`, need `656`), `memcpy`'s (`Mem.Closure.memcpy_image`, need `16`) and `memset`'s
  (`Mem.Memset.memset_image`, any need): the stack need `FRAME + 656 = 1152`.

  ## Main results

  * `keccakHash_image`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakHash
import Rv64mcFaithful.ProofF.Mem.Closure

namespace Rv64mc.ProofF.Hash.KeccakHash

open MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Shared (KeccakH KeccakFData)

/-- **`keccak_hash` of the faithful image keeps its contract**, from `keccak_f`'s tables in the static data and an
8-aligned stack limit, at every stack need from `1152`. -/
theorem keccakHash_image {env : EnvH} (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    {need : Nat} (hn : 1152 ≤ need) : KeccakH env (liftProg GenF.fns) GenF.Idx.Verifier.Hash.KeccakHash need :=
  total GenF.Verifier.Hash.KeccakHash.tmpl_eq GenF.Verifier.Hash.KeccakHash.wf
    (Mem.Closure.keccakF_closed hdata hsl (le_refl 656)) (Mem.Closure.memcpy_image env (le_refl 16))
    (Mem.Memset.memset_image env 0) (by simp only [FRAME]; omega)

end Rv64mc.ProofF.Hash.KeccakHash

/--
info: 'Rv64mc.ProofF.Hash.KeccakHash.keccakHash_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Hash.KeccakHash.keccakHash_image
