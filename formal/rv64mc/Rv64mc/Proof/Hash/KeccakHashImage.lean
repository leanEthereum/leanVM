/-
  Rv64mc.Proof.Hash.KeccakHashImage

  `keccak_hash`'s contract at the faithful image: its function in `liftProg Gen.fns` is the template at the image's
  link (`tmpl_eq`, `wf`), so `total` applies with `keccak_f`'s contract from environment facts only
  (`Mem.Closure.keccakF_closed`, need `656`), `memcpy`'s (`Mem.Closure.memcpy_image`, need `16`) and `memset`'s
  (`Mem.Memset.memset_image`, any need): the stack need `FRAME + 656 = 1152`.

  ## Main results

  * `keccakHash_image`
-/

import Rv64mc.Proof.Hash.KeccakHash
import Rv64mc.Proof.Mem.Closure

namespace Rv64mc.Proof.Hash.KeccakHash

open MachineChecked.RiscV.Lift
open Rv64mc.Proof.Shared (KeccakH KeccakFData)

/-- **`keccak_hash` of the faithful image keeps its contract**, from `keccak_f`'s tables in the static data and an
8-aligned stack limit, at every stack need from `1152`. -/
theorem keccakHash_image {env : EnvH} (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    {need : Nat} (hn : 1152 ≤ need) : KeccakH env (liftProg Gen.fns) Gen.Idx.Verifier.Hash.KeccakHash need :=
  total Gen.Verifier.Hash.KeccakHash.tmpl_eq Gen.Verifier.Hash.KeccakHash.wf
    (Mem.Closure.keccakF_closed hdata hsl (le_refl 656)) (Mem.Closure.memcpy_image env (le_refl 16))
    (Mem.Memset.memset_image env 0) (by simp only [FRAME]; omega)

end Rv64mc.Proof.Hash.KeccakHash

/--
info: 'Rv64mc.Proof.Hash.KeccakHash.keccakHash_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Hash.KeccakHash.keccakHash_image
