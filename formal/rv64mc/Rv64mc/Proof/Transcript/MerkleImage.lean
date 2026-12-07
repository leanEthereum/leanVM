/-
  Rv64mc.Proof.Transcript.MerkleImage

  `Transcript::merkle`'s contract at the faithful image: its function in `liftProg Gen.fns` is the template at the
  image's link (`tmpl_eq`, `wf`), so `Merkle.total` applies, with the image's `memcpy`, `memset`, `memcmp`,
  `keccak_hash` and `keccak_f` (from `keccak_f`'s tables in the static data and an 8-aligned stack limit), `halt`,
  and the allocator's contracts (`AllocateFirstFit.total_image`, `Deallocate.total_image`, `RustAlloc.total_image`).
  The generated need is `1536`: the frame's `0x180` above `keccak_hash`'s `1152`.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Transcript.Merkle
import Rv64mc.Proof.Hash.KeccakHashImage
import Rv64mc.Proof.Mem.Memcmp
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.DeallocateImage
import Rv64mc.Proof.Alloc.RustAlloc
import Rv64mc.Gen.Link.Verifier.Transcript

namespace Rv64mc.Proof.Transcript.Merkle

open MachineChecked.RiscV.Lift
open Rv64mc.Proof.Shared (MerkleC KeccakFData)

/-- **`Transcript::merkle` of the faithful image keeps its contract**, on the image's allocator, from the de Bruijn
multiplier and table and `keccak_f`'s tables in the static data and an 8-aligned stack limit, at every stack need
from the generated `1536`. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (hdmul : (0xa00003d0#64, 0x0218a392cd3d5dbf#64) ∈ env.data)
    (hdtab : ∀ k (h : k < 9), (0xa0000600#64 + BitVec.ofNat 64 (8 * k), tabW[k]) ∈ env.data)
    (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) {need : Nat}
    (hn : Gen.Needs.Verifier.Transcript.Transcript.Merkle ≤ need) :
    MerkleC env (liftProg Gen.fns) Gen.Idx.Verifier.Transcript.Transcript.Merkle need := by
  have hn' := hn
  unfold Gen.Needs.Verifier.Transcript.Transcript.Merkle at hn'
  exact total Gen.Verifier.Transcript.Transcript.Merkle.tmpl_eq Gen.Verifier.Transcript.Transcript.Merkle.wf
    ⟨rfl, rfl, rfl⟩ hae hdmul hdtab (Alloc.AllocateFirstFit.total_image env) (Mem.Closure.memcpy_image env le_rfl)
    (Hash.KeccakHash.keccakHash_image hdata hsl le_rfl) (Alloc.Deallocate.total_image env le_rfl)
    (Alloc.Halt.halt_image env) (Mem.Memset.memset_image env 0) (Mem.Closure.keccakF_closed hdata hsl le_rfl)
    (Mem.Memcmp.memcmp_image env 0) (Alloc.RustAlloc.total_image env le_rfl (Alloc.Halt.halt_image env))
    (by omega) hn

end Rv64mc.Proof.Transcript.Merkle

/-- info: 'Rv64mc.Proof.Transcript.Merkle.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.Merkle.total_image
