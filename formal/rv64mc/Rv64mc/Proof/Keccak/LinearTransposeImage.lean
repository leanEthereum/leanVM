/-
  Rv64mc.Proof.Keccak.LinearTransposeImage

  **`linear_transpose::<E>` of the faithful image meets `LinearTransposeC`** (`total` at the image's link), on the
  image's allocator, from the proved contracts of `allocate_first_fit` (`AllocateFirstFit.total_image`) and `halt`
  (`Alloc.Halt.halt_image`), `memset` (`Mem.Memset.memset_image`) and `assert_failed`
  (`Runtime.Panics.assertFailedUsizeUsize_image`), the last two track T's on the faithful base. Its hypotheses are
  environment facts only: the allocator's (`hae`) and the tables' (`LtData`). The bounds check's panic is unreachable
  under `LtData` (`64 PI[lane] < 1600`), so it needs no hypothesis.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Keccak.LinearTranspose
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Gen.Needs
import Rv64mc.Proof.Mem.Memset
import Rv64mc.Proof.Runtime.Panics

namespace Rv64mc.Proof.Keccak.LinearTranspose

open MachineChecked.RiscV.Lift
open Rv64mc.Gen.Verifier.Keccak.LinearTransposeE (link wf tmpl_eq)

/-- **`linear_transpose::<E>` of the faithful image meets its contract**, at every stack of at least its need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) (hD : LtData env) {need : Nat}
    (hn : Gen.Needs.Verifier.Keccak.LinearTransposeE ≤ need) :
    LinearTransposeC env (liftProg Gen.fns) Gen.Idx.Verifier.Keccak.LinearTransposeE need :=
  total env _ _ link tmpl_eq wf hD.at (by unfold LtAddr; decide) (by decide) (Rv64mc.Proof.Heap.offs_of_image hae)
    (by rw [hae]; rfl) (Mem.Memset.memset_image env 0)
    (Runtime.Panics.assertFailedUsizeUsize_image env 0) (Rv64mc.Proof.Alloc.AllocateFirstFit.total_image env)
    (Alloc.Halt.halt_image env) hn hn

end Rv64mc.Proof.Keccak.LinearTranspose

/--
info: 'Rv64mc.Proof.Keccak.LinearTranspose.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.LinearTranspose.total_image
