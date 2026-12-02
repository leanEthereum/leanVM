/-
  Rv64mcFaithful.ProofF.Keccak.LinearTransposeImage

  **`linear_transpose::<E>` of the faithful image meets `LinearTransposeC`** (`total` at the image's link), on the
  image's allocator, from the proved contracts of `allocate_first_fit` (`AllocateFirstFit.total_image`) and `halt`
  (`Alloc.Halt.halt_image`). Its hypotheses: the environment's tables (`LtData`), `memset`'s frozen contract
  (`MemsetGH`, track T's, wave T1) and `assert_failed`'s `AbortsH` (track T's, wave T1, proved on
  `formal/rv64mc-faithful-wt1`, not on this base). The bounds check's panic is unreachable under `LtData`
  (`64 PI[lane] < 1600`), so it needs no hypothesis.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Keccak.LinearTranspose
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Keccak.LinearTranspose

open MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Keccak.Callees (MemsetGH)
open Rv64mc.GenF.Verifier.Keccak.LinearTransposeE (link wf tmpl_eq)

/-- **`linear_transpose::<E>` of the faithful image meets its contract**, at every stack of at least its need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) (hD : LtData env)
    (hms : MemsetGH env (liftProg GenF.fns) GenF.Idx.Memset 0)
    (haf : AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Panicking.AssertFailedUsizeUsize 0)
    {need : Nat}
    (hn : GenF.Needs.Verifier.Keccak.LinearTransposeE ≤ need) :
    LinearTransposeC env (liftProg GenF.fns) GenF.Idx.Verifier.Keccak.LinearTransposeE need :=
  total env _ _ link tmpl_eq wf hD.at (by unfold LtAddr; decide) (by decide) (Rv64mc.ProofF.Heap.offs_of_image hae)
    (by rw [hae]; rfl) hms haf (Rv64mc.ProofF.Alloc.AllocateFirstFit.total_image env)
    (Alloc.Halt.halt_image env) hn hn

end Rv64mc.ProofF.Keccak.LinearTranspose

/--
info: 'Rv64mc.ProofF.Keccak.LinearTranspose.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Keccak.LinearTranspose.total_image
