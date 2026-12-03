/-
  Rv64mcFaithful.ProofF.Multilinear.StackOffsetsImage

  **`verifier::multilinear::stack_offsets` of the faithful image meets `StackOffsetsC`** (`total_image`), on the
  image's allocator, from the proved contracts at the image of `allocate_first_fit` (`AllocateFirstFit.total_image`),
  `memset` (`Mem.Memset.memsetH_image`) and `halt` (`Alloc.Halt.halt_image`). `panic_bounds_check` is never reached
  (`StackOffsets.Inner`), so its contract is not needed.

  ## Main results

  * `Multilinear.StackOffsets.total_image`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackOffsets
import Rv64mc.GenF.Link.Verifier.Multilinear
import Rv64mcFaithful.ProofF.Mem.Memset
import Rv64mcFaithful.ProofF.Alloc.Halt

namespace Rv64mc.ProofF.Multilinear.StackOffsets

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.BytecodeNew
open Rv64mc.ProofF.Shared.Contracts (StackOffsetsC)

open MachineChecked.RiscV.Lift in
/-- **`stack_offsets` of the faithful image meets `StackOffsetsC`**, on the image's allocator, for every `need` at
least its own (`GenF.Needs`' 80). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat} (hn : 80 ≤ need) :
    StackOffsetsC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.StackOffsets need := by
  have h := total (needM := need - 80) GenF.Verifier.Multilinear.StackOffsets.tmpl_eq
    GenF.Verifier.Multilinear.StackOffsets.wf (GenF.Verifier.Multilinear.StackOffsets.wf.d_ALLOCATOR.trans rfl) hae
    (Alloc.AllocateFirstFit.total_image env) (Mem.Memset.memsetH_image env (by rw [hae]; rfl) _)
    (Alloc.Halt.halt_image env)
  rwa [show 80 + (need - 80) = need by omega] at h

end Rv64mc.ProofF.Multilinear.StackOffsets

/--
info: 'Rv64mc.ProofF.Multilinear.StackOffsets.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.StackOffsets.total_image
