/-
  Rv64mc.Proof.Multilinear.StackOffsetsImage

  **`verifier::multilinear::stack_offsets` of the faithful image meets `StackOffsetsC`** (`total_image`), on the
  image's allocator, from the proved contracts at the image of `allocate_first_fit` (`AllocateFirstFit.total_image`),
  `memset` (`Mem.Memset.memsetH_image`) and `halt` (`Alloc.Halt.halt_image`). `panic_bounds_check` is never reached
  (`StackOffsets.Inner`), so its contract is not needed.

  ## Main results

  * `Multilinear.StackOffsets.total_image`
-/

import Rv64mc.Proof.Multilinear.StackOffsets
import Rv64mc.Gen.Link.Verifier.Multilinear
import Rv64mc.Proof.Mem.Memset
import Rv64mc.Proof.Alloc.Halt

namespace Rv64mc.Proof.Multilinear.StackOffsets

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Proof.BytecodeNew
open Rv64mc.Proof.Shared.Contracts (StackOffsetsC)

open MachineChecked.RiscV.Lift in
/-- **`stack_offsets` of the faithful image meets `StackOffsetsC`**, on the image's allocator, for every `need` at
least its own (`Gen.Needs`' 80). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat} (hn : 80 ≤ need) :
    StackOffsetsC env (liftProg Gen.fns) Gen.Idx.Verifier.Multilinear.StackOffsets need := by
  have h := total (needM := need - 80) Gen.Verifier.Multilinear.StackOffsets.tmpl_eq
    Gen.Verifier.Multilinear.StackOffsets.wf (Gen.Verifier.Multilinear.StackOffsets.wf.d_ALLOCATOR.trans rfl) hae
    (Alloc.AllocateFirstFit.total_image env) (Mem.Memset.memsetH_image env (by rw [hae]; rfl) _)
    (Alloc.Halt.halt_image env)
  rwa [show 80 + (need - 80) = need by omega] at h

end Rv64mc.Proof.Multilinear.StackOffsets

/--
info: 'Rv64mc.Proof.Multilinear.StackOffsets.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.StackOffsets.total_image
