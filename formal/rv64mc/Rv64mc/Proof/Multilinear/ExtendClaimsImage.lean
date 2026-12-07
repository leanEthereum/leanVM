/-
  Rv64mc.Proof.Multilinear.ExtendClaimsImage

  **`walk`'s claim loop of the faithful image meets `ExtendClaimsC`** (`total_image`), on the image's allocator, from
  the proved contracts at the image of `stack_point` (`StackPoint.total_image`), `memcpy`
  (`Mem.Closure.memcpy_image`), `do_reserve_and_handle` (`Mem.Closure.alloc_image_c`) and `panic_bounds_check`
  (`Runtime.Panics.panicBoundsCheck_image`), and from `concat`'s frozen contract `ConcatSliceEC`, which
  `stack_point`'s takes, as a hypothesis for every `need` at least `concat`'s (`Gen.Needs`' 320); `closed_image`
  discharges it with `ConcatSlice.total_image`, leaving only the allocator's environment fact.

  ## Main results

  * `Multilinear.ExtendClaims.total_image`
  * `Multilinear.ExtendClaims.closed_image`
-/

import Rv64mc.Proof.Multilinear.ExtendClaims
import Rv64mc.Proof.Multilinear.StackPointImage
import Rv64mc.Proof.Mem.Closure
import Rv64mc.Proof.Runtime.Panics

namespace Rv64mc.Proof.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Proof.Shared
open Rv64mc.Proof.Shared.Contracts (ExtendClaimsC)

open MachineChecked.RiscV.Lift in
/-- **`walk`'s claim loop of the faithful image meets `ExtendClaimsC`**, on the image's allocator, given `concat`'s
`ConcatSliceEC` for every `need` at least its own, for every `need` at least the loop's (`Gen.Needs`' 592). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hC : ∀ n, 320 ≤ n →
      ConcatSliceEC env (liftProg Gen.fns) Gen.Idx.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat n)
    {need : Nat} (hn : 592 ≤ need) :
    ExtendClaimsC env (liftProg Gen.fns) Gen.Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      need := by
  obtain ⟨-, -, -, -, hG⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  have h := total (needE := need - 160) Gen.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.tmpl_eq
    Gen.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.wf hae
    (StackPoint.total_image env hae hC (by omega)) (Mem.Closure.memcpy_image env (by omega))
    (hG (need - 160) (by omega)).2.2.2.2.2.2.2.2 (Runtime.Panics.panicBoundsCheck_image env _)
  rwa [show 160 + (need - 160) = need by omega] at h

open MachineChecked.RiscV.Lift in
/-- **`walk`'s claim loop of the faithful image meets `ExtendClaimsC`** with only the allocator's environment fact
open: `total_image` with `concat`'s contract discharged by `ConcatSlice.total_image`. -/
theorem closed_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat} (hn : 592 ≤ need) :
    ExtendClaimsC env (liftProg Gen.fns) Gen.Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      need :=
  total_image env hae (fun n hn => Runtime.ConcatSlice.total_image env hae (need := n) hn) hn

end Rv64mc.Proof.Multilinear.ExtendClaims

/--
info: 'Rv64mc.Proof.Multilinear.ExtendClaims.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.ExtendClaims.total_image

/--
info: 'Rv64mc.Proof.Multilinear.ExtendClaims.closed_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.ExtendClaims.closed_image
