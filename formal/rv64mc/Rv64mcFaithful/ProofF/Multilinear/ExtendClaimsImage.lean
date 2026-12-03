/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaimsImage

  **`walk`'s claim loop of the faithful image meets `ExtendClaimsC`** (`total_image`), on the image's allocator, from
  the proved contracts at the image of `stack_point` (`StackPoint.total_image`), `memcpy`
  (`Mem.Closure.memcpy_image`), `do_reserve_and_handle` (`Mem.Closure.alloc_image_c`) and `panic_bounds_check`
  (`Runtime.Panics.panicBoundsCheck_image`), and from `concat`'s frozen contract `ConcatSliceEC`, which
  `stack_point`'s takes, as a hypothesis for every `need` at least `concat`'s (`GenF.Needs`' 320); `closed_image`
  discharges it with `ConcatSlice.total_image`, leaving only the allocator's environment fact.

  ## Main results

  * `Multilinear.ExtendClaims.total_image`
  * `Multilinear.ExtendClaims.closed_image`
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims
import Rv64mcFaithful.ProofF.Multilinear.StackPointImage
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Runtime.Panics

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ExtendClaimsC)

open MachineChecked.RiscV.Lift in
/-- **`walk`'s claim loop of the faithful image meets `ExtendClaimsC`**, on the image's allocator, given `concat`'s
`ConcatSliceEC` for every `need` at least its own, for every `need` at least the loop's (`GenF.Needs`' 592). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hC : ∀ n, 320 ≤ n →
      ConcatSliceEC env (liftProg GenF.fns) GenF.Idx.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat n)
    {need : Nat} (hn : 592 ≤ need) :
    ExtendClaimsC env (liftProg GenF.fns) GenF.Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      need := by
  obtain ⟨-, -, -, -, hG⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  have h := total (needE := need - 160) GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.tmpl_eq
    GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.wf hae
    (StackPoint.total_image env hae hC (by omega)) (Mem.Closure.memcpy_image env (by omega))
    (hG (need - 160) (by omega)).2.2.2.2.2.2.2.2 (Runtime.Panics.panicBoundsCheck_image env _)
  rwa [show 160 + (need - 160) = need by omega] at h

open MachineChecked.RiscV.Lift in
/-- **`walk`'s claim loop of the faithful image meets `ExtendClaimsC`** with only the allocator's environment fact
open: `total_image` with `concat`'s contract discharged by `ConcatSlice.total_image`. -/
theorem closed_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat} (hn : 592 ≤ need) :
    ExtendClaimsC env (liftProg GenF.fns) GenF.Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      need :=
  total_image env hae (fun n hn => Runtime.ConcatSlice.total_image env hae (need := n) hn) hn

end Rv64mc.ProofF.Multilinear.ExtendClaims

/--
info: 'Rv64mc.ProofF.Multilinear.ExtendClaims.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.ExtendClaims.total_image

/--
info: 'Rv64mc.ProofF.Multilinear.ExtendClaims.closed_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.ExtendClaims.closed_image
