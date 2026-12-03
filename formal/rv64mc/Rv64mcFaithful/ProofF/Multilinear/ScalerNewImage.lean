/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNewImage

  **`<verifier::multilinear::Scaler>::new` of the faithful image meets `ScalerNewC`** (`total_image`), on the image's
  allocator, from the proved contracts at the image of `allocate_first_fit` (`AllocateFirstFit.total_image`),
  `memset` (`Mem.Memset.memsetH_image`, track T) and `halt` (`Alloc.Halt.halt_image`).

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Multilinear.ScalerNew
import Rv64mc.GenF.Link.Verifier.Multilinear
import Rv64mcFaithful.ProofF.Mem.Memset
import Rv64mcFaithful.ProofF.Alloc.Halt

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.BytecodeNew

open MachineChecked.RiscV.Lift in
/-- **`Scaler::new` of the faithful image meets `ScalerNewC`**, on the image's allocator, for every `need` at least its
own (`GenF.Needs`' 208). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat} (hn : 208 ≤ need) :
    ScalerNewC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.Scaler.New need := by
  have h := total (needM := need - 208) GenF.Verifier.Multilinear.Scaler.New.tmpl_eq
    GenF.Verifier.Multilinear.Scaler.New.wf (GenF.Verifier.Multilinear.Scaler.New.wf.d_ALLOCATOR.trans rfl) hae
    (Alloc.AllocateFirstFit.total_image env) (Mem.Memset.memsetH_image env (by rw [hae]; rfl) _)
    (Alloc.Halt.halt_image env)
  rwa [show 208 + (need - 208) = need by omega] at h

end Rv64mc.ProofF.Multilinear.ScalerNew

/-- info: 'Rv64mc.ProofF.Multilinear.ScalerNew.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.ScalerNew.total

/--
info: 'Rv64mc.ProofF.Multilinear.ScalerNew.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.ScalerNew.total_image
