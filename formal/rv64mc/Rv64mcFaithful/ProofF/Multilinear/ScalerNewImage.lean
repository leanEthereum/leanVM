/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNewImage

  **`<verifier::multilinear::Scaler>::new` of the faithful image meets `ScalerNewC`** (`total_image`), on the image's
  allocator, from `allocate_first_fit`'s proved contract at the image (`AllocateFirstFit.total_image`) and two frozen
  callee contracts taken as hypotheses: `memset`'s (`BytecodeNew.MemsetH`, track T) and `halt`'s (`HaltH`).

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Multilinear.ScalerNew
import Rv64mc.GenF.Link.Verifier.Multilinear

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.BytecodeNew

open MachineChecked.RiscV.Lift in
/-- **`Scaler::new` of the faithful image meets `ScalerNewC`**, on the image's allocator, for every `need` at least its
own (`GenF.Needs`' 208), given `memset`'s and `halt`'s contracts at the image. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat} (hn : 208 ≤ need)
    (hM : MemsetH env (liftProg GenF.fns) GenF.Idx.Memset 0)
    (hH : HaltH env (liftProg GenF.fns) GenF.Idx.VerifierRv64.Halt) :
    ScalerNewC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.Scaler.New need := by
  have h := total (needM := need - 208) GenF.Verifier.Multilinear.Scaler.New.tmpl_eq
    GenF.Verifier.Multilinear.Scaler.New.wf (GenF.Verifier.Multilinear.Scaler.New.wf.d_ALLOCATOR.trans rfl) hae
    (Alloc.AllocateFirstFit.total_image env) (HoldsTH.mono_need hM (by omega)) hH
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
