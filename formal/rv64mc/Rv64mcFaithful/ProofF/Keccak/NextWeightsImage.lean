/-
  Rv64mcFaithful.ProofF.Keccak.NextWeightsImage

  **`from_iter` with `verify_layer`'s closure 5 of the faithful image meets `NextWeightsC`**, for every `need` at
  least its own `GenF.Needs` value, on the image's allocator, from `clmul`'s contract at the image (`ClmulC`, track
  F's, at its `GenF.Needs` stack); `allocate_first_fit` and `halt` are proved at the image
  (`Alloc/AllocateFirstFitImage`, `Alloc/Halt`).

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Keccak.NextWeights
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Keccak.Callees (ClmulC)

/-- **`from_iter` with `verify_layer`'s closure 5 of the faithful image meets `NextWeightsC`.** -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hC : ClmulC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.Clmul GenF.Needs.Verifier.Field.Clmul) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter ≤ need) :
    NextWeightsC env (liftProg GenF.fns)
      GenF.Idx.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter need :=
  total hae GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.tmpl_eq
    GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.wf
    (GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.ProofF.Alloc.AllocateFirstFit.total_image env) (Rv64mc.ProofF.Alloc.Halt.halt_image env) hC
    (by simp only [GenF.Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter,
      GenF.Needs.Verifier.Field.Clmul] at hn ⊢; omega)

end Rv64mc.ProofF.Keccak.NextWeights

/--
info: 'Rv64mc.ProofF.Keccak.NextWeights.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.NextWeights.total_image
