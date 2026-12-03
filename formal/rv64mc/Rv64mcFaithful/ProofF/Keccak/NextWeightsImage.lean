/-
  Rv64mcFaithful.ProofF.Keccak.NextWeightsImage

  **`from_iter` with `verify_layer`'s closure 5 of the faithful image meets `NextWeightsC`**, for every `need` at
  least its own `GenF.Needs` value, on the image's allocator, from environment facts only: `clmul` is proved at the
  image on the faithful base (`Field.Clmul.total_image`, from its class mask, `ClassMaskData`); `allocate_first_fit`
  and `halt` are proved at the image (`Alloc/AllocateFirstFitImage`, `Alloc/Halt`).

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Keccak.NextWeights
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Keccak.Data
import Rv64mcFaithful.ProofF.Field.Clmul

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift

/-- **`from_iter` with `verify_layer`'s closure 5 of the faithful image meets `NextWeightsC`.** -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hcm : ClassMaskData env) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter ≤ need) :
    NextWeightsC env (liftProg GenF.fns)
      GenF.Idx.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter need :=
  total hae GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.tmpl_eq
    GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.wf
    (GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.ProofF.Alloc.AllocateFirstFit.total_image env) (Rv64mc.ProofF.Alloc.Halt.halt_image env)
    (Field.Clmul.total_image env hcm le_rfl)
    (by simp only [GenF.Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter] at hn
        omega)

end Rv64mc.ProofF.Keccak.NextWeights

/--
info: 'Rv64mc.ProofF.Keccak.NextWeights.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.NextWeights.total_image
