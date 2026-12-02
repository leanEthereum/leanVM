/-
  Rv64mcFaithful.ProofF.Whir.SubspaceAtImage

  **`Subspace::at` of the faithful image meets `SubspaceAtC`** (`total_image`), on the image's allocator, from
  `clmul`'s contract (`Shared.Contracts.ClmulC`, F1's) at any stack `needC`, for every stack at least `0xc0 + needC`;
  `allocate_first_fit`'s contract is the image's (`AllocateFirstFit.total_image`), `halt`'s too
  (`Alloc.Halt.halt_image`).

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceAt
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Verifier.Whir

namespace Rv64mc.ProofF.Whir.SubspaceAt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`Subspace::at` of the faithful image meets `SubspaceAtC`**, from `clmul`'s contract. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image) {needC : Nat}
    (hC : Shared.Contracts.ClmulC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.Clmul needC) {need : Nat}
    (hneed : 0xc0 + needC ≤ need) :
    SubspaceAtC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.Subspace.At need :=
  total GenF.Verifier.Whir.Subspace.At.tmpl_eq GenF.Verifier.Whir.Subspace.At.wf hae rfl
    (Alloc.AllocateFirstFit.total_image env) (Alloc.Halt.halt_image env) hC hneed

end Rv64mc.ProofF.Whir.SubspaceAt

/-- info: 'Rv64mc.ProofF.Whir.SubspaceAt.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.SubspaceAt.total_image
