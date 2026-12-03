/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecBusBlock

  **`drop_glue::<Vec<BusBlock>>` is total** (`DropBBSpecT`, `DropGlueVecBusBlockDefs.lean`) over any program holding
  its template, from `HoleList::deallocate`'s contract (`DeallocSpecTC`) as a hypothesis: its template is the
  generic drop's at `k = 4` (`G.tmpl_bb`, a 48-byte `BusBlock` with its `coordinates: Vec<Form>` at offset 0), so
  `totalG` proves it, `bbB` and `bbOk` being `ovB 4` and `ovOk 4`.

  ## Main results

  * `bb_total`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm
import Rv64mcFaithful.ProofF.Drop.DropGlueVecBusBlockDefs

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.Deallocate

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {needD : Nat}

/-- **`drop_glue::<Vec<BusBlock>>` is total**, over any program holding its template, on the image's allocator,
from `deallocate`'s contract with `needD` bytes of stack. -/
theorem bb_total {L : GenF.Core.Ptr.DropGlueVecBusBlock.Link} (hae : env.alloc = AllocEnv.image)
    (hp : p[i]? = some (GenF.Core.Ptr.DropGlueVecBusBlock.tmpl L)) (hL : L.WF p)
    (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64) (hD : DeallocSpecTC env p L.deallocate.idx needD) :
    DropBBSpecT env p i (128 + needD) :=
  totalG (k := 4) (L := G.bbLink L) hae hp (.inr rfl) (G.bbLink_wf hL) hA hD

end Rv64mc.ProofF.Drop.VecVecForm

/--
info: 'Rv64mc.ProofF.Drop.VecVecForm.bb_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.VecVecForm.bb_total
