/-
  Rv64mc.Table.LayoutT7a7e

  Wave 7, track T1, batch 7e: the second total contract of `Vec<BusBlock>::extend_trusted` over `build_layout`'s
  closure (`ExtendTrustedKeepT`, the old `BusBlock`s' coordinates kept) at the image, with the same environment facts
  as `FormT6c.extendTrusted`: `alloc`'s two and `Vec<Form>::clone`'s two bounds' words in the static data.

  ## Main results

  * `extendTrustedKeep`
-/

import Rv64mc.Proof.Layout.ExtendTrustedKeepT
import Rv64mc.Table.AllocT
import Rv64mc.Table.FormT6a
import Rv64mc.Gen.Link.Alloc.Vec

namespace Rv64mc.Table.LayoutT7a7e

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`Vec<BusBlock>::extend_trusted` at the image with the old `BusBlock`s' coordinates kept** (function 176). -/
theorem extendTrustedKeep (hd : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)]) :
    ExtendTrustedKeepT.SpecT env (liftProg fns) Idx.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77
      Needs.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 :=
  ExtendTrustedKeepT.total env _ _ Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77.link
    Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77.tmpl_eq
    Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77.wf (by decide) (by decide)
    (AllocT.reserveBusBlock env hnext hend) (FormT6a.cloneFormsFresh env hnext hend hd)

end Rv64mc.Table.LayoutT7a7e

/-- info: 'Rv64mc.Table.LayoutT7a7e.extendTrustedKeep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutT7a7e.extendTrustedKeep
