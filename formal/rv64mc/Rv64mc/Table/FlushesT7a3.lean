/-
  Rv64mc.Table.FlushesT7a3

  Wave 7, track T1, batch 3, at the image (`liftProg Gen.fns`): `layout_limb` (`LayoutLimbT`), over `constant`'s,
  `col`'s and `prod`'s aligned contracts (`FormT6e`) and the sum over the flattened option (`FormT7a.sumFlat`). Left
  as hypotheses, environment facts: `alloc`'s two (`RuntimeT.alloc`) and `clmul_low`'s constant
  (`FieldT.ClmulTable`, through `col`, `prod` and `add`).

  ## Main results

  * `layoutLimb`
-/

import Rv64mc.Table.FormT7a
import Rv64mc.Proof.Layout.LayoutLimbT

namespace Rv64mc.Table.FlushesT7a3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`layout_limb` at the image** (function 209). -/
theorem layoutLimb (hd : FieldT.ClmulTable env) :
    LayoutLimbT.SpecT env (liftProg fns) Idx.Verifier.Layout.LayoutLimb Needs.Verifier.Layout.LayoutLimb :=
  LayoutLimbT.total env _ _ _ Verifier.Layout.LayoutLimb.tmpl_eq Verifier.Layout.LayoutLimb.wf
    (needC := Needs.Verifier.Layout.Col) (needP := Needs.Verifier.Layout.Prod)
    (needS := Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3) (by decide) (by decide) (by decide)
    (by decide) (FormT6e.constantAl env hnext hend) (FormT6e.colAl env hnext hend hd)
    (FormT6e.prodAl env hnext hend hd) (FormT7a.sumFlat env hnext hend hd)

end Rv64mc.Table.FlushesT7a3

/-- info: 'Rv64mc.Table.FlushesT7a3.layoutLimb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a3.layoutLimb
