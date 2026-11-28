/-
  Rv64mc.Table.LayoutP8P5e

  Functional contracts at the image (wave 8, track P5, batch 5): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `sumFlatF`, `sumFlatW`: `<Form>::sum` over the flattened `Option<[Option<Form>; 3]>` computes
    `Model.formSumRust` of the present `Form`s of the alive range (given `clmul_low`'s constant)
-/

import Rv64mc.Table.FormT7a
import Rv64mc.Table.LayoutP8P5c
import Rv64mc.Proof.Layout.SumFlatF

namespace Rv64mc.Table.LayoutP8P5e

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `<Form>::sum` over the flattened `Option<[Option<Form>; 3]>` (function 211) computes `Model.formSumRust` of the
    present `Form`s of the alive range, total, given `clmul_low`'s constant. -/
theorem sumFlatF (hd : FieldT.ClmulTable env) :
    SumFlatF.SpecF env (liftProg fns) Idx.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3
      Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 :=
  SumFlatF.totalF env _ _ _ Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3.tmpl_eq
    Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3.wf (needA := Needs.Verifier.Layout.Form.AsAdd.Add)
    (needM := Needs.Memcpy) (by decide) (by decide) (Table.RuntimeT.memcpy env (Table.MemT.memcpyT env))
    (Table.LayoutP8P5c.formAddF env hnext hend hd)

/-- **Its windowed partial contract.** -/
theorem sumFlatW (hd : FieldT.ClmulTable env) :
    SumFlatF.specW env (liftProg fns) Idx.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3
      Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 :=
  SumFlatF.ofF (sumFlatF env hnext hend hd)

end Rv64mc.Table.LayoutP8P5e

/-- info: 'Rv64mc.Table.LayoutP8P5e.sumFlatF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5e.sumFlatF

/-- info: 'Rv64mc.Table.LayoutP8P5e.sumFlatW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5e.sumFlatW
