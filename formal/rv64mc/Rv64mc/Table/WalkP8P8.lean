/-
  Rv64mc.Table.WalkP8P8

  `walk`'s (function 42) functional part around `verify_bus_balance` (48) at the image (`liftProg Gen.fns`):
  `WalkW.P48W` with 48's corrected functional total contract `BusP8P6g.verifyBusBalanceF`, which discharges
  `WalkW.p48W`'s named hypothesis. The other parts of `walk`'s functional proof (`WalkW.totalF`) are not yet all
  proved, so `walk`'s own `Table` theorem is not here. Open: the hypotheses of `verifyBusBalanceF` (the allocator's
  two facts, `staticHi = nextAddr`, the keccak and clmul tables, static words).

  ## Main results

  * `walkP48`
-/

import Rv64mc.Proof.WalkW.P48
import Rv64mc.Table.BusP8P6g

namespace Rv64mc.Table.WalkP8P8

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`walk`'s part around `verify_bus_balance`, at the image.** -/
theorem walkP48 (hhi : env.staticHi = env.nextAddr) (hk : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfe : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)])
    (hfv : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
    (hz : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91,
      Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)])
    (hw : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c16_4cbbd8ca,
      Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)]) :
    WalkW.P48W env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk := by
  rw [← WalkW.P48Wa_eq]
  exact WalkW.p48W _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide)
    (BusP8P6g.verifyBusBalanceF env hnext hend hhi hk hc hdiv hfe hfv hz hw hfd)

end Rv64mc.Table.WalkP8P8

/-- info: 'Rv64mc.Table.WalkP8P8.walkP48' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P8.walkP48
