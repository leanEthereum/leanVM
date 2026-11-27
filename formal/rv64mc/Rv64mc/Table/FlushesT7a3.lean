/-
  Rv64mc.Table.FlushesT7a3

  Wave 7, track T1, batch 3, at the image (`liftProg Gen.fns`): `layout_limb` (`LayoutLimbT`), over `constant`'s,
  `col`'s and `prod`'s aligned contracts (`FormT6e`) and the sum over the flattened option (`FormT7a.sumFlat`);
  `flushes_set` (`FlushesSetT`), over the `Flushes` steps' second contracts (`FlushesT7a`). Left as hypotheses,
  environment facts: `alloc`'s two (`RuntimeT.alloc`), `clmul_low`'s constant (`FieldT.ClmulTable`, through `col`,
  `prod` and `add`), and words of the static data (`DataRef.InData`: `concat`'s and `spec_extend`'s bounds through
  `counted`, `bytecode`'s bound, `flushes_set`'s two columns).

  ## Main results

  * `layoutLimb`, `flushesSet`
-/

import Rv64mc.Table.FormT7a
import Rv64mc.Proof.Layout.LayoutLimbT
import Rv64mc.Table.FlushesT7a
import Rv64mc.Proof.Layout.FlushesSetT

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

/-- **`flushes_set` at the image** (function 189), its result's footprint allocated by the call, given its two
    columns and its callees' bounds in the static data. -/
theorem flushesSet (hd : FieldT.ClmulTable env)
    (hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
      Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    FlushesSetT.SpecT env (liftProg fns) Idx.Verifier.Layout.FlushesSet Needs.Verifier.Layout.FlushesSet :=
  FlushesSetT.total env _ _ _ Verifier.Layout.FlushesSet.tmpl_eq Verifier.Layout.FlushesSet.wf hdf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (FlushesT7a.stateStepFoot env hnext hend hd) (RuntimeT.alloc env hnext hend) (FormT6e.constantAl env hnext hend)
    (FormT6e.colAl env hnext hend hd) (FlushesT7a.bytecode env hnext hend hd hdb hdc hds)
    (FormT6e.prodAl env hnext hend hd) (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds)
    (RuntimeT.panicNounwindFmt env)

end Rv64mc.Table.FlushesT7a3

/-- info: 'Rv64mc.Table.FlushesT7a3.layoutLimb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a3.layoutLimb

/-- info: 'Rv64mc.Table.FlushesT7a3.flushesSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a3.flushesSet
