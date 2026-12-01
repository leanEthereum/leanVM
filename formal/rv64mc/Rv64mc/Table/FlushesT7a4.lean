/-
  Rv64mc.Table.FlushesT7a4

  `flushes_arith` (`FlushesArithT`) at the image (`liftProg Gen.fns`), over the `Flushes` steps' second contracts
  (`FlushesT7a`) and the sums over the mapped triples (`FormT7a.sumMap`). Left as hypotheses, environment facts:
  `alloc`'s two (`RuntimeT.alloc`), `clmul_low`'s constant (`FieldT.ClmulTable`), the bounds' words of `bytecode`,
  `concat` and `spec_extend` and the sum's two tables (`DataRef.InData`, as their callees' instances ask), and
  `flushes_arith`'s own four static tables: the two column pairs and the two triple tables (`DataRef.InData`).

  ## Main results

  * `flushesArith`
-/

import Rv64mc.Table.FlushesT7a
import Rv64mc.Table.FormT7a
import Rv64mc.Proof.Layout.FlushesArithT

namespace Rv64mc.Table.FlushesT7a4

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`flushes_arith` at the image** (function 188), its `Flushes` built from fresh memory. -/
theorem flushesArith (hd : FieldT.ClmulTable env)
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
    (hm0 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
    (hm1 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)])
    (ha0 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_493630ab,
      Verifier.Layout.FlushesArith.d_c16_493630ab_words)])
    (ha1 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_1f281a4e,
      Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)])
    (ha2 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c48_d54022a9,
      Verifier.Layout.FlushesArith.d_c48_d54022a9_words)])
    (ha3 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c72_414ecd3a,
      Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)]) :
    FlushesArithPartsT.SpecT env (liftProg fns) Idx.Verifier.Layout.FlushesArith
      Needs.Verifier.Layout.FlushesArith :=
  FlushesArithT.total env _ _ _ Verifier.Layout.FlushesArith.tmpl_eq Verifier.Layout.FlushesArith.wf ha0 ha1 ha2 ha3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (FlushesT7a.stateStepFoot env hnext hend hd) (RuntimeT.alloc env hnext hend)
    (FormT6e.colAl env hnext hend hd) (FormT6e.constantAl env hnext hend)
    (FlushesT7a.bytecode env hnext hend hd hdb hdc hds) (FormT6e.prodAl env hnext hend hd)
    (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds) (FormT7a.sumMap env hnext hend hd hm0 hm1)
    (FormT6e.formAdd env hnext hend hd) (FlushesT7a.memoryFoot env hnext hend hd hdc hds)
    (RuntimeT.panicNounwindFmt env)

end Rv64mc.Table.FlushesT7a4

/-- info: 'Rv64mc.Table.FlushesT7a4.flushesArith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a4.flushesArith
