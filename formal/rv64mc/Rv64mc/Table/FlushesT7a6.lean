/-
  Rv64mc.Table.FlushesT7a6

  `flushes_deref` (`FlushesDerefT`) at the image (`liftProg Gen.fns`), over the `Flushes` steps' second contracts
  (`FlushesT7a`) and the two sums (`FormT7a.sumChain`, `FormT6g.sumArr3`). Left as hypotheses, environment facts:
  `alloc`'s two (`RuntimeT.alloc`), `clmul_low`'s constant (`FieldT.ClmulTable`), the bounds' words of `bytecode`,
  `concat` and `spec_extend` (`DataRef.InData`, as their callees' instances ask), and `flushes_deref`'s own two
  column arrays (`DataRef.InData`).

  ## Main results

  * `flushesDeref`
-/

import Rv64mc.Table.FlushesT7a
import Rv64mc.Table.FormT7a
import Rv64mc.Proof.Layout.FlushesDerefT

namespace Rv64mc.Table.FlushesT7a6

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`flushes_deref` at the image** (function 190), its `Flushes` built from fresh memory. -/
theorem flushesDeref (hd : FieldT.ClmulTable env)
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
    (hdd : DataRef.InData env [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
      Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)]) :
    FlushesDerefBaseT.SpecT env (liftProg fns) Idx.Verifier.Layout.FlushesDeref
      Needs.Verifier.Layout.FlushesDeref :=
  FlushesDerefT.total env _ _ _ Verifier.Layout.FlushesDeref.tmpl_eq Verifier.Layout.FlushesDeref.wf hdd
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (FormT6e.colAl env hnext hend hd) (FormT6e.prodAl env hnext hend hd)
    (RuntimeT.memcpy env (MemT.memcpyT env)) (FormT7a.sumChain env hnext hend hd)
    (FormT6g.sumArr3 env hnext hend hd) (FlushesT7a.stateStepFoot env hnext hend hd) (RuntimeT.alloc env hnext hend)
    (FlushesT7a.bytecode env hnext hend hd hdb hdc hds) (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds)
    (FlushesT7a.memoryFoot env hnext hend hd hdc hds) (RuntimeT.panicNounwindFmt env)

end Rv64mc.Table.FlushesT7a6

/-- info: 'Rv64mc.Table.FlushesT7a6.flushesDeref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a6.flushesDeref
