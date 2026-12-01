/-
  Rv64mc.Table.FlushesT7a5

  Wave 7, track T1, batch 4, at the image (`liftProg Gen.fns`): `flushes_jump` (`FlushesJumpT`), over `prod`'s,
  `col`'s and `constant`'s aligned contracts and `add`'s (`FormT6e`), and the `Flushes` steps' second contracts
  (`FlushesT7a`). Left as hypotheses, environment facts: `alloc`'s two (`RuntimeT.alloc`), `clmul_low`'s constant
  (`FieldT.ClmulTable`), and words of the static data (`DataRef.InData`: `concat`'s and `spec_extend`'s bounds through
  `counted`, `bytecode`'s bound, `flushes_jump`'s three one-word columns).

  ## Main results

  * `flushesJump`
-/

import Rv64mc.Table.FlushesT7a3
import Rv64mc.Proof.Layout.FlushesJumpT

namespace Rv64mc.Table.FlushesT7a5

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`flushes_jump` at the image** (function 191), its result's footprint allocated by the call, given its three
    columns and its callees' bounds in the static data. -/
theorem flushesJump (hd : FieldT.ClmulTable env)
    (hd1 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
      Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)])
    (hd2 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
      Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)])
    (hd3 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    FlushesJumpT.SpecT env (liftProg fns) Idx.Verifier.Layout.FlushesJump Needs.Verifier.Layout.FlushesJump :=
  FlushesJumpT.total env _ _ _ Verifier.Layout.FlushesJump.tmpl_eq Verifier.Layout.FlushesJump.wf hd1 hd2 hd3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (FormT6e.prodAl env hnext hend hd) (FormT6e.formAdd env hnext hend hd) (FormT6e.colAl env hnext hend hd)
    (FlushesT7a.stateDerivedFoot env hnext hend hd) (RuntimeT.alloc env hnext hend)
    (FormT6e.constantAl env hnext hend) (FlushesT7a.bytecode env hnext hend hd hdb hdc hds)
    (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds) (RuntimeT.panicNounwindFmt env)

end Rv64mc.Table.FlushesT7a5

/-- info: 'Rv64mc.Table.FlushesT7a5.flushesJump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a5.flushesJump
