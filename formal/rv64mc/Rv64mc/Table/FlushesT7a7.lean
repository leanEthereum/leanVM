/-
  Rv64mc.Table.FlushesT7a7

  Wave 7, track T1, batch 5, at the image (`liftProg Gen.fns`): `flushes_keccak` (`FlushesKeccakT`), over
  `state_step`'s (`FlushesT6e`), `memory`'s and `memory_if`'s (`FlushesT6g`) plain contracts, `layout_limb`'s
  (`FlushesT7a3`), `bytecode`'s (`FlushesT7a`), `keccak_cell_lanes`' (`CellLanesT`), `reserve`'s (`AllocT`) and
  `col`'s and `prod`'s aligned contracts (`FormT6e`). Left as hypotheses, environment facts: `alloc`'s two
  (`RuntimeT.alloc`), `clmul_low`'s constant (`FieldT.ClmulTable`), and words of the static data (`DataRef.InData`:
  `concat`'s and `spec_extend`'s bounds through `counted`, `bytecode`'s bound, `flushes_keccak`'s table of four
  words).

  ## Main results

  * `flushesKeccak`
-/

import Rv64mc.Table.FlushesT7a3
import Rv64mc.Table.FlushesT6g
import Rv64mc.Table.AllocT
import Rv64mc.Table.CellLanesT
import Rv64mc.Proof.Layout.FlushesKeccakT

namespace Rv64mc.Table.FlushesT7a7

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`flushes_keccak` at the image** (function 187), given its table and its callees' bounds in the static data. -/
theorem flushesKeccak (hd : FieldT.ClmulTable env)
    (hdk : DataRef.InData env [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
      Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    FlushesKeccakBaseT.SpecT env (liftProg fns) Idx.Verifier.Layout.FlushesKeccak
      Needs.Verifier.Layout.FlushesKeccak :=
  FlushesKeccakT.total env _ _ _ Verifier.Layout.FlushesKeccak.tmpl_eq Verifier.Layout.FlushesKeccak.wf hdk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (FlushesT6e.stateStep env hnext hend hd) (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env)
    (AllocT.reserveForm env hnext hend) (FormT6e.colAl env hnext hend hd)
    (FlushesT7a.bytecode env hnext hend hd hdb hdc hds) (CellLanesT.keccakCellLanesT env)
    (FlushesT7a3.layoutLimb env hnext hend hd) (FormT6e.prodAl env hnext hend hd)
    (FlushesT6g.memoryIf env hnext hend hd hdc hds) (FlushesT6g.memory env hnext hend hd hdc hds)

end Rv64mc.Table.FlushesT7a7

/-- info: 'Rv64mc.Table.FlushesT7a7.flushesKeccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a7.flushesKeccak
