/-
  Rv64mc.Table.LayoutT7a6

  Wave 7, track T1, batch 6, at the image (`liftProg Gen.fns`): `tables` (`TablesT`), over the five `Flushes`
  builders' contracts (`FlushesT7a7`, `FlushesT7a4`, `FlushesT7a3`, `FlushesT7a6`, `FlushesT7a5`), `from_elem::<E>`'s
  (`VecT2`), `keccak_f`'s (`HashT`) and the runtime's (`RuntimeT`, `MemT`). Left as hypotheses, environment facts:
  `alloc`'s two (`RuntimeT.alloc`), `clmul_low`'s constant (`FieldT.ClmulTable`), `keccak_f`'s tables
  (`HashT.KeccakTables`), and the words of the static data the builders read (`DataRef.InData`).

  ## Main results

  * `tables`
-/

import Rv64mc.Table.FlushesT7a7
import Rv64mc.Table.FlushesT7a4
import Rv64mc.Table.FlushesT7a5
import Rv64mc.Table.FlushesT7a6
import Rv64mc.Table.VecT2
import Rv64mc.Table.HashT
import Rv64mc.Proof.Layout.TablesT

namespace Rv64mc.Table.LayoutT7a6

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`tables` at the image** (function 175), given the static data its builders and `keccak_f` read. -/
theorem tables (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
    (hdk : DataRef.InData env [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
      Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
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
      Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)])
    (hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
      Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
    (hdd : DataRef.InData env [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
      Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)])
    (hd1 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
      Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)])
    (hd2 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
      Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)])
    (hd3 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)]) :
    TablesBaseT.SpecT env (liftProg fns) Idx.Verifier.Layout.Tables Needs.Verifier.Layout.Tables :=
  TablesT.total env _ _ _ Verifier.Layout.Tables.tmpl_eq Verifier.Layout.Tables.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (FlushesT7a7.flushesKeccak env hnext hend hd hdk hdb hdc hds) (VecT2.fromElemE env hnext hend)
    (RuntimeT.memset env) (HashT.keccakFT env hk) (RuntimeT.memcpy env (MemT.memcpyT env))
    (RuntimeT.sliceIndexFail env) (RuntimeT.alloc env hnext hend)
    (FlushesT7a4.flushesArith env hnext hend hd hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3)
    (FlushesT7a3.flushesSet env hnext hend hd hdf hdb hdc hds)
    (FlushesT7a6.flushesDeref env hnext hend hd hdb hdc hds hdd)
    (FlushesT7a5.flushesJump env hnext hend hd hd1 hd2 hd3 hdb hdc hds) (RuntimeT.panicNounwindFmt env)

end Rv64mc.Table.LayoutT7a6

/-- info: 'Rv64mc.Table.LayoutT7a6.tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutT7a6.tables
