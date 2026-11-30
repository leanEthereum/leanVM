/-
  Rv64mc.Table.BoolB1e16

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 16, at an `env` whose static data lies
  above the image's heap end (`hlo`), as the `…E` forms of `BoolB1e10`, `BoolB1e11` and `BoolB1e14`:

  * `tablesB`, `tablesW`: `tables` (175) with no abort, `TablesBaseT.PostT` under `Fits` of the constant `tB`
    (`TablesBudB.tB`: `flushes_keccak`'s `kTC bcK`, `from_elem`'s at `92`, `13`, `13`, `7`, `14` and `14`,
    `alloc(480)`'s, `flushes_arith`'s at both opcodes, `flushes_set`'s, `flushes_deref`'s and `flushes_jump`'s), and
    its heap use that budget. Its callees are their `…WE` or `…W` forms, `memset` and `keccak_f` keeping `NEXT`
    (`BoolB1e15`). Not vacuous: `tB < 2 ^ 30` (`BoolB1eFits.tablesFits`), below the image's heap
    (`BoolB1eFits.heap_room`).

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e10
import Rv64mc.Table.BoolB1e11
import Rv64mc.Table.BoolB1e14
import Rv64mc.Table.BoolB1e15
import Rv64mc.Table.BoolB1a3
import Rv64mc.Table.MemT
import Rv64mc.Proof.Layout.TablesB

namespace Rv64mc.Table.BoolB1e16

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hlo : 0x78000000 ≤ env.staticLo.toNat) (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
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
    Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)])
include hnext hlo hd hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3

/-- `tables` with no abort. -/
theorem tablesB : TablesB.SpecB env (liftProg fns) Idx.Verifier.Layout.Tables Needs.Verifier.Layout.Tables :=
  TablesB.totalB env _ _ _ Verifier.Layout.Tables.tmpl_eq Verifier.Layout.Tables.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (BoolB1e14.flushesKeccakCWE env hnext hlo hds hdc hd hdb hdk) (BoolB1a3.fromElemEW env hnext)
    (BoolB1e15.memsetW env) (BoolB1e15.keccakFW env hk) (RuntimeT.memcpy env (MemT.memcpyT env))
    (RuntimeT.sliceIndexFail env) (BoolB1a.allocW env hnext)
    (BoolB1e11.flushesArithWE env hnext hlo hds hdc hd hdb hm0 hm1 ha0 ha1 ha2 ha3)
    (BoolB1e10.flushesSetWE env hnext hlo hds hdc hd hdb hdf)
    (BoolB1e11.flushesDerefWE env hnext hlo hds hdc hd hdb hdd)
    (BoolB1e10.flushesJumpWE env hnext hlo hds hdc hd hdb hd1 hd2 hd3) (RuntimeT.panicNounwindFmt env)

/-- Its heap use: `NEXT` at most `tB` higher. -/
theorem tablesW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Tables Needs.Verifier.Layout.Tables (TablesB.PreB env)
      (fun regs m r' m' => TablesBaseT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + TablesBudB.tB)
      Spec.Runtime.SretVecOut :=
  TablesB.within (tablesB env hnext hlo hd hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3)
    fun hE => tablesB (env.lowerHeap hE) hnext hlo hd hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3

end

end Rv64mc.Table.BoolB1e16

/-- info: 'Rv64mc.Table.BoolB1e16.tablesB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e16.tablesB

/-- info: 'Rv64mc.Table.BoolB1e16.tablesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e16.tablesW
