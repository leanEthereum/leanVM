/-
  Rv64mc.Table.LayoutP8P5j

  Functional contracts at the image (wave 8, track P5, batch 10): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `flushesDerefF`, `flushesDerefW`: `flushes_deref` returns `Model.flushesDerefRust` (given `clmul_low`'s constant,
    its two column arrays and its callees' bounds in the static data)
  * `flushesArithF`, `flushesArithW`: `flushes_arith(opcode, multiply)` returns `Model.flushesArithRust opcode multiply`
    (given `clmul_low`'s constant, its four tables, the sum's two tables and its callees' bounds in the static data)
-/

import Rv64mc.Table.LayoutP8P5i
import Rv64mc.Table.LayoutP8P5e
import Rv64mc.Table.FlushesT7a6
import Rv64mc.Proof.Layout.FlushesDerefF
import Rv64mc.Proof.Layout.FlushesArithF
import Rv64mc.Table.FlushesT7a4

namespace Rv64mc.Table.LayoutP8P5j

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `flushes_deref` (function 190) returns `Model.flushesDerefRust`, total, given `clmul_low`'s constant, its two
    column arrays and its callees' bounds in the static data. -/
theorem flushesDerefF (hd : FieldT.ClmulTable env)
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
    FlushesDerefF.SpecF env (liftProg fns) Idx.Verifier.Layout.FlushesDeref Needs.Verifier.Layout.FlushesDeref :=
  FlushesDerefF.totalF env _ _ _ Verifier.Layout.FlushesDeref.tmpl_eq Verifier.Layout.FlushesDeref.wf hdd
    (by rw [hend, ← hnext]; decide) (by rw [hend, ← hnext]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (FormT6e.colAl env hnext hend hd) (FormT6e.prodAl env hnext hend hd)
    (RuntimeT.memcpy env (MemT.memcpyT env)) (LayoutP8P5e.sumChainF env hnext hend hd)
    (LayoutP8P5d.sumArr3F env hnext hend hd) (LayoutP8P5f.stateStepF env hnext hend hd)
    (FlushesT7a.stateStepFoot env hnext hend hd) (RuntimeT.alloc env hnext hend)
    (LayoutP8P5h.bytecodeF env hnext hend hd hdb hdc hds) (LayoutP8P5g.memoryColsF env hnext hend hd hdc hds)
    (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds) (LayoutP8P5g.memoryF env hnext hend hd hdc hds)
    (FlushesT7a.memoryFoot env hnext hend hd hdc hds) (RuntimeT.panicNounwindFmt env)

/-- **Its windowed partial contract.** -/
theorem flushesDerefW (hd : FieldT.ClmulTable env)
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
    FlushesDerefF.specW env (liftProg fns) Idx.Verifier.Layout.FlushesDeref Needs.Verifier.Layout.FlushesDeref :=
  FlushesDerefF.ofF (flushesDerefF env hnext hend hd hdb hdc hds hdd)

/-- `flushes_arith(opcode, multiply)` (function 188) returns `Model.flushesArithRust opcode multiply`, total, given
    `clmul_low`'s constant, its four tables, the sum's two tables and its callees' bounds in the static data. -/
theorem flushesArithF (hd : FieldT.ClmulTable env)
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
    FlushesArithF.SpecF env (liftProg fns) Idx.Verifier.Layout.FlushesArith Needs.Verifier.Layout.FlushesArith :=
  FlushesArithF.totalF env _ _ _ Verifier.Layout.FlushesArith.tmpl_eq Verifier.Layout.FlushesArith.wf ha0 ha1 ha2 ha3
    (by rw [hend, ← hnext]; decide) (by rw [hend, ← hnext]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (LayoutP8P5f.stateStepF env hnext hend hd) (FlushesT7a.stateStepFoot env hnext hend hd)
    (RuntimeT.alloc env hnext hend) (FormT6e.colAl env hnext hend hd) (LayoutP8P5d.colSelfF env hnext hend hd)
    (FormT6e.constantAl env hnext hend) (LayoutP8P5h.bytecodeF env hnext hend hd hdb hdc hds)
    (FormT6e.prodAl env hnext hend hd) (LayoutP8P5g.memoryColsF env hnext hend hd hdc hds)
    (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds) (LayoutP8P5d.sumMapF env hnext hend hd hm0 hm1)
    (FormAddG.specG_of (LayoutP8P5c.formAddF env hnext hend hd)) (LayoutP8P5g.memoryF env hnext hend hd hdc hds)
    (FlushesT7a.memoryFoot env hnext hend hd hdc hds) (RuntimeT.panicNounwindFmt env)

/-- **Its windowed partial contract.** -/
theorem flushesArithW (hd : FieldT.ClmulTable env)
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
    FlushesArithF.specW env (liftProg fns) Idx.Verifier.Layout.FlushesArith Needs.Verifier.Layout.FlushesArith :=
  FlushesArithF.ofF (flushesArithF env hnext hend hd hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3)

end Rv64mc.Table.LayoutP8P5j

/-- info: 'Rv64mc.Table.LayoutP8P5j.flushesDerefF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5j.flushesDerefF

/-- info: 'Rv64mc.Table.LayoutP8P5j.flushesDerefW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5j.flushesDerefW

/-- info: 'Rv64mc.Table.LayoutP8P5j.flushesArithF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5j.flushesArithF

/-- info: 'Rv64mc.Table.LayoutP8P5j.flushesArithW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5j.flushesArithW
