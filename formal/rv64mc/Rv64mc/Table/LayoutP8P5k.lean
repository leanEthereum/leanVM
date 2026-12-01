/-
  Rv64mc.Table.LayoutP8P5k

  Functional contracts at the image (wave 8, track P5, batch 11): a total contract whose postcondition states the
  value (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `flushesKeccakF`, `flushesKeccakW`: `flushes_keccak` returns `Model.flushesKeccakRust` (given `clmul_low`'s
    constant, its table of four words and its callees' bounds in the static data)
-/

import Rv64mc.Table.LayoutP8P5
import Rv64mc.Table.LayoutP8P5e
import Rv64mc.Table.LayoutP8P5f
import Rv64mc.Table.LayoutP8P5h
import Rv64mc.Table.FlushesT7a7
import Rv64mc.Proof.Layout.FlushesKeccakF

namespace Rv64mc.Table.LayoutP8P5k

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `flushes_keccak` (function 187) returns `Model.flushesKeccakRust`, total, given `clmul_low`'s constant, its
    table and its callees' bounds in the static data. -/
theorem flushesKeccakF (hd : FieldT.ClmulTable env)
    (hdk : DataRef.InData env [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
      Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    FlushesKeccakF.SpecF env (liftProg fns) Idx.Verifier.Layout.FlushesKeccak
      Needs.Verifier.Layout.FlushesKeccak :=
  FlushesKeccakF.totalF env _ _ _ Verifier.Layout.FlushesKeccak.tmpl_eq Verifier.Layout.FlushesKeccak.wf hdk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (LayoutP8P5f.stateStepF env hnext hend hd) (RuntimeT.alloc env hnext hend)
    (RuntimeT.handleError env) (AllocT.reserveForm env hnext hend) (FormT6e.colAl env hnext hend hd)
    (LayoutP8P5h.bytecodeF env hnext hend hd hdb hdc hds)
    (KeccakCellLanesW.total Verifier.Layout.KeccakCellLanes.tmpl_eq)
    (LayoutP8P5e.layoutLimbF env hnext hend hd) (FormT6e.prodAl env hnext hend hd)
    (LayoutP8P5h.memoryIfF env hnext hend hd hdc hds) (LayoutP8P5g.memoryF env hnext hend hd hdc hds)

/-- **Its windowed partial contract.** -/
theorem flushesKeccakW (hd : FieldT.ClmulTable env)
    (hdk : DataRef.InData env [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
      Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    FlushesKeccakF.specW env (liftProg fns) Idx.Verifier.Layout.FlushesKeccak
      Needs.Verifier.Layout.FlushesKeccak :=
  FlushesKeccakF.ofF (flushesKeccakF env hnext hend hd hdk hdb hdc hds)

end Rv64mc.Table.LayoutP8P5k

/-- info: 'Rv64mc.Table.LayoutP8P5k.flushesKeccakF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5k.flushesKeccakF

/-- info: 'Rv64mc.Table.LayoutP8P5k.flushesKeccakW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5k.flushesKeccakW
