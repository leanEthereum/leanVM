/-
  Rv64mc.Table.LayoutP8P5h

  Functional contracts at the image (wave 8, track P5, batch 8): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `memoryIfF`, `memoryIfW`: `Flushes::memory_if` returns `Model.FlushesRust.memoryIf` (given `clmul_low`'s constant
    and `concat`'s and `spec_extend`'s bounds' words in the static data)
-/

import Rv64mc.Table.LayoutP8P5g
import Rv64mc.Table.LayoutP8P5d
import Rv64mc.Proof.Layout.MemoryIfF

namespace Rv64mc.Table.LayoutP8P5h

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `Flushes::memory_if` (function 210) returns `Model.FlushesRust.memoryIf`, total, given `clmul_low`'s constant
    and `concat`'s and `spec_extend`'s bounds' words in the static data. -/
theorem memoryIfF (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryIfF.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryIf Needs.Verifier.Layout.Flushes.MemoryIf :=
  MemoryIfF.totalF env _ _ _ Verifier.Layout.Flushes.MemoryIf.tmpl_eq Verifier.Layout.Flushes.MemoryIf.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (Table.FormT6e.constantAl env hnext hend)
    (LayoutLimbF.colAF_of (Table.FormT6e.colAl env hnext hend hd) (Table.LayoutP8P5d.colSelfF env hnext hend hd))
    (LayoutLimbF.prodAF_of (Table.FormT6e.prodAl env hnext hend hd) (Table.LayoutP8P5d.prodSelfF env hnext hend hd))
    (FormAddG.specG_of (Table.LayoutP8P5c.formAddF env hnext hend hd))
    (Table.LayoutP8P5g.countedF env hnext hend hd hdc hds)

/-- **Its windowed partial contract.** -/
theorem memoryIfW (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryIfF.specW env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryIf Needs.Verifier.Layout.Flushes.MemoryIf :=
  MemoryIfF.ofF (memoryIfF env hnext hend hd hdc hds)

end Rv64mc.Table.LayoutP8P5h

/-- info: 'Rv64mc.Table.LayoutP8P5h.memoryIfF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5h.memoryIfF

/-- info: 'Rv64mc.Table.LayoutP8P5h.memoryIfW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5h.memoryIfW
