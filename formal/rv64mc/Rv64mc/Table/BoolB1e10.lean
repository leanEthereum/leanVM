/-
  Rv64mc.Table.BoolB1e10

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 10, at every heap end `e₀.lowerHeap h`
  below an `e₀` whose heap ends at `HEAP_END` (`hend`, which the functional contracts of track P5 need), as
  `BoolB1e9`'s, and at a plain `env` (the `…E` forms, through `Env.raise`):

  * `flushesSetB`, `flushesSetW` (`flushesSetBE`, `flushesSetWE`): `flushes_set` (189) with no abort, returning
    `Model.flushesSetRust`, under `Fits` of the constant `setB bcR mcR` (`state_step`'s, `alloc`'s, three `col`s',
    two `constant`s', `bytecode`'s, `prod`'s and `memory_cols`' at their calls, `pair`'s bounded by the heap used so
    far), and its heap use that budget; given `clmul_low`'s constant, its two columns and its callees' bounds'
    words. `state_step` with its value and footprint through `FlushesSetB.ssB_lower`, `memory_cols` with its
    footprint through `FlushesSetB.mcB_lower`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e9
import Rv64mc.Table.BoolB1e7
import Rv64mc.Table.LayoutP8P5i
import Rv64mc.Proof.Layout.FlushesSetB

namespace Rv64mc.Table.BoolB1e10

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

section
variable (e₀ : Env) (h : Word) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
  (hend : e₀.heapEnd = 0x78000000#64)
  (hds : DataRef.InData e₀
    [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
      Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
  (hdc : DataRef.InData e₀ [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
    Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
  (hd : FieldT.ClmulTable e₀)
  (hdb : DataRef.InData e₀ [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
    Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
  (hdf : DataRef.InData e₀ [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
    Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
include hnext hend hds hdc hd hdb hdf

/-- `flushes_set` with no abort, returning `Model.flushesSetRust`. -/
theorem flushesSetB :
    FlushesSetB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.FlushesSet
      Needs.Verifier.Layout.FlushesSet :=
  FlushesSetB.totalB (e₀.lowerHeap h) _ _ _ Verifier.Layout.FlushesSet.tmpl_eq Verifier.Layout.FlushesSet.wf hdf
    (by
      have h0 : e₀.heapEnd.toNat ≤ (Verifier.Layout.FlushesSet.link.d_c16_fd223b85.hi +
          Verifier.Layout.FlushesSet.link.d_c16_fd223b85.lo).toNat ∧
          (Verifier.Layout.FlushesSet.link.d_c16_fd223b85.hi +
            Verifier.Layout.FlushesSet.link.d_c16_fd223b85.lo).toNat + 16 ≤ e₀.nextAddr.toNat := by
        rw [hend, ← hnext]; decide
      exact ⟨Nat.le_trans (e₀.lowerHeap_heapEnd_le h) h0.1, h0.2⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (FlushesSetB.ssB_lower (by rw [hend]; decide) (BoolB1e7.stateStepW e₀ h hnext hend hd)
      (LayoutP8P5f.stateStepF e₀ hnext hend hd) (FlushesT7a.stateStepFoot e₀ hnext hend hd))
    (BoolB1a.allocW _ hnext)
    (LayoutLimbB.constBF_lower (by rw [hend]; decide) (fun v => BoolB1e.constantW (e₀.lowerHeap h) hnext v)
      (FormT6e.constantAl e₀ hnext hend))
    (BytecodeB.colAB_of (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd))))
    (BoolB1e9.bytecodeW e₀ h hnext hend hds hdc hd hdb)
    (FlushesSetB.prodAB_of (LayoutLimbB.prodSBF_lower (by rw [hend]; decide) (BoolB1e.prodW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.prodAF_of (FormT6e.prodAl e₀ hnext hend hd) (LayoutP8P5d.prodSelfF e₀ hnext hend hd))))
    (FlushesSetB.mcB_lower (by rw [hend]; decide) (BoolB1e8.memoryColsW e₀ h hnext hend hds hdc hd)
      (FlushesT7a.memoryColsFoot e₀ hnext hend hd hdc hds))
    (RuntimeT.panicNounwindFmt _)

/-- Its heap use: `NEXT` at most `setB bcR mcR` higher. -/
theorem flushesSetW :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.FlushesSet Needs.Verifier.Layout.FlushesSet
      (FlushesSetB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => FlushesSetF.PostF (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + FlushesSetB.setB FlushesSetB.bcR
          FlushesSetB.mcR)
      FlushesSetT.OutT :=
  FlushesSetB.within (flushesSetB e₀ h hnext hend hds hdc hd hdb hdf)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact flushesSetB e₀ _ hnext hend hds hdc hd hdb hdf)

end

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hlo : 0x78000000 ≤ env.staticLo.toNat)
  (hds : DataRef.InData env
    [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
      Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
  (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
    Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
  (hd : FieldT.ClmulTable env)
  (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
    Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
  (hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
    Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
include hnext hlo hds hdc hd hdb hdf

/-- `flushes_set` with no abort, at `env`. -/
theorem flushesSetBE :
    FlushesSetB.SpecB env (liftProg fns) Idx.Verifier.Layout.FlushesSet Needs.Verifier.Layout.FlushesSet :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    flushesSetB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd hdb hdf

/-- Its heap use at `env`: `NEXT` at most `setB bcR mcR` higher. -/
theorem flushesSetWE :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.FlushesSet Needs.Verifier.Layout.FlushesSet
      (FlushesSetB.PreB env)
      (fun regs m r' m' => FlushesSetF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FlushesSetB.setB FlushesSetB.bcR FlushesSetB.mcR)
      FlushesSetT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    flushesSetW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd hdb hdf

end

end Rv64mc.Table.BoolB1e10

/-- info: 'Rv64mc.Table.BoolB1e10.flushesSetB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e10.flushesSetB

/-- info: 'Rv64mc.Table.BoolB1e10.flushesSetW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e10.flushesSetW

/-- info: 'Rv64mc.Table.BoolB1e10.flushesSetBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e10.flushesSetBE

/-- info: 'Rv64mc.Table.BoolB1e10.flushesSetWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e10.flushesSetWE
