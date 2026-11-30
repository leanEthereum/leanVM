/-
  Rv64mc.Table.BoolB1e12

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 12, at every heap end `e₀.lowerHeap h`
  below an `e₀` whose heap ends at `HEAP_END` (`hend`, which the functional contracts of track P5 need), as
  `BoolB1e11`'s, and at a plain `env` (the `…E` forms, through `Env.raise`):

  * `flushesKeccakB`, `flushesKeccakW` (`flushesKeccakBE`, `flushesKeccakWE`): `flushes_keccak` (187) with no abort,
    returning `Model.flushesKeccakRust`, under `Fits` of the constant `kT bcK` (`state_step`'s, `alloc`'s,
    `reserve`'s, twelve `col`s', `bytecode`'s, then each of the `26` cells' two `layout_limb`s, `prod` and `memory` or
    `memory_if`, `pair`'s bounded by the heap used so far), and its heap use that budget; given `clmul_low`'s
    constant, its table of four words and its callees' bounds' words. `state_step` with its value and footprint
    through `FlushesSetB.ssB_lower`. Vacuous: `kT bcK` exceeds every heap (`FlushesKeccakB.preB_false`).

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e11
import Rv64mc.Proof.Layout.FlushesKeccakB

namespace Rv64mc.Table.BoolB1e12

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
  (hdk : DataRef.InData e₀ [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
    Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
include hnext hend hds hdc hd hdb hdk

/-- `flushes_keccak` with no abort, returning `Model.flushesKeccakRust`. -/
theorem flushesKeccakB :
    FlushesKeccakB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.FlushesKeccak
      Needs.Verifier.Layout.FlushesKeccak :=
  FlushesKeccakB.totalB (e₀.lowerHeap h) _ _ _ Verifier.Layout.FlushesKeccak.tmpl_eq Verifier.Layout.FlushesKeccak.wf
    hdk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (FlushesSetB.ssB_lower (by rw [hend]; decide) (BoolB1e7.stateStepW e₀ h hnext hend hd)
      (LayoutP8P5f.stateStepF e₀ hnext hend hd) (FlushesT7a.stateStepFoot e₀ hnext hend hd))
    (BoolB1a.allocW _ hnext) (RuntimeT.handleError _) (BoolB1a.reserveFormW _ hnext)
    (BytecodeB.colAB_of (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd))))
    (BoolB1e9.bytecodeW e₀ h hnext hend hds hdc hd hdb)
    (BoolB1e5.cellLanesW (e₀.lowerHeap h))
    (BoolB1e6.layoutLimbW e₀ h hnext hend hd)
    (FlushesSetB.prodAB_of (LayoutLimbB.prodSBF_lower (by rw [hend]; decide) (BoolB1e.prodW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.prodAF_of (FormT6e.prodAl e₀ hnext hend hd) (LayoutP8P5d.prodSelfF e₀ hnext hend hd))))
    (BoolB1e9.memoryIfW e₀ h hnext hend hds hdc hd)
    (BoolB1e8.memoryW e₀ h hnext hend hds hdc hd)

/-- Its heap use: `NEXT` at most `kT bcK` higher. -/
theorem flushesKeccakW :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.FlushesKeccak Needs.Verifier.Layout.FlushesKeccak
      (FlushesKeccakB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => FlushesKeccakF.PostF (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          FlushesKeccakBudB.kT FlushesKeccakBudB.bcK)
      FlushesSetT.OutT :=
  FlushesKeccakB.within (flushesKeccakB e₀ h hnext hend hds hdc hd hdb hdk)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact flushesKeccakB e₀ _ hnext hend hds hdc hd hdb hdk)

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
  (hdk : DataRef.InData env [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
    Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
include hnext hlo hds hdc hd hdb hdk

/-- `flushes_keccak` with no abort, at `env`. -/
theorem flushesKeccakBE :
    FlushesKeccakB.SpecB env (liftProg fns) Idx.Verifier.Layout.FlushesKeccak Needs.Verifier.Layout.FlushesKeccak :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    flushesKeccakB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd hdb hdk

/-- Its heap use at `env`: `NEXT` at most `kT bcK` higher. -/
theorem flushesKeccakWE :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.FlushesKeccak Needs.Verifier.Layout.FlushesKeccak
      (FlushesKeccakB.PreB env)
      (fun regs m r' m' => FlushesKeccakF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FlushesKeccakBudB.kT FlushesKeccakBudB.bcK)
      FlushesSetT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    flushesKeccakW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd hdb hdk

end

end Rv64mc.Table.BoolB1e12

/-- info: 'Rv64mc.Table.BoolB1e12.flushesKeccakB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e12.flushesKeccakB

/-- info: 'Rv64mc.Table.BoolB1e12.flushesKeccakW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e12.flushesKeccakW

/-- info: 'Rv64mc.Table.BoolB1e12.flushesKeccakBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e12.flushesKeccakBE

/-- info: 'Rv64mc.Table.BoolB1e12.flushesKeccakWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e12.flushesKeccakWE
