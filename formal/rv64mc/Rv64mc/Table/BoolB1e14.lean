/-
  Rv64mc.Table.BoolB1e14

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 14, at every heap end `e₀.lowerHeap h`
  below an `e₀` whose heap ends at `HEAP_END` (`hend`), as `BoolB1e12`'s, and at a plain `env` (the `…E` forms,
  through `Env.raise`):

  * `flushesKeccakC`, `flushesKeccakCW` (`flushesKeccakCE`, `flushesKeccakCWE`): `flushes_keccak` (187) with no
    abort, returning `Model.flushesKeccakRust`, under `Fits` of the additive constant `kTC bcK` (`state_step`'s,
    `alloc`'s, `reserve`'s, twelve `col`s', `bytecode`'s, then each of the `26` cells' two `layout_limb`s, `prod` and
    `memory` or `memory_if`, `pair`'s bounded through `self`'s capacities by the closed `pc`), and its heap use that
    budget. Its callees as `BoolB1e12.flushesKeccakB`'s, but for `memory` and `memory_if` with their capacity steps
    (`BoolB1e13.memoryCW`, `memoryIfCW`). Not vacuous: `kTC bcK < 2 ^ 30` (`BoolB1eFits.keccakFits`), below the
    image's heap (`BoolB1eFits.heap_room`).

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e12
import Rv64mc.Table.BoolB1e13
import Rv64mc.Proof.Layout.FlushesKeccakC

namespace Rv64mc.Table.BoolB1e14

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
theorem flushesKeccakC :
    FlushesKeccakC.SpecC (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.FlushesKeccak
      Needs.Verifier.Layout.FlushesKeccak :=
  FlushesKeccakC.totalC (e₀.lowerHeap h) _ _ _ Verifier.Layout.FlushesKeccak.tmpl_eq Verifier.Layout.FlushesKeccak.wf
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
    (BoolB1e13.memoryIfCW e₀ h hnext hend hds hdc hd)
    (BoolB1e13.memoryCW e₀ h hnext hend hds hdc hd)

/-- Its heap use: `NEXT` at most `kTC bcK` higher. -/
theorem flushesKeccakCW :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.FlushesKeccak Needs.Verifier.Layout.FlushesKeccak
      (FlushesKeccakC.PreC (e₀.lowerHeap h))
      (fun regs m r' m' => FlushesKeccakF.PostF (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          FlushesKeccakBudC.kTC FlushesKeccakBudB.bcK)
      FlushesSetT.OutT :=
  FlushesKeccakC.withinC (flushesKeccakC e₀ h hnext hend hds hdc hd hdb hdk)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact flushesKeccakC e₀ _ hnext hend hds hdc hd hdb hdk)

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
theorem flushesKeccakCE :
    FlushesKeccakC.SpecC env (liftProg fns) Idx.Verifier.Layout.FlushesKeccak Needs.Verifier.Layout.FlushesKeccak :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    flushesKeccakC (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd hdb hdk

/-- Its heap use at `env`: `NEXT` at most `kTC bcK` higher. -/
theorem flushesKeccakCWE :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.FlushesKeccak Needs.Verifier.Layout.FlushesKeccak
      (FlushesKeccakC.PreC env)
      (fun regs m r' m' => FlushesKeccakF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FlushesKeccakBudC.kTC FlushesKeccakBudB.bcK)
      FlushesSetT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    flushesKeccakCW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd hdb hdk

end

end Rv64mc.Table.BoolB1e14

/-- info: 'Rv64mc.Table.BoolB1e14.flushesKeccakC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e14.flushesKeccakC

/-- info: 'Rv64mc.Table.BoolB1e14.flushesKeccakCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e14.flushesKeccakCW

/-- info: 'Rv64mc.Table.BoolB1e14.flushesKeccakCE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e14.flushesKeccakCE

/-- info: 'Rv64mc.Table.BoolB1e14.flushesKeccakCWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e14.flushesKeccakCWE
