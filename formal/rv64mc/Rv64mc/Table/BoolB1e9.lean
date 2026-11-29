/-
  Rv64mc.Table.BoolB1e9

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 9, at every heap end `e₀.lowerHeap h`
  below an `e₀` whose heap ends at `HEAP_END` (`hend`, which the functional contracts of track P5 need), as
  `BoolB1e8`'s, and at a plain `env` (the `…E` forms, through `Env.raise`):

  * `memoryIfB`, `memoryIfW` (`memoryIfBE`, `memoryIfWE`): `Flushes::memory_if` (210) with no abort, returning
    `Model.FlushesRust.memoryIf`, under `Fits` of `miBudget` (`col`'s `62`, two `prod`s' `70`, the two `add`s'
    `asBudget` over the Model's operands, `constant`'s `47`, `counted`'s at its call), and its heap use that budget;
    given `clmul_low`'s constant and `concat`'s and `spec_extend`'s bounds' words.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e8
import Rv64mc.Table.BoolB1e5
import Rv64mc.Proof.Layout.MemoryIfB

namespace Rv64mc.Table.BoolB1e9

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
include hnext hend hds hdc hd

/-- `Flushes::memory_if` with no abort, returning `Model.FlushesRust.memoryIf`. -/
theorem memoryIfB :
    MemoryIfB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryIf
      Needs.Verifier.Layout.Flushes.MemoryIf :=
  MemoryIfB.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.Flushes.MemoryIf.tmpl_eq
    Verifier.Layout.Flushes.MemoryIf.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (LayoutLimbB.constBF_lower (by rw [hend]; decide) (fun v => BoolB1e.constantW (e₀.lowerHeap h) hnext v)
      (FormT6e.constantAl e₀ hnext hend))
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    (LayoutLimbB.prodSBF_lower (by rw [hend]; decide) (BoolB1e.prodW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.prodAF_of (FormT6e.prodAl e₀ hnext hend hd) (LayoutP8P5d.prodSelfF e₀ hnext hend hd)))
    (FormAddGB.specGB_of fun f os lo lo2 hi2 => BoolB1e5.formAddW e₀ h hnext hend hd f os lo lo2 hi2)
    (BoolB1e8.countedW e₀ h hnext hend hds hdc hd)

/-- Its heap use: `NEXT` at most `miBudget` higher. -/
theorem memoryIfW (fl : LeanVM.Protocol.Verifier.Flushes) (flag : Nat) (addr : LeanVM.Protocol.Verifier.Form)
    (c : Nat) (vals : List LeanVM.Protocol.Verifier.Form) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryIf
      Needs.Verifier.Layout.Flushes.MemoryIf (MemoryIfB.PreB (e₀.lowerHeap h) fl flag addr c vals)
      (fun regs m r' m' => MemoryIfF.PostF (e₀.lowerHeap h) fl addr vals regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          MemoryIfB.miBudget flag addr c vals regs m)
      PairT.OutT :=
  MemoryIfB.within (memoryIfB e₀ h hnext hend hds hdc hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact memoryIfB e₀ _ hnext hend hds hdc hd) fl flag addr c vals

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
include hnext hlo hds hdc hd

/-- `Flushes::memory_if` with no abort, at `env`. -/
theorem memoryIfBE :
    MemoryIfB.SpecB env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryIf Needs.Verifier.Layout.Flushes.MemoryIf :=
  fun fl flag addr c vals => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    memoryIfB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd fl flag addr c vals

/-- Its heap use at `env`: `NEXT` at most `miBudget` higher. -/
theorem memoryIfWE (fl : LeanVM.Protocol.Verifier.Flushes) (flag : Nat) (addr : LeanVM.Protocol.Verifier.Form)
    (c : Nat) (vals : List LeanVM.Protocol.Verifier.Form) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryIf Needs.Verifier.Layout.Flushes.MemoryIf
      (MemoryIfB.PreB env fl flag addr c vals)
      (fun regs m r' m' => MemoryIfF.PostF env fl addr vals regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryIfB.miBudget flag addr c vals regs m)
      PairT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    memoryIfW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd fl flag addr c vals

end

end Rv64mc.Table.BoolB1e9

/-- info: 'Rv64mc.Table.BoolB1e9.memoryIfB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e9.memoryIfB

/-- info: 'Rv64mc.Table.BoolB1e9.memoryIfW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e9.memoryIfW

/-- info: 'Rv64mc.Table.BoolB1e9.memoryIfBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e9.memoryIfBE

/-- info: 'Rv64mc.Table.BoolB1e9.memoryIfWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e9.memoryIfWE
