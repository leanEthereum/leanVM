/-
  Rv64mc.Table.BoolB1e8

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 8, at every heap end `e₀.lowerHeap h`
  below an `e₀` whose heap ends at `HEAP_END` (`hend`, which the functional `clone` of track P5 needs), as
  `BoolB1e5`'s, and at a plain `env` (the `…E` forms, through `Env.raise`):

  * `specExtendFormB`, `specExtendFormW` (`specExtendFormBE`, `specExtendFormWE`): `Vec<Form>::spec_extend` from a
    slice (202) with no abort, cloning its source, under `Fits` of `seBudget fs` (`reserve`'s charge and the source's
    clones from their Model values), and its heap use that budget; given its bound's word in the static data.
  * `concatFormB`, `concatFormW` (`concatFormBE`, `concatFormWE`): `<[&[Form]] as Concat<Form>>::concat` (199) with
    no abort, concatenating its slices, under `Fits` of `ccBudget fs0 fs1 fs2` (the result's block and three
    `spec_extend`s, from the slices' Model values), and its heap use that budget; given its bound's word and
    `spec_extend`'s.
  * `countedB`, `countedW` (`countedBE`, `countedWE`): `Flushes::counted` (198) with no abort, returning
    `Model.FlushesRust.counted`, under `Fits` of `cntBudget` (both `concat`s' `ccBudget`, `col`'s `62`, `pair`'s
    `pairBudget` at entry), and its heap use that budget; given `clmul_low`'s constant and both bounds' words; `pair`
    through `CountedB.pairBF_lower` (its no-abort contract and its functional ones at `e₀`).
  * `memoryB`, `memoryW` (`memoryBE`, `memoryWE`): `Flushes::memory` (197) with no abort, returning
    `Model.FlushesRust.memory`, under `Fits` of `memBudget` (`constant`'s `47`, `col`'s `62`, `counted`'s at its call),
    and its heap use that budget; the same hypotheses.
  * `memoryColsB`, `memoryColsW` (`memoryColsBE`, `memoryColsWE`): `Flushes::memory_cols` (196) with no abort,
    returning `Model.FlushesRust.memoryCols`, under `Fits` of `mcBudget` (`218` for two `constant`s and two `col`s,
    `memory`'s at its call), and its heap use that budget; the same hypotheses.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e7
import Rv64mc.Table.LayoutP8P5g
import Rv64mc.Proof.Layout.SpecExtendFormB
import Rv64mc.Proof.Layout.ConcatFormB
import Rv64mc.Proof.Layout.CountedB
import Rv64mc.Proof.Layout.MemoryB
import Rv64mc.Proof.Layout.MemoryColsB

namespace Rv64mc.Table.BoolB1e8

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

section
variable (e₀ : Env) (h : Word) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
  (hend : e₀.heapEnd = 0x78000000#64)
  (hds : DataRef.InData e₀
    [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
      Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
include hnext hend hds

/-- `Vec<Form>::spec_extend` from a slice with no abort, cloning its source. -/
theorem specExtendFormB :
    SpecExtendFormB.SpecB (e₀.lowerHeap h) (liftProg fns)
      Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend :=
  SpecExtendFormB.total (e₀.lowerHeap h) _ _ Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link
    Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.tmpl_eq
    Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.wf hds (by decide) (by decide) (by decide)
    (by decide) (BoolB1a.reserveFormW _ hnext) (BoolB1a.allocW _ hnext)
    (AddScaledInsB.cloneBF_lower (by rw [hend]; decide) (BoolB1a3.cloneUsizeW _ hnext)
      (LayoutP8P5c.cloneUsizeF e₀ hnext hend))
    (RuntimeT.handleError _)

/-- Its heap use: `NEXT` at most `seBudget fs` higher. -/
theorem specExtendFormW (fs : List LeanVM.Protocol.Verifier.Form) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      (SpecExtendFormB.PreB (e₀.lowerHeap h) fs)
      (fun regs m r' m' => SpecExtendFormF.PostF (e₀.lowerHeap h) fs regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + SpecExtendFormB.seBudget fs regs m)
      SpecExtendFormT.OutT :=
  SpecExtendFormB.within (specExtendFormB e₀ h hnext hend hds)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact specExtendFormB e₀ _ hnext hend hds) fs

variable (hdc : DataRef.InData e₀ [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
    Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
include hdc

/-- `<[&[Form]] as Concat<Form>>::concat` with no abort, concatenating its slices. -/
theorem concatFormB :
    ConcatFormB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat
      Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat :=
  ConcatFormB.total (e₀.lowerHeap h) _ _ Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link
    Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.tmpl_eq Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.wf hdc
    (by decide) (by decide) (by decide) (BoolB1a.allocW _ hnext) (specExtendFormW e₀ h hnext hend hds)
    (RuntimeT.handleError _)

/-- Its heap use: `NEXT` at most `ccBudget fs0 fs1 fs2` higher. -/
theorem concatFormW (fs0 fs1 fs2 : List LeanVM.Protocol.Verifier.Form) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat
      Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat (ConcatFormB.PreB (e₀.lowerHeap h) fs0 fs1 fs2)
      (fun regs m r' m' => ConcatFormF.PostF (e₀.lowerHeap h) fs0 fs1 fs2 regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + ConcatFormB.ccBudget fs0 fs1 fs2)
      Spec.Runtime.SretVecOut :=
  ConcatFormB.within (concatFormB e₀ h hnext hend hds hdc)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact concatFormB e₀ _ hnext hend hds hdc) fs0 fs1 fs2

variable (hd : FieldT.ClmulTable e₀)
include hd

/-- `Flushes::counted` with no abort, returning `Model.FlushesRust.counted`. -/
theorem countedB :
    CountedB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.Counted
      Needs.Verifier.Layout.Flushes.Counted :=
  CountedB.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.Flushes.Counted.tmpl_eq Verifier.Layout.Flushes.Counted.wf
    (by decide) (by decide) (by decide) (concatFormW e₀ h hnext hend hds hdc)
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    (CountedB.pairBF_lower (by rw [hend]; decide) (StateDerivedB.pfB_of (BoolB1e7.pairB (e₀.lowerHeap h) hnext))
      (FlushesT6e.pairForm e₀ hnext hend) (LayoutP8P5b.pairF e₀ hnext hend))

/-- Its heap use: `NEXT` at most `cntBudget` higher. -/
theorem countedW (fl : LeanVM.Protocol.Verifier.Flushes) (pre : List LeanVM.Protocol.Verifier.Form)
    (counter : LeanVM.Protocol.Verifier.Form) (suffix : List LeanVM.Protocol.Verifier.Form) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.Counted Needs.Verifier.Layout.Flushes.Counted
      (CountedB.PreB (e₀.lowerHeap h) fl pre counter suffix)
      (fun regs m r' m' => CountedF.PostF (e₀.lowerHeap h) fl pre counter suffix regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          CountedB.cntBudget pre counter suffix regs m)
      PairT.OutT :=
  CountedB.within (countedB e₀ h hnext hend hds hdc hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact countedB e₀ _ hnext hend hds hdc hd) fl pre counter suffix

/-- `Flushes::memory` with no abort, returning `Model.FlushesRust.memory`. -/
theorem memoryB :
    MemoryB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.Memory
      Needs.Verifier.Layout.Flushes.Memory :=
  MemoryB.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.Flushes.Memory.tmpl_eq Verifier.Layout.Flushes.Memory.wf
    (by decide) (by decide) (by decide)
    (LayoutLimbB.constBF_lower (by rw [hend]; decide) (fun v => BoolB1e.constantW (e₀.lowerHeap h) hnext v)
      (FormT6e.constantAl e₀ hnext hend))
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    (countedW e₀ h hnext hend hds hdc hd)

/-- Its heap use: `NEXT` at most `memBudget` higher. -/
theorem memoryW (fl : LeanVM.Protocol.Verifier.Flushes) (addr : LeanVM.Protocol.Verifier.Form) (c : Nat)
    (vals : List LeanVM.Protocol.Verifier.Form) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.Memory Needs.Verifier.Layout.Flushes.Memory
      (MemoryB.PreB (e₀.lowerHeap h) fl addr c vals)
      (fun regs m r' m' => MemoryF.PostF (e₀.lowerHeap h) fl addr vals regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + MemoryB.memBudget addr c vals regs m)
      PairT.OutT :=
  MemoryB.within (memoryB e₀ h hnext hend hds hdc hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact memoryB e₀ _ hnext hend hds hdc hd) fl addr c vals

/-- `Flushes::memory_cols` with no abort, returning `Model.FlushesRust.memoryCols`. -/
theorem memoryColsB :
    MemoryColsB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryCols
      Needs.Verifier.Layout.Flushes.MemoryCols :=
  MemoryColsB.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.Flushes.MemoryCols.tmpl_eq
    Verifier.Layout.Flushes.MemoryCols.wf (by decide) (by decide) (by decide)
    (LayoutLimbB.constBF_lower (by rw [hend]; decide) (fun v => BoolB1e.constantW (e₀.lowerHeap h) hnext v)
      (FormT6e.constantAl e₀ hnext hend))
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    (memoryW e₀ h hnext hend hds hdc hd)

/-- Its heap use: `NEXT` at most `mcBudget` higher. -/
theorem memoryColsW (fl : LeanVM.Protocol.Verifier.Flushes) (addr : LeanVM.Protocol.Verifier.Form) (c : Nat)
    (cols : List Word) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryCols
      Needs.Verifier.Layout.Flushes.MemoryCols (MemoryColsB.PreB (e₀.lowerHeap h) fl addr c cols)
      (fun regs m r' m' => MemoryColsF.PostF (e₀.lowerHeap h) fl addr cols regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + MemoryColsB.mcBudget addr c cols regs m)
      PairT.OutT :=
  MemoryColsB.within (memoryColsB e₀ h hnext hend hds hdc hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact memoryColsB e₀ _ hnext hend hds hdc hd) fl addr c cols

end

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hlo : 0x78000000 ≤ env.staticLo.toNat)
  (hds : DataRef.InData env
    [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
      Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
include hnext hlo hds

/-- `Vec<Form>::spec_extend` from a slice with no abort, at `env`. -/
theorem specExtendFormBE :
    SpecExtendFormB.SpecB env (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend :=
  fun fs => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    specExtendFormB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds fs

/-- Its heap use at `env`: `NEXT` at most `seBudget fs` higher. -/
theorem specExtendFormWE (fs : List LeanVM.Protocol.Verifier.Form) :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (SpecExtendFormB.PreB env fs)
      (fun regs m r' m' => SpecExtendFormF.PostF env fs regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SpecExtendFormB.seBudget fs regs m)
      SpecExtendFormT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    specExtendFormW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds fs

variable (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
    Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
include hdc

/-- `<[&[Form]] as Concat<Form>>::concat` with no abort, at `env`. -/
theorem concatFormBE :
    ConcatFormB.SpecB env (liftProg fns) Idx.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat
      Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat :=
  fun fs0 fs1 fs2 => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    concatFormB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc fs0 fs1 fs2

/-- Its heap use at `env`: `NEXT` at most `ccBudget fs0 fs1 fs2` higher. -/
theorem concatFormWE (fs0 fs1 fs2 : List LeanVM.Protocol.Verifier.Form) :
    HoldsT env (liftProg fns) Idx.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat
      Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat (ConcatFormB.PreB env fs0 fs1 fs2)
      (fun regs m r' m' => ConcatFormF.PostF env fs0 fs1 fs2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ConcatFormB.ccBudget fs0 fs1 fs2)
      Spec.Runtime.SretVecOut :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    concatFormW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc fs0 fs1 fs2

variable (hd : FieldT.ClmulTable env)
include hd

/-- `Flushes::counted` with no abort, at `env`. -/
theorem countedBE :
    CountedB.SpecB env (liftProg fns) Idx.Verifier.Layout.Flushes.Counted Needs.Verifier.Layout.Flushes.Counted :=
  fun fl pre counter suffix => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    countedB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd fl pre counter suffix

/-- Its heap use at `env`: `NEXT` at most `cntBudget` higher. -/
theorem countedWE (fl : LeanVM.Protocol.Verifier.Flushes) (pre : List LeanVM.Protocol.Verifier.Form)
    (counter : LeanVM.Protocol.Verifier.Form) (suffix : List LeanVM.Protocol.Verifier.Form) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Flushes.Counted Needs.Verifier.Layout.Flushes.Counted
      (CountedB.PreB env fl pre counter suffix)
      (fun regs m r' m' => CountedF.PostF env fl pre counter suffix regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountedB.cntBudget pre counter suffix regs m)
      PairT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    countedW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd fl pre counter suffix

/-- `Flushes::memory` with no abort, at `env`. -/
theorem memoryBE :
    MemoryB.SpecB env (liftProg fns) Idx.Verifier.Layout.Flushes.Memory Needs.Verifier.Layout.Flushes.Memory :=
  fun fl addr c vals => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    memoryB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd fl addr c vals

/-- Its heap use at `env`: `NEXT` at most `memBudget` higher. -/
theorem memoryWE (fl : LeanVM.Protocol.Verifier.Flushes) (addr : LeanVM.Protocol.Verifier.Form) (c : Nat)
    (vals : List LeanVM.Protocol.Verifier.Form) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Flushes.Memory Needs.Verifier.Layout.Flushes.Memory
      (MemoryB.PreB env fl addr c vals)
      (fun regs m r' m' => MemoryF.PostF env fl addr vals regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryB.memBudget addr c vals regs m)
      PairT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    memoryW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd fl addr c vals

/-- `Flushes::memory_cols` with no abort, at `env`. -/
theorem memoryColsBE :
    MemoryColsB.SpecB env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryCols
      Needs.Verifier.Layout.Flushes.MemoryCols :=
  fun fl addr c cols => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    memoryColsB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd fl addr c cols

/-- Its heap use at `env`: `NEXT` at most `mcBudget` higher. -/
theorem memoryColsWE (fl : LeanVM.Protocol.Verifier.Flushes) (addr : LeanVM.Protocol.Verifier.Form) (c : Nat)
    (cols : List Word) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryCols Needs.Verifier.Layout.Flushes.MemoryCols
      (MemoryColsB.PreB env fl addr c cols)
      (fun regs m r' m' => MemoryColsF.PostF env fl addr cols regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryColsB.mcBudget addr c cols regs m)
      PairT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    memoryColsW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd fl addr c cols

end

end Rv64mc.Table.BoolB1e8

/-- info: 'Rv64mc.Table.BoolB1e8.specExtendFormB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.specExtendFormB

/-- info: 'Rv64mc.Table.BoolB1e8.specExtendFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.specExtendFormW

/-- info: 'Rv64mc.Table.BoolB1e8.specExtendFormBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.specExtendFormBE

/-- info: 'Rv64mc.Table.BoolB1e8.specExtendFormWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.specExtendFormWE

/-- info: 'Rv64mc.Table.BoolB1e8.concatFormB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.concatFormB

/-- info: 'Rv64mc.Table.BoolB1e8.concatFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.concatFormW

/-- info: 'Rv64mc.Table.BoolB1e8.concatFormBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.concatFormBE

/-- info: 'Rv64mc.Table.BoolB1e8.concatFormWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.concatFormWE

/-- info: 'Rv64mc.Table.BoolB1e8.countedB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.countedB

/-- info: 'Rv64mc.Table.BoolB1e8.countedW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.countedW

/-- info: 'Rv64mc.Table.BoolB1e8.countedBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.countedBE

/-- info: 'Rv64mc.Table.BoolB1e8.countedWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.countedWE

/-- info: 'Rv64mc.Table.BoolB1e8.memoryB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.memoryB

/-- info: 'Rv64mc.Table.BoolB1e8.memoryW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.memoryW

/-- info: 'Rv64mc.Table.BoolB1e8.memoryBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.memoryBE

/-- info: 'Rv64mc.Table.BoolB1e8.memoryWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.memoryWE

/-- info: 'Rv64mc.Table.BoolB1e8.memoryColsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.memoryColsB

/-- info: 'Rv64mc.Table.BoolB1e8.memoryColsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.memoryColsW

/-- info: 'Rv64mc.Table.BoolB1e8.memoryColsBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.memoryColsBE

/-- info: 'Rv64mc.Table.BoolB1e8.memoryColsWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.memoryColsWE
