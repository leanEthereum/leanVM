/-
  Rv64mc.Table.BoolB1e13

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 13 (the capacity fix), over `NEXT`'s data
  reference (`hnext`) alone, each with its heap use (`HoldsT.within`, `...W`):

  * `pairC`, `pairCW`: `Flushes::pair` (200) with no abort and each vector's capacity step (`PairCapB.SpecC`), budget
    `pairBudget` as `BoolB1e7.pairB`'s, over `BoolB1a2.growOneVecFormW`.

  At every heap end `e₀.lowerHeap h` below an `e₀` whose heap ends at `HEAP_END` (`hend`), as `BoolB1e8`'s, with its
  hypotheses, each budget its `B` contract's:

  * `countedC`, `countedCW`: `Flushes::counted` (198) with no abort and `self`'s capacity steps
    (`CountedCapB.SpecC`), `pair` through `CountedCapB.pairBFC_lower` over `pairC`.
  * `memoryC`, `memoryCW`: `Flushes::memory` (197), the same (`MemoryCapB.SpecMC`), over `countedCW`.
  * `memoryIfC`, `memoryIfCW`: `Flushes::memory_if` (210), the same (`MemoryIfCapB.SpecIC`), over `countedCW`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e7
import Rv64mc.Proof.Layout.PairCapB
import Rv64mc.Table.BoolB1e9
import Rv64mc.Proof.Layout.MemoryIfCapB

namespace Rv64mc.Table.BoolB1e13

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

/-- **`Flushes::pair` with no abort and its capacity steps** (function 200). -/
theorem pairC :
    PairCapB.SpecC env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair :=
  PairCapB.totalC env _ _ Verifier.Layout.Flushes.Pair.link Verifier.Layout.Flushes.Pair.tmpl_eq
    Verifier.Layout.Flushes.Pair.wf (by decide) (Table.BoolB1a2.growOneVecFormW env hnext)

/-- Its heap use: `NEXT` at most `pairBudget` higher. -/
theorem pairCW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair (PairB.PreB env)
      (fun regs m r' m' => PairCapB.PostC env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + PairB.pairBudget regs m) PairT.OutT :=
  PairCapB.withinC (pairC env hnext) fun hE => pairC (env.lowerHeap hE) hnext

end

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

/-- **`Flushes::counted` with no abort and its capacity steps** (function 198). -/
theorem countedC :
    CountedCapB.SpecC (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.Counted
      Needs.Verifier.Layout.Flushes.Counted :=
  CountedCapB.totalC (e₀.lowerHeap h) _ _ _ Verifier.Layout.Flushes.Counted.tmpl_eq
    Verifier.Layout.Flushes.Counted.wf (by decide) (by decide) (by decide)
    (BoolB1e8.concatFormW e₀ h hnext hend hds hdc)
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    (CountedCapB.pairBFC_lower (by rw [hend]; decide) (CountedCapB.pfC_of (pairC (e₀.lowerHeap h) hnext))
      (FlushesT6e.pairForm e₀ hnext hend) (LayoutP8P5b.pairF e₀ hnext hend))

/-- Its heap use: `NEXT` at most `cntBudget` higher. -/
theorem countedCW (fl : LeanVM.Protocol.Verifier.Flushes) (pre : List LeanVM.Protocol.Verifier.Form)
    (counter : LeanVM.Protocol.Verifier.Form) (suffix : List LeanVM.Protocol.Verifier.Form) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.Counted Needs.Verifier.Layout.Flushes.Counted
      (CountedB.PreB (e₀.lowerHeap h) fl pre counter suffix)
      (fun regs m r' m' => CountedCapB.PostC (e₀.lowerHeap h) fl pre counter suffix regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          CountedB.cntBudget pre counter suffix regs m)
      PairT.OutT :=
  CountedCapB.withinC (countedC e₀ h hnext hend hds hdc hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact countedC e₀ _ hnext hend hds hdc hd) fl pre counter suffix

/-- **`Flushes::memory` with no abort and its capacity steps** (function 197). -/
theorem memoryC :
    MemoryCapB.SpecMC (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.Memory
      Needs.Verifier.Layout.Flushes.Memory :=
  MemoryCapB.memoryC (e₀.lowerHeap h) _ _ _ Verifier.Layout.Flushes.Memory.tmpl_eq Verifier.Layout.Flushes.Memory.wf
    (by decide) (by decide) (by decide)
    (LayoutLimbB.constBF_lower (by rw [hend]; decide) (fun v => BoolB1e.constantW (e₀.lowerHeap h) hnext v)
      (FormT6e.constantAl e₀ hnext hend))
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    (countedCW e₀ h hnext hend hds hdc hd)

/-- Its heap use: `NEXT` at most `memBudget` higher. -/
theorem memoryCW (fl : LeanVM.Protocol.Verifier.Flushes) (addr : LeanVM.Protocol.Verifier.Form) (c : Nat)
    (vals : List LeanVM.Protocol.Verifier.Form) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.Memory Needs.Verifier.Layout.Flushes.Memory
      (MemoryB.PreB (e₀.lowerHeap h) fl addr c vals)
      (fun regs m r' m' => MemoryCapB.PostMC (e₀.lowerHeap h) fl addr vals regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + MemoryB.memBudget addr c vals regs m)
      PairT.OutT :=
  MemoryCapB.withinMC (memoryC e₀ h hnext hend hds hdc hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact memoryC e₀ _ hnext hend hds hdc hd) fl addr c vals

/-- **`Flushes::memory_if` with no abort and its capacity steps** (function 210). -/
theorem memoryIfC :
    MemoryIfCapB.SpecIC (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryIf
      Needs.Verifier.Layout.Flushes.MemoryIf :=
  MemoryIfCapB.memoryIfC (e₀.lowerHeap h) _ _ _ Verifier.Layout.Flushes.MemoryIf.tmpl_eq
    Verifier.Layout.Flushes.MemoryIf.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (LayoutLimbB.constBF_lower (by rw [hend]; decide) (fun v => BoolB1e.constantW (e₀.lowerHeap h) hnext v)
      (FormT6e.constantAl e₀ hnext hend))
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    (LayoutLimbB.prodSBF_lower (by rw [hend]; decide) (BoolB1e.prodW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.prodAF_of (FormT6e.prodAl e₀ hnext hend hd) (LayoutP8P5d.prodSelfF e₀ hnext hend hd)))
    (FormAddGB.specGB_of fun f os lo lo2 hi2 => BoolB1e5.formAddW e₀ h hnext hend hd f os lo lo2 hi2)
    (countedCW e₀ h hnext hend hds hdc hd)

/-- Its heap use: `NEXT` at most `miBudget` higher. -/
theorem memoryIfCW (fl : LeanVM.Protocol.Verifier.Flushes) (flag : Nat) (addr : LeanVM.Protocol.Verifier.Form)
    (c : Nat) (vals : List LeanVM.Protocol.Verifier.Form) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryIf
      Needs.Verifier.Layout.Flushes.MemoryIf (MemoryIfB.PreB (e₀.lowerHeap h) fl flag addr c vals)
      (fun regs m r' m' => MemoryIfCapB.PostIC (e₀.lowerHeap h) fl addr vals regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          MemoryIfB.miBudget flag addr c vals regs m)
      PairT.OutT :=
  MemoryIfCapB.withinIC (memoryIfC e₀ h hnext hend hds hdc hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact memoryIfC e₀ _ hnext hend hds hdc hd) fl flag addr c vals

end

end Rv64mc.Table.BoolB1e13

/-- info: 'Rv64mc.Table.BoolB1e13.pairC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e13.pairC

/-- info: 'Rv64mc.Table.BoolB1e13.pairCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e13.pairCW

/-- info: 'Rv64mc.Table.BoolB1e13.countedC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e13.countedC

/-- info: 'Rv64mc.Table.BoolB1e13.countedCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e13.countedCW

/-- info: 'Rv64mc.Table.BoolB1e13.memoryC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e13.memoryC

/-- info: 'Rv64mc.Table.BoolB1e13.memoryCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e13.memoryCW

/-- info: 'Rv64mc.Table.BoolB1e13.memoryIfC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e13.memoryIfC

/-- info: 'Rv64mc.Table.BoolB1e13.memoryIfCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e13.memoryIfCW
