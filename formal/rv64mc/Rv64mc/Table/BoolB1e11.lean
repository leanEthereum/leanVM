/-
  Rv64mc.Table.BoolB1e11

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 11, at every heap end `e₀.lowerHeap h`
  below an `e₀` whose heap ends at `HEAP_END` (`hend`, which the functional contracts of track P5 need), as
  `BoolB1e10`'s, and at a plain `env` (the `…E` forms, through `Env.raise`):

  * `flushesDerefB`, `flushesDerefW` (`flushesDerefBE`, `flushesDerefWE`): `flushes_deref` (190) with no abort,
    returning `Model.flushesDerefRust`, under `Fits` of the constant `DT (dJ cD sD)` (the first sum's five builders,
    the sum over the chain, the second sum's three builders and its sum, `state_step`'s, `alloc`'s, the five operands'
    `col`s, and the second half's: `bytecode`, two `memory_cols`, `memory` and three `prod`s, `pair`'s bounded by the
    heap used so far), and its heap use that budget; given `clmul_low`'s constant, its two column arrays and its
    callees' bounds' words. `state_step` with its value and footprint through `FlushesSetB.ssB_lower`, `memory_cols`
    and `memory` with their footprints through `FlushesSetB.mcB_lower` and `FlushesDerefB.memB_lower`.

  * `flushesArithB`, `flushesArithW` (`flushesArithBE`, `flushesArithWE`): `flushes_arith` (188) with no abort,
    returning `Model.flushesArithRust opcode multiply`, under `Fits` of `arT (bcA opcode)` (`state_step`'s,
    `alloc`'s, three `col`s' and two `constant`s', `bytecode`'s at the opcode, two `memory_cols` with a `prod` before
    each, both branches' calls, the join's `prod` and `memory` at either branch's values, `pair`'s bounded through
    `Base`), and its heap use that budget; given `clmul_low`'s constant, its four tables, the sum's two tables and
    its callees' bounds' words. The sums through `BoolB1e5.sumMapW`, `add` through `FormAddGB`.

  ## Main results

  * the theorems above, and `ck16` (a 16-byte static object above every lowered heap end)
-/

import Rv64mc.Table.BoolB1e10
import Rv64mc.Table.BoolB1e6
import Rv64mc.Table.LayoutP8P5j
import Rv64mc.Proof.Layout.FlushesDerefB
import Rv64mc.Proof.Layout.FlushesArithB
import Rv64mc.Table.BoolB1e5

namespace Rv64mc.Table.BoolB1e11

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
  (hdd : DataRef.InData e₀ [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
    Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)])
include hnext hend hds hdc hd hdb hdd

/-- `flushes_deref` with no abort, returning `Model.flushesDerefRust`. -/
theorem flushesDerefB :
    FlushesDerefB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.FlushesDeref
      Needs.Verifier.Layout.FlushesDeref :=
  FlushesDerefB.totalB (e₀.lowerHeap h) _ _ _ Verifier.Layout.FlushesDeref.tmpl_eq Verifier.Layout.FlushesDeref.wf
    hdd (BoolB1e10.ck8 e₀ h (by rw [hend, ← hnext]; decide))
    (by
      have h0 : e₀.heapEnd.toNat ≤ (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d.hi +
          Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d.lo).toNat ∧
          (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d.hi +
            Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d.lo).toNat + 16 ≤ e₀.nextAddr.toNat := by
        rw [hend, ← hnext]; decide
      exact ⟨Nat.le_trans (e₀.lowerHeap_heapEnd_le h) h0.1, h0.2⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (BytecodeB.colAB_of (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd))))
    (FlushesSetB.prodAB_of (LayoutLimbB.prodSBF_lower (by rw [hend]; decide) (BoolB1e.prodW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.prodAF_of (FormT6e.prodAl e₀ hnext hend hd) (LayoutP8P5d.prodSelfF e₀ hnext hend hd))))
    (BoolB1a.memcpyN _)
    (BoolB1e6.sumChainW e₀ h hnext hend hd)
    (BoolB1e5.sumArr3W e₀ h hnext hend hd)
    (FlushesSetB.ssB_lower (by rw [hend]; decide) (BoolB1e7.stateStepW e₀ h hnext hend hd)
      (LayoutP8P5f.stateStepF e₀ hnext hend hd) (FlushesT7a.stateStepFoot e₀ hnext hend hd))
    (BoolB1a.allocW _ hnext)
    (BoolB1e9.bytecodeW e₀ h hnext hend hds hdc hd hdb)
    (FlushesSetB.mcB_lower (by rw [hend]; decide) (BoolB1e8.memoryColsW e₀ h hnext hend hds hdc hd)
      (FlushesT7a.memoryColsFoot e₀ hnext hend hd hdc hds))
    (FlushesDerefB.memB_lower (by rw [hend]; decide) (BoolB1e8.memoryW e₀ h hnext hend hds hdc hd)
      (FlushesT7a.memoryFoot e₀ hnext hend hd hdc hds))
    (RuntimeT.panicNounwindFmt _)

/-- Its heap use: `NEXT` at most `DT (dJ cD sD)` higher. -/
theorem flushesDerefW :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.FlushesDeref Needs.Verifier.Layout.FlushesDeref
      (FlushesDerefB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => FlushesDerefF.PostF (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          FlushesDerefTailB.DT (FlushesDerefB.dJ FlushesDerefB.cD FlushesDerefB.sD))
      FlushesDerefBaseT.OutT :=
  FlushesDerefB.within (flushesDerefB e₀ h hnext hend hds hdc hd hdb hdd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact flushesDerefB e₀ _ hnext hend hds hdc hd hdb hdd)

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
  (hdd : DataRef.InData env [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
    Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)])
include hnext hlo hds hdc hd hdb hdd

/-- `flushes_deref` with no abort, at `env`. -/
theorem flushesDerefBE :
    FlushesDerefB.SpecB env (liftProg fns) Idx.Verifier.Layout.FlushesDeref Needs.Verifier.Layout.FlushesDeref :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    flushesDerefB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd hdb hdd

/-- Its heap use at `env`: `NEXT` at most `DT (dJ cD sD)` higher. -/
theorem flushesDerefWE :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.FlushesDeref Needs.Verifier.Layout.FlushesDeref
      (FlushesDerefB.PreB env)
      (fun regs m r' m' => FlushesDerefF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          FlushesDerefTailB.DT (FlushesDerefB.dJ FlushesDerefB.cD FlushesDerefB.sD))
      FlushesDerefBaseT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    flushesDerefW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd hdb hdd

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
  (hdb : DataRef.InData e₀ [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
    Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
  (hm0 : DataRef.InData e₀ [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
  (hm1 : DataRef.InData e₀ [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)])
  (ha0 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c16_493630ab,
    Verifier.Layout.FlushesArith.d_c16_493630ab_words)])
  (ha1 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c16_1f281a4e,
    Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)])
  (ha2 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c48_d54022a9,
    Verifier.Layout.FlushesArith.d_c48_d54022a9_words)])
  (ha3 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c72_414ecd3a,
    Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)])
include hnext hend hds hdc hd hdb hm0 hm1 ha0 ha1 ha2 ha3

omit hnext hend hds hdc hd hdb hm0 hm1 ha0 ha1 ha2 ha3 in
/-- A 16-byte static object of `flushes_arith` between the heap's end at every `e₀.lowerHeap h` and `NEXT`'s
    word. -/
theorem ck16 {D : DataRef}
    (h0 : e₀.heapEnd.toNat ≤ (D.hi + D.lo).toNat ∧ (D.hi + D.lo).toNat + 16 ≤ e₀.nextAddr.toNat) :
    (e₀.lowerHeap h).heapEnd.toNat ≤ (D.hi + D.lo).toNat ∧
      (D.hi + D.lo).toNat + 16 ≤ (e₀.lowerHeap h).nextAddr.toNat :=
  ⟨Nat.le_trans (e₀.lowerHeap_heapEnd_le h) h0.1, h0.2⟩

/-- `flushes_arith` with no abort, returning `Model.flushesArithRust opcode multiply`. -/
theorem flushesArithB :
    FlushesArithB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.FlushesArith
      Needs.Verifier.Layout.FlushesArith :=
  FlushesArithB.totalB (e₀.lowerHeap h) _ _ _ Verifier.Layout.FlushesArith.tmpl_eq Verifier.Layout.FlushesArith.wf
    ha0 ha1 ha2 ha3 (ck16 e₀ h (by rw [hend, ← hnext]; decide)) (ck16 e₀ h (by rw [hend, ← hnext]; decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (FlushesSetB.ssB_lower (by rw [hend]; decide) (BoolB1e7.stateStepW e₀ h hnext hend hd)
      (LayoutP8P5f.stateStepF e₀ hnext hend hd) (FlushesT7a.stateStepFoot e₀ hnext hend hd))
    (BoolB1a.allocW _ hnext)
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    (LayoutLimbB.constBF_lower (by rw [hend]; decide) (fun v => BoolB1e.constantW (e₀.lowerHeap h) hnext v)
      (FormT6e.constantAl e₀ hnext hend))
    (BoolB1e9.bytecodeW e₀ h hnext hend hds hdc hd hdb)
    (FlushesSetB.prodAB_of (LayoutLimbB.prodSBF_lower (by rw [hend]; decide) (BoolB1e.prodW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.prodAF_of (FormT6e.prodAl e₀ hnext hend hd) (LayoutP8P5d.prodSelfF e₀ hnext hend hd))))
    (FlushesSetB.mcB_lower (by rw [hend]; decide) (BoolB1e8.memoryColsW e₀ h hnext hend hds hdc hd)
      (FlushesT7a.memoryColsFoot e₀ hnext hend hd hdc hds))
    (BoolB1e5.sumMapW e₀ h hnext hend hd hm0 hm1)
    (FormAddGB.specGB_of fun f os lo lo2 hi2 => BoolB1e5.formAddW e₀ h hnext hend hd f os lo lo2 hi2)
    (FlushesDerefB.memB_lower (by rw [hend]; decide) (BoolB1e8.memoryW e₀ h hnext hend hds hdc hd)
      (FlushesT7a.memoryFoot e₀ hnext hend hd hdc hds))
    (RuntimeT.panicNounwindFmt _)

/-- Its heap use: `NEXT` at most `arT (bcA opcode)` higher. -/
theorem flushesArithW :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.FlushesArith Needs.Verifier.Layout.FlushesArith
      (FlushesArithB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => FlushesArithF.PostF (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          FlushesArithB.arT (FlushesArithB.bcA (regs .x11)))
      FlushesArithPartsT.OutT :=
  FlushesArithB.within (flushesArithB e₀ h hnext hend hds hdc hd hdb hm0 hm1 ha0 ha1 ha2 ha3)
    (fun hE => by
      rw [Env.lowerHeap_lowerHeap]; exact flushesArithB e₀ _ hnext hend hds hdc hd hdb hm0 hm1 ha0 ha1 ha2 ha3)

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
include hnext hlo hds hdc hd hdb hm0 hm1 ha0 ha1 ha2 ha3

/-- `flushes_arith` with no abort, at `env`. -/
theorem flushesArithBE :
    FlushesArithB.SpecB env (liftProg fns) Idx.Verifier.Layout.FlushesArith Needs.Verifier.Layout.FlushesArith :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    flushesArithB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd hdb hm0 hm1 ha0 ha1 ha2 ha3

/-- Its heap use at `env`: `NEXT` at most `arT (bcA opcode)` higher. -/
theorem flushesArithWE :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.FlushesArith Needs.Verifier.Layout.FlushesArith
      (FlushesArithB.PreB env)
      (fun regs m r' m' => FlushesArithF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FlushesArithB.arT (FlushesArithB.bcA (regs .x11)))
      FlushesArithPartsT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    flushesArithW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds hdc hd hdb hm0 hm1 ha0 ha1 ha2 ha3

end

end Rv64mc.Table.BoolB1e11

/-- info: 'Rv64mc.Table.BoolB1e11.flushesDerefB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e11.flushesDerefB

/-- info: 'Rv64mc.Table.BoolB1e11.flushesDerefW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e11.flushesDerefW

/-- info: 'Rv64mc.Table.BoolB1e11.flushesDerefBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e11.flushesDerefBE

/-- info: 'Rv64mc.Table.BoolB1e11.flushesDerefWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e11.flushesDerefWE

/-- info: 'Rv64mc.Table.BoolB1e11.flushesArithB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e11.flushesArithB

/-- info: 'Rv64mc.Table.BoolB1e11.flushesArithW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e11.flushesArithW

/-- info: 'Rv64mc.Table.BoolB1e11.flushesArithBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e11.flushesArithBE

/-- info: 'Rv64mc.Table.BoolB1e11.flushesArithWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e11.flushesArithWE

/-- info: 'Rv64mc.Table.BoolB1e11.ck16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e11.ck16
