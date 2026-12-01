/-
  Rv64mc.Table.BoolB1e18

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 18, at a plain `env` with `alloc`'s
  `hnext`:

  * `cloneFormsB`, `cloneFormsW`: `<Vec<Form> as Clone>::clone` (168) with no abort, `CloneFormsFreshT.PostT` (the
    clones' terms' blocks fresh) under `Fits` of `FormSizeB.cloneFormsBudget` (read at entry: the result's block and
    each `Form`'s and monomial's clone), and its heap use that budget; given its two bounds' words in the static data.
    At a memory holding the Model's `Form`s the budget is their `vfCost` (`CloneFormsBudB.budget_eq`), below `2 ^ 30`
    for every vector `build_layout` clones (`BoolB1eFits.cloneFormsFits`, `cloneColFits`).
  * `extendTrustedB`, `extendTrustedW`: `Vec<BusBlock>::extend_trusted` (176) with no abort,
    `ExtendTrustedBParts.PostKB` (the old `BusBlock`s' coordinates kept, `reserve`'s capacity step) under `Fits` of
    `ExtendTrustedBParts.etBudget` (read at entry: `reserve`'s `reserveBudget 48` and each source's clone) and the
    closure's captures `Placed`, and its heap use that budget; over `cloneFormsW` and `BoolB1a.reserveBusBlockW`. At
    `build_layout`'s calls the budget is below `2 ^ 30` (`BoolB1eFits.etBudget_lt`): the capacity at most `capB k`,
    kept table by table by the post's step (`CloneFormsBudB.capStep_capB`), and the sources' clones the table's
    `pushC` or `pullC` (`CloneFormsBudB.srcsB_eq`).
  * `tablesBF`: `tables` (175) with no abort and the Model's values, at every heap end `e₀.lowerHeap h` below an `e₀`
    whose heap ends at `HEAP_END` (`hend`, which the functional proof needs): `BoolB1e16.tablesW` (`TablesBaseT.PostT`
    and its heap use, at the lower end) with `LayoutP8P5m.tablesF`'s `TablesT.PostF` (each `Table` the
    `Model.tablesRust` one's, at `e₀`) by `HoldsT.of_holds_lower`. `build_layout`'s budget (`BuildLayoutBudB.blBud`)
    reads the clones' sizes from these values.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1a3
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Layout.CloneFormsB
import Rv64mc.Proof.Layout.ExtendTrustedB
import Rv64mc.Table.BoolB1e16
import Rv64mc.Table.LayoutP8P5m
import Rv64mc.Proof.Runtime.RaiseB

namespace Rv64mc.Table.BoolB1e18

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hdc : DataRef.InData env
    [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
      (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
include hnext hdc

/-- `<Vec<Form> as Clone>::clone` with no abort. -/
theorem cloneFormsB :
    CloneFormsB.SpecB env (liftProg fns) Idx.Alloc.Vec.VecForm.AsClone.Clone Needs.Alloc.Vec.VecForm.AsClone.Clone :=
  CloneFormsB.total env _ _ Alloc.Vec.VecForm.AsClone.Clone.link Alloc.Vec.VecForm.AsClone.Clone.tmpl_eq
    Alloc.Vec.VecForm.AsClone.Clone.wf hdc (by decide) (by decide) (by decide) (BoolB1a.allocW env hnext)
    (BoolB1a3.cloneUsizeW env hnext) (RuntimeT.handleError env)

/-- Its heap use: `NEXT` at most `cloneFormsBudget` higher. -/
theorem cloneFormsW :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.VecForm.AsClone.Clone Needs.Alloc.Vec.VecForm.AsClone.Clone
      (CloneFormsB.PreB env)
      (fun regs m r' m' => CloneFormsFreshT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FormSizeB.cloneFormsBudget regs m)
      Spec.Runtime.SretVecOut :=
  CloneFormsB.within (cloneFormsB env hnext hdc) fun hE => cloneFormsB (env.lowerHeap hE) hnext hdc

/-- `Vec<BusBlock>::extend_trusted` with no abort, the old `BusBlock`s' coordinates kept. -/
theorem extendTrustedB :
    ExtendTrustedB.SpecB env (liftProg fns) Idx.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77
      Needs.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 :=
  ExtendTrustedB.total env _ _ Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77.link
    Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77.tmpl_eq
    Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77.wf (by decide) (by decide)
    (BoolB1a.reserveBusBlockW env hnext) (cloneFormsW env hnext hdc)

/-- Its heap use: `NEXT` at most `etBudget` higher. -/
theorem extendTrustedW :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77
      Needs.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 (ExtendTrustedB.PreB env)
      (fun regs m r' m' => ExtendTrustedBParts.PostKB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ExtendTrustedBParts.etBudget regs m)
      ExtendTrustedT.OutT :=
  ExtendTrustedB.within (extendTrustedB env hnext hdc) fun hE => extendTrustedB (env.lowerHeap hE) hnext hdc

end

section
variable (e₀ : Env) (h : Word) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
  (hend : e₀.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable e₀) (hk : HashT.KeccakTables e₀)
  (hdk : DataRef.InData e₀ [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
    Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
  (hdb : DataRef.InData e₀ [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
    Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
  (hdc : DataRef.InData e₀ [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
    Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
  (hds : DataRef.InData e₀
    [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
      Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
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
  (hdf : DataRef.InData e₀ [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
    Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
  (hdd : DataRef.InData e₀ [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
    Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)])
  (hd1 : DataRef.InData e₀ [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
    Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)])
  (hd2 : DataRef.InData e₀ [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
    Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)])
  (hd3 : DataRef.InData e₀ [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)])
include hnext hend hd hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3

/-- **`tables` with no abort and the Model's values**: its no-abort contract and heap use at `e₀.lowerHeap h`, with
    the functional postcondition at `e₀`. -/
theorem tablesBF :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Tables Needs.Verifier.Layout.Tables
      (TablesB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => (TablesBaseT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + TablesBudB.tB) ∧
        TablesT.PostF e₀ regs m r' m')
      Spec.Runtime.SretVecOut :=
  HoldsT.of_holds_lower
    (BoolB1e16.tablesW (e₀.lowerHeap h) hnext
      (by have := e₀.layout; show 0x78000000 ≤ e₀.staticLo.toNat; rw [hend] at this; exact this.1)
      hd hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3)
    (LayoutP8P5m.tablesF e₀ hnext hend hd hk hdk hdb hdc hds hdf hd1 hd2 hd3 hdd hm0 hm1 ha0 ha1 ha2 ha3).holds_abort
    fun _ _ hP hw => ⟨hP.1, hw.raise (by rw [hend]; decide)⟩

end

end Rv64mc.Table.BoolB1e18

/-- info: 'Rv64mc.Table.BoolB1e18.cloneFormsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e18.cloneFormsB

/-- info: 'Rv64mc.Table.BoolB1e18.cloneFormsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e18.cloneFormsW

/-- info: 'Rv64mc.Table.BoolB1e18.extendTrustedB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e18.extendTrustedB

/-- info: 'Rv64mc.Table.BoolB1e18.extendTrustedW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e18.extendTrustedW

/-- info: 'Rv64mc.Table.BoolB1e18.tablesBF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e18.tablesBF
