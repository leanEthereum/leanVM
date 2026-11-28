/-
  Rv64mc.Table.BoolB1e5

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 5:

  * `cellLanesW`: `keccak_cell_lanes` (208, no abort already: `LayoutP8P5.keccakCellLanesF`) with its lanes and
    `NEXT` kept, from the returned array `Placed`.
  * `addScaledB`, `addScaledW`: `Form::add_scaled` (163) with no abort, computing `addScaledRust`, under `Fits` of
    `asBudget f os`, and its heap use that budget; at every heap end `e₀.lowerHeap h` below an `e₀` whose heap ends
    at `HEAP_END` (`hend`, which the functional `clone` of track P5 needs), as `BoolB1e2.stackedBlocksBF`.
  * `formAddB`, `formAddW`: `<Form as Add>::add` (193) with no abort, computing `addRust`, budget `asBudget f os`.
  * `sumArr3B`, `sumArr3W`: `<Form>::sum::<[Form; 3]>` (204) with no abort, computing `formSumRust`, budget
    `sum3Budget f0 f1 f2` (the three `add`s' at the running sums), over `add`'s with its ghosts chosen by the state
    (`FormAddGB.specGB_of formAddW`).
  * `sumMapB`, `sumMapW`: the sum over `iter().map(|&(a, b, k)| prod(T0[a], T1[b], k))` (207) with no abort,
    computing `formSumRust`, where every triple's table indices are below `2`, budget `mapBudget` (per pass `prod`'s
    `70` and `add`'s at the running sum), given the two tables in the static data (as `LayoutP8P5d.sumMapF`).

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.LayoutP8P5
import Rv64mc.Table.LayoutP8P5c
import Rv64mc.Table.BoolB1a2
import Rv64mc.Table.BoolB1a3
import Rv64mc.Table.BoolB1c4
import Rv64mc.Proof.Layout.KeccakCellLanesB
import Rv64mc.Proof.Layout.AddScaledB
import Rv64mc.Proof.Layout.FormAddB
import Rv64mc.Proof.Layout.SumArr3B
import Rv64mc.Proof.Layout.SumMapB
import Rv64mc.Table.BoolB1e
import Rv64mc.Table.FormT6e

namespace Rv64mc.Table.BoolB1e5

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env)

/-- `keccak_cell_lanes` returns `Model.keccakCellLanesRust odd` and keeps `NEXT`. -/
theorem cellLanesW (odd : Bool) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.KeccakCellLanes Needs.Verifier.Layout.KeccakCellLanes
      (KeccakCellLanesB.PreBP env odd) (fun r m r' m' => KeccakCellLanesW.PostF odd r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) KeccakCellLanesT.CellOut :=
  HoldsT.within (Pre := fun e => KeccakCellLanesB.PreBP e odd) (B := fun _ _ => 0)
    (KeccakCellLanesB.totalP (LayoutP8P5.keccakCellLanesF env) odd)
    (fun hE => KeccakCellLanesB.totalP (LayoutP8P5.keccakCellLanesF (env.lowerHeap hE)) odd)
    fun _ _ _ _ _ h _ => KeccakCellLanesB.preBP_lower h (by omega)

section
variable (e₀ : Env) (h : Word) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
  (hend : e₀.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable e₀)
include hnext hend hd

/-- `Form::add_scaled` with no abort, computing `addScaledRust`, given `clmul_low`'s constant. -/
theorem addScaledB :
    AddScaledB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.AddScaled
      Needs.Verifier.Layout.Form.AddScaled :=
  AddScaledB.total (e₀.lowerHeap h) _ _ Verifier.Layout.Form.AddScaled.link Verifier.Layout.Form.AddScaled.tmpl_eq
    Verifier.Layout.Form.AddScaled.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => RuntimeT.memcmp _) (fun _ => FieldT.eMul _ hd) (BoolB1c4.eMulW _ hd)
    (AddScaledInsB.cloneBF_lower (by rw [hend]; decide) (BoolB1a3.cloneUsizeW _ hnext)
      (LayoutP8P5c.cloneUsizeF e₀ hnext hend))
    (BoolB1a2.growOneVecUsizeEW _ hnext) (fun _ => MemT6a.memmoveWrapT _)

/-- Its heap use: `NEXT` at most `asBudget f os` higher. -/
theorem addScaledW (f : LeanVM.Protocol.Verifier.Form) (os : List (List Nat × LeanVM.Parameters.E))
    (w : LeanVM.Parameters.E) (lo lo2 hi2 : Word) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.AddScaled Needs.Verifier.Layout.Form.AddScaled
      (AddScaledB.PreB (e₀.lowerHeap h) f os w lo lo2 hi2)
      (fun regs m r' m' => AddScaledF.PostF (e₀.lowerHeap h) f os w lo regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + AddScaledBudgetB.asBudget f os)
      AddScaledT.OutT :=
  AddScaledB.within (addScaledB e₀ h hnext hend hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact addScaledB e₀ _ hnext hend hd) f os w lo lo2 hi2

/-- `<Form as Add>::add` with no abort, computing `addRust`. -/
theorem formAddB :
    FormAddB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.AsAdd.Add
      Needs.Verifier.Layout.Form.AsAdd.Add :=
  FormAddB.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.Form.AsAdd.Add.tmpl_eq Verifier.Layout.Form.AsAdd.Add.wf
    (by decide) (addScaledB e₀ h hnext hend hd)

/-- Its heap use: `NEXT` at most `asBudget f os` higher. -/
theorem formAddW (f : LeanVM.Protocol.Verifier.Form) (os : List (List Nat × LeanVM.Parameters.E))
    (lo lo2 hi2 : Word) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.AsAdd.Add Needs.Verifier.Layout.Form.AsAdd.Add
      (FormAddB.PreB (e₀.lowerHeap h) f os lo lo2 hi2)
      (fun regs m r' m' => FormAddF.PostF (e₀.lowerHeap h) f os lo regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + AddScaledBudgetB.asBudget f os)
      FormAddT.OutT :=
  FormAddB.within (formAddB e₀ h hnext hend hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact formAddB e₀ _ hnext hend hd) f os lo lo2 hi2

/-- `<Form>::sum::<[Form; 3]>` with no abort, computing `formSumRust`. -/
theorem sumArr3B :
    SumArr3B.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.SumArrFormN3
      Needs.Verifier.Layout.Form.SumArrFormN3 :=
  SumArr3B.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.Form.SumArrFormN3.tmpl_eq
    Verifier.Layout.Form.SumArrFormN3.wf (by decide)
    (FormAddGB.specGB_of fun f os lo lo2 hi2 => formAddW e₀ h hnext hend hd f os lo lo2 hi2)

/-- Its heap use: `NEXT` at most `sum3Budget f0 f1 f2` higher. -/
theorem sumArr3W (f0 f1 f2 : LeanVM.Protocol.Verifier.Form) (lo2 hi2 : Word) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.SumArrFormN3
      Needs.Verifier.Layout.Form.SumArrFormN3 (SumArr3B.PreB (e₀.lowerHeap h) f0 f1 f2 lo2 hi2)
      (fun regs m r' m' => SumArr3F.PostF (e₀.lowerHeap h) f0 f1 f2 regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + SumArr3B.sum3Budget f0 f1 f2)
      SumArr3T.OutT :=
  SumArr3B.within (sumArr3B e₀ h hnext hend hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact sumArr3B e₀ _ hnext hend hd) f0 f1 f2 lo2 hi2

section
variable (hd0 : DataRef.InData e₀ [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
  (hd1 : DataRef.InData e₀ [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)])
include hd0 hd1

/-- The sum over the mapped triples with no abort, computing `formSumRust`. -/
theorem sumMapB :
    SumMapB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64
      Needs.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64 :=
  SumMapB.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.tmpl_eq
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.wf hd0 hd1 (by decide) (by decide) (by decide)
    (SumMapB.prodBF_lower (by rw [hend]; decide) (BoolB1e.prodW _ hnext hd) (FormT6e.prodAl e₀ hnext hend hd))
    (FormAddGB.specGB_of fun f os lo lo2 hi2 => formAddW e₀ h hnext hend hd f os lo lo2 hi2)
    (RuntimeT.panicBoundsCheck _)

/-- Its heap use: `NEXT` at most `mapBudget` of all the passes higher. -/
theorem sumMapW (lane : List (Nat × Nat × Nat)) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64
      Needs.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64 (SumMapB.PreB (e₀.lowerHeap h) lane)
      (fun regs m r' m' => SumMapF.PostF (e₀.lowerHeap h) lane regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤
          ((e₀.lowerHeap h).next m).toNat + SumMapB.mapBudget (SumMapF.mapF lane) lane.length)
      SumArr3T.OutT :=
  SumMapB.within (sumMapB e₀ h hnext hend hd hd0 hd1)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact sumMapB e₀ _ hnext hend hd hd0 hd1) lane

end

end

end Rv64mc.Table.BoolB1e5

/-- info: 'Rv64mc.Table.BoolB1e5.cellLanesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e5.cellLanesW

/-- info: 'Rv64mc.Table.BoolB1e5.addScaledB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e5.addScaledB

/-- info: 'Rv64mc.Table.BoolB1e5.addScaledW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e5.addScaledW

/-- info: 'Rv64mc.Table.BoolB1e5.formAddB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e5.formAddB

/-- info: 'Rv64mc.Table.BoolB1e5.formAddW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e5.formAddW

/-- info: 'Rv64mc.Table.BoolB1e5.sumArr3B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e5.sumArr3B

/-- info: 'Rv64mc.Table.BoolB1e5.sumArr3W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e5.sumArr3W

/-- info: 'Rv64mc.Table.BoolB1e5.sumMapB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e5.sumMapB

/-- info: 'Rv64mc.Table.BoolB1e5.sumMapW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e5.sumMapW
