/-
  Rv64mc.Table.BoolB1e6

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 6.

  `BoolB1e5`'s theorems at a plain `env` through `Env.raise` (`Env.raise_lowerHeap`, `HoldsT.of_heapEnd_le`), as
  `BoolB1e3.stackedBlocksBFE`: `env`'s static data start at or above `HEAP_END` (`hlo`), and the `clmul_low` table
  and the sum's two tables are `env`'s (its raise has the same static data).

  * `addScaledBE`, `addScaledWE`: `Form::add_scaled` (163) with no abort and its heap use.
  * `formAddBE`, `formAddWE`: `<Form as Add>::add` (193).
  * `sumArr3BE`, `sumArr3WE`: `<Form>::sum::<[Form; 3]>` (204).
  * `sumMapBE`, `sumMapWE`: the sum over the mapped triples (207).

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e5
import Rv64mc.Proof.Runtime.RaiseB

namespace Rv64mc.Table.BoolB1e6

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hlo : 0x78000000 ≤ env.staticLo.toNat) (hd : FieldT.ClmulTable env)
include hnext hlo hd

/-- `Form::add_scaled` with no abort, computing `addScaledRust`, at `env`. -/
theorem addScaledBE :
    AddScaledB.SpecB env (liftProg fns) Idx.Verifier.Layout.Form.AddScaled Needs.Verifier.Layout.Form.AddScaled :=
  fun f os w lo lo2 hi2 => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    BoolB1e5.addScaledB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd f os w lo lo2 hi2

/-- Its heap use at `env`: `NEXT` at most `asBudget f os` higher. -/
theorem addScaledWE (f : LeanVM.Protocol.Verifier.Form) (os : List (List Nat × LeanVM.Parameters.E))
    (w : LeanVM.Parameters.E) (lo lo2 hi2 : Word) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Form.AddScaled Needs.Verifier.Layout.Form.AddScaled
      (AddScaledB.PreB env f os w lo lo2 hi2)
      (fun regs m r' m' => AddScaledF.PostF env f os w lo regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + AddScaledBudgetB.asBudget f os)
      AddScaledT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    BoolB1e5.addScaledW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd f os w lo lo2 hi2

/-- `<Form as Add>::add` with no abort, computing `addRust`, at `env`. -/
theorem formAddBE :
    FormAddB.SpecB env (liftProg fns) Idx.Verifier.Layout.Form.AsAdd.Add Needs.Verifier.Layout.Form.AsAdd.Add :=
  fun f os lo lo2 hi2 => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    BoolB1e5.formAddB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd f os lo lo2 hi2

/-- Its heap use at `env`: `NEXT` at most `asBudget f os` higher. -/
theorem formAddWE (f : LeanVM.Protocol.Verifier.Form) (os : List (List Nat × LeanVM.Parameters.E))
    (lo lo2 hi2 : Word) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Form.AsAdd.Add Needs.Verifier.Layout.Form.AsAdd.Add
      (FormAddB.PreB env f os lo lo2 hi2)
      (fun regs m r' m' => FormAddF.PostF env f os lo regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + AddScaledBudgetB.asBudget f os)
      FormAddT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    BoolB1e5.formAddW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd f os lo lo2 hi2

/-- `<Form>::sum::<[Form; 3]>` with no abort, computing `formSumRust`, at `env`. -/
theorem sumArr3BE :
    SumArr3B.SpecB env (liftProg fns) Idx.Verifier.Layout.Form.SumArrFormN3
      Needs.Verifier.Layout.Form.SumArrFormN3 :=
  fun f0 f1 f2 lo2 hi2 => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    BoolB1e5.sumArr3B (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd f0 f1 f2 lo2 hi2

/-- Its heap use at `env`: `NEXT` at most `sum3Budget f0 f1 f2` higher. -/
theorem sumArr3WE (f0 f1 f2 : LeanVM.Protocol.Verifier.Form) (lo2 hi2 : Word) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Form.SumArrFormN3
      Needs.Verifier.Layout.Form.SumArrFormN3 (SumArr3B.PreB env f0 f1 f2 lo2 hi2)
      (fun regs m r' m' => SumArr3F.PostF env f0 f1 f2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumArr3B.sum3Budget f0 f1 f2)
      SumArr3T.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    BoolB1e5.sumArr3W (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd f0 f1 f2 lo2 hi2

section
variable (hd0 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
  (hd1 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)])
include hd0 hd1

/-- The sum over the mapped triples with no abort, computing `formSumRust`, at `env`. -/
theorem sumMapBE :
    SumMapB.SpecB env (liftProg fns) Idx.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64
      Needs.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64 :=
  fun lane => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    BoolB1e5.sumMapB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd hd0 hd1 lane

/-- Its heap use at `env`: `NEXT` at most `mapBudget` of all the passes higher. -/
theorem sumMapWE (lane : List (Nat × Nat × Nat)) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64
      Needs.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64 (SumMapB.PreB env lane)
      (fun regs m r' m' => SumMapF.PostF env lane regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumMapB.mapBudget (SumMapF.mapF lane) lane.length)
      SumArr3T.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    BoolB1e5.sumMapW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd hd0 hd1 lane

end

end Rv64mc.Table.BoolB1e6

/-- info: 'Rv64mc.Table.BoolB1e6.addScaledBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.addScaledBE

/-- info: 'Rv64mc.Table.BoolB1e6.addScaledWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.addScaledWE

/-- info: 'Rv64mc.Table.BoolB1e6.formAddBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.formAddBE

/-- info: 'Rv64mc.Table.BoolB1e6.formAddWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.formAddWE

/-- info: 'Rv64mc.Table.BoolB1e6.sumArr3BE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumArr3BE

/-- info: 'Rv64mc.Table.BoolB1e6.sumArr3WE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumArr3WE

/-- info: 'Rv64mc.Table.BoolB1e6.sumMapBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumMapBE

/-- info: 'Rv64mc.Table.BoolB1e6.sumMapWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumMapWE
