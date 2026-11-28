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

  New no-abort contracts, at every heap end `e₀.lowerHeap h` below an `e₀` whose heap ends at `HEAP_END` (`hend`), as
  `BoolB1e5`'s, and at a plain `env` (the `…E` forms):

  * `sumFlatB`, `sumFlatW` (`sumFlatBE`, `sumFlatWE`): `<Form>::sum` over the flattened `Option<[Option<Form>; 3]>`
    (211) with no abort, computing `formSumRust` of the present `Form`s, budget `flatBudget` (each `add`'s
    `asBudget` at the running sum), over `add`'s with its ghosts chosen by the state and `memcpy` keeping `NEXT`.
  * `partialDropFormN`: `partial_drop` over `Form`s keeps `NEXT`.
  * `sumChainB`, `sumChainW` (`sumChainBE`, `sumChainWE`): `<Form>::sum` over the chained `array::IntoIter<Form, 3>`
    and `array::IntoIter<Form, 2>` (203) with no abort, computing `formSumRust` of the two alive ranges, budget
    `chainBudget` (each `add`'s `asBudget` at the running sum).
  * `layoutLimbB`, `layoutLimbW` (`layoutLimbBE`, `layoutLimbWE`): `layout_limb` (209) with no abort, computing
    `Model.layoutLimbRust`, budget `limbBudget` (`202` for its calls, and the sum's budget of the Model's list).

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e5
import Rv64mc.Proof.Runtime.RaiseB
import Rv64mc.Proof.Layout.SumFlatB
import Rv64mc.Proof.Layout.SumChainB
import Rv64mc.Proof.Layout.LayoutLimbB
import Rv64mc.Table.LayoutP8P5d
import Rv64mc.Table.BoolB1a

namespace Rv64mc.Table.BoolB1e6

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

section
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

end

section
variable (e₀ : Env) (h : Word) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
  (hend : e₀.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable e₀)
include hnext hend hd

/-- The sum over the flattened `Option<[Option<Form>; 3]>` with no abort, computing `formSumRust`. -/
theorem sumFlatB :
    SumFlatB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3
      Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 :=
  SumFlatB.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3.tmpl_eq
    Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3.wf (needA := Needs.Verifier.Layout.Form.AsAdd.Add)
    (needM := Needs.Memcpy) (by decide) (by decide) (BoolB1a.memcpyN _)
    (FormAddGB.specGB_of fun f os lo lo2 hi2 => BoolB1e5.formAddW e₀ h hnext hend hd f os lo lo2 hi2)

/-- Its heap use: `NEXT` at most `flatBudget os` higher. -/
theorem sumFlatW (os : List (Option LeanVM.Protocol.Verifier.Form)) (lo2 hi2 : Word) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3
      Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 (SumFlatB.PreB (e₀.lowerHeap h) os lo2 hi2)
      (fun regs m r' m' => SumFlatF.PostF (e₀.lowerHeap h) os regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + SumFlatB.flatBudget os regs m)
      SumArr3T.OutT :=
  SumFlatB.within (sumFlatB e₀ h hnext hend hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact sumFlatB e₀ _ hnext hend hd) os lo2 hi2

omit hnext hend hd in
/-- `partial_drop` over `Form`s keeps `NEXT` (`HoldsT.within`, budget `0`). -/
theorem partialDropFormN (env : Env) :
    SumChainB.DropN env (liftProg fns) Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2.link.partialDrop.idx
      0 :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0)
    (Rv64mc.Proof.Runtime.DropT.partialDropForm_total env _ _ _
      Core.Array.Iter.IterInner.SliceMaybeUninitForm.AsPartialDrop.PartialDrop.tmpl_eq 0)
    (fun hE => Rv64mc.Proof.Runtime.DropT.partialDropForm_total (env.lowerHeap hE) _ _ _
      Core.Array.Iter.IterInner.SliceMaybeUninitForm.AsPartialDrop.PartialDrop.tmpl_eq 0)
    fun _ _ _ _ _ _ _ => trivial

/-- The sum over the chained `array::IntoIter<Form, 3>` and `array::IntoIter<Form, 2>` with no abort, computing
    `formSumRust`. -/
theorem sumChainB :
    SumChainB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2
      Needs.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2 :=
  SumChainB.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2.tmpl_eq
    Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2.wf (needA := Needs.Verifier.Layout.Form.AsAdd.Add)
    (needM := Needs.Memcpy) (by decide) (by decide) (BoolB1a.memcpyN _)
    (FormAddGB.specGB_of fun f os lo lo2 hi2 => BoolB1e5.formAddW e₀ h hnext hend hd f os lo lo2 hi2)
    (partialDropFormN _)

/-- Its heap use: `NEXT` at most `chainBudget fs1 fs2` higher. -/
theorem sumChainW (fs1 fs2 : List LeanVM.Protocol.Verifier.Form) (lo2 hi2 : Word) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2
      Needs.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2
      (SumChainB.PreB (e₀.lowerHeap h) fs1 fs2 lo2 hi2)
      (fun regs m r' m' => SumChainF.PostF (e₀.lowerHeap h) fs1 fs2 regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + SumChainB.chainBudget fs1 fs2 regs m)
      SumArr3T.OutT :=
  SumChainB.within (sumChainB e₀ h hnext hend hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact sumChainB e₀ _ hnext hend hd) fs1 fs2 lo2 hi2

/-- `layout_limb` with no abort, computing `Model.layoutLimbRust`. -/
theorem layoutLimbB :
    LayoutLimbB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.LayoutLimb Needs.Verifier.Layout.LayoutLimb :=
  LayoutLimbB.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.LayoutLimb.tmpl_eq Verifier.Layout.LayoutLimb.wf
    (needC := Needs.Verifier.Layout.Col) (needP := Needs.Verifier.Layout.Prod)
    (needS := Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3) (by decide) (by decide) (by decide)
    (by decide)
    (LayoutLimbB.constBF_lower (by rw [hend]; decide) (fun v => BoolB1e.constantW (e₀.lowerHeap h) hnext v)
      (FormT6e.constantAl e₀ hnext hend))
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    (LayoutLimbB.prodSBF_lower (by rw [hend]; decide) (BoolB1e.prodW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.prodAF_of (FormT6e.prodAl e₀ hnext hend hd) (LayoutP8P5d.prodSelfF e₀ hnext hend hd)))
    (sumFlatB e₀ h hnext hend hd)

/-- Its heap use: `NEXT` at most `limbBudget` higher. -/
theorem layoutLimbW :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.LayoutLimb Needs.Verifier.Layout.LayoutLimb
      (LayoutLimbB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => LayoutLimbF.PostF (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + LayoutLimbB.limbBudget regs m)
      SumArr3T.OutT :=
  LayoutLimbB.within (layoutLimbB e₀ h hnext hend hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact layoutLimbB e₀ _ hnext hend hd)

end

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hlo : 0x78000000 ≤ env.staticLo.toNat) (hd : FieldT.ClmulTable env)
include hnext hlo hd

/-- The sum over the flattened option with no abort, at `env`. -/
theorem sumFlatBE :
    SumFlatB.SpecB env (liftProg fns) Idx.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3
      Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 :=
  fun os lo2 hi2 => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    sumFlatB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd os lo2 hi2

/-- Its heap use at `env`. -/
theorem sumFlatWE (os : List (Option LeanVM.Protocol.Verifier.Form)) (lo2 hi2 : Word) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3
      Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 (SumFlatB.PreB env os lo2 hi2)
      (fun regs m r' m' => SumFlatF.PostF env os regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumFlatB.flatBudget os regs m)
      SumArr3T.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    sumFlatW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd os lo2 hi2

/-- The sum over the chained iterators with no abort, at `env`. -/
theorem sumChainBE :
    SumChainB.SpecB env (liftProg fns) Idx.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2
      Needs.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2 :=
  fun fs1 fs2 lo2 hi2 => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    sumChainB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd fs1 fs2 lo2 hi2

/-- Its heap use at `env`. -/
theorem sumChainWE (fs1 fs2 : List LeanVM.Protocol.Verifier.Form) (lo2 hi2 : Word) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2
      Needs.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2 (SumChainB.PreB env fs1 fs2 lo2 hi2)
      (fun regs m r' m' => SumChainF.PostF env fs1 fs2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SumChainB.chainBudget fs1 fs2 regs m)
      SumArr3T.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    sumChainW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd fs1 fs2 lo2 hi2

/-- `layout_limb` with no abort, at `env`. -/
theorem layoutLimbBE :
    LayoutLimbB.SpecB env (liftProg fns) Idx.Verifier.Layout.LayoutLimb Needs.Verifier.Layout.LayoutLimb :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    layoutLimbB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd

/-- Its heap use at `env`. -/
theorem layoutLimbWE :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.LayoutLimb Needs.Verifier.Layout.LayoutLimb (LayoutLimbB.PreB env)
      (fun regs m r' m' => LayoutLimbF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + LayoutLimbB.limbBudget regs m)
      SumArr3T.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    layoutLimbW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd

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

/-- info: 'Rv64mc.Table.BoolB1e6.sumFlatB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumFlatB

/-- info: 'Rv64mc.Table.BoolB1e6.sumFlatW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumFlatW

/-- info: 'Rv64mc.Table.BoolB1e6.sumFlatBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumFlatBE

/-- info: 'Rv64mc.Table.BoolB1e6.sumFlatWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumFlatWE

/-- info: 'Rv64mc.Table.BoolB1e6.partialDropFormN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.partialDropFormN

/-- info: 'Rv64mc.Table.BoolB1e6.sumChainB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumChainB

/-- info: 'Rv64mc.Table.BoolB1e6.sumChainW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumChainW

/-- info: 'Rv64mc.Table.BoolB1e6.sumChainBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumChainBE

/-- info: 'Rv64mc.Table.BoolB1e6.sumChainWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.sumChainWE

/-- info: 'Rv64mc.Table.BoolB1e6.layoutLimbB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.layoutLimbB

/-- info: 'Rv64mc.Table.BoolB1e6.layoutLimbW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.layoutLimbW

/-- info: 'Rv64mc.Table.BoolB1e6.layoutLimbBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.layoutLimbBE

/-- info: 'Rv64mc.Table.BoolB1e6.layoutLimbWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e6.layoutLimbWE
