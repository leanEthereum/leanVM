/-
  Rv64mc.Table.BoolB1e7

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 7, over `NEXT`'s data reference (`hnext`)
  alone, each with its heap use (`HoldsT.within`, `...W`):

  * `pairB`, `pairW`: `Flushes::pair` (200) with no abort (`PairB.SpecB`), budget `pairBudget` (one `grow_one` of each
    vector at its capacity at entry), over `BoolB1a2.growOneVecFormW`.
  * `stateDerivedB`, `stateDerivedW`: `Flushes::state_derived` (194) with no abort (`StateDerivedB.SpecB`), budget
    `sdBudget` (`376` for its `alloc`s, `constant`s and `col`s, and `pair`'s at entry), at every heap end
    `e₀.lowerHeap h` below an `e₀` whose heap ends at `HEAP_END` (`hend`), as `BoolB1e6.layoutLimbB`: `constant`'s and
    `col`'s aligned contracts hold at the image's heap end; and at a plain `env` (`stateDerivedBE`, `stateDerivedWE`,
    through `Env.raise`, `hlo`).
  * `stateStepB`, `stateStepW`, `stateStepBE`, `stateStepWE`: `Flushes::state_step` (205) with no abort
    (`StateStepB.SpecB`), budget `ssBudget` (its two `col`s and `sdBudget`), in the same two forms.

  ## Main results

  * `pairB`, `pairW`, `stateDerivedB`, `stateDerivedW`, `stateDerivedBE`, `stateDerivedWE`, `stateStepB`,
    `stateStepW`, `stateStepBE`, `stateStepWE`
-/

import Rv64mc.Table.BoolB1a2
import Rv64mc.Table.BoolB1e6
import Rv64mc.Proof.Layout.PairB
import Rv64mc.Proof.Layout.StateDerivedB
import Rv64mc.Proof.Layout.StateStepB
import Rv64mc.Gen.Link.Verifier.Layout.Flushes

namespace Rv64mc.Table.BoolB1e7

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

/-- **`Flushes::pair` with no abort** (function 200). -/
theorem pairB :
    PairB.SpecB env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair :=
  PairB.total env _ _ Verifier.Layout.Flushes.Pair.link Verifier.Layout.Flushes.Pair.tmpl_eq
    Verifier.Layout.Flushes.Pair.wf (by decide) (Table.BoolB1a2.growOneVecFormW env hnext)

/-- **`Flushes::pair`'s heap use**: `NEXT` at most `pairBudget` higher. -/
theorem pairW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair (PairB.PreB env)
      (fun regs m r' m' => PairT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + PairB.pairBudget regs m) PairT.OutT :=
  PairB.within (pairB env hnext) fun hE => pairB (env.lowerHeap hE) hnext

end

section
variable (e₀ : Env) (h : Word) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
  (hend : e₀.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable e₀)
include hnext hend hd

/-- **`Flushes::state_derived` with no abort** (function 194), at every heap end below `HEAP_END`. -/
theorem stateDerivedB :
    StateDerivedB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.StateDerived
      Needs.Verifier.Layout.Flushes.StateDerived :=
  StateDerivedB.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.Flushes.StateDerived.tmpl_eq
    Verifier.Layout.Flushes.StateDerived.wf (by decide) (by decide) (by decide)
    (HoldsT.mono_need (BoolB1a.allocW (e₀.lowerHeap h) hnext) (by decide))
    (LayoutLimbB.constBF_lower (by rw [hend]; decide) (fun v => BoolB1e.constantW (e₀.lowerHeap h) hnext v)
      (FormT6e.constantAl e₀ hnext hend))
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    (StateDerivedB.pfB_of (pairB (e₀.lowerHeap h) hnext)) (RuntimeT.panicNounwindFmt (e₀.lowerHeap h))

/-- Its heap use: `NEXT` at most `sdBudget` higher. -/
theorem stateDerivedW :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.StateDerived
      Needs.Verifier.Layout.Flushes.StateDerived (StateDerivedB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => StateDerivedT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + StateDerivedB.sdBudget regs m)
      PairT.OutT :=
  StateDerivedB.within (stateDerivedB e₀ h hnext hend hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact stateDerivedB e₀ _ hnext hend hd)

/-- **`Flushes::state_step` with no abort** (function 205), at every heap end below `HEAP_END`. -/
theorem stateStepB :
    StateStepB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.StateStep
      Needs.Verifier.Layout.Flushes.StateStep :=
  StateStepB.total (e₀.lowerHeap h) _ _ _ Verifier.Layout.Flushes.StateStep.tmpl_eq
    Verifier.Layout.Flushes.StateStep.wf (by decide) (by decide)
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    (stateDerivedB e₀ h hnext hend hd)

/-- Its heap use: `NEXT` at most `ssBudget` higher. -/
theorem stateStepW :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Flushes.StateStep
      Needs.Verifier.Layout.Flushes.StateStep (StateStepB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => StateDerivedT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + StateStepB.ssBudget regs m)
      PairT.OutT :=
  StateStepB.within (stateStepB e₀ h hnext hend hd)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact stateStepB e₀ _ hnext hend hd)

end

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hlo : 0x78000000 ≤ env.staticLo.toNat) (hd : FieldT.ClmulTable env)
include hnext hlo hd

/-- `Flushes::state_derived` with no abort, at `env`. -/
theorem stateDerivedBE :
    StateDerivedB.SpecB env (liftProg fns) Idx.Verifier.Layout.Flushes.StateDerived
      Needs.Verifier.Layout.Flushes.StateDerived :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    stateDerivedB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd

/-- Its heap use at `env`. -/
theorem stateDerivedWE :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Flushes.StateDerived Needs.Verifier.Layout.Flushes.StateDerived
      (StateDerivedB.PreB env)
      (fun regs m r' m' => StateDerivedT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + StateDerivedB.sdBudget regs m) PairT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    stateDerivedW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd

/-- `Flushes::state_step` with no abort, at `env`. -/
theorem stateStepBE :
    StateStepB.SpecB env (liftProg fns) Idx.Verifier.Layout.Flushes.StateStep
      Needs.Verifier.Layout.Flushes.StateStep :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    stateStepB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd

/-- Its heap use at `env`. -/
theorem stateStepWE :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Flushes.StateStep Needs.Verifier.Layout.Flushes.StateStep
      (StateStepB.PreB env)
      (fun regs m r' m' => StateDerivedT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + StateStepB.ssBudget regs m) PairT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    stateStepW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd

end

end Rv64mc.Table.BoolB1e7

/-- info: 'Rv64mc.Table.BoolB1e7.pairB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.pairB

/-- info: 'Rv64mc.Table.BoolB1e7.pairW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.pairW

/-- info: 'Rv64mc.Table.BoolB1e7.stateDerivedB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.stateDerivedB

/-- info: 'Rv64mc.Table.BoolB1e7.stateDerivedW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.stateDerivedW

/-- info: 'Rv64mc.Table.BoolB1e7.stateDerivedBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.stateDerivedBE

/-- info: 'Rv64mc.Table.BoolB1e7.stateDerivedWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.stateDerivedWE

/-- info: 'Rv64mc.Table.BoolB1e7.stateStepB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.stateStepB

/-- info: 'Rv64mc.Table.BoolB1e7.stateStepW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.stateStepW

/-- info: 'Rv64mc.Table.BoolB1e7.stateStepBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.stateStepBE

/-- info: 'Rv64mc.Table.BoolB1e7.stateStepWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e7.stateStepWE
