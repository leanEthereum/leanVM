/-
  Rv64mc.Table.MultilinearP8P6b

  `Placement::stack_point`'s first partial contract (`Spec.Multilinear.StackPoint.spec`) is false at the image
  (`stackPoint_spec_false`): its precondition does not bound `variables`, the code computes `stack_log - variables`
  as a word and the Model as a truncated `Nat`. From `stack_log = 0`, `variables = 2^64 - 1` and the empty point
  the code returns one coordinate (`StackPointT.PostT`'s length, the word difference) and the spec asks for none.

  The witness is not a concrete run (`Core/LocalRun.lean` runs no calls), as in `Table/DigestScratch`: the no-abort
  total contract (`BoolB1b3.stackPointB`) and the partial one give, by `HoldsT.of_holds`, a total contract under
  both preconditions whose postconditions disagree on the result's length, from `CopyScratch.entryM`, which meets
  both preconditions, `Fits` and `Windows`. The corrected contract is `Proof/Multilinear/StackPointW`'s.

  ## Main results

  * `stackPoint_spec_false`
-/

import Rv64mc.Table.BoolB1b3
import Rv64mc.Table.DigestScratch
import Rv64mc.Spec.Multilinear.StackPoint

namespace Rv64mc.Table.MultilinearP8P6b

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Spec.Runtime
open Rv64mc.Table.CopyScratch (entryM entryRegs entry_pre entryM_next)
open Rv64mc.Table.DigestScratch (total_false digestAt)

/-- The entry: the result's slot at `digestAt`, `variables = 2^64 - 1`, `index = 0`, the empty point at `0`,
    `stack_log = 0`. -/
noncomputable def regs0 : Reg → Word := entryRegs digestAt 0xffffffffffffffff#64 0#64

/-- The memory: zero but for the image's static data. -/
noncomputable def m0 : MachineState := entryM fun _ => 0

theorem windows0 : Windows env stackTop m0 := by
  obtain ⟨h1, h2, h3, h4⟩ := env_windows
  exact ⟨by decide, h1, h2, by rw [m0, entryM_next]; decide, h3, h4, fun _ h => absurd rfl h⟩

/-- **`stack_point`'s first partial contract is false at the image**: with `variables` above `stack_log` by
    `2^64 - 1`, the code returns one coordinate, where the Model's truncated difference gives none. -/
theorem stackPoint_spec_false :
    ¬ Spec.Multilinear.StackPoint.spec env (liftProg fns) Idx.Verifier.Multilinear.Placement.StackPoint
      Needs.Verifier.Multilinear.Placement.StackPoint := by
  intro hs
  have hc := HoldsT.of_holds (BoolB1b3.stackPointB env rfl) (hs [])
  have hn : stackLimit.toNat + Needs.Verifier.Multilinear.Placement.StackPoint ≤ stackTop.toNat := by decide
  have hnx : env.next m0 = heapStart := entryM_next _
  refine total_false (hc (fun _ => False) 0x1000#64 stackTop [] regs0 m0
    ⟨entry_pre hn _ ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩, windows0⟩ (fun _ _ _ _ h _ => h)
    fun r' m' ⟨⟨_, _, _, hq1, hq2⟩, _⟩ => ?_)
  · exact ⟨.inl (by rw [entryM_next]; decide), by decide⟩
  · exact .inl ⟨by decide, by decide⟩
  · decide
  · exact .inl (by decide)
  · unfold Fits Proof.Multilinear.StackPointB.stBudget
    rw [entryM_next]
    decide
  · exact ⟨.inl (by rw [entryM_next]; decide), by decide⟩
  · exact ⟨by decide, by simpa using BitVec.isLt _, fun k hk => by simp at hk⟩
  · unfold Env.Live
    rw [entryM_next]
    decide
  · exfalso
    obtain ⟨-, hl, -⟩ := hq1
    obtain ⟨ptr, cap, hv, -⟩ := hq2
    have he := hv.len_eq
    simp only [Spec.Multilinear.StackPoint.placement, Model.PlacementRust.stackPoint, Model.selectorPointRust,
      List.nil_append] at he
    rw [he] at hl
    revert hl
    decide

end Rv64mc.Table.MultilinearP8P6b

/-- info: 'Rv64mc.Table.MultilinearP8P6b.stackPoint_spec_false' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P6b.stackPoint_spec_false
