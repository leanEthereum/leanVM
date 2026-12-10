/-
  LeanVM.Arithmetization.Runs

  The states of a valid run, step by step, and its register sequence.
-/

module

public import Statement.LeanIsa
public import LeanVM.Semantics.Lemmas
import Mathlib.Data.Nat.Init

@[expose] public section

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics

section Run

variable {prog : LeanIsaProgram}

/-- The state after `k` steps of the run of `t`, the initial state if the run fails. -/
noncomputable def stateAt (t : Execution prog) (k : ℕ) : Registers K :=
  (run prog t.memory t.keccakFreeAt k Registers.initial).getD Registers.initial

/-- A list all of whose entries map to `some` is the `filterMap` of the entries' values. -/
theorem filterMap_eq_map_of {α β : Type} (p : α → Option β) (f : α → β) (l : List α)
    (h : ∀ x ∈ l, p x = some (f x)) : l.filterMap p = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons, h x List.mem_cons_self, List.map_cons, ih fun y hy ↦
      h y (List.mem_cons_of_mem _ hy)]

variable {t : Execution prog}

/-- The run to step `k ≤ steps` reaches `stateAt t k`. -/
theorem run_stateAt (hv : run prog t.memory t.keccakFreeAt t.stepCount Registers.initial =
      some (Registers.final prog)) {k : ℕ}
    (hk : k ≤ t.stepCount) :
    run prog t.memory t.keccakFreeAt k Registers.initial = some (stateAt t k) := by
  obtain ⟨r, hr, -⟩ := run_prefix (m := k) (n := t.stepCount - k)
    (by rwa [Nat.add_sub_cancel' hk])
  simp [stateAt, hr]

/-- Every step of a valid run is taken away from the final state, fetches and executes. -/
theorem stateAt_step (hv : run prog t.memory t.keccakFreeAt t.stepCount Registers.initial =
      some (Registers.final prog))
    {k : ℕ} (hk : k < t.stepCount) :
    stateAt t k ≠ Registers.final prog ∧
      step prog t.memory t.keccakFreeAt (stateAt t k) = some (stateAt t (k + 1)) := by
  have h1 := run_stateAt hv (show k + 1 ≤ t.stepCount by omega)
  have h0 := run_stateAt hv (Nat.le_of_lt hk)
  rw [run_add, h0] at h1
  have h1' : run prog t.memory t.keccakFreeAt 1 (stateAt t k) = some (stateAt t (k + 1)) := h1
  have hne := ne_final_of_run_succ h1'
  refine ⟨hne, ?_⟩
  rw [run_succ_of_ne_final hne] at h1'
  generalize step prog t.memory t.keccakFreeAt (stateAt t k) = s at h1' ⊢
  cases s with
  | none => simp at h1'
  | some r => simpa using h1'

/-- The register sequence of a valid run is the states `stateAt t 0, …, stateAt t steps`. -/
theorem regs_eq_map (hv : run prog t.memory t.keccakFreeAt t.stepCount Registers.initial =
      some (Registers.final prog)) :
    t.regs = (List.range (t.stepCount + 1)).map (stateAt t) := by
  unfold Execution.regs
  exact filterMap_eq_map_of _ _ _ fun k hk ↦ by
    simp only [run_stateAt hv (Nat.lt_succ_iff.mp (List.mem_range.mp hk))]

/-- Every state stepped from fetches an instruction that executes to the next state. -/
theorem stateAt_exec (hv : run prog t.memory t.keccakFreeAt t.stepCount Registers.initial =
      some (Registers.final prog))
    {k : ℕ} (hk : k < t.stepCount) :
    ∃ ins, prog.fetch (stateAt t k).pc = some ins ∧
      execute t.memory t.keccakFreeAt (stateAt t k) ins = some (stateAt t (k + 1)) := by
  obtain ⟨-, hs⟩ := stateAt_step hv hk
  unfold step at hs
  obtain ⟨ins, hf, hex⟩ := Option.bind_eq_some_iff.mp hs
  exact ⟨ins, hf, hex⟩

end Run

end LeanVM.Arithmetization

end
