/-
  LeanVM.Arithmetization.Runs

  The states of a valid run, step by step, and its register sequence.
-/

module

public import Statement.LeanIsa
public import LeanVM.Semantics.Lemmas
import Mathlib.Data.Nat.Init
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics

section Run

variable {prog : LeanIsaProgram}

/-- The state after `k` steps of the run of `t`, the initial state if the run fails. -/
noncomputable def stateAt (t : Execution prog) (k : ℕ) : Registers K :=
  (run prog t.memory k Registers.initial).getD Registers.initial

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
theorem run_stateAt (hv : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)) {k : ℕ}
    (hk : k ≤ t.stepCount) : run prog t.memory k Registers.initial = some (stateAt t k) := by
  obtain ⟨r, hr, -⟩ := run_prefix (m := k) (n := t.stepCount - k)
    (by rwa [Nat.add_sub_cancel' hk])
  simp [stateAt, hr]

/-- Every step of a valid run is taken away from the final state, fetches and executes. -/
theorem stateAt_step (hv : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog))
    {k : ℕ} (hk : k < t.stepCount) :
    stateAt t k ≠ Registers.final prog ∧ step prog t.memory (stateAt t k) = some (stateAt t (k + 1)) := by
  have h1 := run_stateAt hv (show k + 1 ≤ t.stepCount by omega)
  have h0 := run_stateAt hv (Nat.le_of_lt hk)
  rw [run_add, h0] at h1
  have h1' : run prog t.memory 1 (stateAt t k) = some (stateAt t (k + 1)) := h1
  have hne := ne_final_of_run_succ h1'
  refine ⟨hne, ?_⟩
  rw [run_succ_of_ne_final hne] at h1'
  generalize step prog t.memory (stateAt t k) = s at h1' ⊢
  cases s with
  | none => simp at h1'
  | some r => simpa using h1'

/-- The register sequence of a valid run is the states `stateAt t 0, …, stateAt t steps`. -/
theorem regs_eq_map (hv : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)) :
    t.regs = (List.range (t.stepCount + 1)).map (stateAt t) := by
  unfold Execution.regs
  exact filterMap_eq_map_of _ _ _ fun k hk ↦ by
    simp only [run_stateAt hv (Nat.lt_succ_iff.mp (List.mem_range.mp hk))]

/-- Every state stepped from fetches an instruction that executes to the next state. -/
theorem stateAt_exec (hv : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog))
    {k : ℕ} (hk : k < t.stepCount) :
    ∃ ins, prog.fetch (stateAt t k).pc = some ins ∧
      execute t.memory (stateAt t k) ins = some (stateAt t (k + 1)) := by
  obtain ⟨-, hs⟩ := stateAt_step hv hk
  unfold step at hs
  obtain ⟨ins, hf, hex⟩ := Option.bind_eq_some_iff.mp hs
  exact ⟨ins, hf, hex⟩

end Run

section Halting

variable {prog : LeanIsaProgram} {κ : ℕ}

/-- A run that halts after `n` steps visits no state twice before it: a state reached again would
be reached in every multiple of the gap, past the halt. -/
theorem run_ne_self {L : MemoryImage κ} {r : Registers K} {m j : ℕ}
    (hm : run prog L m r = some (Registers.final prog)) (hj : run prog L (j + 1) r = some r) :
    False := by
  have hmul : ∀ c, run prog L (c * (j + 1)) r = some r := by
    intro c
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.succ_mul, run_add, ih]; exact hj
  have hN := hmul (m + 1)
  have hlt : m + 1 ≤ (m + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
  rw [hd, Nat.add_assoc, run_add, hm, Nat.add_comm 1 d] at hN
  simp [run_succ_of_eq (L := L) (rfl : Registers.final prog = Registers.final prog)] at hN

/-- **The run's `KECCAK` steps**, for a run that halts: distinct, and each a state the run reaches
before its last step, where the program holds a `KECCAK`. -/
theorem keccakStepsInRun_facts {L : MemoryImage κ} :
    ∀ (n : ℕ) (r : Registers K), run prog L n r = some (Registers.final prog) →
      (keccakStepsInRun prog L n r).Nodup ∧ ∀ s ∈ keccakStepsInRun prog L n r,
        ∃ k < n, run prog L k r = some s ∧
          ∃ ins, prog.fetch s.pc = some ins ∧ ins.opcode = .keccak
  | 0, _, _ => ⟨List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  | n + 1, r, hrun => by
    have hne := ne_final_of_run_succ hrun
    rw [run_succ_of_ne_final hne] at hrun
    obtain ⟨r', hstep, hrun'⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨ins, hfetch, -⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨hnd, hmem⟩ := keccakStepsInRun_facts n r' hrun'
    have hsucc : ∀ k, run prog L (k + 1) r = run prog L k r' := fun k ↦ by
      rw [run_succ_of_ne_final hne, hstep]; rfl
    have hlist : keccakStepsInRun prog L (n + 1) r =
        (if ins.opcode = .keccak then [r] else []) ++ keccakStepsInRun prog L n r' := by
      simp only [keccakStepsInRun, hfetch, hstep]
    rw [hlist]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · refine List.Nodup.append (by split_ifs <;> simp) hnd ?_
      intro a ha hb
      split_ifs at ha <;> simp at ha
      subst ha
      obtain ⟨k, -, hk, -⟩ := hmem _ hb
      exact run_ne_self (by rw [hsucc]; exact hrun') (show run prog L (k + 1) a = some a by
        rw [hsucc]; exact hk)
    · rcases List.mem_append.mp hs with hs | hs
      · split_ifs at hs with hk <;> simp at hs
        subst hs
        exact ⟨0, by omega, rfl, ins, hfetch, hk⟩
      · obtain ⟨k, hk, hrk, hins⟩ := hmem s hs
        exact ⟨k + 1, by omega, by rw [hsucc]; exact hrk, hins⟩


end Halting

end LeanVM.Arithmetization

end
