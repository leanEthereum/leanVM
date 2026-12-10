import LeanVM.Arithmetization.Soundness.Theorem
import LeanVM.Arithmetization.Completeness.Theorem
import LeanVMTests.Arithmetization.Completeness.Fixture

/-!
# Tests: constraint soundness

`constraintSoundness` is inhabited at an instance and its trust base is the kernel's three axioms.
The instance is a round trip through completeness and soundness: the valid execution `badTrace` of
`Completeness.Fixture` (one `JUMP` to the sentinel) has, by `constraintCompleteness`, a witness
satisfying the statement; `constraintSoundness` extracts from that witness a trace that is a valid
execution on the witness's image, and its step count is the run's, `1` (runs are deterministic and
halt in the final state, `run_steps_unique`).

**The hypotheses of Lemma 6.3 are load-bearing.** A zero count is closed under multiplication by
`g` (`zero_closed`), and so are the `2^64 - 1` powers of `g` (`powers_closed`): neither the nonzero
count product nor the read bound can be dropped from the lookup argument. Soundness puts no
condition on the program: the machine halts in the final state, so a `JUMP` in the last slot,
reached in another frame, is a step of a valid execution
(`tests/LeanVMTests/Semantics/Execution.lean`, leanVM's `halts_in_the_final_state`).
-/

namespace LeanVMTests.Arithmetization.Soundness.Theorem

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open Air.Flat (EnsembleWitness)
open LeanVMTests.Arithmetization.Completeness.Fixture

/-! ## The trust base -/

/--
info: 'LeanVM.Arithmetization.constraintSoundness' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constraintSoundness

/--
info: 'LeanVM.Arithmetization.mem_channel_sound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_channel_sound

/--
info: 'LeanVM.Arithmetization.bytecode_channel_sound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bytecode_channel_sound

/--
info: 'LeanVM.Arithmetization.exists_run_of_balanced' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_run_of_balanced

/-! ## A round trip -/

/-- Runs from one state that reach the final registers take the same number of steps: the machine
halts there. -/
theorem run_steps_unique {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    {free : Registers K → Vector UInt8 18} {r : Registers K} {m n : ℕ}
    (hm : run prog L free m r = some (Registers.final prog))
    (hn : run prog L free n r = some (Registers.final prog)) : m = n := by
  have key : ∀ a b, run prog L free a r = some (Registers.final prog) →
      run prog L free b r = some (Registers.final prog) → a < b → False := by
    intro a b ha hb hab
    obtain ⟨c, rfl⟩ : ∃ c, b = a + (c + 1) := ⟨b - a - 1, by omega⟩
    rw [run_add, ha] at hb
    change run prog L free (c + 1) (Registers.final prog) = _ at hb
    rw [run_succ_of_eq rfl] at hb
    simp at hb
  rcases Nat.lt_trichotomy m n with h | h | h
  · exact (key m n hm hn h).elim
  · exact h
  · exact (key n m hn hm h).elim

/-- A program with no `KECCAK` runs alike under any hinted values. -/
theorem run_free_irrel {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    (hp : ∀ i, (prog.instructions i).opcode ≠ .keccak) (free free' : Registers K → Vector UInt8 18) :
    ∀ n r, run prog L free n r = run prog L free' n r
  | 0, _ => rfl
  | n + 1, r => by
    have hs : step prog L free r = step prog L free' r := by
      cases hf : prog.fetch r.pc with
      | none => rw [step_eq_none_of_fetch_eq_none hf, step_eq_none_of_fetch_eq_none hf]
      | some ins =>
        rw [step_of_fetch_eq_some hf, step_of_fetch_eq_some hf]
        obtain ⟨i, -, rfl⟩ := (prog.fetch_eq_some_iff).mp hf
        exact executeWith_free_irrel _ _ _ _ (hp i)
    rw [run, run, hs]
    split
    · rfl
    · exact congrArg _ (funext fun r' ↦ run_free_irrel hp free free' n r')

/-- `jumpProg` has no `KECCAK`. -/
theorem jumpProg_no_keccak (i : Fin (2 ^ jumpProg.logSize)) :
    (jumpProg.instructions i).opcode ≠ .keccak := by
  show (if (i : ℕ) = 0 then LeanIsaInstruction.jump (addressOfIndex 2) (addressOfIndex 2)
    (addressOfIndex 3) else .setConstant (addressOfIndex 0) 0).opcode ≠ .keccak
  by_cases h : (i : ℕ) = 0 <;> simp [h, LeanIsaInstruction.opcode]

/-- **Constraint soundness at an instance, after completeness.** The witness completeness builds
for `badTrace` satisfies the statement, and soundness extracts from it a valid execution that the
witness represents, of one step, the run's. -/
theorem bad_roundtrip :
    ∃ w : EnsembleWitness (leanIsaEnsemble jumpProg badTrace.logMemorySize),
      SatisfiedBy jumpProg badInput w ∧
        ∃ t, AssignmentRepresents w t ∧ ValidExecution jumpProg badInput t ∧ t.stepCount = 1 := by
  obtain ⟨w, hs, hr'⟩ := constraintCompleteness badTrace_valid (by decide)
  obtain ⟨t, hr, hv, -⟩ := constraintSoundness hs
  refine ⟨w, hs, t, hr, hv, ?_⟩
  have himg := (assignmentRepresents_image hr).symm.trans (assignmentRepresents_image hr')
  show t.stepCount = badTrace.stepCount
  obtain ⟨κ, img, n, rows⟩ := t
  obtain ⟨rfl, himg⟩ := Sigma.mk.inj himg
  obtain rfl := eq_of_heq himg
  exact run_steps_unique hv.2.1 ((run_free_irrel jumpProg_no_keccak _ _ _ _).trans
    badTrace_valid.2.1)

/-! ## Lemma 6.3 needs its hypotheses -/

/-- A zero count is closed under multiplication by `g`: the nonzero count product is
load-bearing. -/
theorem zero_closed : (([0] : List K).map (g * ·)).Perm [0] := by
  simp

/-- Without the nonzero hypothesis, Lemma 6.3 fails. -/
example : ¬ ∀ P : List K, (P.map (g * ·)).Perm P → P.length < 2 ^ 64 - 1 → P = [] :=
  fun h ↦ List.cons_ne_nil _ _ (h [0] zero_closed (by decide))

/-- The `2^64 - 1` powers of `g` are closed under multiplication by `g`: the read bound is
load-bearing. -/
theorem powers_closed :
    (((List.range (2 ^ 64 - 1)).map addressOfIndex).map (g * ·)).Perm
      ((List.range (2 ^ 64 - 1)).map addressOfIndex) := by
  have e1 : ((List.range (2 ^ 64 - 1)).map addressOfIndex).map (g * ·) =
      (List.range (2 ^ 64 - 1)).map fun i ↦ addressOfIndex (i + 1) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ ↦ (gpow_succ i).symm
  have hN : addressOfIndex (2 ^ 64 - 2 + 1) = addressOfIndex 0 := by
    rw [show 2 ^ 64 - 2 + 1 = 2 ^ 64 - 1 by decide]
    exact g_pow_card_sub_one
  rw [e1, show 2 ^ 64 - 1 = (2 ^ 64 - 2) + 1 by decide]
  conv_lhs => rw [List.range_succ, List.map_append, List.map_singleton, hN]
  conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  exact List.perm_append_singleton _ _

/-- Without the read bound, Lemma 6.3 fails. -/
example : ¬ ∀ P : List K, (∀ c ∈ P, c ≠ 0) → (P.map (g * ·)).Perm P → P = [] := fun h ↦ by
  have := h _ (fun c hc ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    exact gpow_ne_zero i) powers_closed
  simp at this

end LeanVMTests.Arithmetization.Soundness.Theorem
