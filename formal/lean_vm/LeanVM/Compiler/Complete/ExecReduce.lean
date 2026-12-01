/-
  LeanVM.Compiler.Complete.ExecReduce

  The executor's completeness on the back end's programs from its pieces: the tracked run and
  `execute_of_track`.
-/

module

public import LeanVM.Compiler.Complete.ExecSpec
public import LeanVM.Core.RunCount

/-!
# The executor's completeness from its pieces

`program_exec_complete_of`: `TrackedRunStmt` gives, at some temporaries, a memory (the honest
memory extended by the hints' words) and a counted run of the program on it from the initial
registers to the final ones and the tracked reference run; the memory holds the header, so the run
is a valid execution (`HoldsPublicInput`, `run`), of at most `maxSteps` steps by the budget;
`execute_of_track` makes the executor return an execution of the reference's opcode counts
(`count_eq_of_runC`: the counted run's) and at most its memory, valid by `execute_sound`.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- **A run's steps are its instructions**, counted by opcode. -/
theorem run_steps_le_counts {κ : ℕ} {prog : LeanIsaProgram} {M : MemoryImage κ} :
    ∀ (n : ℕ) (r r' : Registers K), run prog M n r = some r' →
      n ≤ opcodeCountInRun prog M .xor n r + opcodeCountInRun prog M .mulNative n r +
        opcodeCountInRun prog M .setConstant n r + opcodeCountInRun prog M .deref n r +
        opcodeCountInRun prog M .jump n r + opcodeCountInRun prog M .keccak n r
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, r, r', h => by
    rw [run] at h
    split_ifs at h
    cases hs : Semantics.step prog M r with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some r1 =>
      rw [hs] at h
      have ih := run_steps_le_counts n r1 r' h
      cases hf : prog.fetch r.pc with
      | none => rw [Semantics.step, hf] at hs; exact absurd hs (by simp)
      | some ins =>
        simp only [opcodeCountInRun, hf, hs]
        cases ins <;> simp only [LeanIsaInstruction.opcode] <;> simp <;> omega

/-- **The executor's completeness on the back end's programs, from its pieces.** -/
theorem program_exec_complete_of (hB : HintTableStmt) (hC : ReserveStmt) (hD : HintWordsStmt)
    (hA : TrackedRunStmt) : ProgramExecCompleteStmt := by
  intro p a hp κ₀ W hWp hW hs keyed hdr T M hR streams hE input h0 h1
  have hdec := (hB p a hp W hWp hW hs).1
  obtain ⟨ν, L, c, hc, hcle, hr0, hr1, hmf, ht⟩ :=
    hA hB hC hD p a hp W hWp hW hs keyed hdr T M hR streams hE
  have htot : (reT W T ν).total W.fsB = T.total W.fsB := total_retemp _ _
  have hbud := hE.budget ν
  obtain ⟨n, hn, hcn⟩ := hc
  have hκ28 : logMem ((reT W T ν).total W.fsB) ≤ 28 := by rw [htot]; exact hR.log28
  have hκ23 : 23 ≤ logMem ((reT W T ν).total W.fsB) := le_max_left _ _
  have hval : ValidExecution (a.program W.logSize W.hl) input
      ⟨logMem ((reT W T ν).total W.fsB), L, n⟩ := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · show minLogMem ≤ logMem _
      unfold minLogMem; omega
    · show logMem _ ≤ maxLogMem
      unfold maxLogMem; omega
    · rw [h0]; exact hr0
    · rw [h1]; exact hr1
    · exact hn
  have hsteps : n ≤ LeanVM.Prover.Exec.maxSteps := by
    have hle := run_steps_le_counts n _ _ hn
    rw [hcn, hcn, hcn, hcn, hcn, hcn] at hle
    have e1 := hcle .xor
    have e2 := hcle .mulNative
    have e3 := hcle .setConstant
    have e4 := hcle .deref
    have e5 := hcle .jump
    have e6 := hcle .keccak
    simp only [prologueOps, reduceCtorEq, ↓reduceIte, add_zero] at e1 e2 e3 e4 e5 e6
    omega
  have hpow : 2 ^ 23 ≤ 2 ^ logMem ((reT W T ν).total W.fsB) := Nat.pow_le_pow_right (by norm_num) hκ23
  obtain ⟨t, he, -, hops, hlog⟩ := LeanVM.Prover.Exec.execute_of_track hκ28 hsteps hval hdec
    (by rw [htot]; exact hmf) (by omega) (fun C hCtx => ht C n hCtx hn)
  refine ⟨ν, t, he, LeanVM.Prover.Exec.execute_sound he, fun op => ?_, by rw [← htot]; exact hlog⟩
  rw [hops op, count_eq_of_runC ⟨n, hn, hcn⟩ hn op]
  exact hcle op

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.program_exec_complete_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.program_exec_complete_of
