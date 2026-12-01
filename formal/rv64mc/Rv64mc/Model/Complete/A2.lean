module

public import Rv64mc.Model.Complete.Goals

/-!
# Completeness, step 2: a root's read

`commit_goal : CommitGoal`: wherever the statement reads a commitment (two scalars from the
stream, no ground challenge waiting), `TM.commit` returns (`commit_succeeds`).
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

public section

/-- **Step 2's read is complete.** -/
theorem commit_goal : CommitGoal := by
  intro height width t b σ' hi h
  unfold runK VerifierProgram.readCommitment at h
  rw [Compile.run] at h
  split at h
  · rename_i x0 x1 xs hs hg
    have hl := congrArg List.length hs
    simp only [TState.toSpec, List.length_drop, List.length_cons] at hs hl
    exact commit_succeeds hi height width (by omega) (by rw [← toSpec_ground]; exact hg)
  · cases h

end

/-- info: 'Rv64mc.Model.commit_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms commit_goal

end Rv64mc.Model
