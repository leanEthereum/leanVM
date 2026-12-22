/-
  LeanVM.Guest.B1.Pcs.FoldRoundsAt

  `pcs_fold_rounds` complete, placed, within its exact words, by a tree that pops nothing and is
  exact at every node.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRoundsAtPlain
public import LeanVM.Guest.B1.Pcs.PowerAt

/-!
# `pcs_fold_rounds`, placed

The function from its loop helper placed (`foldRoundsFn_completeAt`), at the helper of each
specialization.

* `foldRounds_loops`: a specialization's function is not a loop, its helper is one.
* `pcs_fold_rounds0_completeAt`: the specialization without a grind. Its tree pops nothing and is
  exact at every node, whatever the memory (`foldRounds_noWit`, `foldRounds0_exactOk`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.VerifySub (ptr)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A specialization's function is not a loop, its helper is one.** -/
theorem foldRounds_loops : ∀ e ∈ foldRoundsTable,
    coreProgram.loop e.2.1 = false ∧ coreProgram.loop e.2.2 = true := by
  have h : (foldRoundsTable.all fun e ↦
      !coreProgram.loop e.2.1 && coreProgram.loop e.2.2) = true := by
    decide +kernel
  intro e he
  have := List.all_eq_true.mp h e he
  simpa using this

/-- **`pcs_fold_rounds__L0` is complete, placed**: on rounds that run without a grind, the
caller's words holding the sponge's run, the rounds' words and their challenges, it returns a
pointer to its own run of the last state, the cursor past the rounds and the last claim, within
`foldRoundsWords`, by a tree that pops nothing and is exact at every node. -/
theorem pcs_fold_rounds0_completeAt (hfit : Lift.RunsFit fs cert) (κ : ℕ)
    {rounds : List (E × E × E)} {S : KeccakState} {claim : E} {out : List E × E × KeccakState}
    {fsE curE alE sqE : ℕ} {Lin : Main.Layout} (hne : rounds ≠ []) (hlen : rounds.length < 2 ^ 32)
    (hrun : foldRun 0 rounds S claim = some out) (hS : (fsE, cellsList S) ∈ Lin)
    (hcur : (curE, foldWords 0 rounds) ∈ Lin) (hal : (alE, out.1) ∈ Lin) :
    CompleteAtDTBR fs cert κ fn_idx% «pcs_fold_rounds__L0» Lin
      [ptr fsE, ptr curE, claim, ptr alE, ptr sqE * gen ^ winTabAt, gen ^ rounds.length]
      (RunOut out.2.2 [] [ptr (curE + roundLen 0 * rounds.length), out.2.1])
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd))
      (foldRoundsWords fs
        (0, fn_idx% «pcs_fold_rounds__L0», fn_idx% «pcs_fold_rounds__L0_loop0»)
        rounds.length) := by
  have hmem : (0, fn_idx% «pcs_fold_rounds__L0», fn_idx% «pcs_fold_rounds__L0_loop0») ∈
      foldRoundsTable := List.mem_cons_self
  have he := foldRoundsTable_ok _ hmem
  obtain ⟨hnl, hl⟩ := foldRounds_loops _ hmem
  exact CompleteAtDTBR.static (foldRounds_noWit _ hmem) foldRounds0_exactOk
    (foldRoundsFn_completeAt κ he hnl (plainLoop_at hfit κ he rfl hl) hne hlen hrun hS hcur hal
      fun h ↦ absurd rfl h)

end
end LeanVM.Guest.B1.Pcs
