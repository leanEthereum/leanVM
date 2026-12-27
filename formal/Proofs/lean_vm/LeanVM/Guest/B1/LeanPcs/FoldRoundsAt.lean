/-
  LeanVM.Guest.B1.LeanPcs.FoldRoundsAt

  `lean_pcs_fold_rounds` complete, placed, within its exact words, by a tree that pops nothing and is
  exact at every node.
-/

module

public import LeanVM.Guest.B1.LeanPcs.FoldRoundsAtPlain
public import LeanVM.Guest.B1.LeanPcs.FoldRoundsAtGrind
public import LeanVM.Guest.B1.LeanPcs.PowerAt

/-!
# `lean_pcs_fold_rounds`, placed

The function from its loop helper placed (`foldRoundsFn_completeAt`), at the helper of each
specialization: `plainLoop_at` at zero bits, `grindLoop_at` where the level grinds.

* `foldRounds_loops`: a specialization's function is not a loop, its helper is one.
* `lean_pcs_fold_rounds_completeAt`: every specialization, on rounds that run. Its tree pops nothing
  (`foldRounds_noWit`). At zero bits it is exact whatever the memory (`foldRounds0_exactOk`). Where
  the level grinds, the function's node has no computed hint and the helper's tree is exact by its
  honest valuation.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Protocol LeanVM.Protocol.Verifier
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

/-- The specialization without a grind is `lean_pcs_fold_rounds__L0`. -/
theorem foldRoundsTable_zero : ∀ e ∈ foldRoundsTable, e.1 = 0 →
    e.2.1 = fn_idx% «lean_pcs_fold_rounds__L0» := by
  decide

/-- The function's body has no computed hint. -/
theorem foldRoundsBody_pins (bits : ℕ) (loop : FnId) :
    Stmt.blockPinOk isComputed pinsAll [] (foldRoundsBody bits loop) = true := by
  unfold foldRoundsBody
  split <;> rfl

/-- **`lean_pcs_fold_rounds` is complete, placed**, at every specialization: on rounds that run, the
caller's words holding the sponge's run, the rounds' words, their challenges and, when the level
grinds, the exponent table, it returns a pointer to its own run of the last state, the cursor past
the rounds and the last claim, within `foldRoundsWords`, by a tree that pops nothing and is exact
at every node. -/
theorem lean_pcs_fold_rounds_completeAt (hfit : Lift.RunsFit fs cert) : ∀ e ∈ foldRoundsTable,
    ∀ {κ : ℕ}, 8 ≤ κ → ∀ {rounds : List (E × E × E)} {S : KeccakState} {claim : E}
    {out : List E × E × KeccakState} {fsE curE alE sqE : ℕ} {Lin : Main.Layout},
    rounds ≠ [] → rounds.length < 2 ^ 32 → foldRun e.1 rounds S claim = some out →
    (fsE, cellsList S) ∈ Lin → (curE, foldWords e.1 rounds) ∈ Lin → (alE, out.1) ∈ Lin →
    (e.1 ≠ 0 → (sqE, expTabAllWords) ∈ Lin) →
    CompleteAtDTBR fs cert κ e.2.1 Lin
      [ptr fsE, ptr curE, claim, ptr alE, ptr sqE * gen ^ winTabAt, gen ^ rounds.length]
      (RunOut out.2.2 [] [ptr (curE + roundLen e.1 * rounds.length), out.2.1])
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd))
      (foldRoundsWords fs e rounds.length) := by
  intro e he κ hκ rounds S claim out fsE curE alE sqE Lin hne hlen hrun hS hcur hal hsq
  have hIs := foldRoundsTable_ok e he
  obtain ⟨hnl, hl⟩ := foldRounds_loops e he
  by_cases hb0 : e.1 = 0
  · -- no grind: exact whatever the memory
    have hex : ExactOk e.2.1 := by
      rw [foldRoundsTable_zero e he hb0]
      exact foldRounds0_exactOk
    exact CompleteAtDTBR.static (foldRounds_noWit e he) hex
      (foldRoundsFn_completeAt κ hIs hnl (plainLoop_at hfit κ hIs hb0 hl) hne hlen hrun hS hcur
        hal hsq)
  · -- a grind: the function's node has no computed hint, the helper's tree is exact
    have hb := (foldRoundsTable_bits e he).resolve_left hb0
    have hpin := List.all_eq_true.mp grindLoop_pins e he
    refine (foldRoundsFn_completeAt κ hIs hnl (grindLoop_at hfit hκ hIs hb hb0 hl hpin) hne hlen
      hrun hS hcur hal hsq).monoV le_rfl fun rd t rets hv ⟨σ, ks, ht, hK⟩ ↦ ?_
    subst ht
    refine ⟨pops_nil_of_noWitness (foldRounds_noWit e he) hv rfl rd, ?_⟩
    obtain ⟨fn, hfind, -, hbody⟩ := hIs.1
    obtain ⟨fn', hf', -, es, vs, hw, -, hes, -⟩ := id hv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    obtain ⟨hF, -, hD, -, -, -, hC⟩ := foldRoundsPre_chk e.1 e.2.2
    have hcalls : calls es = flatCalls (foldRoundsPre e.1 e.2.2) σ :=
      calls_of_walk_flat hfind (by rw [hbody, foldRoundsBody_eq]) hF (Tables.gw_dispOk hD) fn es
        vs hfind hw
    refine every_node_of_exact hfind hw
      (exact_of_pins (by rw [hbody]; exact foldRoundsBody_pins _ _) hw hes rd) hv ?_
      (fun T hT t h ↦ ?_) (by rw [hcalls]; exact hK)
    · rw [hcalls]
      unfold flatCalls
      rw [Tables.gw_callSF hD, hC]
      exact le_rfl
    · rw [List.mem_singleton] at hT
      subst hT
      exact h

end
end LeanVM.Guest.B1.LeanPcs
