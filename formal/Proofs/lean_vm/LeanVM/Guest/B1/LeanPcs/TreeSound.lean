/-
  LeanVM.Guest.B1.LeanPcs.TreeSound

  A level's tree opens the phase the witness reads off its frame: what the level's soundness takes
  of `lean_pcs_tree`.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Tree
public import LeanVM.Guest.B1.LeanPcs.TreeAt

/-!
# `lean_pcs_tree`, sound on the frames

`lean_pcs_level_soundW` and the final level's soundness take one fact of the level's tree, `TreeSoundW`:
a call of `lean_pcs_tree` on the level's shape opens the phase the witness reads off its frame
(`leanPcsPhaseOf`).

* **`treeSoundW`**: `TreeSoundW` from `lean_pcs_queries`' soundness on the witness's walk
  (`QueriesSoundW`, `TreeAt.lean`), for a size and a level of leanPCS: the body unfolded
  (`pt_sound_at`), the cap in memory (`CapHeap`), and the paths' meaning composed with it, each
  query's path the one its mark names (`treeOpens_of_cap_queries_marks`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

/-- The witness's value of the cap's buffer is the template's. -/
theorem treeCapVal_eq (i : ℕ) : treeCapVal i = ptCap (levelBase i) (levelFolds i) := by
  unfold treeCapVal levelBase levelFolds
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    rfl

/-- The witness's value of the pointer to the cap's leaves is the template's. -/
theorem treeLeavesVal_eq (i : ℕ) : treeLeavesVal i = ptCap (levelBase i) (levelFolds i) + 1 := by
  unfold treeLeavesVal levelBase levelFolds
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    rfl

/-- The witness's value of the pointer to the leaves' flags is the template's. -/
theorem treeReachedVal_eq (i : ℕ) :
    treeReachedVal i = ptCap (levelBase i) (levelFolds i) + 2 := by
  unfold treeReachedVal levelBase levelFolds
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    rfl

/-- The pointer the witness reads `lean_pcs_queries`' table through is the template's: the buffer at
value `7`, where the level's rows read it. -/
theorem treeEqw_eq (i : ℕ) (σ : Val) :
    treeEqw i (σ (.n (treeTabVal i))) =
      σ (.n 7) * gen ^ Whir.lqTabOff (levelBase i) (levelFolds i) := by
  by_cases h : i = 0
  · subst h
    show σ (.n 7) = σ (.n 7) * gen ^ 0
    rw [pow_zero, mul_one]
  · have hb : levelBase i = 0 := ite_eq_right h
    rw [treeEqw, ite_eq_right h, treeTabVal, ite_eq_right h, Whir.lqTabOff, hb,
      ite_eq_right (show ¬ (0 : ℕ) = 1 by decide)]

/-- **`lean_pcs_tree` opens the phase the witness reads off its frame**: `TreeSoundW`, at a size and a
level of leanPCS, under a call relation below the program's that unfolds at the frame map, given
`lean_pcs_queries`' soundness with the walk named (`QueriesSoundW`). -/
theorem treeSoundW {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) {rd : Reader}
    {C : CallRel} {V : FrameMap} (hU : UnfoldsV rd C V) (hle : CallRel.Le C (coreProgram.Rel rd))
    (hq : QueriesSoundW rd C V n i) : TreeSoundW rd C V n i := by
  intro a r hc
  obtain ⟨fn, hfind, hpar, hbody⟩ := hU _ _ _ hc
  obtain ⟨fn', hfind', hpar', hbody'⟩ := ptFound (treeFn_mem i)
  obtain rfl : fn = fn' := Option.some.inj (hfind.symm.trans hfind')
  rw [hbody'] at hbody
  rw [hpar'] at hpar
  generalize V (treeFn i) a r = σ at hpar hbody ⊢
  subst hpar
  show MeaningLeanPcsTreeAt n i rd (leanPcsPhaseOf rd V n i σ (σ (.n 0)) (σ (.n 2)))
    (σ (.n 0) :: σ (.n 1) :: σ (.n 2) :: [σ (.n 3), σ (.n 4), σ (.n 5)]) r
  intro hrest hG hW hS as positions hal has hpl hrec
  simp only [treeShapeArgs, List.cons.injEq, and_true] at hrest
  obtain ⟨h3, h4, h5⟩ := hrest
  have hrow := levelTables h16 h32 hi
  have hQ := hrow.queries_lt
  have hcd1 := hrow.capMin_le
  have hcd2 := hrow.capDepth_lt
  have hw1 := hrow.windows_pos
  have hw2 := hrow.windows_le
  have hdep := hrow.depth_eq
  have hf : 1 ≤ levelFolds i ∧ 2 ^ levelFolds i - 2 < 64 := by
    unfold levelFolds
    split <;> decide
  obtain ⟨hE, ⟨flags, hlv, hre, hheap⟩, ⟨hw, r', hcall⟩, hr⟩ :=
    pt_sound_at hle hf.1 levelFolds_of_base hf.2 hbody hcd1 hcd2 hw1 hw2 h4 h5
  rw [← treeLeavesVal_eq, ← treeReachedVal_eq, ← treeEqw_eq] at hcall
  rw [← treeLeavesVal_eq, ← treeCapVal_eq] at hlv
  rw [← treeReachedVal_eq] at hre
  rw [← treeCapVal_eq] at hheap hr
  rw [leanPcsQueriesFns_getElem i _ hw1 hw, h3] at hcall
  have hdepth : qw * levelWindows n i + levelCapDepth n i = levelDepth n i := by omega
  have hrecs : QueryRecsOk rd (σ (.n 0)) (levelQueries n i) (levelDepth n i)
      (levelCapDepth n i) := fun j hj bp hbp ↦ by
    obtain ⟨hp, hlt, bp', hbp', hrun⟩ := hrec j (by rw [hpl]; exact hj)
    rw [loadHolds_unique hbp hbp']
    exact ⟨_, hlt, hp, hrun⟩
  have hm := hq σ _ _ r' hG hrecs hS hcall
  rw [hlv, hre] at hm
  have hd : qw * levelWindows n i + levelCapDepth n i ≤ 64 := by
    have h1 : qw * levelWindows n i ≤ qw * leanPcsWindows := Nat.mul_le_mul_left _ hw2
    have h2 : qw * leanPcsWindows + (leanPcsCapMin + leanPcsCaps) ≤ 64 := by decide
    omega
  have hn : levelQueries n i < 2 ^ 34 :=
    lt_of_lt_of_le hQ (Nat.pow_le_pow_right (by decide) (by decide))
  have hlg : ∀ e < levelQueries n i, idxLog (gen ^ e) = e := fun e he ↦ by
    have he34 : e < 2 ^ 34 := lt_trans he hn
    have hlog := Main.gLog_gen_pow he34
    rw [idxLog_eq_gLog (by rw [hlog]; exact lt_trans he (levelQueries_lt h16 h32 hi)), hlog]
  have ht := treeOpens_of_cap_queries_marks hheap hm hd hn hlg hpl
    (fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      exact lt_of_lt_of_le (hrec j hj).2.1 (Nat.pow_le_pow_right (by decide) (hdepth ▸ hd)))
    (fun j hj ↦ (hrec j hj).1) ((levelFolds_eq i).trans hal.symm).symm
    (by rw [treeEqw_eq]; exact hE as ((levelFolds_eq i).trans hal.symm).symm has)
  refine ⟨_, hr, ?_⟩
  rw [← hdepth, ← rowLen_level]
  exact ht

end
end LeanVM.Guest.B1.LeanPcs
