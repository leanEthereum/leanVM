/-
  LeanVM.Guest.B1.Pcs.TreeSound

  A level's tree opens the phase the witness reads off its frame: what the level's soundness takes
  of `pcs_tree`.
-/

module

public import LeanVM.Guest.B1.Pcs.Tree
public import LeanVM.Guest.B1.Pcs.TreeAt
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_tree__L»
import LeanVM.Guest.Data.ValNames.«pcs_tree__L1_L6»
import LeanVM.Guest.Data.ValNames.«pcs_tree__L0_L5»
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_tree`, sound on the frames

`pcs_level_soundW` and the final level's soundness take one fact of the level's tree, `TreeSoundW`:
a call of `pcs_tree` on the level's shape opens the phase the witness reads off its frame
(`pcsPhaseOf`).

* `QueriesSoundW`: what this module takes of `pcs_queries`, the paths' package: its meaning for
  the walked paths the witness reads off the frames (`pcsWalkOf`), on a memory image, query records
  that `decode_query_windows` wrote and the split tables;
* **`treeSoundW`**: `TreeSoundW` from it, for a size and a level of leanPCS: the body unfolded
  (`pt_sound_at`), the cap in memory (`CapHeap`), and the paths' meaning composed with it, each
  query's path the one its mark names (`treeOpens_of_cap_queries_marks`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

/-- **What `treeSoundW` takes of `pcs_queries`** at level `i` of `2^n` words, under the frame map
`V`: on a memory image, query records holding positions of the tree with their windows
(`QueryRecsOk`) and the split tables, a call from `pcs_tree`'s frame `σt` on the cap's leaves,
their flags and the eq table has `pcs_queries`' meaning for the walked paths the witness reads off
the frames (`pcsWalkOf`). -/
def QueriesSoundW (rd : Reader) (C : CallRel) (V : FrameMap) (n i : ℕ) : Prop :=
  ∀ (σt : Val) (queries tabs r : E), GrindImage rd →
    QueryRecsOk rd queries (levelQueries n i) (levelDepth n i) (levelCapDepth n i) →
    SplitTabs rd tabs →
    C (queriesFn i (levelWindows n i))
      [σt (.n (treeLeavesVal i)),
        σt (.n (treeReachedVal i)),
        σt (.n (valf% «pcs_tree» "eqs")) * gen ^ (2 ^ levelFolds i - 2), queries, tabs,
        gen ^ levelQueries n i] [r] →
    MeaningPcsQueries (levelBase i) (levelFolds i) (levelWindows n i) (levelCapDepth n i)
      (levelQueries n i) rd (pcsWalkOf rd V n i σt queries tabs)
      [σt (.n (treeLeavesVal i)),
        σt (.n (treeReachedVal i)),
        σt (.n (valf% «pcs_tree» "eqs")) * gen ^ (2 ^ levelFolds i - 2), queries, tabs,
        gen ^ levelQueries n i] [r]

/-- The witness's value of the cap's buffer is the template's. -/
theorem treeCapVal_eq (i : ℕ) : treeCapVal i = ptCap (levelFolds i) := by
  unfold treeCapVal levelFolds
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- The witness's value of the pointer to the cap's leaves is the template's. -/
theorem treeLeavesVal_eq (i : ℕ) : treeLeavesVal i = ptCap (levelFolds i) + 1 := by
  unfold treeLeavesVal levelFolds
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- The witness's value of the pointer to the leaves' flags is the template's. -/
theorem treeReachedVal_eq (i : ℕ) : treeReachedVal i = ptCap (levelFolds i) + 2 := by
  unfold treeReachedVal levelFolds
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- **`pcs_tree` opens the phase the witness reads off its frame**: `TreeSoundW`, at a size and a
level of leanPCS, under a call relation below the program's that unfolds at the frame map, given
`pcs_queries`' soundness with the walk named (`QueriesSoundW`). -/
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
  show MeaningPcsTreeAt n i rd (pcsPhaseOf rd V n i σ (σ (.n 0)) (σ (.n 2)))
    (σ (.n 0) :: σ (.n 1) :: σ (.n 2) :: [σ (.n 3), σ (.n 4), σ (.n 5)]) r
  intro hrest hG hW hS as positions hal has hpl hrec
  simp only [treeShapeArgs, List.cons.injEq, and_true] at hrest
  obtain ⟨h3, h4, h5⟩ := hrest
  obtain ⟨-, hQ, -, -, -, -, -, -, hcd1, hcd2, -, hw1, hw2, hdep, -⟩ := levelTables h16 h32 hi
  have hf : 1 ≤ levelFolds i ∧ 2 ^ levelFolds i - 2 < 64 := by
    unfold levelFolds
    split <;> decide
  obtain ⟨hE, ⟨flags, hlv, hre, hheap⟩, ⟨hw, r', hcall⟩, hr⟩ :=
    pt_sound_at hle hf.1 hf.2 hbody hcd1 hcd2 hw1 hw2 h4 h5
  rw [← treeLeavesVal_eq, ← treeReachedVal_eq] at hcall
  rw [← treeLeavesVal_eq, ← treeCapVal_eq] at hlv
  rw [← treeReachedVal_eq] at hre
  rw [← treeCapVal_eq] at hheap hr
  rw [pcsQueriesFns_getElem i _ hw1 hw, h3] at hcall
  have hdepth : qw * levelWindows n i + levelCapDepth n i = levelDepth n i := by omega
  have hrecs : QueryRecsOk rd (σ (.n 0)) (levelQueries n i) (levelDepth n i)
      (levelCapDepth n i) := fun j hj bp hbp ↦ by
    obtain ⟨hp, hlt, bp', hbp', hrun⟩ := hrec j (by rw [hpl]; exact hj)
    rw [loadHolds_unique hbp hbp']
    exact ⟨_, hlt, hp, hrun⟩
  have hm := hq σ _ _ r' hG hrecs hS hcall
  rw [hlv, hre] at hm
  have hd : qw * levelWindows n i + levelCapDepth n i ≤ 64 := by
    have h1 : qw * levelWindows n i ≤ qw * pcsWindows := Nat.mul_le_mul_left _ hw2
    have h2 : qw * pcsWindows + (pcsCapMin + pcsCaps) ≤ 64 := by decide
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
    (hE as ((levelFolds_eq i).trans hal.symm).symm has)
  refine ⟨_, hr, ?_⟩
  rw [← hdepth, ← rowLen_level]
  exact ht

end
end LeanVM.Guest.B1.Pcs
