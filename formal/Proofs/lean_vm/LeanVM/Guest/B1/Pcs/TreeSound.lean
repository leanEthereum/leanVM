/-
  LeanVM.Guest.B1.Pcs.TreeSound

  A level's tree opens the phase the witness reads off its frame: what the level's soundness takes
  of `pcs_tree`.
-/

module

public import LeanVM.Guest.B1.Pcs.Tree
public import LeanVM.Guest.B1.Pcs.Level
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
      [σt (.n (treeCapVal i)) * gen ^ (3 * 2 ^ levelCapDepth n i),
        σt (.n (treeFlagsVal i)) * gen ^ 2 ^ levelCapDepth n i,
        σt (.n (valf% «pcs_tree» "eqs")) * gen ^ (2 ^ levelFolds i - 2), queries, tabs,
        gen ^ levelQueries n i] [r] →
    MeaningPcsQueries (levelBase i) (levelFolds i) (levelWindows n i) (levelCapDepth n i)
      (levelQueries n i) rd (pcsWalkOf rd V n i σt queries tabs)
      [σt (.n (treeCapVal i)) * gen ^ (3 * 2 ^ levelCapDepth n i),
        σt (.n (treeFlagsVal i)) * gen ^ 2 ^ levelCapDepth n i,
        σt (.n (valf% «pcs_tree» "eqs")) * gen ^ (2 ^ levelFolds i - 2), queries, tabs,
        gen ^ levelQueries n i] [r]

/-- The tree's specialization of a level is a deployed one, at the level's base and folds. -/
theorem treeFn_mem (i : ℕ) : (treeFn i, levelBase i, levelFolds i) ∈ pcsTreeNames := by
  unfold treeFn levelBase levelFolds pcsTreeNames
  split <;> simp

/-- The witness's value of the cap's buffer is the template's. -/
theorem treeCapVal_eq (i : ℕ) : treeCapVal i = ptCap (levelFolds i) := by
  unfold treeCapVal levelFolds
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- The witness's value of the flags' buffer is the template's. -/
theorem treeFlagsVal_eq (i : ℕ) : treeFlagsVal i = ptCap (levelFolds i) + 1 := by
  unfold treeFlagsVal levelFolds
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- The guest's fold rounds of a level are the verifier's. -/
theorem levelFolds_eq (i : ℕ) : levelFolds i = levelFold i := by
  unfold levelFolds levelFold
  split <;> rfl

/-- A row of a level has the level's width. -/
theorem rowLen_level (i : ℕ) : rowLen (levelBase i) (levelFolds i) = levelWidth i := by
  unfold levelBase levelFolds levelWidth rowLen
  split <;> rfl

/-- The arm of `pcs_queries` at `w` windows is the witness's specialization. -/
theorem pcsQueriesFns_getElem (i w : ℕ) (hw1 : 1 ≤ w)
    (hw : w - 1 < (pcsQueriesFns (levelBase i)).length) :
    (pcsQueriesFns (levelBase i))[w - 1] = queriesFn i w := by
  obtain ⟨j, rfl⟩ : ∃ j, w = j + 1 := ⟨w - 1, by omega⟩
  unfold queriesFn
  by_cases h0 : i = 0
  · subst h0
    have hj : j < 4 := hw
    interval_cases j <;> rfl
  · have hb : levelBase i = 0 := ite_eq_right h0
    simp only [hb, ite_eq_right h0] at hw ⊢
    have hj : j < 4 := hw
    interval_cases j <;> rfl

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
  obtain ⟨hE, hheap, ⟨hw, r', hcall⟩, hr⟩ :=
    pt_sound_at hle hf.1 hf.2 hbody hcd1 hcd2 hw1 hw2 h4 h5
  rw [← treeFlagsVal_eq, ← treeCapVal_eq] at hheap hcall
  rw [← treeCapVal_eq] at hr
  rw [pcsQueriesFns_getElem i _ hw1 hw, h3] at hcall
  have hdepth : qw * levelWindows n i + levelCapDepth n i = levelDepth n i := by omega
  have hrecs : QueryRecsOk rd (σ (.n 0)) (levelQueries n i) (levelDepth n i)
      (levelCapDepth n i) := fun j hj bp hbp ↦ by
    obtain ⟨hp, hlt, bp', hbp', hrun⟩ := hrec j (by rw [hpl]; exact hj)
    rw [loadHolds_unique hbp hbp']
    exact ⟨_, hlt, hp, hrun⟩
  have hm := hq σ _ _ r' hG hrecs hS hcall
  have hd : qw * levelWindows n i + levelCapDepth n i ≤ 64 := by
    have h1 : qw * levelWindows n i ≤ qw * pcsWindows := Nat.mul_le_mul_left _ hw2
    have h2 : qw * pcsWindows + (pcsCapMin + pcsCaps) ≤ 64 := by decide
    omega
  have hn : levelQueries n i < 2 ^ 34 :=
    lt_of_lt_of_le hQ (Nat.pow_le_pow_right (by decide) (by decide))
  have ht := treeOpens_of_cap_queries_marks hheap hm hd hn hpl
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
