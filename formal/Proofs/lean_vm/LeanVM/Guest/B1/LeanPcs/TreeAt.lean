/-
  LeanVM.Guest.B1.LeanPcs.TreeAt

  What a leanPCS level asks of its tree's call: definitions only, shared by the level's proofs and
  the tree's.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Roles
public import LeanVM.Guest.B1.LeanPcs.Witness
public import LeanVM.Guest.B1.Bits.QueryWindowsT
public import LeanVM.Guest.B1.Main.FramesP

/-!
# What a level asks of its tree

* `MeaningLeanPcsTreeAt n i rd phase`: what a level asks of its tree's call, the phase it opens given:
  the witness reads that phase off the call's frame (`leanPcsPhaseOf`), so `lean_pcs_tree`'s soundness proves
  it of that phase and the level's `d.phase` is the witness's.
* `QueriesSoundW rd C V n i`: what the tree's soundness takes of `lean_pcs_queries`: its meaning for the
  walked paths the witness reads off the frames (`leanPcsWalkOf`).
* `TreeSoundW rd C V n i`: every call of level `i`'s tree under `C` meets it at the phase the
  witness reads off its frame.
* `levelFolds_of_base`: the level of base `1` folds six rounds, as its weights ask.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

/-- Level `0`, the one of base `1`, folds six rounds. -/
theorem levelFolds_of_base {i : ℕ} (h : levelBase i = 1) : levelFolds i = 6 := by
  unfold levelBase at h
  unfold levelFolds
  by_cases h0 : i = 0
  · exact ite_eq_left h0
  · rw [ite_eq_right h0] at h
    exact absurd h (by decide)

/-- **What a level asks of its tree's call**, level `i` of `2^n` words, the phase `phase` it opens
given: on the level's counts as the shape record holds them (`treeShapeArgs`), a memory image and
the tables, for the level's fold challenges at `alphas` and query records at `queries` that hold
the positions `positions`, each below the tree's leaves with its windows behind its pointer, the
three returned words are a root's node and `phase` opens the tree against it at the positions
(`TreeOpens`). -/
def MeaningLeanPcsTreeAt (n i : ℕ) (rd : Reader) (phase : List LeanPcs.Opening) :
    List E → List E → Prop
  | queries :: alphas :: tabs :: rest, rets =>
      rest = treeShapeArgs n i → GrindImage rd → WinTabs rd tabs → SplitTabs rd tabs →
        ∀ (as : List E) (positions : List ℕ), as.length = levelFold i → ReadsAt rd alphas as →
          positions.length = levelQueries n i →
          (∀ j (hj : j < positions.length),
            LoadHolds rd queries j (eOfNat positions[j]) ∧ positions[j] < 2 ^ levelDepth n i ∧
              ∃ bp, LoadHolds rd queries (qWins + j) bp ∧
                FrameRun rd bp (qwN (levelDepth n i) (levelCapDepth n i)) fun k ↦
                  gen ^ qwVal (levelDepth n i) (levelCapDepth n i) positions[j] k) →
          ∃ root : Digest320, rets = digestOdd root ∧
            TreeOpens rd queries (levelBase i) as root (levelDepth n i) (levelWidth i) positions
              phase
  | _, _ => False

/-- **What `treeSoundW` takes of `lean_pcs_queries`** at level `i` of `2^n` words, under the frame map
`V`: on a memory image, query records holding positions of the tree with their windows
(`QueryRecsOk`) and the split tables, a call from `lean_pcs_tree`'s frame `σt` on the cap's leaves,
their flags and the table its rows fold by (`treeEqw`) has `lean_pcs_queries`' meaning for the walked
paths the witness reads off the frames (`leanPcsWalkOf`). -/
def QueriesSoundW (rd : Reader) (C : CallRel) (V : FrameMap) (n i : ℕ) : Prop :=
  ∀ (σt : Val) (queries tabs r : E), GrindImage rd →
    QueryRecsOk rd queries (levelQueries n i) (levelDepth n i) (levelCapDepth n i) →
    SplitTabs rd tabs →
    C (queriesFn i (levelWindows n i))
      [σt (.n (treeLeavesVal i)),
        σt (.n (treeReachedVal i)),
        treeEqw i (σt (.n (treeTabVal i))), queries, tabs,
        gen ^ levelQueries n i] [r] →
    MeaningLeanPcsQueries (levelBase i) (levelFolds i) (levelWindows n i) (levelCapDepth n i)
      (levelQueries n i) rd (leanPcsWalkOf rd V n i σt queries tabs)
      [σt (.n (treeLeavesVal i)),
        σt (.n (treeReachedVal i)),
        treeEqw i (σt (.n (treeTabVal i))), queries, tabs,
        gen ^ levelQueries n i] [r]

/-- What `lean_pcs_level_soundW` assumes of level `i`'s tree: under the frame map `V`, a call opens the
phase the witness reads off its frame. -/
def TreeSoundW (rd : Reader) (C : CallRel) (V : FrameMap) (n i : ℕ) : Prop :=
  ∀ a r, C (treeFn i) a r →
    MeaningLeanPcsTreeAt n i rd (leanPcsPhaseOf rd V n i (V (treeFn i) a r) (a.getD 0 0) (a.getD 2 0)) a r

end
end LeanVM.Guest.B1.LeanPcs
