/-
  LeanVM.Guest.B1.Pcs.TreeAt

  What a leanPCS level asks of its tree's call: definitions only, shared by the level's proofs and
  the tree's.
-/

module

public import LeanVM.Guest.B1.Pcs.Roles
public import LeanVM.Guest.B1.Pcs.Witness
public import LeanVM.Guest.B1.Bits.QueryWindowsT
public import LeanVM.Guest.B1.Main.FramesP

/-!
# What a level asks of its tree

* `MeaningPcsTreeAt n i rd phase`: what a level asks of its tree's call, the phase it opens given:
  the witness reads that phase off the call's frame (`pcsPhaseOf`), so `pcs_tree`'s soundness proves
  it of that phase and the level's `d.phase` is the witness's.
* `TreeSoundW rd C V n i`: every call of level `i`'s tree under `C` meets it at the phase the
  witness reads off its frame.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

/-- **What a level asks of its tree's call**, level `i` of `2^n` words, the phase `phase` it opens
given: on the level's counts as the shape record holds them (`treeShapeArgs`), a memory image and
the tables, for the level's fold challenges at `alphas` and query records at `queries` that hold
the positions `positions`, each below the tree's leaves with its windows behind its pointer, the
three returned words are a root's node and `phase` opens the tree against it at the positions
(`TreeOpens`). -/
def MeaningPcsTreeAt (n i : ℕ) (rd : Reader) (phase : List LeanPcs.Opening) :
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

/-- What `pcs_level_soundW` assumes of level `i`'s tree: under the frame map `V`, a call opens the
phase the witness reads off its frame. -/
def TreeSoundW (rd : Reader) (C : CallRel) (V : FrameMap) (n i : ℕ) : Prop :=
  ∀ a r, C (treeFn i) a r →
    MeaningPcsTreeAt n i rd (pcsPhaseOf rd V n i (V (treeFn i) a r) (a.getD 0 0) (a.getD 2 0)) a r

end
end LeanVM.Guest.B1.Pcs
