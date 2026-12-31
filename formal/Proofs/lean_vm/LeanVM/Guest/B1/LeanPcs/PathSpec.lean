/-
  LeanVM.Guest.B1.LeanPcs.PathSpec

  `lean_pcs_path`'s soundness at a frame, as its callers take it.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PathT
public import LeanVM.Guest.B1.LeanPcs.PathTies
public import LeanVM.Guest.B1.Main.FramesP

/-!
# `lean_pcs_path`'s soundness, stated

`PathBodySound pw` states `lean_pcs_path`'s soundness with its walked path read off the frame by
`pw`, so that `lean_pcs_queries`' proof reads the level's walk off the frames too.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

/-- A walked path read off a frame of `lean_pcs_path`, from the tie, the window count, the memory,
the frame map, the frame, the position and the row. -/
abbrev PathWitness : Type := ℕ → ℕ → Reader → FrameMap → Val → ℕ → List K → Walked

/-- **`lean_pcs_path` is sound at a frame, its walked path named by `pw`**: a valuation that holds
its body returns `0`, and from `PathPre` the path `pw` reads is at the position, of the row and of
the tie, and `PathAt` holds of it. -/
def PathBodySound (pw : PathWitness) : Prop :=
  ∀ (c w cd : ℕ), 1 ≤ w → w ≤ 4 → c < 3 + 6 * w → 2 ≤ cd → cd ≤ 8 →
    ∀ {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → ∀ (rd : Reader), rd = L.read →
    ∀ (C : CallRel) (V : FrameMap), UnfoldsVP coreProgram rd C V →
      CallRel.Le C (coreProgram.Rel rd) →
    ∀ (σ : Val) (rets : List E),
      Stmt.HoldsList C rd σ (leanPcsPathT c w) False (fun rs ↦ rs = rets) →
      rets = [0] ∧
      ∀ (j : ℕ) (ws : List Walked) (folds : List E) (q : ℕ) (row : List K) (wins fold : E),
        PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs) j ws folds
          q row wins fold →
        (pw c w rd V σ q row).leafIndex = q ∧ (pw c w rd V σ q row).leaf = row ∧
          (pw c w rd V σ q row).tie = Tie.ofCode c ∧
          PathAt w cd rd (σ ppRec) (σ ppCap) (σ ppFlags) j ws folds fold (pw c w rd V σ q row)

end

end LeanVM.Guest.B1.LeanPcs
