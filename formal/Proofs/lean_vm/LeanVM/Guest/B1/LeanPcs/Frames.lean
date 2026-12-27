/-
  LeanVM.Guest.B1.LeanPcs.Frames

  What a pointer to a frame run reads, and the leaves' and the window walk's meanings on it.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Roles
import LeanVM.Core.Value.Bits
import LeanVM.Parameters.Generator

/-!
# Nodes and runs behind a frame's address

`lean_pcs_leaf0`, `lean_pcs_leaf1`, `shake_window` and `shake_part` (`LeanVM/Guest/Program/`) return the address of
a run of their own frame (`addr`). The core semantics of `addr` (`Atom.frameAddr`) says what a word
read through the address is, not that one is read: a caller learns the run's cells from its own
loads. So a node or a run behind such an address is stated on what a load reads.

* `ReadsIf rd p xs`: `p` is in `K`, and a word read at `p·g^k` is `xs[k]`; `ReadsIf.load` gives a
  load's word, `readsIf_mul_gen_pow` moves the pointer.
* `NodeIf`, `RunIf`: `NodeAt` and `RunAt` on `ReadsIf`.
* `WalkedIf`: a walk along named siblings, on `NodeIf` and `RunIf`.
-/

@[expose] public section

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

/-! ## Words read through an address -/

/-- **A word read through `p` is one of `xs`**: `p` is in `K`, and a word read at `p·g^k`,
`k < |xs|`, is `xs[k]`. -/
def ReadsIf (rd : Reader) (p : E) (xs : List E) : Prop :=
  IsInK p ∧ ∀ k (hk : k < xs.length) (v : E),
    rd (p.limb 0 * Parameters.addressOfIndex k) = some v → v = xs[k]

variable {rd : Reader} {p : E} {xs : List E}

/-- A load through the address reads the run's word. -/
theorem ReadsIf.load (h : ReadsIf rd p xs) {k : ℕ} {v : E} (hl : LoadHolds rd p k v)
    (hk : k < xs.length) : v = xs[k] :=
  h.2 k hk v hl.2

/-- **The address moved by `g^j`**: a word read at `p·g^(j + k)` is `xs[k]`. -/
theorem readsIf_mul_gen_pow (rd : Reader) (p : E) (j : ℕ) (xs : List E) :
    ReadsIf rd (p * gen ^ j) xs ↔ IsInK p ∧ ∀ k (hk : k < xs.length) (v : E),
      rd (p.limb 0 * Parameters.addressOfIndex (j + k)) = some v → v = xs[k] := by
  have hg : Parameters.addressOfIndex j ≠ 0 := pow_ne_zero _ g_ne_zero
  have e : ∀ k, (p * gen ^ j).limb 0 * Parameters.addressOfIndex k =
      p.limb 0 * Parameters.addressOfIndex (j + k) := fun k ↦ by
    rw [gen_pow_eq_ofK, limb0_mul_ofK, mul_assoc, Parameters.addressOfIndex,
      Parameters.addressOfIndex, Parameters.addressOfIndex, ← pow_add]
  unfold ReadsIf
  simp only [e]
  rw [gen_pow_eq_ofK, isInK_mul_ofK hg]

/-- A load at `j + k` through `p` reads word `k` of the run at `p·g^j`. -/
theorem ReadsIf.load_add {j : ℕ} (h : ReadsIf rd (p * gen ^ j) xs) {k : ℕ} {v : E}
    (hl : LoadHolds rd p (j + k) v) (hk : k < xs.length) : v = xs[k] :=
  h.load ((loadHolds_mul_gen_pow rd p j k v).mpr hl) hk

/-! ## Nodes and runs -/

/-- **The node `d` is what is read through `p`**, in the odd layout. -/
def NodeIf (rd : Reader) (p : E) (d : Digest320) : Prop := ReadsIf rd p (digestOdd d)

/-- **A window's run is what is read through `run`** (`RunAt` on `ReadsIf`): block `r` reads the
path's node after `r` levels, and from `LEAN_PCS_SIB` level `r`'s sibling. -/
def RunIf (rd : Reader) (run : E) (node : Digest320) (q : ℕ) (sibs : List Digest320) : Prop :=
  (∀ r ≤ sibs.length, NodeIf rd (run * gen ^ (leanPcsBlk * r)) (climbNode node q sibs r)) ∧
    ∀ r (hr : r < sibs.length), ReadsIf rd (run * gen ^ (leanPcsBlk * r + leanPcsSib)) (digestSib sibs[r])

/-! ## The leaves and the window walk -/

/-- **What a leaf's call leaves of the row `row`**, at the base `base` and `folds` fold rounds: the
row has the level's width, its leaf's node is read through `leaf`, and its fold at any challenges
with the fold table `eqw` (`FoldTabAt`) is in the query's fold cell. -/
def LeafIf (rd : Reader) (base folds : ℕ) (eqw query leaf : E) (row : List K) : Prop :=
  row.length = rowLen base folds ∧ NodeIf rd leaf (leafDigest row) ∧
    ∀ alphas : List E, alphas.length = folds → FoldTabAt rd base eqw alphas →
      LoadHolds rd query qFold (foldRow (lanesOf base row) alphas)

/-- **A path's first `w` windows walked along the siblings `sibs`**, from the node `d` at the
position `q`: there are `QW · w` siblings, window `i`'s run is recorded in `rec`'s cell `i`, and
the node above the windows is read through `top`. -/
def WalkedIf (rd : Reader) (w : ℕ) (d : Digest320) (q : ℕ) (rec top : E)
    (sibs : List Digest320) : Prop :=
  sibs.length = qw * w ∧ NodeIf rd top (climbNode d q sibs (qw * w)) ∧
    ∀ i < w, ∃ run : E, LoadHolds rd rec i run ∧
      RunIf rd run (climbNode d q sibs (qw * i)) (pathWindow q i) ((sibs.drop (qw * i)).take qw)

end LeanVM.Guest.B1.LeanPcs

end
