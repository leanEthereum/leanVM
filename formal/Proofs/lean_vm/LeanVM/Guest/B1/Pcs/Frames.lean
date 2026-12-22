/-
  LeanVM.Guest.B1.Pcs.Frames

  What a pointer to a frame run reads, and the leaves' and the window walk's meanings on it.
-/

module

public import LeanVM.Guest.B1.Pcs.Roles
import LeanVM.Guest.Value.Bits
import LeanVM.Parameters.Generator

/-!
# Nodes and runs behind a frame's address

`pcs_leaf0`, `pcs_leaf1`, `shake_window` and `shake_part` (`lean_ethereum.py`) return the address of
a run of their own frame (`addr`). The core semantics of `addr` (`Atom.frameAddr`) says what a word
read through the address is, not that one is read: a caller learns the run's cells from its own
loads. So a node or a run behind such an address is stated on what a load reads.

* `ReadsIf rd p xs`: `p` is in `K`, and a word read at `p·g^k` is `xs[k]`; `ReadsIf.load` gives a
  load's word, `readsIf_mul_gen_pow` moves the pointer.
* `NodeIf`, `RunIf`: `NodeAt` and `RunAt` on `ReadsIf` (`NodeAt.nodeIf`, `RunAt.runIf`).
* `MeaningPcsLeafIf`, `MeaningShakeLevelsIf`, `MeaningPcsWalkIf`: the meanings of the leaves and of
  the window walk (`MeaningPcsLeaf`, `MeaningShakeLevels`, `MeaningPcsWalk`) on `NodeIf` and
  `RunIf`; `WalkedIf` is a walk along named siblings.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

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

/-- Words that lie at `p` are what is read through it. -/
theorem ReadsAt.readsIf (h : ReadsAt rd p xs) (hp : IsInK p) : ReadsIf rd p xs :=
  ⟨hp, fun k hk _ hv ↦ Option.some.inj (hv.symm.trans (h k hk).2)⟩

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

/-- A node that lies at `p` is what is read through it. -/
theorem NodeAt.nodeIf {d : Digest320} (h : NodeAt rd p d) : NodeIf rd p d :=
  ReadsAt.readsIf h (h 0 (by simp [digestOdd])).1

/-- **A window's run is what is read through `run`** (`RunAt` on `ReadsIf`): block `r` reads the
path's node after `r` levels, and from `PCS_SIB` level `r`'s sibling. -/
def RunIf (rd : Reader) (run : E) (node : Digest320) (q : ℕ) (sibs : List Digest320) : Prop :=
  (∀ r ≤ sibs.length, NodeIf rd (run * gen ^ (pcsBlk * r)) (climbNode node q sibs r)) ∧
    ∀ r (hr : r < sibs.length), ReadsIf rd (run * gen ^ (pcsBlk * r + pcsSib)) (digestSib sibs[r])

/-- A run that lies at `run` is what is read through it. -/
theorem RunAt.runIf {run : E} {node : Digest320} {q : ℕ} {sibs : List Digest320}
    (h : RunAt rd run node q sibs) : RunIf rd run node q sibs :=
  ⟨fun r hr ↦ (h.1 r hr).nodeIf, fun r hr ↦
    ReadsAt.readsIf (h.2 r hr) (h.2 r hr 0 (by simp [digestSib])).1⟩

/-! ## The leaves and the window walk -/

/-- **What a leaf's call leaves of the row `row`**, at the base `base` and `folds` fold rounds: the
row has the level's width, its leaf's node is read through `leaf`, and its fold at any challenges
with the eq table `eqw` is in the query's fold cell. -/
def LeafIf (rd : Reader) (base folds : ℕ) (eqw query leaf : E) (row : List K) : Prop :=
  row.length = rowLen base folds ∧ NodeIf rd leaf (leafDigest row) ∧
    ∀ alphas : List E, alphas.length = folds → EqwAt rd eqw alphas →
      LoadHolds rd query qFold (foldRow (lanesOf base row) alphas)

/-- **`pcs_leaf0(eqw, query)`** (`base = 1`) **and `pcs_leaf1`** (`base = 0`), at `folds` fold
rounds: there is a row of the level's width whose leaf's node is read through the returned pointer,
and whose fold at any challenges with the eq table `eqw` is in the query's fold cell (`LeafIf`). -/
def MeaningPcsLeafIf (base folds : ℕ) (rd : Reader) : List E → List E → Prop
  | [eqw, query], rets => ∃ (row : List K) (leaf : E), rets = [leaf] ∧
      LeafIf rd base folds eqw query leaf row
  | _, _ => False

/-- **`shake_window(node, k)` and `shake_part`**, of `levels` levels whose order bits are `k`'s:
for the node `d` read through `node`, the returned pointer reads a run of `levels` hinted siblings
from `d` (`RunIf`). -/
def MeaningShakeLevelsIf (levels k : ℕ) (rd : Reader) : List E → List E → Prop
  | [node], rets => ∃ run : E, rets = [run] ∧ ∀ d : Digest320, NodeIf rd node d →
      ∃ sibs : List Digest320, sibs.length = levels ∧ RunIf rd run d k sibs
  | _, _ => False

/-- **A path's first `w` windows walked along the siblings `sibs`**, from the node `d` at the
position `q`: there are `QW · w` siblings, window `i`'s run is recorded in `rec`'s cell `i`, and
the node above the windows is read through `top`. -/
def WalkedIf (rd : Reader) (w : ℕ) (d : Digest320) (q : ℕ) (rec top : E)
    (sibs : List Digest320) : Prop :=
  sibs.length = qw * w ∧ NodeIf rd top (climbNode d q sibs (qw * w)) ∧
    ∀ i < w, ∃ run : E, LoadHolds rd rec i run ∧
      RunIf rd run (climbNode d q sibs (qw * i)) (pathWindow q i) ((sibs.drop (qw * i)).take qw)

/-- **`pcs_walk(leaf, wins, rec)`** of `w` windows, on the pointer `top` to the node above them:
for the node `d` read through `leaf` and a position `q` whose first `w` windows lie at `wins`, the
windows are walked along some siblings (`WalkedIf`). -/
def MeaningPcsWalkIf (w : ℕ) (rd : Reader) (leaf wins rec top : E) : Prop :=
  ∀ (d : Digest320) (q : ℕ), NodeIf rd leaf d →
    (∀ i < w, LoadHolds rd wins i (gen ^ pathWindow q i)) →
    ∃ sibs : List Digest320, WalkedIf rd w d q rec top sibs

end LeanVM.Guest.B1.Pcs

end
