/-
  LeanVM.Guest.B1.Pcs.PathOwn

  The runs of a path's own call: what the memory holds behind them, and what the walk's calls and
  loads get from it.
-/

module

public import LeanVM.Guest.B1.Pcs.PathHonest
public import LeanVM.Guest.B1.Pcs.RecChain
public import LeanVM.Guest.B1.Pcs.ShakePlaced
import LeanVM.Guest.B1.Pcs.ShakeBody
import LeanVM.Guest.B1.Pcs.ShakeComplete
import LeanVM.Guest.B1.Pcs.Walk
import LeanVM.Guest.Value.Bits

/-!
# The runs of a path's own call

A call of `pcs_path` hashes its path a window at a time. Each window's call leaves a run in its
own frame, which the path's record points to and which the path reads back: the node above the
window through the run, to start the next window from, and the node above its last window.

* `Walked.Ok.node_eq`, `Walked.Ok.window_node`: a walked path's nodes are climbs from its leaf's
  node, and within a window from the node below the window, at the window's order bits;
* `OwnRunsHeld rd rec p`: the memory holds the runs of the windows the path `p` hashes, whole or
  in part, behind the pointers of its record at `rec`;
* `shakeWindow_rel`: a window's call from the run's words;
* **`ownWalk`**: for a path's first `n` whole windows, their runs given: the node above `m ≤ n`
  windows is read through the run of window `m - 1`, and each window's call holds.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {rd : Reader}

/-! ## A walked path's nodes -/

section Nodes

variable {cap : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop} {depth height j : ℕ} {ws : List Walked}
  {p : Walked}

/-- **A walked path's node `k` levels up**, a level it hashes: the climb from its leaf's digest
along its siblings. -/
theorem _root_.LeanPcs.Walked.Ok.node_eq (h : p.Ok treeHash cap flag depth height ws j) {k : ℕ}
    (hk : k ≤ p.tie.hashed depth) :
    p.nodes.getD k default = climbNode (leafDigest p.leaf) p.leafIndex p.siblings k := by
  rw [h.nodes k hk]
  exact ownAt_eq_climb treeHash p.below k (le_of_le_of_eq hk h.siblings.symm)

/-- **A node `r ≤ QW` levels into window `v`**: the climb from the node below the window, at the
window's order bits, along the window's siblings. -/
theorem climbNode_pathWindow (d : Digest320) (q : ℕ) (sibs : List Digest320) {v r : ℕ}
    (hv : qw * v + r ≤ sibs.length) (hr : r ≤ qw) :
    climbNode d q sibs (qw * v + r) =
      climbNode (climbNode d q sibs (qw * v)) (pathWindow q v)
        ((sibs.drop (qw * v)).take qw) r := by
  have hl : (sibs.take (qw * v)).length = qw * v := by
    rw [List.length_take]
    omega
  have h := climbNode_window d q (sibs.take (qw * v)) (sibs.drop (qw * v)) (m := qw) r
    (by rw [List.length_drop]; omega) hr
  rw [List.take_append_drop, hl] at h
  have e1 : climbNode d q (sibs.take (qw * v)) (qw * v) = climbNode d q sibs (qw * v) :=
    climbNode_congr d q (by rw [List.take_take, Nat.min_self])
  rw [h, e1]
  exact climbNode_congr _ _ (by
    rw [List.take_take]
    congr 1
    omega)

/-- **A walked path's node `r ≤ QW` levels into window `v`**, levels it hashes. -/
theorem _root_.LeanPcs.Walked.Ok.window_node (h : p.Ok treeHash cap flag depth height ws j) {v r : ℕ}
    (hv : qw * v + r ≤ p.tie.hashed depth) (hr : r ≤ qw) :
    p.nodes.getD (qw * v + r) default =
      climbNode (p.nodes.getD (qw * v) default) (pathWindow p.leafIndex v)
        ((p.siblings.drop (qw * v)).take qw) r := by
  rw [h.node_eq hv, h.node_eq (k := qw * v) (by omega),
    climbNode_pathWindow _ _ _ (le_of_le_of_eq hv h.siblings.symm) hr]

end Nodes

/-! ## The runs, held -/

/-- **The memory holds the runs of the path's own call** behind the pointers of its record at
`rec`: for each window it hashes whole, the words of the run of the window's call, from the node
below the window along the window's siblings; and where it hashes `b` levels of a last window,
`0 < b < QW`, the words of the run of the part's call, at the window's `b` low order bits. -/
def OwnRunsHeld (rd : Reader) (rec : E) (p : Walked) : Prop :=
  (∀ v, qw * v + qw ≤ p.siblings.length → ∃ run : E, LoadHolds rd rec v run ∧
    ReadsAt rd run (shakeRunW (pathWindow p.leafIndex v) qw (p.nodes.getD (qw * v) default)
      ((p.siblings.drop (qw * v)).take qw))) ∧
  ∀ v b, 0 < b → b < qw → p.siblings.length = qw * v + b → ∃ run : E, LoadHolds rd rec v run ∧
    ReadsAt rd run (shakeRunW (pathWindow p.leafIndex v % 2 ^ b) b
      (p.nodes.getD (qw * v) default) (p.siblings.drop (qw * v)))

/-! ## The windows' calls -/

/-- **A window's call from its run's words**: for the node `d` that lies at `node` and the
window's siblings, on a memory holding the run's words at `run`, the arm `k` of `shake_window`
has the call `[node] ↦ [run]`. -/
theorem shakeWindow_rel {k : ℕ} (hk : k < 64) {node run : E} {d : Digest320}
    {sibs : List Digest320} (hlen : sibs.length = qw) (hnode : NodeAt rd node d)
    (hrun : ReadsAt rd run (shakeRunW k qw d sibs)) :
    coreProgram.Rel rd (shakeWindowNames.getD k 0) [node] [run] := by
  obtain ⟨f, hf, hp, hb⟩ := shake_window_fn hk
  have hK : IsInK run := (hrun 0 (by rw [length_shakeRunW]; decide)).1
  exact shakeLevels_rel hf hp hb hlen hnode
    (frameAddr_of_readsAt (by decide) (by decide) hrun hK)

/-- The node above a whole window lies in its run, at `PCS_TOP`. -/
theorem runTop_nodeAt {k : ℕ} {run : E} {d : Digest320} {sibs : List Digest320}
    (hlen : sibs.length = qw) (hrun : ReadsAt rd run (shakeRunW k qw d sibs)) :
    NodeAt rd (run * gen ^ pcsTop) (climbNode d k sibs qw) :=
  (runAt_shakeRunW hlen (by decide) hrun).1 qw (le_of_eq hlen.symm)

/-- A node that lies behind a moved pointer is loaded through the pointer, from the move. -/
theorem NodeAt.load_add {p : E} {n : ℕ} {d : Digest320} (h : NodeAt rd (p * gen ^ n) d) {j : ℕ}
    (hj : j < 3) : LoadHolds rd p (n + j) ((digestOdd d).getD j 0) :=
  (loadHolds_mul_gen_pow rd p n j _).mp (h.load hj)

section Own

variable {cap : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop} {depth height j : ℕ} {ws : List Walked}
  {p : Walked}

/-- The siblings of a window the path hashes whole. -/
theorem length_windowSibs {sibs : List Digest320} {v : ℕ} (h : qw * v + qw ≤ sibs.length) :
    ((sibs.drop (qw * v)).take qw).length = qw := by
  rw [List.length_take, List.length_drop]
  omega

/-- **A path's first `n` whole windows, their runs given**: on a memory that holds the leaf's node
at `leaf` and the words of each window's run at `run v`, the node above `m ≤ n` windows lies at
the leaf's pointer or, above the run of window `m - 1`, at `PCS_TOP`; and each window's call
holds, from the node below it to its run. -/
theorem ownWalk (hok : p.Ok treeHash cap flag depth height ws j) {n : ℕ}
    (hn : qw * n ≤ p.tie.hashed depth) {leaf : E}
    (hleaf : NodeAt rd leaf (p.nodes.getD 0 default)) {run : ℕ → E}
    (hruns : ∀ v < n, ReadsAt rd (run v) (shakeRunW (pathWindow p.leafIndex v) qw
      (p.nodes.getD (qw * v) default) ((p.siblings.drop (qw * v)).take qw))) :
    (∀ m ≤ n, NodeAt rd (if m = 0 then leaf else run (m - 1) * gen ^ pcsTop)
      (p.nodes.getD (qw * m) default)) ∧
    ∀ v < n, coreProgram.Rel rd (shakeWindowNames.getD (pathWindow p.leafIndex v) 0)
      [if v = 0 then leaf else run (v - 1) * gen ^ pcsTop] [run v] := by
  have hsl := hok.siblings
  have hwin : ∀ v < n, qw * v + qw ≤ p.siblings.length := fun v hv ↦ by
    have h1 : qw * (v + 1) ≤ qw * n := Nat.mul_le_mul_left qw hv
    rw [Nat.mul_succ] at h1
    omega
  have htop : ∀ m ≤ n, NodeAt rd (if m = 0 then leaf else run (m - 1) * gen ^ pcsTop)
      (p.nodes.getD (qw * m) default) := by
    intro m hm
    rcases m with _ | v
    · rw [ite_eq_left rfl, Nat.mul_zero]
      exact hleaf
    · have hv : v < n := hm
      have hl := length_windowSibs (hwin v hv)
      have h := runTop_nodeAt hl (hruns v hv)
      rw [← hok.window_node (v := v) (r := qw) (by have := hwin v hv; omega) le_rfl] at h
      rw [ite_eq_right (Nat.succ_ne_zero v), Nat.add_sub_cancel, Nat.mul_succ]
      exact h
  exact ⟨htop, fun v hv ↦ shakeWindow_rel (pathWindow_lt_64 _ _) (length_windowSibs (hwin v hv))
    (htop v hv.le) (hruns v hv)⟩

end Own

end

end LeanVM.Guest.B1.Pcs
