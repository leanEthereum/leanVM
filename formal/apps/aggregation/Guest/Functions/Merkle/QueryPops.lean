/-
  Guest.Functions.Merkle.QueryPops

  At the honest values a query's entries are the honest hint generator's for its opening (`Hints.leafCells`, `Hints.climbSteps`), and a level's entries are `Hints.levelHints`', stream by stream.
-/

module

public import Guest.Functions.Opening.QueriesPops
public import Guest.Facts.MerkleLeaf
public import Guest.Hints
public import Guest.Functions.Merkle.Climb
import Iop.ToMathlib.List

/-!
# A path's siblings are the hint generator's

* `climbSteps_fst`: the generator's steps from tree index `idx` are, level `l`, the index `idx / 2^l`, the node `climbD` reaches after `l` levels and the sibling;
* `climbD_mod`: `climbD` reads the position's low bits only;
* `pathCells_eq_steps`: the `2 pd` sibling cells `pathCell` of a path's first `pd` levels, from leaf `q` of a depth-`D` tree, are the first `pd` steps' siblings.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash Common
  Common.KeccakHash

@[expose] public section

/-- **The generator's steps**: level `l`'s index, node and sibling. -/
theorem climbSteps_fst : ∀ (ss : List Digest256) (idx : ℕ) (node : Digest256),
    (Hints.climbSteps idx node ss).1 = (List.range ss.length).map fun l =>
      (idx / 2 ^ l, climbD node idx (ss.take l), ss.getD l (Vector.replicate 4 0))
  | [], _, _ => rfl
  | s :: ss, idx, node => by
    simp only [Hints.climbSteps, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [climbSteps_fst ss]
    simp only [pow_zero, Nat.div_one, List.take_zero, climbD_nil, List.getD_cons_zero, List.cons.injEq,
      true_and]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply, List.take_succ_cons, climbD_cons, List.getD_cons_succ,
      Nat.div_div_eq_div_mul, pow_succ']

/-- **`climbD` reads the position's low bits only.** -/
theorem climbD_mod : ∀ (ss : List Digest256) (x : Digest256) (q q' : ℕ),
    q % 2 ^ ss.length = q' % 2 ^ ss.length → climbD x q ss = climbD x q' ss
  | [], _, _, _, _ => rfl
  | s :: ss, x, q, q', h => by
    rw [List.length_cons, pow_succ'] at h
    have h2 : q % 2 = q' % 2 := by
      rw [← Nat.mod_mod_of_dvd q (dvd_mul_right 2 (2 ^ ss.length)),
        ← Nat.mod_mod_of_dvd q' (dvd_mul_right 2 (2 ^ ss.length)), h]
    have hd : q / 2 % 2 ^ ss.length = q' / 2 % 2 ^ ss.length := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]
    rw [climbD_cons, climbD_cons, h2]
    exact climbD_mod ss _ _ _ hd

/-- **A path's sibling cells are the generator's steps**: the first `pd` levels of the path from
leaf `q` of a depth-`D` tree, `pd ≤ D`. -/
theorem pathCells_eq_steps {D pd q : ℕ} (leaf : Digest256) (path : List Digest256) (hl : pd ≤ path.length) :
    (List.range (2 * pd)).map (pathCell (path.take pd)) =
      ((Hints.climbSteps (2 ^ D + q) leaf path).1.take pd).flatMap Hints.stepSibling := by
  rw [climbSteps_fst, ← List.map_take, List.take_range, min_eq_left hl, List.flatMap_map,
    List.map_range_two_mul]
  refine List.flatMap_congr fun l hl' => ?_
  have hlp := List.mem_range.mp hl'
  have hs : (path.take pd)[l]? = path[l]? := by
    rw [List.getElem?_take]; simp [hlp]
  simp [pathCell, Hints.stepSibling, digestCells, hs, show 2 * l / 2 = l by omega,
    show (2 * l + 1) / 2 = l by omega, show 2 * l % 2 = 0 by omega, show (2 * l + 1) % 2 = 1 by omega]

end
end LeanVM.Guest.Functions
/-!
# A query's and a level's entries are the generator's

* `WD.wpPops_eq`: an honest walk's entry is `merkle_children`, the siblings of the generator's steps below the cap;
* `queryEntries`: an opening's two entries (`Hints.levelHints`' per-opening pushes);
* `levelHints_eq`, `level_sameStreams`: a level's entries, the cap's and the flags' first (as `level_queries` pops them), are `Hints.levelHints`', stream by stream.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common Common.KeccakHash Common.Transcript

@[expose] public section

variable {σ : Val}

/-! ## The walk -/

/-- **An honest walk's entry is the generator's siblings below the cap**: its siblings the path's first `pd`, its leaf `q` of a depth-`D` tree. -/
theorem WD.wpPops_eq (w : WD) {D : ℕ} {path : List Digest256} (hs : w.sibs = path.take w.pd)
    (hl : w.pd ≤ path.length) :
    w.wpPops = [("merkle_children", ((Hints.climbSteps (2 ^ D + w.q) w.leaf path).1.take w.pd).flatMap
      Hints.stepSibling)] := by
  rw [WD.wpPops, ← pathCells_eq_steps (D := D) (q := w.q) w.leaf path hl]
  congr 3
  funext k
  rw [WD.pc, hs]

/-! ## A level -/

/-- **An opening's two entries** in `Hints.levelHints`: its leaf's cells and its siblings below the cap. -/
def queryEntries (first : Bool) (depth pathDepth : ℕ) (o : Opening) : List (String × Hints.Entry) :=
  [("merkle_leaf_rows", Hints.leafCells first o.leaf),
    ("merkle_children", ((Hints.climbSteps (2 ^ depth + o.leafIndex) (merkleLeafDigest o.leaf) o.path).1.take
      pathDepth).flatMap Hints.stepSibling)]

/-- The pushes of a level's openings, in phase order. -/
def levelPushes (first : Bool) (depth count : ℕ) (phase : List Opening) : List (String × Hints.Entry) :=
  phase.flatMap (queryEntries first depth (depth - Hints.capDepthOf count depth))

/-- The cap's and the flags' pushes of a level. -/
def levelCapPushes (depth count : ℕ) (phase : List Opening) : List (String × Hints.Entry) :=
  let capDepth := Hints.capDepthOf count depth
  let pathDepth := depth - capDepth
  let climbs := phase.map fun o ↦
    (o, Hints.climbSteps (2 ^ depth + o.leafIndex) (merkleLeafDigest o.leaf) o.path)
  let capSteps := climbs.flatMap fun (_, steps, _) ↦ steps.drop pathDepth
  let nodes := capSteps.foldl (fun (a : Array Digest256) step ↦
      (a.set! step.1 step.2.1).set! (step.1 ^^^ 1) step.2.2)
    (Array.replicate (2 * 2 ^ capDepth) (Vector.replicate 4 0))
  let nodes := climbs.foldl (fun (a : Array Digest256) (_, _, root) ↦ a.set! 1 root) nodes
  let active := capSteps.foldl (fun (a : Array E) step ↦ a.set! (step.1 / 2) 1)
    (Array.replicate (2 ^ capDepth) 0)
  [("merkle_caps", nodes.toList.flatMap digestCells), ("merkle_cap_active", active.toList)]

theorem levelHints_eq (first : Bool) (depth count : ℕ) (phase : List Opening) :
    Hints.levelHints first depth count phase = levelPushes first depth count phase ++ levelCapPushes depth count phase := by
  simp only [Hints.levelHints, levelPushes, levelCapPushes, List.flatMap_map]
  rfl

/-- **A level's entries, the cap's and the flags' first, are `Hints.levelHints`'**, stream by stream. -/
theorem level_sameStreams (first : Bool) (depth count : ℕ) (phase : List Opening) :
    SameStreams (levelCapPushes depth count phase ++ levelPushes first depth count phase)
      (Hints.levelHints first depth count phase) := by
  rw [levelHints_eq]
  refine sameStreams_append_comm fun p hp r hr => ?_
  simp only [levelCapPushes, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨o, -, hr⟩ := List.mem_flatMap.mp hr
  simp only [queryEntries, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> (dsimp only; decide)

end
end LeanVM.Guest.Functions
