/-
  Guest.Functions.Merkle.QueryPops

  The honest hint generator's climb of an opening (`Hints.climbSteps`), level by level.
-/

module

public import Guest.Hints
import Guest.Functions.Merkle.Climb
public import Guest.Functions.Opening.Interface

/-!
# The hint generator's climb

* `climbSteps_fst`: the generator's steps from tree index `idx` are, level `l`, the index `idx / 2^l`, the node `climbD` reaches after `l` levels and the sibling;
* `climbD_mod`: `climbD` reads the position's low bits only.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash Common
  Common.KeccakHash
open Snark.KeccakHash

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
      Nat.div_div_eq_div_mul, pow_succ', hashPair]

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

end
end LeanVM.Guest.Functions
