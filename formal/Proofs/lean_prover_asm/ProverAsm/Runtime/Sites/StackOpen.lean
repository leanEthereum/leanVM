module

public import ProverAsm.Runtime.Sites.Whir
public import ProverAsm.Model.Whir.StackOpen.LiftEq
public import ProverAsm.Model.Whir.StackOpen.Project

/-!
# The stacked opening's dispatch sites are the C10 sites' tasks

Each parallel loop of the stacked opening's model (`ProverAsm.Model.Whir.StackOpen`) is an instance
of its site's minimal model in `Sites/Whir.lean`, so the site's determinism lemma concludes about
the model's function:

- `equal_blocks` (`equalBlocks_site`): every tiling of its blocks of `2^10` words writes block
  `b`'s tag, computed as the Rust does (`b > 0` and every word equal to the block before's), as
  the model's `equalBlocks`.
- `Terms::lift`'s pattern weights (`liftPatterns_site`): every tiling of its chunks of
  `max n_patterns 1` entries writes the model's `patternWeights`, `Σ_c a[c]·γ_c(h)` over the
  pattern's claims (`patternWeights_getD`).
- `Terms::lift`'s weight (`liftBlocks_site`): every tiling of its chunks of `2^low_vars` words
  writes the model's `lift`, `Σ_t a[t]·K_t(x)` for the terms `initial_basis` builds (`lift_getD`).
- `Terms::project` (`project_site`): every tiling of its `n_lanes · n_ranges` tasks writes each
  task's part, and the dispatcher's sum of the parts in task order is the model's `project`
  (`project_eq`), whatever the pool's size.
-/

namespace ProverAsm.Runtime

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Whir.StackOpen

@[expose] public section

/-! ## `equal_blocks` -/

/-- **Every tiling of `equal_blocks`' blocks writes the model's tags.** -/
theorem equalBlocks_site (stack : Array K) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 (stack.size / 2 ^ lowVarsMax) cs) (hr : Reorder cs π) (v : Nat → Bool) :
    runClaims (loopEff (mapRange id (· + 1) (fun b _ ↦
        0 < b && (List.range (2 ^ lowVarsMax)).all fun x ↦
          stack.getD (b * 2 ^ lowVarsMax + x) 0 == stack.getD ((b - 1) * 2 ^ lowVarsMax + x) 0))) π v =
      fun b ↦ if b < stack.size / 2 ^ lowVarsMax then (equalBlocks stack).getD b false else v b := by
  rw [equalBlocks_deterministic _ ht hr v]
  funext b
  split
  · simp [equalBlocks, Array.getD_eq_getD_getElem?, ‹b < _›]
  · rfl

/-! ## `Terms::lift` -/

/-- **Every tiling of `Terms::lift`'s pattern chunks writes the model's pattern weights**: entry
`h · n_patterns + p` is `Σ_c a[c]·γ_c(h)` over pattern `p`'s claims. -/
theorem liftPatterns_site (Tm : Terms) (a : Array E) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((Tm.nBlocks * Tm.patterns.length + max Tm.patterns.length 1 - 1) /
      max Tm.patterns.length 1) cs) (hr : Reorder cs π) (v : Nat → E) :
    runClaims (loopEff (mapRange (chunkLo (max Tm.patterns.length 1))
        (chunkHi (max Tm.patterns.length 1) (Tm.nBlocks * Tm.patterns.length))
        (fun j _ ↦ (Tm.patternWeights a).getD j 0))) π v =
      fun j ↦ if j < Tm.nBlocks * Tm.patterns.length then
        (((Tm.patterns.getD (j % Tm.patterns.length) default).claims).map fun c ↦
          a.getD c 0 * Tm.gammaAt c (j / Tm.patterns.length)).sum
      else v j := by
  rw [liftPatterns_deterministic _ ht hr v]
  funext j
  split
  · rename_i hj
    have hnP : 0 < Tm.patterns.length := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hj; omega
    have hp := Nat.mod_lt j hnP
    have hh : j / Tm.patterns.length < Tm.nBlocks := by rw [Nat.div_lt_iff_lt_mul hnP]; exact hj
    conv_lhs => rw [← Nat.div_add_mod' j Tm.patterns.length]
    rw [patternWeights_getD Tm a _ _ hh hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
      Option.getD_some]
  · rfl

/-- **Every tiling of `Terms::lift`'s block chunks writes the model's lift**: word `x` of the lane
block is `Σ_t a[t]·K_t(x)`, for the terms `initial_basis` builds, its ring claims at blocks aligned
to their points. -/
theorem liftBlocks_site (stack : Array K) (logN laneVars : Nat) (claims : List PointClaim)
    (lambdas : List E) (offset : Nat) (weights : List RingWeight) (hlv : laneVars ≤ logN)
    (hlam : lambdas.length = claims.length) (hal : ∀ w ∈ weights, 2 ^ w.point.length ∣ offset)
    (a : Array E) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((2 ^ laneVars +
      2 ^ (initialBasis stack logN laneVars claims lambdas offset weights).terms.lowVars - 1) /
      2 ^ (initialBasis stack logN laneVars claims lambdas offset weights).terms.lowVars) cs)
    (hr : Reorder cs π) (v : Nat → E) :
    runClaims (loopEff (mapRange
        (chunkLo (2 ^ (initialBasis stack logN laneVars claims lambdas offset weights).terms.lowVars))
        (chunkHi (2 ^ (initialBasis stack logN laneVars claims lambdas offset weights).terms.lowVars)
          (2 ^ laneVars))
        (fun j _ ↦ ((initialBasis stack logN laneVars claims lambdas offset weights).terms.lift a).getD
          j 0))) π v =
      fun x ↦ if x < 2 ^ laneVars then
        sumRange (initialBasis stack logN laneVars claims lambdas offset weights).terms.nTerms fun t ↦
          a.getD t 0 * (initialBasis stack logN laneVars claims lambdas offset weights).terms.kernel t x
      else v x := by
  rw [liftBlocks_deterministic _ ht hr v]
  funext x
  split
  · exact (lift_getD stack logN laneVars claims lambdas offset weights hlv hlam hal a).2 x ‹_›
  · rfl

/-! ## `Terms::project` -/

section Project

variable (Tm : Terms) (threads : Nat) (stack : Array K)

/-- The stack's lanes. -/
def projLanes : Nat := stack.size / 2 ^ Tm.laneVars

/-- `Terms::project`'s blocks per range, which depends on the pool's size `threads`. -/
def projPer : Nat :=
  max (Tm.nBlocks / ((8 * threads + max (projLanes Tm stack) 1 - 1) /
    max (projLanes Tm stack) 1).nextPowerOfTwo) (min sweep Tm.nBlocks)

/-- `Terms::project`'s ranges per lane. -/
def projRanges : Nat := (Tm.nBlocks + projPer Tm threads stack - 1) / projPer Tm threads stack

/-- Task `t` of `Terms::project`: lane `t / n_ranges`'s row over its range of blocks
`t % n_ranges`. -/
def projPart (t : Nat) : Array E :=
  let lane := t / projRanges Tm threads stack
  let k := t % projRanges Tm threads stack
  let bStart := k * projPer Tm threads stack
  let bEnd := min ((k + 1) * projPer Tm threads stack) Tm.nBlocks
  let words := stack.extract (lane * 2 ^ Tm.laneVars + (bStart <<< Tm.lowVars))
    (lane * 2 ^ Tm.laneVars + (bEnd <<< Tm.lowVars))
  let repeats := if lane * Tm.nBlocks + bEnd ≤ Tm.repeats.size then
    Tm.repeats.extract (lane * Tm.nBlocks + bStart) (lane * Tm.nBlocks + bEnd) else #[]
  ((Projection.new Tm bStart (bEnd - bStart)).feed Tm words repeats).finish Tm
    (Array.replicate Tm.nTerms 0)

end Project

/-- The dispatcher's sum of the parts in task order: task `t`'s part added into the row of lane
`t / nR`. -/
def accumParts (nR nT : Nat) (part : Nat → Array E) (n : Nat) (init : Array E) : Array E :=
  (List.range n).foldl (fun acc t ↦ (List.range nT).foldl (fun acc j ↦
    acc.modify (t / nR * nT + j) (· + (part t).getD j 0)) acc) init

theorem foldl_zipIdx_map_range {α σ : Type} (f : Nat → α) (G : σ → α × Nat → σ) :
    ∀ N init, ((List.range N).map f).zipIdx.foldl G init =
      (List.range N).foldl (fun acc t ↦ G acc (f t, t)) init
  | 0, _ => rfl
  | N + 1, init => by
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.foldl_append, List.foldl_append,
      foldl_zipIdx_map_range f G N]
    simp

/-- **`Terms::project` is the sum of its tasks' parts in task order.** -/
theorem project_eq (Tm : Terms) (threads : Nat) (stack : Array K) :
    Tm.project threads stack =
      accumParts (projRanges Tm threads stack) Tm.nTerms (projPart Tm threads stack)
        (projLanes Tm stack * projRanges Tm threads stack)
        (Array.replicate (projLanes Tm stack * Tm.nTerms) 0) := by
  unfold Terms.project
  rw [foldl_zipIdx_map_range]
  rfl

/-- **Every tiling of `Terms::project`'s tasks gives the model's projection**: the dispatcher's
sum of the parts the tasks write, in task order, is `project`, for every pool size. -/
theorem project_site (Tm : Terms) (threads : Nat) (stack : Array K) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 (projLanes Tm stack * projRanges Tm threads stack) cs) (hr : Reorder cs π)
    (v : Nat → Array E) :
    accumParts (projRanges Tm threads stack) Tm.nTerms
        (runClaims (loopEff (mapRange id (· + 1) (fun t _ ↦ projPart Tm threads stack t))) π v)
        (projLanes Tm stack * projRanges Tm threads stack)
        (Array.replicate (projLanes Tm stack * Tm.nTerms) 0) =
      Tm.project threads stack := by
  rw [project_deterministic _ ht hr v, project_eq]
  unfold accumParts
  refine List.foldl_ext _ _ _ fun acc t ht' ↦ ?_
  beta_reduce
  rw [ite_eq_left (List.mem_range.1 ht')]

end

end ProverAsm.Runtime
