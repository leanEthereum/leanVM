/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaimsBudget

  **`ExtendClaimsC`'s peak at its allowance** (`waves.md` section 6, the row `extend_desugared`: 2,000,000 bytes).

  `extendP l claims cap len` is `growsP 80 cap (len + pushed) + Σ claimCost`. The growth chain is bounded by L's
  `AddScaledBudget.growsP_le` (`4 · 80 · n + 4 · 80` for `n` elements, whatever the capacity). A claim on a placement
  costs `stack_point`'s two allocations, `16 d` and `16 (n + d)` bytes with `d = stack_log - variables` and `n` the
  point's length, each at most 24 bytes over (`allocP_le`); a claim on no placement costs nothing. At the shapes
  `walk` checks before the call (at most 160 claims, one stack claim already pushed, `stack_log ≤ 30`, every point
  on a placement at most `stack_log` long) the peak is below the allowance (`extendP_le`).

  ## Main definitions

  * `extendAllow`: the allowance, 2,000,000 bytes

  ## Main results

  * `allocP_le`, `claimCost_le`, `extendP_le`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.ExtendClaims
import Rv64mcFaithful.ProofF.Layout.AddScaledBudget

namespace Rv64mc.ProofF.Multilinear.ExtendClaimsBudget

open Rv64mc.Heap.Llff LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts

/-- **The allowance of `walk`'s one `extend_desugared` call** (`waves.md` section 6). -/
def extendAllow : Nat := 2000000

theorem allocP_le (x : Nat) : allocP x ≤ x + 24 := by
  unfold allocP alignSize alignUp minSize; split <;> omega

/-- **One claim's allocations**: at most `16 d + 16 (n + d) + 48` bytes, so at most 1,488 at `stack_log ≤ 30`. -/
theorem claimCost_le {l : Model.LayoutRust} {c : ColumnClaim} (hs : l.stackLog ≤ 30)
    (hn : ∀ p, l.placements.getD c.column none = some p → c.point.length ≤ l.stackLog) : claimCost l c ≤ 1488 := by
  unfold claimCost
  split
  · rename_i p hp
    have h0 := hn p hp
    unfold stackPointP
    have h1 := allocP_le (GenF.Layouts.E.byteSize * (l.stackLog - p.variableCount))
    have h2 := allocP_le (GenF.Layouts.E.byteSize * (c.point.length + (l.stackLog - p.variableCount)))
    have hE : GenF.Layouts.E.byteSize = 16 := rfl
    rw [hE] at h1 h2 ⊢
    omega
  · exact Nat.zero_le _

private theorem sum_claimCost_le {l : Model.LayoutRust} (hs : l.stackLog ≤ 30) :
    ∀ claims : List ColumnClaim,
      (∀ c ∈ claims, ∀ p, l.placements.getD c.column none = some p → c.point.length ≤ l.stackLog) →
      (claims.map (claimCost l)).sum ≤ claims.length * 1488
  | [], _ => by simp
  | c :: cs, h => by
    have h1 := claimCost_le hs (h c List.mem_cons_self)
    have h2 := sum_claimCost_le hs cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]; omega

/-- **`extend_desugared`'s peak at its allowance**, at the shapes `walk` checks: at most 160 claims, at most one
element in `self`, `stack_log ≤ 30`, and each claim on a placement no longer than `stack_log`. -/
theorem extendP_le {l : Model.LayoutRust} {claims : List ColumnClaim} {cap len : Nat} (hK : claims.length ≤ 160)
    (hL : len ≤ 1) (hs : l.stackLog ≤ 30)
    (hn : ∀ c ∈ claims, ∀ p, l.placements.getD c.column none = some p → c.point.length ≤ l.stackLog) :
    extendP l claims cap len ≤ extendAllow := by
  unfold extendP extendAllow
  have hS : GenF.Layouts.StackClaim.byteSize = 80 := rfl
  have hg := Layout.AddScaledBudget.growsP_le (sz := GenF.Layouts.StackClaim.byteSize) (by rw [hS]; decide)
    (by rw [hS]; decide) cap (len + (claims.filterMap (Model.onStackRust l)).length)
  have hf := List.length_filterMap_le (Model.onStackRust l) claims
  have hc := sum_claimCost_le hs claims hn
  rw [hS] at hg ⊢
  omega

end Rv64mc.ProofF.Multilinear.ExtendClaimsBudget

/--
info: 'Rv64mc.ProofF.Multilinear.ExtendClaimsBudget.extendP_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Multilinear.ExtendClaimsBudget.extendP_le
