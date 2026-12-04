/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Obligations.VkPLe

  **`verify_keccak`'s peak at its allowance** (track E's `VkPLe`, owed by K): `vkP l.keccak.logSteps ≤ 12,000,000`
  at a layout `build_layout` made. It feeds E's `walkP_le`, a `BoolVerdict` and `CompleteVerdict` fact; no `Ok` or
  safety module imports it.

  `vkAllow`, `VkPLe` and `BuiltFor` are E's (`Walk/Budget.lean`, `Walk/Stages.lean`).

  **The bound.** `build_layout` sets `keccak` to `keccak_shape` of the table heights, each at most `30` (every row
  count at most `2^30`), so `log_steps ≤ 30` (`builtFor_logSteps_le`). Each term of `vkP` is bounded by an expression
  linear in `log_steps`, every allocation charged `allocP x ≤ x + 24` and `alignSize x ≤ x + 24`; `eq_kernel`
  runs on at most six coordinates (`ekP_le` holds up to eight) and builds a `Scaled` table only from nine,
  `multilinear_eval` on 16 entries none. One layer
  costs at most `61624 + 40 npt` for a point of `npt` coordinates (`vlP_le`), the 1,600 next weights and their
  transpose dominating; the twelve layers dominate `vkP`.

  ## Main results

  * `builtFor_logSteps_le`, `vlP_le`, `vkP_le`
  * `vkPLe : VkPLe`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.LayoutBuild
import Rv64mcFaithful.ProofF.Walk.Obligations.LayoutColumns
import Rv64mcFaithful.ProofF.Walk.Budget

namespace Rv64mc.ProofF.Keccak.VerifyKeccak.Obligations

open Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
  Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Keccak.VerifyKeccak
open Rv64mc.ProofF.Keccak.VerifyLayer (vlP)
open Rv64mc.ProofF.Keccak.NextWeights (nwP)
open Rv64mc.ProofF.Keccak.LinearTranspose (ltP)
open Rv64mc.ProofF.Walk (BuiltFor VkPLe vkAllow)

/-! ## The layout's `log_steps` -/

private theorem getD_le {l : List Nat} {b : Nat} (h : ∀ x ∈ l, x ≤ b) (i : Nat) : l.getD i 0 ≤ b := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hi)

/-- **A built layout's `log_steps` is at most `30`**: the `KECCAK` table's height, every height at most `30`. -/
theorem builtFor_logSteps_le {n : Nat} {l : Model.LayoutRust} (h : BuiltFor n l) : l.keccak.logSteps ≤ 30 := by
  obtain ⟨lm, rows, -, hb⟩ := h
  rw [Layout.buildLayoutRust_keccak hb]
  exact getD_le (Layout.buildLayoutRust_heights_le hb) _

/-! ## Allocations -/

private theorem allocP_le (x : Nat) : allocP x ≤ x + 24 := by
  unfold allocP alignSize alignUp minSize; split <;> omega

private theorem alignSize_le (x : Nat) : alignSize x ≤ x + 24 := by
  unfold alignSize alignUp minSize; omega

private theorem collectCaps_sublist {n m : Nat} (h : n ≤ m) : (collectCaps n).Sublist (collectCaps m) := by
  unfold collectCaps
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, show m ≠ 0 by omega, ↓reduceIte]
    exact (List.monotone_filter_right _ fun j hj => by
      simp only [decide_eq_true_eq] at hj ⊢; exact hj.imp_right fun h' => lt_of_lt_of_le h' h).map _

/-- A collected `Vec<E>` of at most 64 scalars: the capacities 4 to 64. -/
private theorem nsP_le {n : Nat} (h : n ≤ 64) : nsP n ≤ 1984 :=
  (((collectCaps_sublist h).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans (by decide +kernel)

/-- `eq_kernel` on at most eight coordinates: the result's buffer, no `Scaled` table. -/
private theorem ekP_le {n : Nat} (h : n ≤ 8) : ekP n ≤ 16 * 2 ^ n + 24 := by
  have := alignSize_le (GenF.Layouts.E.byteSize * 2 ^ n)
  have hE : GenF.Layouts.E.byteSize = 16 := rfl
  unfold ekP eqKernelP eqKernelD
  rw [hE] at this ⊢
  rw [ite_eq_right (by omega)]
  omega

/-- `sumcheck` of `count ≤ 65` coefficients over `n` rounds. -/
private theorem scP_le {count : Nat} (n : Nat) (h : count ≤ 65) : scP count n ≤ 16 * n + 16 * count + 2088 := by
  have hE : GenF.Layouts.E.byteSize = 16 := rfl
  have h1 := allocP_le (GenF.Layouts.E.byteSize * n)
  have h2 : collectP (count - 1) ≤ 1984 := nsP_le (by omega)
  have h3 := alignSize_le (2 * GenF.Layouts.E.byteSize)
  have h4 := allocP_le (GenF.Layouts.E.byteSize * count)
  rw [hE] at h1 h3 h4
  unfold scP sumcheckP; rw [hE]; split <;> omega

/-- `multilinear_eval` on a table of `t` entries, at most `2^8` of them: the copy, no `Scaled` table. -/
private theorem mleP_le {t n : Nat} (h : t ≤ 2 ^ 8) : mleP t n ≤ 16 * t + 24 := by
  have hE : GenF.Layouts.E.byteSize = 16 := rfl
  have := alignSize_le (GenF.Layouts.E.byteSize * t)
  rw [hE] at this
  unfold mleP multilinearEvalEP; rw [hE]
  split
  · rw [ite_eq_right (by omega)]; omega
  · omega

/-! ## The layers and the openings -/

/-- **A layer**: at most `61624 + 40 npt` for a point of `npt` coordinates whose tail past `log_steps - 4` is at
most one coordinate. -/
theorem vlP_le {logSteps npt : Nat} (h : npt - (logSteps - 4) ≤ 1) : vlP logSteps npt ≤ 61624 + 40 * npt := by
  have hE : GenF.Layouts.E.byteSize = 16 := rfl
  have h1 := nsP_le (n := 47) (by norm_num)
  have h2 := ekP_le (n := npt - (logSteps - 4)) (by omega)
  have hp : 2 ^ (npt - (logSteps - 4)) ≤ 2 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h0 <;> rw [h0] <;> norm_num
  have h3 := alignSize_le 256
  have h4 := alignSize_le (24 * npt)
  have h5 := scP_le (count := 3) npt (by norm_num)
  have h6 := scP_le (count := 4) 11 (by norm_num)
  have h7 := nsP_le (n := 3) (by norm_num)
  have h8 := ekP_le (n := 6) (by norm_num)
  have h9 := ekP_le (n := 5) (by norm_num)
  have h10 : nwP 0 1600 ≤ 25624 := by
    have := alignSize_le (GenF.Layouts.E.byteSize * (1600 - 0))
    unfold nwP; rw [hE] at this ⊢; rw [ite_eq_left (by norm_num)]; omega
  have h11 : ltP ≤ 25624 := by
    have := alignSize_le (GenF.Layouts.E.byteSize * 1600)
    unfold ltP; rw [hE] at this ⊢; omega
  norm_num at h8 h9
  unfold vlP; omega

/-- **An `open`** at `depth = 12`: at most `3504`. -/
private theorem vkOpenP_le : vkOpenP ≤ 3504 := by
  have h1 := alignSize_le (24 * 6)
  have h2 := scP_le (count := 3) 6 (by norm_num)
  have h3 := ekP_le (n := 1) (by norm_num)
  have h4 := ekP_le (n := 6) (by norm_num)
  norm_num at h3 h4
  unfold vkOpenP; omega

/-! ## The peak -/

/-- **`verify_keccak`'s peak**: at most `778000 + 528 log_steps`, the twelve layers `12 (61624 + 40 (log_steps - 3))`
dominating. -/
theorem vkP_le {logSteps : Nat} : vkP logSteps ≤ 778000 + 528 * logSteps := by
  have h1 := allocP_le 16
  have h2 := allocP_le (16 * (logSteps - 3))
  have h3 := alignSize_le 80
  have h4 := ekP_le (n := 5) (by norm_num)
  have h5 := alignSize_le (16 * 1600)
  have h6 := ekP_le (n := 1) (by norm_num)
  have h7 := ekP_le (n := 4) (by norm_num)
  have h8 := vlP_le (logSteps := logSteps) (npt := logSteps - 3) (by omega)
  have h9 := vkOpenP_le
  have h10 := allocP_le (16 * (logSteps + 6))
  have h11 := scP_le (count := 3) 4 (by norm_num)
  have h12 := nsP_le (n := 64) le_rfl
  have h13 := mleP_le (t := 16) (n := 4) (by norm_num)
  have h14 := allocP_le (16 * (4 + (logSteps - 4) + 6))
  norm_num at h4 h6 h7
  unfold vkP; omega

/-- **`verify_keccak`'s peak fits `12,000,000`** (E's `VkPLe`): `vkP_le` at `log_steps ≤ 30`. -/
theorem vkPLe : VkPLe := by
  intro n l h
  have := builtFor_logSteps_le h
  have := vkP_le (logSteps := l.keccak.logSteps)
  unfold vkAllow; omega

example : Rv64mc.ProofF.Walk.VkPLe := vkPLe

end Rv64mc.ProofF.Keccak.VerifyKeccak.Obligations

/--
info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.Obligations.vkPLe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.Obligations.vkPLe
