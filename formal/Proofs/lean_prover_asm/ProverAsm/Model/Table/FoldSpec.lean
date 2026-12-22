module

public import ProverAsm.Model.Table.KernelSpec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# `fold_and_message` against its rows

`foldAndMessage_spec`: from a state holding the rows `row` of `2·2^m` entries, `foldAndMessage`
at `r` holds the folded rows `foldRow row (2^m) r` and returns their message against the next
round's weights.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover

theorem entryE_foldRow (s : Summand) (row : Nat → Nat → E) (h : Nat) (r : E) (y j : Nat) :
    entryE s (foldRow row h r y) j =
      entryE s (row y) j + r * (entryE s (row (y + h)) j + entryE s (row y) j) := by
  have h1 := entryE_line s (row (y + h)) (row y) 1 j
  simp only [one_mul] at h1
  rw [← h1]
  exact entryE_line s (row y) (fun i ↦ row (y + h) i + row y i) r j

/-- `StateRep` by block and lane. -/
theorem StateRep.at {s : Summand} {row : Nat → Nat → E} {half : Nat} {S : State}
    (hrep : StateRep s row half S) {k l j : Nat} (hl : l < 8) (hy : 8 * k + l < 2 * half)
    (hj : j < s.width) : S (k * s.width + j) l = entryE s (row (8 * k + l)) j := by
  have := hrep _ hy j hj
  rwa [show (8 * k + l) / 8 = k by omega, show (8 * k + l) % 8 = l by omega] at this

/-- `StateRep` of a state below eight rows per half: one vector per column. -/
theorem StateRep.small {s : Summand} {row : Nat → Nat → E} {half : Nat} {S : State}
    (hrep : StateRep s row half S) {y j : Nat} (hy8 : y < 8) (hy : y < 2 * half)
    (hj : j < s.width) : S j y = entryE s (row y) j := by
  have := hrep.at (k := 0) hy8 (by omega) hj
  simpa using this

theorem foldSmall_rep {s : Summand} {row : Nat → Nat → E} {half : Nat} {S : State}
    (hrep : StateRep s row half S) (hh : half = 8 ∨ half = 4 ∨ half = 2) (r : E) :
    StateRep s (foldRow row half r) (half / 2) (foldSmall s.width S r half) := by
  intro y hy j hj
  rw [entryE_foldRow, Nat.div_eq_of_lt (by omega), Nat.zero_mul, Nat.zero_add,
    Nat.mod_eq_of_lt (by omega)]
  unfold foldSmall
  rcases hh with rfl | rfl | rfl
  · simp only [ite_true, hj]
    rw [hrep.small (by omega) (by omega) hj]
    have := hrep.at (k := 1) (l := y) (by omega) (by omega) hj
    rw [show 8 * 1 + y = y + 8 by omega] at this
    rw [show j + s.width = 1 * s.width + j by ring, this]; ring
  · simp only [show ¬((4 : Nat) = 8) by decide, ite_false, show y < 4 by omega, ite_true]
    rw [hrep.small (by omega) (by omega) hj, hrep.small (by omega) (by omega) hj]; ring
  · simp only [show ¬((2 : Nat) = 8) by decide, ite_false, show y < 2 by omega, ite_true]
    rw [hrep.small (by omega) (by omega) hj, hrep.small (by omega) (by omega) hj]; ring

theorem foldAndMessage_spec (s : Summand) {row : Nat → Nat → E} {m : Nat} (hm : 1 ≤ m) {S : State}
    (hrep : StateRep s row (2 ^ m) S) (r : E) (eqr : Array E)
    (hsum : ∑ x ∈ Finset.range (2 ^ (m - 1)), eqr.getD x 0 = 1) (atOne : Bool) :
    StateRep s (foldRow row (2 ^ m) r) (2 ^ (m - 1)) (foldAndMessage s S r (2 ^ m) eqr atOne).1 ∧
      (foldAndMessage s S r (2 ^ m) eqr atOne).2 =
        msgSem s (foldRow row (2 ^ m) r) eqr (2 ^ (m - 1)) atOne := by
  have hhalf : 2 ^ m / 2 = 2 ^ (m - 1) := by
    rw [show m = m - 1 + 1 by omega, pow_succ]; simp
  unfold foldAndMessage
  split
  · rename_i h
    have hm4 : m < 4 := by
      by_contra hm4
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 4 ≤ m by omega)
      simp at this; omega
    have hh : 2 ^ m = 8 ∨ 2 ^ m = 4 ∨ 2 ^ m = 2 := by interval_cases m <;> simp
    have hrep' := foldSmall_rep hrep hh r
    rw [hhalf] at hrep'
    refine ⟨hrep', ?_⟩
    simp only [hhalf]
    exact messageSmall_spec hrep' (by rw [← hhalf]; omega) eqr hsum atOne
  · rename_i h
    obtain ⟨B, hB⟩ : 16 ∣ 2 ^ m := by
      have hm4 : 4 ≤ m := by
        by_contra hm4
        interval_cases m <;> simp at h
      exact ⟨2 ^ (m - 4), by rw [show m = 4 + (m - 4) by omega, pow_add]; simp⟩
    have hB16 : 2 ^ m / 16 = B := by omega
    have hhalf' : 2 ^ (m - 1) = 8 * B := by omega
    rw [hB16, hhalf']
    rw [hhalf'] at hsum
    have hw : 0 < s.width := by unfold Summand.width; omega
    -- the folded entry of block `k`, lane `l`, column `c`, from rows `8k + l` and `8k + l + 16B`
    have hfold : ∀ k l c, l < 8 → 8 * k + l < 16 * B → c < s.width →
        S (k * s.width + c) l + (S (k * s.width + c) l + S (k * s.width + c + 2 * B * s.width) l) * r =
          entryE s (foldRow row (2 ^ m) r (8 * k + l)) c := by
      intro k l c hl hk hc
      rw [hrep.at hl (by omega) hc, show k * s.width + c + 2 * B * s.width = (k + 2 * B) * s.width + c
        by ring, hrep.at hl (by omega) hc, entryE_foldRow, hB,
        show 8 * (k + 2 * B) + l = 8 * k + l + 16 * B by ring]
      ring
    constructor
    · intro y hy j hj
      have hv : y / 8 * s.width + j < 2 * B * s.width := by
        have : y / 8 + 1 ≤ 2 * B := by omega
        nlinarith
      simp only [hv, ite_true]
      have := hfold (y / 8) (y % 8) j (Nat.mod_lt _ (by omega)) (by omega) hj
      rwa [Nat.div_add_mod] at this
    · have hblock : ∀ k acc l, l < 8 → k < B →
          (foldBlock s S r B eqr atOne k acc).1 l = acc.1 l +
            (s.eval (if atOne then foldRow row (2 ^ m) r (8 * k + l + 8 * B)
              else foldRow row (2 ^ m) r (8 * k + l)) - s.constant) * eqr.getD (8 * k + l) 0 ∧
          (foldBlock s S r B eqr atOne k acc).2 l = acc.2 l +
            s.quad (fun i ↦ foldRow row (2 ^ m) r (8 * k + l) i +
              foldRow row (2 ^ m) r (8 * k + l + 8 * B) i) * eqr.getD (8 * k + l) 0 := by
        intro k acc l hl hk
        refine blockMessage_spec s _ _ (fun l ↦ foldRow row (2 ^ m) r (8 * k + l))
          (fun l ↦ foldRow row (2 ^ m) r (8 * k + l + 8 * B)) _ atOne acc l
          (fun c hc ↦ hfold k l c hl (by omega) hc) (fun c hc ↦ ?_)
        have := hfold (B + k) l c hl (by omega) hc
        rwa [show 8 * (B + k) + l = 8 * k + l + 8 * B by ring] at this
      have hacc : ∀ (L : List Nat), (∀ k ∈ L, k < B) → ∀ (init : Vec8 × Vec8) (l : Nat), l < 8 →
          (L.foldl (fun acc k ↦ foldBlock s S r B eqr atOne k acc) init).1 l = init.1 l +
            (L.map fun k ↦ (s.eval (if atOne then foldRow row (2 ^ m) r (8 * k + l + 8 * B)
              else foldRow row (2 ^ m) r (8 * k + l)) - s.constant) * eqr.getD (8 * k + l) 0).sum ∧
          (L.foldl (fun acc k ↦ foldBlock s S r B eqr atOne k acc) init).2 l = init.2 l +
            (L.map fun k ↦ s.quad (fun i ↦ foldRow row (2 ^ m) r (8 * k + l) i +
              foldRow row (2 ^ m) r (8 * k + l + 8 * B) i) * eqr.getD (8 * k + l) 0).sum := by
        intro L
        induction L with
        | nil => simp
        | cons k L ih =>
          intro hL init l hl
          obtain ⟨h1, h2⟩ := ih (fun k' hk' ↦ hL k' (List.mem_cons_of_mem _ hk'))
            (foldBlock s S r B eqr atOne k init) l hl
          obtain ⟨e1, e2⟩ := hblock k init l hl (hL k List.mem_cons_self)
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          exact ⟨by rw [h1, e1]; ring, by rw [h2, e2]; ring⟩
      simp only [foldl_tasks B foldBlocks (by decide)]
      have hacc := fun l (hl : l < 8) ↦ hacc (List.range B) (fun k hk ↦ List.mem_range.1 hk)
        (zero8, zero8) l hl
      simp only [zero8, zero_add] at hacc
      simp only [finish, msgSem, Prod.mk.injEq]
      constructor
      · rw [reduce_blocks B _ (fun x ↦ (s.eval (if atOne then foldRow row (2 ^ m) r (x + 8 * B)
          else foldRow row (2 ^ m) r x) - s.constant) * eqr.getD x 0) (fun l hl ↦ (hacc l hl).1)]
        rw [finish_sum _ _ _ _ hsum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases ha : atOne <;> simp [ha]
      · rw [reduce_blocks B _ (fun x ↦ s.quad (fun i ↦ foldRow row (2 ^ m) r x i +
          foldRow row (2 ^ m) r (x + 8 * B) i) * eqr.getD x 0) (fun l hl ↦ (hacc l hl).2)]
        exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

end ProverAsm.Model.Table

end
