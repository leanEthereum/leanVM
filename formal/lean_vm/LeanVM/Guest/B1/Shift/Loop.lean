/-
  LeanVM.Guest.B1.Shift.Loop

  `verify_shift`'s loop `verify_shift_loop0`: one `shift_round` an iteration, soundly.
-/

module

public import LeanVM.Guest.B1.Shift.Interface
public import LeanVM.Guest.Pack.P6.Core
public import LeanVM.Guest.CoreFind
public import LeanVM.Guest.B1.Whir.Loops
import LeanVM.Guest.StmtsAppend
import Mathlib.Tactic.Ring

/-!
# The rounds' loop

`verify_shift_loop0(x, N, rounds, chi, rho, tabs)` calls `shift_round(rounds·x^6, chi[x], rho, x,
tabs)` and runs on to `x·g` below `N` (`ShiftIter`). Entered from `1` behind its guard `1 + g^τ`,
it ran `shift_round` on the record `rounds·g^(6j)` at every `j < τ` (`shift_loop_sound`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- An iteration at `x`: `shift_round` on the record `rounds·x^6`, at the point's word at `chi·x`. -/
def ShiftIter (P : Program) (rd : Reader) (rounds chi rho tabs x : E) : Prop :=
  ∃ c, LoadHolds rd (chi * x) 0 c ∧ P.Rel rd fn_idx% «shift_round» [rounds * x ^ 6, c, rho, x, tabs] []

/-- The loop's body before its tail call. -/
noncomputable def shiftLoopA : List Stmt := (Fn.«verify_shift_loop0».core).body.take 12

theorem shiftLoop_body : (Fn.«verify_shift_loop0».core).body = shiftLoopA ⧺
    [.callIf (.n 14) fn_idx% «verify_shift_loop0» [.n 16, .n 1, .n 2, .n 3, .n 4, .n 5], .ret []] :=
  rfl

/-- **The loop, soundly**: from its relation at `g^k`, it ends at some `g^m`, `m > k`, and every
iteration `g^j`, `k ≤ j < m`, ran (`ShiftIter`). -/
theorem shift_loop_steps (P : Program)
    [Finds P fn_idx% «verify_shift_loop0» Fn.«verify_shift_loop0».core] {rd : Reader}
    {N rounds chi rho tabs : E} :
    ∀ k, P.Rel rd fn_idx% «verify_shift_loop0» (gen ^ k :: N :: [rounds, chi, rho, tabs]) [] →
      ∃ m, k < m ∧ N = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ N) ∧
        ∀ j, k ≤ j → j < m → ShiftIter P rd rounds chi rho tabs (gen ^ j) := by
  refine Whir.loop_sound_flat (Finds.find (P := P)) (A := shiftLoopA) (by decide) shiftLoop_body ?_
  intro σ x hp hA
  simp only [Fn.«verify_shift_loop0».core, List.map_cons, List.map_nil, List.cons.injEq] at hp
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hp
  simp only [shiftLoopA, Fn.«verify_shift_loop0».core, Fn.«verify_shift_loop0».core.body,
    List.take, Whir.allOk_cons, Whir.allOk_nil, Whir.StmtOk, Atom.Holds, List.map_cons,
    List.map_nil] at hA
  obtain ⟨e6, e7, e8, e9, e10, hl, hc, e12, e13, e14, e15, e16, -⟩ := hA
  have hg : word 2 0 = gen := B1.word_gen
  refine ⟨⟨σ (.n 11), ?_, ?_⟩, ?_, ?_⟩
  · rw [← h3, ← h0, ← e10]; exact hl
  · rw [e9, e8, e7, e6, h0, h2, h4, h5] at hc
    rw [show x ^ 6 = x * x * x * (x * x * x) by ring]
    exact hc
  · rw [e14, e13, e12, h0, h1, hg]
  · simp only [List.map_cons, List.map_nil, e16, e15, h0, h1, h2, h3, h4, h5, hg]

/-- **The loop entered from `1` behind its guard `1 + g^τ`** (`0 < τ < ord g`): `shift_round` on
the record `rounds·g^(6j)` at the point's word `j`, for every `j < τ`. -/
theorem shift_loop_sound (P : Program)
    [Finds P fn_idx% «verify_shift_loop0» Fn.«verify_shift_loop0».core] (hs : shift_round_SpecP P)
    {rd : Reader} {N rounds chi rho tabs : E} {τ : ℕ} (h0 : 0 < τ) (hτ : τ < ordG)
    (hN : N = gen ^ τ)
    (hg : 1 + N ≠ 0 →
      P.Rel rd fn_idx% «verify_shift_loop0» [1, N, rounds, chi, rho, tabs] []) :
    ∀ j, 0 ≤ j → j < 0 + τ → ∃ c, LoadHolds rd chi j c ∧
      MeaningShiftRound rd [rounds * gen ^ (6 * j), c, rho, gen ^ j, tabs] [] := by
  intro j _ hj
  obtain ⟨c, hl, hr⟩ := Whir.loop_guarded h0 hτ hN (shift_loop_steps P) hg j (by omega)
  refine ⟨c, by simpa using (loadHolds_mul_gen_pow _ _ _ _ _).mp hl, ?_⟩
  rw [← hs, show 6 * j = j * 6 from Nat.mul_comm _ _, pow_mul]
  exact hr

/-- **The records' cursors**: the loop entered from `1` runs to some `N = g^m`, and round record `j ≤ m`
holds the cursor `2j` words past the first record's, each `shift_round` stepping it two words. -/
theorem shift_loop_cursors (P : Program)
    [Finds P fn_idx% «verify_shift_loop0» Fn.«verify_shift_loop0».core] (hs : shift_round_SpecP P)
    {rd : Reader} {N rounds chi rho tabs cur : E} (hc0 : LoadHolds rd rounds 1 cur)
    (hl : P.Rel rd fn_idx% «verify_shift_loop0» [1, N, rounds, chi, rho, tabs] []) :
    ∃ m, 0 < m ∧ N = gen ^ m ∧ (∀ j, 0 < j → j < m → gen ^ j ≠ N) ∧
      ∀ j ≤ m, LoadHolds rd (rounds * gen ^ (6 * j)) 1 (cur * gen ^ (2 * j)) := by
  obtain ⟨m, hm0, hN, hne, hit⟩ := shift_loop_steps P 0 (by simpa using hl)
  refine ⟨m, hm0, hN, hne, fun j ↦ ?_⟩
  induction j with
  | zero => intro _; simpa using hc0
  | succ j ih =>
    intro hj
    obtain ⟨c, -, hr⟩ := hit j (Nat.zero_le _) (by omega)
    obtain ⟨t, cu, cl, e, b, n, hrec, t', cu', cl', r, hot, hnext, -, -⟩ := (hs rd _ _).mp hr
    obtain ⟨c0, c2, -, r', d, t'', -, hrets⟩ := hot
    simp only [List.cons.injEq, and_true] at hrets
    obtain ⟨-, rfl, -, -⟩ := hrets
    have hp : rounds * (gen ^ j) ^ 6 = rounds * gen ^ (6 * j) := by rw [← pow_mul, Nat.mul_comm]
    have h1 := hrec 1 (by simp)
    rw [hp] at h1
    obtain rfl : cu = cur * gen ^ (2 * j) := loadHolds_unique h1 (ih (by omega))
    have h2 := hnext 1 (by simp)
    rw [hp, mul_assoc, ← pow_add] at h2
    simpa [show 6 * j + 6 = 6 * (j + 1) by ring, show cur * gen ^ (2 * j) * gen ^ 2 = cur * gen ^ (2 * (j + 1)) by
      ring] using h2

end
end LeanVM.Guest.B1
