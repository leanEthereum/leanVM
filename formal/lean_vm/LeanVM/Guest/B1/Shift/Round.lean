/-
  LeanVM.Guest.B1.Shift.Round

  `shift_round` computes its meaning.
-/

module

public import LeanVM.Guest.B1.Shift.Interface
public import LeanVM.Guest.Pack.P0.Core
public import LeanVM.Guest.CoreFind
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Vc
import Mathlib.Tactic.IntervalCases

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- A record of six words, word by word. -/
theorem readsAt_six (rd : K → Option E) (p a b c d e f : E) :
    ReadsAt rd p [a, b, c, d, e, f] ↔ LoadHolds rd p 0 a ∧ LoadHolds rd p 1 b ∧
      LoadHolds rd p 2 c ∧ LoadHolds rd p 3 d ∧ LoadHolds rd p 4 e ∧ LoadHolds rd p 5 f := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), h 1 (by simp), h 2 (by simp), h 3 (by simp), h 4 (by simp), h 5 (by simp)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    exacts [h0, h1, h2, h3, h4, h5]

/-- **`shift_round` is its meaning**, in every program that finds it and whose
`opening_tail_round` is its own. -/
theorem shift_round_holdsP (P : Program) [Finds P fn_idx% «shift_round» Fn.«shift_round».core]
    (hot : opening_tail_round_SpecP P) : shift_round_SpecP P := by
  intro rd args rets
  rw [rel_iff_fnSem (Finds.find (P := P) (fn := Fn.«shift_round».core))]
  rcases args with _ | ⟨rec, _ | ⟨chik, _ | ⟨rho, _ | ⟨xk, _ | ⟨tabs, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    vc [word_one] <;>
    simp only [MeaningShiftRound]
  have hot9 : ∀ rd args rets, P.Rel rd 9 args rets ↔ MeaningOpeningTailRound rd args rets := hot
  simp only [hot9, readsAt_six, loadHolds_mul_gen_pow, shiftStep, @eq_comm _ rets]
  constructor
  · rintro ⟨t, h0, cur, h1, claim, h2, t', cur', claim', r, hc, h6, h7, h8, b, h4, e, h3, h9, h10,
      n, h5, h11, hr, rfl⟩
    exact ⟨t, cur, claim, e, b, n, ⟨h0, h1, h2, h3, h4, h5⟩, t', cur', claim', r, hc,
      ⟨h6, h7, h8, h9, h10, h11⟩, hr, rfl⟩
  · rintro ⟨t, cur, claim, e, b, n, ⟨h0, h1, h2, h3, h4, h5⟩, t', cur', claim', r, hc,
      ⟨h6, h7, h8, h9, h10, h11⟩, hr, rfl⟩
    exact ⟨t, h0, cur, h1, claim, h2, t', cur', claim', r, hc, h6, h7, h8, b, h4, e, h3, h9, h10,
      n, h5, h11, hr, rfl⟩

end
end LeanVM.Guest.B1
