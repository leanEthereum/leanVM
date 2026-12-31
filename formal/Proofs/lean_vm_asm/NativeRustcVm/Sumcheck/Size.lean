module

public import NativeRustcVm.Sumcheck.Model
public import NativeRustcVm.Sumcheck.RoundPoly

/-!
# The sumcheck's point has one challenge per round
-/

namespace NativeRustcVm.Sumcheck

open NativeVm.Model

public section

/-- `n` rounds of the sumcheck return `n` challenges. -/
theorem sumcheckFn_size (claim : EW) (count : Nat) (E : Nat → Option EW) :
    ∀ (n : Nat) {s s' : TState} {xs : Array EW} {c : EW},
      sumcheckFn claim count E n s = some ((xs, c), s') → xs.size = n
  | 0, s, s', xs, c, h => by
    rw [sumcheckFn_zero] at h
    cases h
    rfl
  | n + 1, s, s', xs, c, h => by
    rw [sumcheckFn_succ_apply] at h
    cases h0 : sumcheckFn claim count E n s with
    | none => rw [h0] at h; cases h
    | some p =>
      obtain ⟨⟨xs0, c0⟩, s0⟩ := p
      rw [h0, Option.bind_some] at h
      have ih := sumcheckFn_size claim count E n h0
      simp only [sumcheckRound, bind, StateT.bind, pure, StateT.pure] at h
      cases h1 : sumcheckRoundPoly count c0 (E n) s0 with
      | none => rw [h1] at h; cases h
      | some q =>
        rw [h1] at h
        simp only [Option.bind_some] at h
        cases h2 : sampleChallenge q.2 with
        | none => rw [h2] at h; cases h
        | some r =>
          rw [h2] at h
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1.1, Array.size_push, ih]

/-- The plain sumcheck of `n` rounds returns `n` challenges. -/
theorem sumcheckPlain_size {claim : EW} {count n : Nat} {s s' : TState} {xs : Array EW} {c : EW}
    (h : (sumcheckPlain claim count n).run s = some ((xs, c), s')) : xs.size = n := by
  rw [← sumcheckFn_none] at h
  exact sumcheckFn_size _ _ _ n h

end

end NativeRustcVm.Sumcheck
