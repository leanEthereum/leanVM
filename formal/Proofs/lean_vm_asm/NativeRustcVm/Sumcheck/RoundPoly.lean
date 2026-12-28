module

public import NativeVm.Model.Transcript
import NativeRustcVm.Transcript.Loop

/-!
# `sumcheck_round_poly` as `transcript.rs` runs it

The model's `sumcheckRoundPoly count claim eq` step by step, as the Rust's two branches run it
(`roundPoly_some_run`, `roundPoly_none_run`); the round polynomial has `count` coefficients
(`roundPoly_size`, from `readScalars_size`).
-/

namespace NativeRustcVm.Sumcheck

open NativeVm.Model

public section

/-- `readScalars n` returns `n` elements. -/
theorem readScalars_size {n : Nat} {s s' : TState} {xs : Array EW}
    (h : (readScalars n).run s = some (xs, s')) : xs.size = n := by
  rw [Transcript.readScalars_eq] at h
  exact Transcript.pushes_size h

/-- The equality mode reads the tail and derives the constant coefficient. -/
theorem roundPoly_some_run (count : Nat) (claim e : EW) (s : TState) :
    (sumcheckRoundPoly count claim (some e)).run s =
      ((readScalars (count - 1)).run s).bind fun p ↦
        some (#[claim + e * sumE p.1] ++ p.1, p.2) := rfl

/-- The plain mode reads the constant and tail and derives the linear coefficient. -/
theorem roundPoly_none_run (count : Nat) (claim : EW) (s : TState) :
    (sumcheckRoundPoly count claim none).run s =
      (readScalar.run s).bind fun p0 ↦
        ((readScalars (count - 2)).run p0.2).bind fun p ↦
          some (#[p0.1, claim + sumE p.1] ++ p.1, p.2) := rfl

/-- The round polynomial has `count` coefficients (`2 ≤ count`). -/
theorem roundPoly_size {count : Nat} (hc : 2 ≤ count) {claim : EW} {e : Option EW}
    {s s' : TState} {msg : Array EW}
    (h : (sumcheckRoundPoly count claim e).run s = some (msg, s')) : msg.size = count := by
  cases e with
  | none =>
    rw [roundPoly_none_run] at h
    rcases h0 : readScalar.run s with _ | ⟨c, t⟩
    · simp [h0] at h
    · rcases h1 : (readScalars (count - 2)).run t with _ | ⟨xs, u⟩
      · simp [h0, h1] at h
      · simp only [h0, Option.bind_some, h1, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, Array.size_append, readScalars_size h1]
        exact Nat.add_sub_of_le hc
  | some e =>
    rw [roundPoly_some_run] at h
    rcases h1 : (readScalars (count - 1)).run s with _ | ⟨xs, u⟩
    · simp [h1] at h
    · simp only [h1, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, Array.size_append, readScalars_size h1]
      exact Nat.add_sub_of_le (show 1 ≤ count by omega)

end

end NativeRustcVm.Sumcheck
