/-
  LeanVM.Protocol.EndToEnd.Sound.ExtractLift

  The lifted descent on the extractor's trace: what it reads of a trace.
-/

module

public import LeanVM.Protocol.Whir.Sound.Lift
public import LeanVM.Protocol.EndToEnd.Sound.ReplayUpTo

/-!
# The lifted descent on the extractor's trace

Stuck at a permutation the adversary did not query, the extractor's trace has placeholders for the
challenges of the rounds past the first `kn` (`ReplayUpTo.lean`). `descendTraceL` with the count
`kn` reads only the first `kn` rounds' challenges, the rounds' counts, the high parts and the final
polynomial, so it returns the same on any trace agreeing with the true one there
(`descendTraceL_congr`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound

@[expose] public section

/-- **The lifted descent reads the first `kn` rounds only.** -/
theorem descendTraceL_congr (D : NearDecoder) (codes : ℕ → LevelCode)
    (cs : List (ℕ × ℕ × Word)) :
    ∀ {kn : ℕ} {t' t : WhirTrace} (i : ℕ), TraceAgree kn t' t →
      descendTraceL D codes cs kn t' i = descendTraceL D codes cs kn t i
  | kn, .final r f, .final r' f', i, ⟨hl, ht, hf⟩ => by
    simp only [descendTraceL]
    rw [ht, hl, hf]
  | kn, .mid r h t, .mid r' h' t', i, ⟨hl, ht, hh, hrest⟩ => by
    simp only [descendTraceL]
    rw [descendTraceL_congr D codes cs (i + 1) hrest, ht, hl, hh]
  | _, .final _ _, .mid _ _ _, _, h => h.elim
  | _, .mid _ _ _, .final _ _, _, h => h.elim

end

end LeanVM.Protocol.EndToEnd.Sound
