module

public import LeanSphincs.Proof.Checkers.Options

@[expose] public section

/-! Checkers: the shape of a cover certificate of the large route and the two functions of the heights that
`Checkers/Levels.lean` reads. No proof is imported. The parameter `b` of the checkers is `r = subtreeHeight`. -/

set_option exponentiation.threshold 512

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- A cover entry: budgets `[qa, qb]` and the index of its option. -/
abbrev EntryF := ℕ × ℕ × ℕ

structure CoverW where
  qtop : ℕ
  tab : PoisT
  opts : List Opt
  entries : List EntryF

/-- The inverse landing probability, `2^(H - r)`. -/
def scanMb (H b : ℕ) : ℕ := 2 ^ (H - b)

/-- The cap on the landed pairs at heights `H`, `b` and budget `q`. -/
def lmaxB (H b q : ℕ) : ℕ := 65 * ((q + 64 * scanMb H b - 1) / (64 * scanMb H b)) + 2 ^ 15

end leanSphincs.Security.H0
