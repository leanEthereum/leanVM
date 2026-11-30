module

public import Cost.Rules

/-!
# The extractor's exact prices

The closed-form prices `snark` proves of the compiled extractor's parts (`Cost/Bounds/`,
`Cost/AgreementSet/Bounds/`), natural-number formulas only. The statement's budget
`leanVmKnowledgeExtractorBudget` (`Snark/Statement/CostMachine.lean`) is a short upper bound on
them, above the agreement-set extractor's price wherever it extracts, at the stack size the proof
announces (`asPrice_within`, `Cost/AgreementSet/End.lean`). The guest decoder's price is
`Guest/Cost/Prices.lean`'s; the limbs of a natural below a power of two (`limbsBelowTwoPow`)
are `Cost/Rules.lean`'s.
-/

/-! ## The extractor's parts

The transcript's index and the committed leaves (`Cost/Bounds/Leaves.lean`), the runner's step and
the bytecode's words; the agreement-set extractor's price is assembled from them in
`Cost/AgreementSet/Bounds/Top.lean` and bounded by the budget in `Cost/AgreementSet/Within.lean`. -/

namespace LeanVM.Cost

@[expose] public section

/-- One step of a leanISA run replayed (the extractor's candidate runs, the guest decoder's
replay), its memory of `2^κ` words and its program of `2^ℓ` instructions indexed in sorted
tables. -/
def runnerStepPrice (κ ℓ : ℕ) : ℕ := 366000 + 36 * ℓ + 936 * κ

/-- One step of the transcript's replay, amortized: two lookups among `25`-word keys, one among
`8`-word keys, three insertions into sorted maps below `2^D` entries, a block's `B` bytes; `W` the
limbs of positions and weights. -/
def replayStepPrice (B D W : ℕ) : ℕ :=
  2 * (D * (20 + (40 + 26 * 25 + 9 * W) * (D + 2))) + D * (20 + (40 + 26 * 8 + 9 * W) * (D + 2)) +
    2 * ((26 * 25 + 37) * D) + (26 * 8 + 37) * D + 3 * ((32 + 2 * W) * D) + 6 * W + 19 * B + 10342

/-- One step of the first answers, amortized: a lookup and an insertion of a key of at most `L`
bytes. -/
def firstAnswersStepPrice (L D W : ℕ) : ℕ :=
  D * (20 + (40 + 26 * L + 9 * W) * (D + 2)) + (26 * L + 37) * D + (32 + 2 * W) * D + 78 + 2 * W

/-- One step of the preimage index, amortized: a key of at most `L` bytes, a lookup, an
insertion. -/
def preimageStepPrice (L D W : ℕ) : ℕ :=
  31 * L + 162 * (D * D) + 537 * D + 145 + W * (9 * (D * (D + 2)) + 2 * (D + 1))

/-- The transcript's index: `N` permutation queries, `N + 2 ≤ 2^D`, evaluations of at most `L`
bytes kept. -/
def transcriptIndexPrice (D L N W : ℕ) : ℕ :=
  (26 * 8 + 37) * D + (replayStepPrice (L + 136) D W + 16) * N +
    (120 * (L + 136) + 9363) * (N + 1) + 442 +
    (N + 1) * ((firstAnswersStepPrice L D W + 11) + (preimageStepPrice L D W + 11) +
      D * (20 + (40 + 26 * L + 9 * W) * (D + 2)) + 67) + 44

/-- The bytecode's words: `16·2^ℓ` words. -/
def bytecodeWordsPrice (ℓ : ℕ) : ℕ := 5712 * 2 ^ ℓ + 947

/-- The levels of the extractor's sorted maps for `N` permutation queries: `log₂(N + 2) + 1`. -/
def extractorSortedMapLevels (N : ℕ) : ℕ := Nat.log2 (N + 2) + 1

end

end LeanVM.Cost
