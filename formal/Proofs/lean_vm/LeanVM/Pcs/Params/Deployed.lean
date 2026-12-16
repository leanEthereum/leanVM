/-
  LeanVM.Pcs.Params.Deployed

  leanPCS's level codes at every valid shape, from the checked certificates: what the
  round-by-round analysis takes of them.
-/

module

public import LeanVM.Pcs.Params.Check
public import LeanVM.Pcs.Ladder
public import LeanVM.Pcs.Sound.TViolW
public import LeanVM.Protocol.Field

/-!
# The deployed leanPCS parameters

Level `i` of a valid shape is `pcsCodes shape i`: the level `(pcsLevels shape)[i]` of
`ladder shape.n shape.logInvRate` and its certificate. Its code has the degree bound
`D = laneLen − 1` on `n = 2^logDomain` points, and the analysis runs at the threshold `A`, with
the list bound `L` and the exception count `exc` (`PcsCode`). From `pcsShapeOK_all`:

* the bridge to the counting lemmas: a list at threshold `A` and degree `D` has at most `L`
  tuples (`card_tlist_le`), and the fold of a pair of words is exact outside `|ρ| exc` challenges
  for `|ρ|` lanes (`foldExact`, from `lineExact`, ArkLib's exact line agreement);
* every verifier message's error, a count over `|E|`, is at most `pcsTau = 7 / 2^131`: the fold
  rounds (`fold_le`), the batchings (`batch0_le`, `batch_le`), the out-of-domain point
  (`ood_le`), the queries with the next batching after their grind (`query_le`,
  `query_last_le`), `γ*` (`gamma_le`), the tail rounds (`tail_le`), and level `0`'s
  out-of-domain points (`ood0_le`); the per-query collision and fit terms of level `0` are at
  most `2^-168` (`coll_fit_le`), and `pcsTau + 2^-131 = 2^-128` (`pcsTau_add`).
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir.Sound
open scoped ENNReal

@[expose] public section

noncomputable section

/-! ## The codes -/

/-- A level of the ladder with its certificate. -/
structure PcsCode where
  /-- The level. -/
  level : Level
  /-- Its certificate. -/
  cert : PcsCert

namespace PcsCode

variable (P : PcsCode)

/-- The threshold `A`. -/
def A : ℕ := P.cert.thrHi

/-- The list bound `L = jl n A D`. -/
def L : ℕ := P.cert.L

/-- The exception count of one lane's line. -/
def exc : ℕ := P.cert.excHi

/-- The block length `n`. -/
def n : ℕ := P.cert.n

/-- The degree bound `D`. -/
def D : ℕ := P.cert.D

/-- The query count `t`. -/
def t : ℕ := P.level.queries

end PcsCode

/-- The fallback level, never read at a valid shape. -/
def junkLevel : Level := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- The levels of a shape (`[]` off the valid shapes). -/
def pcsLevels (shape : Shape) : List Level := (ladder shape.n shape.logInvRate).getD []

/-- **Level `i`'s code** of a shape. -/
def pcsCodes (shape : Shape) (i : ℕ) : PcsCode :=
  ⟨(pcsLevels shape).getD i junkLevel, (pcsCertsOf shape.n shape.logInvRate).getD i junkCert⟩

/-- The target of every entry, `τ = 7 / 2^131 = (1 − 1/8) 2^-128`. -/
def pcsTau : ℝ≥0∞ := 7 * 2⁻¹ ^ 131

variable {shape : Shape} {i : ℕ}

/-! ## The ladder -/

/-- A valid shape's ladder is its levels, which satisfy `LadderFacts`. -/
theorem pcsLevels_facts (h : shape.Valid) :
    ladder shape.n shape.logInvRate = some (pcsLevels shape) ∧
      LadderFacts shape (pcsLevels shape) := by
  sorry

/-- Level `i`'s code reads level `i` of the ladder. -/
theorem pcsCodes_level (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).level = (pcsLevels shape)[i] := by
  sorry

/-- The degree bound is the lane's length less one. -/
theorem D_eq (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).D = (pcsCodes shape i).level.laneLen - 1 := by
  sorry

/-- The block length is the level's domain. -/
theorem n_eq (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).n = 2 ^ (pcsCodes shape i).level.logDomain := by
  sorry

/-- **The threshold exceeds the degree.** -/
theorem D_lt_A (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).D < (pcsCodes shape i).A := by
  sorry

/-- The Johnson gap `n D < A²`. -/
theorem gap (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).n * (pcsCodes shape i).D < (pcsCodes shape i).A * (pcsCodes shape i).A := by
  sorry

/-! ## The bridge to the counting lemmas -/

/-- **The list bound**: at most `L` tuples of degree at most `D` agree with a word on at least `A`
columns. -/
theorem card_tlist_le (h : shape.Valid) (hi : i < (pcsLevels shape).length) {ρ : Type}
    [Fintype ρ] (dom : Fin (pcsCodes shape i).n ↪ E) (Q : ρ → Fin (pcsCodes shape i).n → E) :
    (tlist dom Q (pcsCodes shape i).A (pcsCodes shape i).D).card ≤ (pcsCodes shape i).L := by
  sorry

/-- **Exact line agreement** of the level's code at the threshold `A`, at most `exc` exceptional
challenges per pair of words, over any field. -/
theorem lineExact (h : shape.Valid) (hi : i < (pcsLevels shape).length) {F : Type*} [Field F]
    [DecidableEq F] (domain : Fin (pcsCodes shape i).n ↪ F) :
    ReedSolomon.LineExactAgreementBound domain ((pcsCodes shape i).D + 1) (pcsCodes shape i).A
      (pcsCodes shape i).exc := by
  sorry

/-- **The fold is exact** outside `|ρ| exc` challenges, for a pair of words of `ρ` lanes. -/
theorem foldExact (h : shape.Valid) (hi : i < (pcsLevels shape).length)
    (dom : Fin (pcsCodes shape i).n ↪ E) {ρ : Type} [Fintype ρ]
    (f g : ρ → Fin (pcsCodes shape i).n → E) :
    FoldExact dom ((pcsCodes shape i).D + 1) (pcsCodes shape i).A f g
      (Fintype.card ρ * (pcsCodes shape i).exc) := by
  sorry

/-! ## The errors -/

/-- **The fold rounds**, with the lane factor `2^(ℓ − 1)`: `(2 L + 2^(ℓ − 1) exc) / |E| ≤ τ`. -/
theorem fold_le (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    ((2 * (pcsCodes shape i).L + 2 ^ ((pcsCodes shape i).level.fold - 1) * (pcsCodes shape i).exc
      : ℕ) : ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  sorry

/-- The fold rounds without the lane factor: `(2 L + exc) / |E| ≤ τ`. -/
theorem fold_one_le (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    ((2 * (pcsCodes shape i).L + (pcsCodes shape i).exc : ℕ) : ℝ≥0∞) / Fintype.card E ≤
      pcsTau := by
  sorry

/-- **Level `0`'s batching** of the three claims: `3 L₀ / |E| ≤ τ`. -/
theorem batch0_le (h : shape.Valid) :
    ((3 * (pcsCodes shape 0).L : ℕ) : ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  sorry

/-- **A level's batching** of one claim: `L / |E| ≤ τ`. -/
theorem batch_le (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    ((pcsCodes shape i).L : ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  sorry

/-- **The out-of-domain point** into level `i + 1`, `logLaneLen_i` coordinates and the pad
weights: `C(L_(i+1), 2) (logLaneLen_i + 1) / |E| ≤ τ`. -/
theorem ood_le (h : shape.Valid) (hi : i + 1 < (pcsLevels shape).length) :
    (((pcsCodes shape (i + 1)).L.choose 2 * ((pcsCodes shape i).level.logLaneLen + 1) : ℕ) :
      ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  sorry

/-- The out-of-domain point with `max μ 1` coordinates' worth, `μ = logLaneLen_i`:
`C(L_(i+1), 2) max μ 1 / |E| ≤ τ`. -/
theorem ood_max_le (h : shape.Valid) (hi : i + 1 < (pcsLevels shape).length) :
    (((pcsCodes shape (i + 1)).L.choose 2 * max (pcsCodes shape i).level.logLaneLen 1 : ℕ) :
      ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  sorry

/-- **The queries of a level before the last, with the next batching**, after the grind:
`2^-q (((A − 1)/n)^t + (t + 1) L_(i+1) / |E|) ≤ τ`, `q = Whir.queryGrindingBits`. -/
theorem query_le (h : shape.Valid) (hi : i + 1 < (pcsLevels shape).length) :
    (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
      (((((pcsCodes shape i).A - 1 : ℕ) : ℝ≥0∞) / ((pcsCodes shape i).n : ℝ≥0∞)) ^
          (pcsCodes shape i).t +
        ((((pcsCodes shape i).t + 1) * (pcsCodes shape (i + 1)).L : ℕ) : ℝ≥0∞) /
          Fintype.card E) ≤
      pcsTau := by
  sorry

/-- **The last level's queries**, after the grind: `2^-q ((A − 1)/n)^t ≤ τ`. -/
theorem query_last_le (h : shape.Valid) (hi : i + 1 = (pcsLevels shape).length) :
    (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
      ((((pcsCodes shape i).A - 1 : ℕ) : ℝ≥0∞) / ((pcsCodes shape i).n : ℝ≥0∞)) ^
        (pcsCodes shape i).t ≤ pcsTau := by
  sorry

/-- **`γ*`** at the last level: `(L + exc) / |E| ≤ τ`. -/
theorem gamma_le (h : shape.Valid) (hi : i + 1 = (pcsLevels shape).length) :
    (((pcsCodes shape i).L + (pcsCodes shape i).exc : ℕ) : ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  sorry

/-- A tail round: `2 / |E| ≤ τ`. -/
theorem tail_le : (2 : ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  sorry

/-- **Level `0`'s out-of-domain points** at commit time: `C(L₀, 2) (n + 1) / |E| ≤ τ`. -/
theorem ood0_le (h : shape.Valid) :
    (((pcsCodes shape 0).L.choose 2 * (shape.n + 1) : ℕ) : ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  sorry

/-- Level `0`'s list is at most `2^12`. -/
theorem L0_le (h : shape.Valid) : (pcsCodes shape 0).L ≤ 2 ^ 12 := by
  sorry

/-- **Level `0`'s per-query terms**, an out-of-domain collision and a non-constant fit:
`(C(L₀, 2) + L₀) / |E| ≤ 2^-168`. -/
theorem coll_fit_le (h : shape.Valid) :
    (((pcsCodes shape 0).L.choose 2 + (pcsCodes shape 0).L : ℕ) : ℝ≥0∞) / Fintype.card E ≤
      2⁻¹ ^ 168 := by
  sorry

/-- The target and `2^-131` make `2^-128`. -/
theorem pcsTau_add : pcsTau + 2⁻¹ ^ 131 = 2⁻¹ ^ 128 := by
  sorry

end

end
end LeanPcs
