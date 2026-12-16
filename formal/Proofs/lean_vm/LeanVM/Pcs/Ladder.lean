module

public import Spec.Schemes.LeanPcsVerifier

/-!
# The levels of a valid shape

Facts about `LeanPcs.ladder` that the soundness and zero-knowledge proofs of leanPCS share, checked
once for the 68 valid shapes by the kernel (`ladder_facts`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM.Parameters

/-- **What the levels of a valid shape satisfy.** -/
structure LadderFacts (shape : Shape) (levels : List Level) : Prop where
  /-- There are three to seven levels. -/
  three_le_length : 3 ≤ levels.length
  length_le : levels.length ≤ 7
  /-- The pairs `(ℓ_i, ν_i)` are `ladderShape`. -/
  shape_eq : levels.map (fun level ↦ (level.fold, level.logInvRate)) =
    ladderShape shape.n shape.logInvRate
  /-- Every level folds `4` to `6` variables, queries `1` to `244` positions, has a code of at most
  `2^64` points, and a lane longer than its seed and shorter than the code. -/
  level_bounds : ∀ level ∈ levels, 4 ≤ level.fold ∧ level.fold ≤ 6 ∧ 1 ≤ level.queries ∧
    level.queries ≤ 244 ∧ level.logDomain ≤ 64 ∧ level.laneLen < 2 ^ level.logDomain ∧
    level.seedLen ≤ level.laneLen
  /-- The first level has the shape's rate, `ℓ_0 = firstFold n`, six mask cells and no aux cell,
  and `d_0 + ℓ_0 = n`. -/
  first : ∀ level ∈ levels.head?, level.logInvRate = shape.logInvRate ∧
    level.fold = firstFold shape.n ∧ level.maskLen = 6 ∧ level.auxLen = 0 ∧
    level.mainVars + level.fold = shape.n
  /-- The later levels fold four variables and have two mask cells. -/
  rest : ∀ level ∈ levels.tail, level.fold = 4 ∧ level.maskLen = 2
  /-- Each level before the last has a pad and room for the weights of its queries and of the
  carried cells. -/
  before_last : ∀ level ∈ levels.dropLast, 1 ≤ level.padLen ∧ level.seedMaskLen < 2 ^ level.mainVars ∧
    level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars
  /-- Consecutive levels: the next one's folds leave `d_(i+1) = d_i - ℓ_(i+1)` variables, and its
  `a_(i+1) 2^(ℓ_(i+1))` cells are the seed, mask, aux and pad cells of the previous one. -/
  chain : ∀ pair ∈ levels.zip levels.tail,
    pair.2.mainVars + pair.2.fold = pair.1.mainVars ∧
    pair.1.seedMaskAuxLen + pair.1.padLen = pair.2.auxLen * 2 ^ pair.2.fold
  /-- The last level has no pad, `2` to `5` main variables left and at most `79` cells in a lane. -/
  last : ∀ level ∈ levels.getLast?, level.padLen = 0 ∧ 2 ≤ level.mainVars ∧
    level.mainVars ≤ 5 ∧ level.laneLen ≤ 79
  /-- The code lengths sum to at most `2^31`. -/
  sum_domain_le : (levels.map (fun level ↦ 2 ^ level.logDomain)).sum ≤ 2 ^ 31

instance (shape : Shape) (levels : List Level) : Decidable (LadderFacts shape levels) :=
  decidable_of_iff (3 ≤ levels.length ∧ levels.length ≤ 7 ∧
    levels.map (fun level ↦ (level.fold, level.logInvRate)) = ladderShape shape.n shape.logInvRate ∧
    (∀ level ∈ levels, 4 ≤ level.fold ∧ level.fold ≤ 6 ∧ 1 ≤ level.queries ∧
      level.queries ≤ 244 ∧ level.logDomain ≤ 64 ∧ level.laneLen < 2 ^ level.logDomain ∧
      level.seedLen ≤ level.laneLen) ∧
    (∀ level ∈ levels.head?, level.logInvRate = shape.logInvRate ∧
      level.fold = firstFold shape.n ∧ level.maskLen = 6 ∧ level.auxLen = 0 ∧
      level.mainVars + level.fold = shape.n) ∧
    (∀ level ∈ levels.tail, level.fold = 4 ∧ level.maskLen = 2) ∧
    (∀ level ∈ levels.dropLast, 1 ≤ level.padLen ∧ level.seedMaskLen < 2 ^ level.mainVars ∧
      level.seedMaskAuxLen + level.padLen ≤ 2 ^ level.mainVars) ∧
    (∀ pair ∈ levels.zip levels.tail,
      pair.2.mainVars + pair.2.fold = pair.1.mainVars ∧
      pair.1.seedMaskAuxLen + pair.1.padLen = pair.2.auxLen * 2 ^ pair.2.fold) ∧
    (∀ level ∈ levels.getLast?, level.padLen = 0 ∧ 2 ≤ level.mainVars ∧
      level.mainVars ≤ 5 ∧ level.laneLen ≤ 79) ∧
    (levels.map (fun level ↦ 2 ^ level.logDomain)).sum ≤ 2 ^ 31)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

/-- **The ladder of a valid shape is `some levels`, and `levels` satisfies `LadderFacts`.** -/
theorem ladder_facts {shape : Shape} (h : shape.Valid) :
    ∃ levels, ladder shape.n shape.logInvRate = some levels ∧ LadderFacts shape levels := by
  sorry

/-- The folds and the last level's main variables sum to `n`. -/
theorem LadderFacts.sum_fold {shape : Shape} {levels : List Level} (h : LadderFacts shape levels)
    (last : Level) (hl : last ∈ levels.getLast?) :
    (levels.map Level.fold).sum + last.mainVars = shape.n := by
  sorry

/-- `K.ofBits` is injective below `2^64`: distinct leaf indices of a domain of at most `2^64`
points are distinct domain points. -/
theorem K_ofBits_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : K.ofBits x = K.ofBits y) :
    x = y := by
  sorry

/-- Distinct leaves `x ≠ y` of a level's domain are distinct domain points. -/
theorem Level.ofBits_inj {level : Level} (hd : level.logDomain ≤ 64) {x y : Nat}
    (hx : x < 2 ^ level.logDomain) (hy : y < 2 ^ level.logDomain) (h : K.ofBits x = K.ofBits y) :
    x = y :=
  K_ofBits_inj (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hd))
    (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hd)) h

end LeanPcs
