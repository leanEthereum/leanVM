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
  most `2^-167` (`coll_fit_le`), and `pcsTau + 2^-131 = 2^-128` (`pcsTau_add`).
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
  obtain ⟨levels, hl, hf⟩ := ladder_facts h
  rw [pcsLevels, hl]
  exact ⟨rfl, hf⟩

/-- Level `i`'s code reads level `i` of the ladder. -/
theorem pcsCodes_level (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).level = (pcsLevels shape)[i] :=
  List.getD_eq_getElem _ _ hi

/-! ## What the check gives -/

/-- What `chainOK` checks of its level `j`. -/
theorem chainOK_at : ∀ (j : ℕ) {b : ℕ} {levels : List Level} {cs : List PcsCert},
    chainOK b levels cs = true → j < levels.length →
      levelOK (if j = 0 then b else 1) (levels.getD j junkLevel) (cs.getD j junkCert) = true ∧
      (j + 1 < levels.length →
        nextOK (levels.getD j junkLevel) (cs.getD j junkCert) (cs.getD (j + 1) junkCert) = true) ∧
      (j + 1 = levels.length → lastOK (levels.getD j junkLevel) (cs.getD j junkCert) = true)
  | 0, b, [l], [c], h, _ => by
    simp only [chainOK, Bool.and_eq_true] at h
    simp [h]
  | 0, b, l :: l' :: rest, c :: c' :: cs, h, _ => by
    simp only [chainOK, Bool.and_eq_true] at h
    simp [h]
  | j + 1, b, l :: l' :: rest, c :: c' :: cs, h, hj => by
    simp only [chainOK, Bool.and_eq_true] at h
    have := chainOK_at j h.2 (by simp only [List.length_cons] at hj ⊢; omega)
    simpa using this
  | 0, _, [], _, _, hj => absurd hj (by simp)
  | j + 1, _, [], _, _, hj => absurd hj (by simp)
  | j + 1, _, [_], _, _, hj => absurd hj (by simp)
  | _, _, [_], [], h, _ => by simp [chainOK] at h
  | _, _, [_], _ :: _ :: _, h, _ => by simp [chainOK] at h
  | _, _, _ :: _ :: _, [], h, _ => by simp [chainOK] at h
  | _, _, _ :: _ :: _, [_], h, _ => by simp [chainOK] at h

/-- What `pcsShapeOK` checks of a valid shape. -/
theorem shape_facts (h : shape.Valid) :
    chainOK 3 (pcsLevels shape) (pcsCertsOf shape.n shape.logInvRate) = true ∧
      (pcsCodes shape 0).L * ((pcsCodes shape 0).L - 1) / 2 * (shape.n + 1) ≤ tauNum ∧
      (pcsCodes shape 0).L ≤ 2 ^ 12 := by
  have hok := pcsShapeOK_all shape.n shape.logInvRate h
  unfold pcsShapeOK at hok
  rw [(pcsLevels_facts h).1] at hok
  rcases hc : pcsCertsOf shape.n shape.logInvRate with _ | ⟨c, cs⟩ <;> rw [hc] at hok
  · simp at hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨h1, h2⟩, h3⟩ := hok
    have h0 : (pcsCodes shape 0).cert = c := by simp [pcsCodes, hc]
    exact ⟨h1, by simpa only [PcsCode.L, h0] using h2, by simpa only [PcsCode.L, h0] using h3⟩

/-- What the check gives of level `i`'s code. -/
theorem codes_ok (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    levelOK (if i = 0 then 3 else 1) (pcsCodes shape i).level (pcsCodes shape i).cert = true ∧
      (i + 1 < (pcsLevels shape).length → nextOK (pcsCodes shape i).level (pcsCodes shape i).cert
        (pcsCodes shape (i + 1)).cert = true) ∧
      (i + 1 = (pcsLevels shape).length →
        lastOK (pcsCodes shape i).level (pcsCodes shape i).cert = true) :=
  chainOK_at i (shape_facts h).1 hi

/-- Level `i`'s own checks. -/
theorem level_facts (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).D = (pcsCodes shape i).level.laneLen - 1 ∧
      (pcsCodes shape i).cert.logN = (pcsCodes shape i).level.logDomain ∧
      (pcsCodes shape i).cert.OK ∧
      (pcsCodes shape i).n * (pcsCodes shape i).D < (pcsCodes shape i).A * (pcsCodes shape i).A ∧
      2 * (pcsCodes shape i).L + 2 ^ ((pcsCodes shape i).level.fold - 1) * (pcsCodes shape i).exc ≤
        tauNum ∧
      (if i = 0 then 3 else 1) * (pcsCodes shape i).L ≤ tauNum := by
  have := (codes_ok h hi).1
  generalize (if i = 0 then 3 else 1) = b at this ⊢
  simp only [levelOK, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The degree bound is the lane's length less one. -/
theorem D_eq (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).D = (pcsCodes shape i).level.laneLen - 1 :=
  (level_facts h hi).1

/-- The block length is the level's domain. -/
theorem n_eq (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).n = 2 ^ (pcsCodes shape i).level.logDomain := by
  rw [← (level_facts h hi).2.1]
  rfl

/-- **The threshold exceeds the degree.** -/
theorem D_lt_A (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).D < (pcsCodes shape i).A :=
  PcsCert.D_lt_thrHi (level_facts h hi).2.2.1

/-- The Johnson gap `n D < A²`. -/
theorem gap (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).n * (pcsCodes shape i).D < (pcsCodes shape i).A * (pcsCodes shape i).A :=
  (level_facts h hi).2.2.2.1

/-! ## The bridge to the counting lemmas -/

/-- **The list bound**: at most `L` tuples of degree at most `D` agree with a word on at least `A`
columns. -/
theorem card_tlist_le (h : shape.Valid) (hi : i < (pcsLevels shape).length) {ρ : Type}
    [Fintype ρ] (dom : Fin (pcsCodes shape i).n ↪ E) (Q : ρ → Fin (pcsCodes shape i).n → E) :
    (tlist dom Q (pcsCodes shape i).A (pcsCodes shape i).D).card ≤ (pcsCodes shape i).L :=
  card_tlist_le_jl dom Q _ _ (gap h hi)

/-- **Exact line agreement** of the level's code at the threshold `A`, at most `exc` exceptional
challenges per pair of words, over any field. -/
theorem lineExact (h : shape.Valid) (hi : i < (pcsLevels shape).length) {F : Type*} [Field F]
    [DecidableEq F] (domain : Fin (pcsCodes shape i).n ↪ F) :
    ReedSolomon.LineExactAgreementBound domain ((pcsCodes shape i).D + 1) (pcsCodes shape i).A
      (pcsCodes shape i).exc :=
  PcsCert.lineExact (level_facts h hi).2.2.1 domain

/-- **The fold is exact** outside `|ρ| exc` challenges, for a pair of words of `ρ` lanes. -/
theorem foldExact (h : shape.Valid) (hi : i < (pcsLevels shape).length)
    (dom : Fin (pcsCodes shape i).n ↪ E) {ρ : Type} [Fintype ρ]
    (f g : ρ → Fin (pcsCodes shape i).n → E) :
    FoldExact dom ((pcsCodes shape i).D + 1) (pcsCodes shape i).A f g
      (Fintype.card ρ * (pcsCodes shape i).exc) := by
  have := foldExact_of_lineExact dom (lineExact h hi dom) f g
  rwa [Nat.floor_natCast] at this

/-! ## The errors -/

/-- `2^m 2^-m = 1`. -/
theorem inv_two_pow_cancel (m : ℕ) : (2 : ℝ≥0∞) ^ m * 2⁻¹ ^ m = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

/-- `X · 2^-b ≤ c · 2^-k` from `X · 2^k ≤ c · 2^b`. -/
theorem natMul_le {X c b k : ℕ} (h : X * 2 ^ k ≤ c * 2 ^ b) :
    (X : ℝ≥0∞) * 2⁻¹ ^ b ≤ c * 2⁻¹ ^ k := by
  have h' : ((X * 2 ^ k : ℕ) : ℝ≥0∞) ≤ ((c * 2 ^ b : ℕ) : ℝ≥0∞) := by exact_mod_cast h
  push_cast at h'
  calc (X : ℝ≥0∞) * 2⁻¹ ^ b = X * 2 ^ k * 2⁻¹ ^ b * 2⁻¹ ^ k := by
        rw [mul_assoc (X : ℝ≥0∞) (2 ^ k), mul_assoc, mul_assoc, mul_comm (2⁻¹ ^ b),
          ← mul_assoc (2 ^ k), inv_two_pow_cancel, one_mul]
    _ ≤ c * 2 ^ b * 2⁻¹ ^ b * 2⁻¹ ^ k := by gcongr
    _ = c * 2⁻¹ ^ k := by rw [mul_assoc (c : ℝ≥0∞), inv_two_pow_cancel, mul_one]

/-- A count over `|E|` is the count times `2^-192`. -/
theorem div_card (X : ℕ) : (X : ℝ≥0∞) / Fintype.card E = X * 2⁻¹ ^ 192 := by
  rw [card_E, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

/-- A count at most `τ |E|`, over `|E|`, is at most `τ`. -/
theorem div_card_le_tau {X : ℕ} (h : X ≤ tauNum) : (X : ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  have := natMul_le (X := X) (c := 7) (b := 192) (k := 131)
    (by calc X * 2 ^ 131 ≤ tauNum * 2 ^ 131 := Nat.mul_le_mul_right _ h
          _ = 7 * 2 ^ 192 := by norm_num [tauNum])
  rw [div_card, pcsTau]
  exact_mod_cast this

/-- A sum of two counts over powers of two, after a grind of `q` bits. -/
theorem grind_sum_le {a Y K e q : ℕ} (h : (a * 2 ^ e + Y * 2 ^ K) * 2 ^ 131 ≤ 7 * 2 ^ (q + K + e)) :
    (2 : ℝ≥0∞)⁻¹ ^ q * ((a : ℝ≥0∞) * 2⁻¹ ^ K + Y * 2⁻¹ ^ e) ≤ 7 * 2⁻¹ ^ 131 := by
  have hX := natMul_le (c := 7) h
  push_cast at hX
  calc (2 : ℝ≥0∞)⁻¹ ^ q * ((a : ℝ≥0∞) * 2⁻¹ ^ K + Y * 2⁻¹ ^ e)
      = 2⁻¹ ^ q * ((a : ℝ≥0∞) * 2⁻¹ ^ K * (2 ^ e * 2⁻¹ ^ e) + Y * 2⁻¹ ^ e * (2 ^ K * 2⁻¹ ^ K)) := by
        rw [inv_two_pow_cancel, inv_two_pow_cancel, mul_one, mul_one]
    _ = ((a : ℝ≥0∞) * 2 ^ e + Y * 2 ^ K) * 2⁻¹ ^ (q + K + e) := by
        rw [pow_add, pow_add]
        ring
    _ ≤ _ := hX

/-- A query message's count gives its error after the grind. -/
theorem query_entry {A logN t Y : ℕ}
    (h : (A - 1) ^ t * 2 ^ 192 + Y * (2 ^ logN) ^ t ≤
      tauNum * 2 ^ Whir.queryGrindingBits * (2 ^ logN) ^ t) :
    (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
      ((((A - 1 : ℕ) : ℝ≥0∞) / ((2 ^ logN : ℕ) : ℝ≥0∞)) ^ t + (Y : ℝ≥0∞) / Fintype.card E) ≤
      pcsTau := by
  rw [← pow_mul] at h
  have e1 : (((A - 1 : ℕ) : ℝ≥0∞) / ((2 ^ logN : ℕ) : ℝ≥0∞)) ^ t =
      (((A - 1) ^ t : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (logN * t) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow,
      ← pow_mul, ENNReal.inv_pow]
  rw [e1, div_card, pcsTau]
  refine grind_sum_le ?_
  calc _ ≤ tauNum * 2 ^ Whir.queryGrindingBits * 2 ^ (logN * t) * 2 ^ 131 :=
        Nat.mul_le_mul_right _ h
    _ = 7 * 2 ^ (Whir.queryGrindingBits + logN * t + 192) := by
        rw [tauNum, pow_add, pow_add]
        ring

/-- **The fold rounds**, with the lane factor `2^(ℓ − 1)`: `(2 L + 2^(ℓ − 1) exc) / |E| ≤ τ`. -/
theorem fold_le (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    ((2 * (pcsCodes shape i).L + 2 ^ ((pcsCodes shape i).level.fold - 1) * (pcsCodes shape i).exc
      : ℕ) : ℝ≥0∞) / Fintype.card E ≤ pcsTau :=
  div_card_le_tau (level_facts h hi).2.2.2.2.1

/-- The fold rounds without the lane factor: `(2 L + exc) / |E| ≤ τ`. -/
theorem fold_one_le (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    ((2 * (pcsCodes shape i).L + (pcsCodes shape i).exc : ℕ) : ℝ≥0∞) / Fintype.card E ≤
      pcsTau := by
  refine div_card_le_tau (le_trans ?_ (level_facts h hi).2.2.2.2.1)
  have := Nat.one_le_two_pow (n := (pcsCodes shape i).level.fold - 1)
  have := Nat.mul_le_mul_right (pcsCodes shape i).exc this
  omega

/-- A valid shape has a level `0`. -/
theorem length_pos (h : shape.Valid) : 0 < (pcsLevels shape).length := by
  have := (pcsLevels_facts h).2.three_le_length
  omega

/-- **Level `0`'s batching** of the three claims: `3 L₀ / |E| ≤ τ`. -/
theorem batch0_le (h : shape.Valid) :
    ((3 * (pcsCodes shape 0).L : ℕ) : ℝ≥0∞) / Fintype.card E ≤ pcsTau :=
  div_card_le_tau (by simpa using (level_facts h (length_pos h)).2.2.2.2.2)

/-- **A level's batching** of one claim: `L / |E| ≤ τ`. -/
theorem batch_le (h : shape.Valid) (hi : i < (pcsLevels shape).length) :
    ((pcsCodes shape i).L : ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  refine div_card_le_tau (le_trans ?_ (level_facts h hi).2.2.2.2.2)
  split_ifs <;> omega

/-- The checks of a level before the last with the next one. -/
theorem next_facts (h : shape.Valid) (hi : i + 1 < (pcsLevels shape).length) :
    (pcsCodes shape (i + 1)).L * ((pcsCodes shape (i + 1)).L - 1) / 2 *
        ((pcsCodes shape i).level.logLaneLen + 1) ≤ tauNum ∧
      ((pcsCodes shape i).A - 1) ^ (pcsCodes shape i).t * 2 ^ 192 +
          ((pcsCodes shape i).t + 1) * (pcsCodes shape (i + 1)).L *
            (2 ^ (pcsCodes shape i).cert.logN) ^ (pcsCodes shape i).t ≤
        tauNum * 2 ^ Whir.queryGrindingBits *
          (2 ^ (pcsCodes shape i).cert.logN) ^ (pcsCodes shape i).t := by
  have := (codes_ok h (by omega)).2.1 hi
  simp only [nextOK, queryOK, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-- The checks of the last level. -/
theorem last_facts (h : shape.Valid) (hi : i + 1 = (pcsLevels shape).length) :
    (pcsCodes shape i).L + (pcsCodes shape i).exc ≤ tauNum ∧
      ((pcsCodes shape i).A - 1) ^ (pcsCodes shape i).t * 2 ^ 192 +
          0 * (2 ^ (pcsCodes shape i).cert.logN) ^ (pcsCodes shape i).t ≤
        tauNum * 2 ^ Whir.queryGrindingBits *
          (2 ^ (pcsCodes shape i).cert.logN) ^ (pcsCodes shape i).t := by
  have := (codes_ok h (by omega)).2.2 hi
  simp only [lastOK, queryOK, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-- **The out-of-domain point** into level `i + 1`, `logLaneLen_i` coordinates and the pad
weights: `C(L_(i+1), 2) (logLaneLen_i + 1) / |E| ≤ τ`. -/
theorem ood_le (h : shape.Valid) (hi : i + 1 < (pcsLevels shape).length) :
    (((pcsCodes shape (i + 1)).L.choose 2 * ((pcsCodes shape i).level.logLaneLen + 1) : ℕ) :
      ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  refine div_card_le_tau ?_
  rw [Nat.choose_two_right]
  exact (next_facts h hi).1

/-- The out-of-domain point with `max μ 1` coordinates' worth, `μ = logLaneLen_i`:
`C(L_(i+1), 2) max μ 1 / |E| ≤ τ`. -/
theorem ood_max_le (h : shape.Valid) (hi : i + 1 < (pcsLevels shape).length) :
    (((pcsCodes shape (i + 1)).L.choose 2 * max (pcsCodes shape i).level.logLaneLen 1 : ℕ) :
      ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  refine div_card_le_tau (le_trans (Nat.mul_le_mul_left _
    (show max (pcsCodes shape i).level.logLaneLen 1 ≤ (pcsCodes shape i).level.logLaneLen + 1 by
      omega)) ?_)
  rw [Nat.choose_two_right]
  exact (next_facts h hi).1

/-- **The queries of a level before the last, with the next batching**, after the grind:
`2^-q (((A − 1)/n)^t + (t + 1) L_(i+1) / |E|) ≤ τ`, `q = Whir.queryGrindingBits`. -/
theorem query_le (h : shape.Valid) (hi : i + 1 < (pcsLevels shape).length) :
    (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
      (((((pcsCodes shape i).A - 1 : ℕ) : ℝ≥0∞) / ((pcsCodes shape i).n : ℝ≥0∞)) ^
          (pcsCodes shape i).t +
        ((((pcsCodes shape i).t + 1) * (pcsCodes shape (i + 1)).L : ℕ) : ℝ≥0∞) /
          Fintype.card E) ≤
      pcsTau :=
  query_entry (next_facts h hi).2

/-- **The last level's queries**, after the grind: `2^-q ((A − 1)/n)^t ≤ τ`. -/
theorem query_last_le (h : shape.Valid) (hi : i + 1 = (pcsLevels shape).length) :
    (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
      ((((pcsCodes shape i).A - 1 : ℕ) : ℝ≥0∞) / ((pcsCodes shape i).n : ℝ≥0∞)) ^
        (pcsCodes shape i).t ≤ pcsTau := by
  have := query_entry (last_facts h hi).2
  rwa [Nat.cast_zero, ENNReal.zero_div, add_zero] at this

/-- **`γ*`** at the last level: `(L + exc) / |E| ≤ τ`. -/
theorem gamma_le (h : shape.Valid) (hi : i + 1 = (pcsLevels shape).length) :
    (((pcsCodes shape i).L + (pcsCodes shape i).exc : ℕ) : ℝ≥0∞) / Fintype.card E ≤ pcsTau :=
  div_card_le_tau (last_facts h hi).1

/-- A tail round: `2 / |E| ≤ τ`. -/
theorem tail_le : (2 : ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  have := div_card_le_tau (X := 2) (by norm_num [tauNum])
  rwa [Nat.cast_ofNat] at this

/-- **Level `0`'s out-of-domain points** at commit time: `C(L₀, 2) (n + 1) / |E| ≤ τ`. -/
theorem ood0_le (h : shape.Valid) :
    (((pcsCodes shape 0).L.choose 2 * (shape.n + 1) : ℕ) : ℝ≥0∞) / Fintype.card E ≤ pcsTau := by
  refine div_card_le_tau ?_
  rw [Nat.choose_two_right]
  exact (shape_facts h).2.1

/-- Level `0`'s list is at most `2^12`. -/
theorem L0_le (h : shape.Valid) : (pcsCodes shape 0).L ≤ 2 ^ 12 :=
  (shape_facts h).2.2

/-- **Level `0`'s per-query terms**, an out-of-domain collision and a non-constant fit:
`(C(L₀, 2) + L₀) / |E| ≤ 2^-167`. -/
theorem coll_fit_le (h : shape.Valid) :
    (((pcsCodes shape 0).L.choose 2 + (pcsCodes shape 0).L : ℕ) : ℝ≥0∞) / Fintype.card E ≤
      2⁻¹ ^ 167 := by
  have hL := L0_le h
  generalize (pcsCodes shape 0).L = L at hL ⊢
  have hC : L.choose 2 ≤ 2 ^ 12 * 2 ^ 12 := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hL (by omega))
  have := natMul_le (X := L.choose 2 + L) (c := 1) (b := 192) (k := 167)
    (by calc (L.choose 2 + L) * 2 ^ 167 ≤ (2 ^ 12 * 2 ^ 12 + 2 ^ 12) * 2 ^ 167 :=
            Nat.mul_le_mul_right _ (Nat.add_le_add hC hL)
          _ ≤ 1 * 2 ^ 192 := by norm_num)
  rw [div_card]
  simpa using this

/-- The target and `2^-131` make `2^-128`. -/
theorem pcsTau_add : pcsTau + 2⁻¹ ^ 131 = 2⁻¹ ^ 128 := by
  rw [pcsTau]
  calc (7 : ℝ≥0∞) * 2⁻¹ ^ 131 + 2⁻¹ ^ 131 = 2⁻¹ ^ 128 * (2 ^ 3 * 2⁻¹ ^ 3) := by ring
    _ = _ := by rw [inv_two_pow_cancel, mul_one]

end

end
end LeanPcs
