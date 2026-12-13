/-
  Snark.Bridges.ToArkLib.SumcheckRound

  One round of a sumcheck: the prover sends the coefficients of a univariate polynomial, the
  verifier checks its weighted sum over a domain against the running claim, draws a challenge
  and carries the polynomial's value there as the next claim. Generic over the family of claims
  it reduces. Candidate for ArkLib.
-/

module

public import VCVio.OracleComp.Constructions.SampleableType
import CompPoly.Univariate.ToPoly.Impl
public import CompPoly.Univariate.Basic

/-!
# A sumcheck round

A sumcheck reduces a claim about a sum over the cube to a claim about one point, one variable at
a time. After `j` rounds the statement is the public data, the `j` challenges drawn so far and
the running claim (`Stmt`); a `Family` says what the claim should be at every stage (`claim`),
which polynomial the honest prover sends (`poly`), the weighted domain the verifier sums the
polynomial over (`weight`), and a side condition on the context and the challenges (`inv`), which
a protocol uses to carry facts the round does not touch. Two domains give the two usual rounds:

* *plain*: the points `0, 1` with unit weights; the message is the round polynomial itself;
* *normalized* (`normalizedWeights`): the points `0, 1` with the weights `1 - r_j, r_j`, for a
  sum `Σ_x eq(r, x) g(x)`; the message is the cofactor of the equality factor, the running claim
  leaves out the equality factor of the coordinates already bound, and the final claim is `g` at
  the challenges, with no equality factor.

A round message is the `d + 1` coefficients of a polynomial of degree at most `d`, low degree
first (`Message`), read whole; `evaluate` is its value at a point,
and `ofCPolynomial` reads the coefficients off a computable polynomial of that degree. The
degree bound is the length of the message: a prover cannot send more coefficients.

The round from stage `j` to stage `j + 1` records the prover's polynomial in the statement (`MidStmt`), rejects unless its weighted sum over the domain is the running claim (`check`), draws the challenge, and carries the polynomial's value there as the next claim (`next`). The relations are `rel Φ j`: the invariant holds and the running claim is the family's; with the polynomial recorded, `relMid Φ j` adds that it is the honest one. Completeness needs the family to be honest (`Family.Honest`, `drawChallenge_honest`): the honest polynomial passes the check and evaluates to the next claim (`Family.Consistent`), and the invariant survives every challenge. Soundness needs it consistent and sound (`Family.Sound`: a challenge restores a broken invariant at `d` values at most): a recorded polynomial that passes the check at a wrong claim is not the honest one, and two polynomials of degree `d` agree at `d` points at most (`card_filter_evaluate_eq_le`), so at most `d` challenges are bad (`card_badChallenge_le`). The oracles and the witness are passed through untouched.

ArkLib's computable sumcheck (`Sumcheck.Impl.Representation.Message`, a polynomial with a
degree bound queried by evaluation) sums its message over a unit-weight domain and is not an
oracle reduction; this round sends coefficients, as a verifier reading them off a wire does, and
weights the domain.
-/

namespace Snark

open CompPoly OracleComp OracleSpec
open scoped NNReal

@[expose] public section

/-- The values satisfying `p`, counted as a subtype, are those of the filtered universe: errors
count bad challenges with `Nat.card`, which needs no `Fintype` instance, and proofs count them
with `Finset`. -/
theorem natCard_subtype_eq_card_filter {α : Type} [Fintype α]
    (p : α → Prop) [DecidablePred p] : Nat.card {a // p a} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

namespace SumcheckRound

section Data

variable {F : Type} [Field F] {X : Type} {ι : Type} {O : ι → Type} {W : Type}

/-! ## Messages: the coefficients of a polynomial -/

/-- A round message: the `d + 1` coefficients of a polynomial of degree at most `d`, low degree
first. -/
abbrev Message (F : Type) (d : ℕ) : Type := Vector F (d + 1)

/-- The value of a message at a point, `Σ_i q_i · x^i`. -/
def evaluate (d : ℕ) (q : Message F d) (x : F) : F := ∑ i : Fin (d + 1), q[i] * x ^ (i : ℕ)

/-- The coefficients of a computable polynomial, as a message. -/
def ofCPolynomial (d : ℕ) (p : CPolynomial F) : Message F d := Vector.ofFn fun i ↦ p.coeff i

/-- On a polynomial of degree at most `d`, the message evaluates as the polynomial. -/
theorem evaluate_ofCPolynomial [BEq F] [LawfulBEq F] (d : ℕ) (p : CPolynomial F)
    (hp : p.degree ≤ (d : WithBot ℕ)) (x : F) : evaluate d (ofCPolynomial d p) x = p.eval x := by
  rw [CPolynomial.eval_toPoly, CPolynomial.degree_toPoly] at *
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hp)),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ofCPolynomial, Fin.getElem_fin, Vector.getElem_ofFn, CPolynomial.coeff_toPoly]

/-- The verifier's domain: points with weights. Unit weights on `0, 1` are the plain sumcheck;
`1 - r_j, r_j` on `0, 1` keep an `eq(r, ·)` factor outside the polynomial. -/
abbrev WeightedDomain (F : Type) : Type := List (F × F)

/-- The weighted sum of a message over the domain. -/
def weightedSum (d : ℕ) (dom : WeightedDomain F) (q : Message F d) : F :=
  (dom.map fun p ↦ p.2 * evaluate d q p.1).sum

/-! ## Families of claims -/

/-- What a round reads: the public data, the oracles' contents and the witness. -/
abbrev Ctx (X : Type) {ι : Type} (O : ι → Type) (W : Type) : Type := (X × ∀ i, O i) × W

/-- The honest polynomials: at every stage, from the context and the challenges so far. -/
abbrev Polys (F X : Type) {ι : Type} (O : ι → Type) (W : Type) (d : ℕ) : Type :=
  Ctx X O W → (j : ℕ) → Vector F j → Message F d

/-- The verifier's weighted domain, per stage. -/
abbrev Weights (F X : Type) : Type := X → ℕ → WeightedDomain F

/-- The domain of the normalized round against the point `pt x`: at stage `j`, the points `0, 1`
with the weights `1 - r_j, r_j` (`1 + r_j, r_j` in characteristic two), the check a cofactor of
`eq(r, ·)` meets; past the point, no domain. -/
def normalizedWeights {m : ℕ} (pt : X → Vector F m) : Weights F X :=
  fun x j ↦ if h : j < m then [(0, 1 - (pt x)[j]), (1, (pt x)[j])] else []

/-- A family of claims to reduce, one stage per number of challenges drawn. -/
structure Family (F X : Type) [Field F] {ι : Type} (O : ι → Type) (W : Type) (d : ℕ) where
  /-- The true claim at stage `j`, given the challenges so far. -/
  claim : Ctx X O W → (j : ℕ) → Vector F j → F
  /-- The honest round polynomial at stage `j`. -/
  poly : Polys F X O W d
  /-- The verifier's weighted domain at stage `j`. -/
  weight : Weights F X
  /-- The side invariant on the challenges. -/
  inv : Ctx X O W → (j : ℕ) → Vector F j → Prop

variable {d : ℕ}

/-- The statement at stage `j`: the public data, the challenges so far, the running claim. -/
abbrev Stmt (X F : Type) (j : ℕ) : Type := X × (Vector F j × F)

/-- The statement between a round's message and its challenge: the stage's statement and the
polynomial received. -/
abbrev MidStmt (X F : Type) (j d : ℕ) : Type := Stmt X F j × Message F d

/-- The context of a stage's input. -/
abbrev ctxOf {j : ℕ} (p : (Stmt X F j × ∀ i, O i) × W) : Ctx X O W := ((p.1.1.1, p.1.2), p.2)

/-- The relation at stage `j`: the invariant holds of the challenges, and the running claim is
the family's. -/
def rel (Φ : Family F X O W d) (j : ℕ) : Set ((Stmt X F j × ∀ i, O i) × W) :=
  {p | Φ.inv (ctxOf p) j p.1.1.2.1 ∧ p.1.1.2.2 = Φ.claim (ctxOf p) j p.1.1.2.1}

instance [DecidableEq F] (Φ : Family F X O W d) [∀ ctx j c, Decidable (Φ.inv ctx j c)] (j : ℕ)
    (p : (Stmt X F j × ∀ i, O i) × W) : Decidable (p ∈ rel Φ j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The relation between a round's message and its challenge: the stage's relation, and the
polynomial received is the honest one. -/
def relMid (Φ : Family F X O W d) (j : ℕ) : Set ((MidStmt X F j d × ∀ i, O i) × W) :=
  {p | ((p.1.1.1, p.1.2), p.2) ∈ rel Φ j ∧
    p.1.1.2 = Φ.poly (ctxOf ((p.1.1.1, p.1.2), p.2)) j p.1.1.1.2.1}

/-- A consistent family, up to stage `m`: the honest polynomial passes the check and evaluates
to the next claim. What knowledge soundness needs of the honest polynomials. -/
structure Family.Consistent (Φ : Family F X O W d) (m : ℕ) : Prop where
  /-- The honest polynomial's weighted sum over the domain is the claim. -/
  check : ∀ ctx j (c : Vector F j), j < m →
    weightedSum d (Φ.weight ctx.1.1 j) (Φ.poly ctx j c) = Φ.claim ctx j c
  /-- The honest polynomial's value at the challenge is the next claim. -/
  next : ∀ ctx j (c : Vector F j) (x : F), j < m →
    evaluate d (Φ.poly ctx j c) x = Φ.claim ctx (j + 1) (c.push x)

/-- An honest family, up to stage `m`: consistent, and the invariant survives every
challenge. What completeness needs. -/
structure Family.Honest (Φ : Family F X O W d) (m : ℕ) : Prop extends Family.Consistent Φ m where
  /-- The invariant survives a challenge. -/
  inv_push : ∀ ctx j (c : Vector F j) (x : F), j < m → Φ.inv ctx j c → Φ.inv ctx (j + 1) (c.push x)

/-- A sound family over a finite field, up to stage `m`: a challenge restores a broken invariant
at `d` values at most. What knowledge soundness needs of the invariant. -/
def Family.Sound [Finite F] (Φ : Family F X O W d) (m : ℕ) : Prop :=
  ∀ ctx j (c : Vector F j), j < m → ¬ Φ.inv ctx j c →
    Nat.card {x // Φ.inv ctx (j + 1) (c.push x)} ≤ d

/-- Two distinct messages take the same value at `d` points at most: their difference is a
nonzero polynomial of degree at most `d`. -/
theorem card_filter_evaluate_eq_le [Fintype F] [DecidableEq F] (q q' : Message F d)
    (hne : q ≠ q') :
    (Finset.univ.filter fun x ↦ evaluate d q x = evaluate d q' x).card ≤ d := by
  let p : Polynomial F := ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (q[i] - q'[i])
  have hcoeff : ∀ i : Fin (d + 1), p.coeff i = q[i] - q'[i] := fun i ↦ by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Finsupp.single_apply, ite_eq_right fun h ↦ hji (Fin.ext h)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hp0 : p ≠ 0 := by
    intro hp
    apply hne
    ext i hi
    have := hcoeff ⟨i, hi⟩
    rw [hp, Polynomial.coeff_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have hdeg : p.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)
  have heval : ∀ x : F, p.eval x = evaluate d q x - evaluate d q' x := fun x ↦ by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, evaluate,
      ← Finset.sum_sub_distrib, sub_mul]
  refine (Polynomial.card_le_degree_of_subset_roots (p := p) ?_).trans hdeg
  intro x hx
  rw [Finset.mem_val, Finset.mem_filter] at hx
  rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, heval, hx.2, sub_self]

/-! ## The round -/

variable (j : ℕ)

/-- The next statement: the challenge appended, the claim replaced by the value `v` of the
polynomial at the challenge. -/
def next (s : Stmt X F j) (v c : F) : Stmt X F (j + 1) := (s.1, (s.2.1.push c, v))

variable [DecidableEq F] (wt : Weights F X)

/-- The verifier's check: the weighted sum of the polynomial over the domain is the running
claim. -/
def check (s : Stmt X F j) (q : Message F d) : Bool :=
  decide (weightedSum d (wt s.1 j) q = s.2.2)

/-- On an honest family, the recorded polynomial passes the check and the next statement is at
stage `j + 1`, at every challenge. -/
theorem drawChallenge_honest (Φ : Family F X O W d) {m : ℕ} (H : Φ.Honest m) (hj : j < m)
    (p : MidStmt X F j d) (o : ∀ i, O i) (w : W) (h : ((p, o), w) ∈ relMid Φ j) :
    check j Φ.weight p.1 p.2 = true ∧
      ∀ c, ((next j p.1 (evaluate d p.2 c) c, o), w) ∈ rel Φ (j + 1) := by
  obtain ⟨⟨hinv, hclaim⟩, hq⟩ := h
  refine ⟨?_, fun c ↦ ⟨H.inv_push _ j _ c hj hinv, ?_⟩⟩
  · show check j Φ.weight p.1 p.2 = true
    rw [check, decide_eq_true_eq, hq, hclaim]
    exact H.check _ j _ hj
  · show evaluate d p.2 c = Φ.claim _ (j + 1) (p.1.2.1.push c)
    rw [hq]
    exact H.next _ j _ c hj

variable [Finite F] [Subsingleton W]

/-- From a recorded polynomial that passes the check, a challenge lands in the next relation
while the stage's relation failed at `d` values at most: if the invariant failed, by the family's
soundness; otherwise the polynomial is not the honest one, since the honest one sums to the
honest claim and the running claim differs or the polynomial does, and two distinct polynomials
agree at `d` points at most. The round carries no witness. -/
theorem card_badChallenge_le (Φ : Family F X O W d) {m : ℕ} (H : Φ.Consistent m) (S : Φ.Sound m)
    (hj : j < m) (p : MidStmt X F j d) (o : ∀ i, O i) (hc : check j Φ.weight p.1 p.2 = true) :
    Nat.card {x // ∃ w, ((p, o), w) ∉ relMid Φ j ∧
      ((next j p.1 (evaluate d p.2 x) x, o), w) ∈ rel Φ (j + 1)} ≤ d := by
  have := Fintype.ofFinite F
  classical
  rw [natCard_subtype_eq_card_filter]
  by_cases hW : Nonempty W
  · obtain ⟨w⟩ := hW
    obtain ⟨s, q⟩ := p
    have hbad : ∀ x, (∃ w', ((((s, q), o), w') ∉ relMid Φ j ∧
        ((next j (s, q).1 (evaluate d (s, q).2 x) x, o), w') ∈ rel Φ (j + 1))) ↔
        ((((s, q), o), w) ∉ relMid Φ j ∧
          ((next j s (evaluate d q x) x, o), w) ∈ rel Φ (j + 1)) := by
      intro x
      constructor
      · rintro ⟨w', h₁, h₂⟩
        rw [Subsingleton.elim w' w] at h₁ h₂
        exact ⟨h₁, h₂⟩
      · exact fun h ↦ ⟨w, h⟩
    simp only [hbad]
    rw [check, decide_eq_true_eq] at hc
    by_cases hinv : Φ.inv ((s.1, o), w) j s.2.1
    · by_cases hqh : q = Φ.poly ((s.1, o), w) j s.2.1
      · -- The honest polynomial passing the check at the running claim: the stage's relation
        -- holds, so no challenge is bad.
        refine le_trans (le_of_eq ?_) (Nat.zero_le d)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro x _ ⟨hmid, -⟩
        refine hmid ⟨⟨hinv, ?_⟩, hqh⟩
        show s.2.2 = Φ.claim ((s.1, o), w) j s.2.1
        rw [← H.check ((s.1, o), w) j s.2.1 hj, ← hqh]
        exact hc.symm
      · -- Another polynomial: bad challenges are where it agrees with the honest one.
        refine (Finset.card_le_card fun x hx ↦ ?_).trans
          (card_filter_evaluate_eq_le q (Φ.poly ((s.1, o), w) j s.2.1) hqh)
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hnext : evaluate d q x = Φ.claim ((s.1, o), w) (j + 1) (s.2.1.push x) := hx.2.2.2
        rw [hnext, H.next ((s.1, o), w) j s.2.1 x hj]
    · -- The invariant fails: a bad challenge restores it.
      refine (Finset.card_le_card fun x hx ↦ ?_).trans
        ((natCard_subtype_eq_card_filter _).symm.trans_le
          (S ((s.1, o), w) j s.2.1 hj hinv))
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2.2.1⟩
  · refine le_trans (le_of_eq ?_) (Nat.zero_le d)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x _ ⟨w, -⟩
    exact hW ⟨w⟩

end Data

end SumcheckRound

end
end Snark
