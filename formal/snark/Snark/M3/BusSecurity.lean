/-
  Snark.M3.BusSecurity

  Round-by-round soundness of the bus phase's parts: the fingerprint challenges at
  `2^{μ_bus}/|E|`, the roots and the boundary values at none.
-/

module

public import Snark.M3.Bus
public import Snark.Bridges.ToArkLib.GrandProductSecurity

/-!
# Knowledge soundness of the bus phase

The soundness of the bus phase's parts besides the grand-product argument (whose parts are in `Snark.Bridges.ToArkLib.GrandProductSecurity`), from `Seam.commit` to `Seam.bus`, between the same intermediate relations as the honest prover's (`Bus.challenge_honest`, `Bus.roots_honest`, `Bus.values_honest`). The stack is the
oracle and every witness is trivial, so it is round-by-round soundness: a stack outside `Holds`
reaches `Seam.bus` only through a bad challenge. The verifier program's doom reads them
(`Snark.M3.Generic.TablePhase`):

* **The challenges `(α, β)`** (`challenge_card_le`), at `2^{μ_bus}/|E|` (Theorem 5.1 and
  Proposition `prop:pad`, `doc/leanvm/body/08-end-to-end-protocol.tex` at leanVM `3a37fb6e1`).
  The state after them is `afterChallenge`: the push and pull products agree at `(α, β)`, the
  count product is nonzero, every constraint vanishes, and the public lines and the auxiliary
  predicate hold. It asks the products to agree, not the multisets, since a collision of the
  products could be charged to no later challenge. An oracle outside `Holds` whose executed count
  cells are nonzero and that meets the clauses no challenge touches is unbalanced: its executed
  rows' two multisets differ. Each side's product is then its executed tuples' product times its
  padding leaves `1 − π_α(d)`, nonzero polynomials whatever the padding rows hold, so the two
  sides of at most `2^{μ_bus}` leaves collide at no more than `2^{μ_bus}·|E|^w` of the `|E|^{w+1}`
  challenges (`card_paddedSideProduct_collision_le`). A zero executed count cell makes the count
  product zero at every challenge (`countsNonzero_of_prod`).
* **The roots** (`roots_reflect`), at no error: a root that passes the check `R_c ≠ 0` and is
  the product of its leaves makes the count product nonzero, and one root for push and pull makes
  their products agree. This is where the check is load-bearing: a zero count is otherwise
  balanced on the bus (§6.2, `06-bus-interactions.tex`; the deployed verifier's check is
  `crates/verifier/src/bus.rs`).
* **The boundary values** (`values_reflect`), at no error: the claims of `Seam.bus` force the
  values sent to be the boundary columns' extensions, and then the forms sum to the totals
  exactly when the leaf claims hold (`sum_forms_eq_total_iff`); the zerocheck clause gives the
  riders' vanishing.

The count of bad challenges is written with `|E|` as `2^128` (`card_E`): `Nat.card E` does not compute.

Written from the specification and the protocol's relations; nothing is transcribed.
-/

namespace Snark

open LeanVM.Parameters CompPoly CMlPolynomialEval OracleComp OracleSpec LeanVM.Protocol M3.Generic
open scoped NNReal ENNReal

@[expose] public section

namespace Bus

variable {I : OracleInstance}

/-! ## The challenges -/

/-- From an oracle outside `Holds`, at most `2^{μ_bus}·|E|^w` challenges `(α, β)` lead into
`afterChallenge`: none if an executed count cell is zero (the count product is then zero) or a
clause no challenge touches fails, a collision of the two products otherwise, whatever the padding
rows hold (Proposition `prop:pad`). -/
theorem card_afterChallenge_le (h : Conditions I) (s : I.Stmt) (o : ∀ i, TheOracle I i)
    (hs : ¬ I.Holds s (theStack o)) :
    Nat.card {ab : (Fin I.w → E) × E // (((s, ab), o), ()) ∈ afterChallenge I} ≤
      2 ^ I.μBus * (2 ^ 128) ^ I.w := by
  rw [← card_E, ← Nat.card_eq_fintype_card]
  by_cases hrest : I.CountsNonzero (theStack o) ∧ I.ConstraintsVanish (theStack o) ∧
      I.PublicLinesHold s (theStack o) ∧ I.aux.full (theStack o)
  · have hb : ¬ I.Balanced (theStack o) := fun hb ↦
      hs ⟨hrest.2.1, hb, hrest.1, hrest.2.2.1, hrest.2.2.2⟩
    have hne : (I.tuples (theStack o) .push : Multiset (Vector K I.w)) ≠
        (I.tuples (theStack o) .pull : Multiset (Vector K I.w)) :=
      fun he ↦ hb (Multiset.coe_eq_coe.mp he)
    have hP : (sidePadTuples I (theStack o) .push : Multiset (Vector K I.w)).card +
        (I.tuples (theStack o) .push : Multiset (Vector K I.w)).card ≤ 2 ^ I.μBus := by
      rw [Multiset.coe_card, Multiset.coe_card, length_side (k := 0) rfl, ← blocks_total]
      exact push_fits I
    have hQ : (sidePadTuples I (theStack o) .pull : Multiset (Vector K I.w)).card +
        (I.tuples (theStack o) .pull : Multiset (Vector K I.w)).card ≤ 2 ^ I.μBus := by
      rw [Multiset.coe_card, Multiset.coe_card, length_side (k := 1) rfl]
      exact h.pull_fits
    refine (Finite.card_le_of_embedding (Subtype.impEmbedding _ _ fun ab hab ↦ ?_)).trans
      (card_paddedSideProduct_collision_le hne hP hQ)
    have hprod := hab.1
    change ∏ x : Fin (2 ^ I.μBus), (pushLeaves I ab.1 ab.2 (theStack o))[x] =
      ∏ x : Fin (2 ^ I.μBus), (pullLeaves I ab.1 ab.2 (theStack o))[x] at hprod
    rw [prod_pushLeaves, prod_pullLeaves h] at hprod
    exact hprod
  · have : IsEmpty {ab : (Fin I.w → E) × E // (((s, ab), o), ()) ∈ afterChallenge I} :=
      ⟨fun ab ↦ hrest ⟨countsNonzero_of_prod h _ _ _ ab.2.2.1, ab.2.2.2⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- The challenges' count over their number is the slot's error, `2^{μ_bus}/|E|`. -/
private theorem challenge_error_eq :
    ((2 ^ I.μBus * (2 ^ 128) ^ I.w : ℕ) : ℝ≥0) / (Nat.card ((Fin I.w → E) × E) : ℝ≥0) =
      overE (2 ^ I.μBus) := by
  rw [← card_E, ← Nat.card_eq_fintype_card]
  have hE : (Nat.card E : ℝ≥0) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero
  rw [overE, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  push_cast
  rw [mul_comm ((Nat.card E : ℝ≥0) ^ I.w) (Nat.card E : ℝ≥0),
    mul_div_mul_right _ _ (pow_ne_zero I.w hE)]

open Classical in
/-- From an oracle outside `Holds`, the challenges `(α, β)` that lead into `afterChallenge` are
at most a fraction `2^{μ_bus}/|E|` of them (Theorem 5.1). -/
theorem challenge_card_le (h : Conditions I) (s : I.Stmt) (o : ∀ i, TheOracle I i)
    (hs : ((s, o), ()) ∉ Seam.commit I) :
    (Fintype.card ((Fin I.w → E) × E) : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun ab ↦
      (((s, ab), o), ()) ∈ afterChallenge I).card : ℝ≥0∞) ≤ (overE (2 ^ I.μBus) : ℝ≥0∞) := by
  have hle : (Finset.univ.filter fun ab : (Fin I.w → E) × E ↦
      (((s, ab), o), ()) ∈ afterChallenge I).card ≤ 2 ^ I.μBus * (2 ^ 128) ^ I.w := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_afterChallenge_le h s o hs
  rw [← challenge_error_eq, ENNReal.coe_div (by
      rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero),
    Nat.card_eq_fintype_card, ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv, mul_comm]
  gcongr

/-! ## The roots -/

/-- A root that passes the check `R_c ≠ 0` and is the product of its leaves makes the count
product nonzero, and one root for push and pull makes their products agree. -/
theorem roots_reflect (h : Conditions I) (x : Data I) (o : ∀ i, TheOracle I i) (w : Unit)
    (r : E × E) (hc : decide (r.2 ≠ 0) = true)
    (hout : (((x, ![r.1, r.1, r.2]), o), w) ∈ Gkr.relIn 3 I.μBus (leaves I) (riders I)) :
    ((x, o), w) ∈ afterChallenge I := by
  cases w
  obtain ⟨hz, hroots⟩ := hout
  obtain ⟨hcons, hl, ha⟩ := (ridersZero_iff h x o).mp hz
  have h0 : r.1 = ∏ i : Fin (2 ^ I.μBus), (leaves I x o 0)[i] := hroots 0
  have h1 : r.1 = ∏ i : Fin (2 ^ I.μBus), (leaves I x o 1)[i] := hroots 1
  have h2 : r.2 = ∏ i : Fin (2 ^ I.μBus), (leaves I x o 2)[i] := hroots 2
  have hnz : r.2 ≠ 0 := of_decide_eq_true hc
  rw [h2] at hnz
  exact ⟨h0.symm.trans h1, hnz, hcons, hl, ha⟩

/-! ## The boundary values -/

/-- The boundary claims force the values sent, the forms summing to the totals then force the
leaf claims, and the zerocheck clause the riders' vanishing. -/
theorem values_reflect (h : Conditions I) (ℓ : Gkr.LayerStmt (Data I) E 3 I.μBus)
    (o : ∀ i, TheOracle I i) (w : Unit) (vals : Vector E I.busClaims)
    (_ : (fun (_ : Gkr.LayerStmt (Data I) E 3 I.μBus) (_ : Vector E I.busClaims) ↦ true) ℓ vals
      = true)
    (hout : (((ℓ.1.1, busOut h ℓ vals), o), w) ∈ Seam.bus I) :
    ((ℓ, o), w) ∈ Gkr.relOut 3 I.μBus (leaves I) (riders I) := by
  cases w
  obtain ⟨hzero, hforms, hclaims, hl, ha⟩ := hout
  have hvals : ∀ i : Fin I.busClaims, vals[i] = eval₂Mle
      (I.cols (theStack o) I.boundaryColumns[i]).values (algebraMap K E)
      (columnPoint h ℓ.2.1 i) := fun i ↦
    (hclaims ⟨I.boundaryColumns[i], columnPoint h ℓ.2.1 i, vals[i]⟩
      (by simp only [busOut, Vector.toList_ofFn, List.mem_ofFn]; exact ⟨i, rfl⟩)).symm
  refine ⟨fun k ↦ (sum_forms_eq_total_iff h k _ _ _ _ _ _ hvals).mp (hforms k),
    (riders_vanish_iff ℓ.1 o ℓ.2.1).mpr ⟨fun j hj C hC ↦ ?_, hl, ha⟩⟩
  have := hzero ⟨j, Or.inl (List.ne_nil_of_mem hC)⟩ C hC
  rwa [show (busOut h ℓ vals).point = point h ℓ.2.1 from rfl, lowPoint_point] at this

end Bus

end
end Snark
