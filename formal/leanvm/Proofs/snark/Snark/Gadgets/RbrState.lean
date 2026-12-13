/-
  Snark.Gadgets.RbrState

  The invalid state of a relation: no candidate oracle puts the statement in the relation. Prover
  moves preserve it; a challenge leaves it with probability bounded through a count of bad
  challenges and a union bound over the candidates, in the form the calculus of verifier programs
  takes it.
-/

module

public import Iop.Bridges.ToCompPoly.PowerBatching
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Snark.Piop.FieldOracle

/-!
# The invalid state of a relation

A front phase's steps are a checked message or a checked challenge, each between two relations on `(statement, oracles)`. The verifier program carries the statement in its variables (the GKR state, the sumcheck's claim and point), so its invalid state after a sub-program can be stated on the step's relation: `InvalidState C R x`, no oracle `o` of the candidate set `C` has `((x, o), ()) ∈ R`. A prover message that passes its check preserves the invalid state when the check reflects the output relation (`proverMove_preserves`), and a challenge leaves it, over the candidates, with probability at most `|C|` times the fraction of bad challenges (`challenge_error_le`; for batching by powers, `batch_escape_le` from `card_badBatch_le`): the count of bad challenges that `Spec.sampleE` asks for.
-/

namespace Snark.Gadgets

open Common.Parameters OracleComp OracleSpec Iop
open scoped NNReal ENNReal

@[expose] public section

/-- **The invalid state of a relation**: no candidate oracle puts the statement in the relation. -/
def InvalidState {S : Type} {ι : Type} {O : ι → Type} (C : Set (∀ i, O i))
    (R : Set ((S × ∀ i, O i) × Unit)) (x : S) : Prop :=
  ∀ o ∈ C, ((x, o), ()) ∉ R

/-- A challenge event's probability is the fraction of the challenges in it. -/
theorem prEvent_uniform_E (p : E → Prop) [DecidablePred p] :
    Pr{let c ← $ᵗ E}[p c] =
      (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter p).card : ℝ≥0∞) := by
  rw [SampleableType.prEvent_uniformSample, div_eq_mul_inv, mul_comm]

open Classical in
/-- **The union bound over candidates**, counted, for any finite type of challenges: the
challenges bad for some of at most `L₀` candidates, each bad for at most a fraction `e` of the
challenges, are at most a fraction `L₀ · e`. -/
theorem card_exists_le {α β : Type} [Fintype α] {C : Set β} (hfin : C.Finite) {L₀ : ℕ}
    (hcard : C.ncard ≤ L₀) (P : β → α → Prop) {e : ℝ≥0∞}
    (h : ∀ q ∈ C, (Fintype.card α : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun c ↦ P q c).card : ℝ≥0∞) ≤ e) :
    (Fintype.card α : ℝ≥0∞)⁻¹ *
        ((Finset.univ.filter fun c ↦ ∃ q ∈ C, P q c).card : ℝ≥0∞) ≤ L₀ * e := by
  classical
  let s := hfin.toFinset
  have hsub : (Finset.univ.filter fun c ↦ ∃ q ∈ C, P q c) ⊆
      s.biUnion fun q ↦ Finset.univ.filter fun c ↦ P q c := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨q, hq, hp⟩ := hc
    exact Finset.mem_biUnion.mpr ⟨q, hfin.mem_toFinset.mpr hq, by simpa using hp⟩
  calc (Fintype.card α : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c ↦ ∃ q ∈ C, P q c).card : ℝ≥0∞)
      ≤ (Fintype.card α : ℝ≥0∞)⁻¹ *
          ∑ q ∈ s, ((Finset.univ.filter fun c ↦ P q c).card : ℝ≥0∞) := by
        gcongr
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ q ∈ s, (Fintype.card α : ℝ≥0∞)⁻¹ *
          ((Finset.univ.filter fun c ↦ P q c).card : ℝ≥0∞) := Finset.mul_sum _ _ _
    _ ≤ ∑ _q ∈ s, e := Finset.sum_le_sum fun q hq ↦ h q (hfin.mem_toFinset.mp hq)
    _ = s.card * e := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L₀ * e := by
        gcongr
        rw [← Set.ncard_eq_toFinset_card C hfin]
        exact_mod_cast hcard

section Say

variable {S T : Type} {ι : Type} {O : ι → Type} {M : Type} {chk : S → M → Bool} {f : S → M → T}
  {relIn : Set ((S × ∀ i, O i) × Unit)} {relOut : Set ((T × ∀ i, O i) × Unit)}

/-- **A checked message preserves the invalid state**: when a message that passes the check and
lands in the output relation comes from a statement in the input relation, a message that passes
the check carries an invalid statement to an invalid statement. -/
theorem proverMove_preserves (hrefl : ∀ (s : S) (o : ∀ i, O i) (w : Unit) (m : M), chk s m = true →
      ((f s m, o), w) ∈ relOut → ((s, o), w) ∈ relIn)
    {C : Set (∀ i, O i)} {s : S} (hpre : InvalidState C relIn s) (m : M) (hchk : chk s m = true) :
    InvalidState C relOut (f s m) := fun o ho hout ↦ hpre o ho (hrefl s o () m hchk hout)

end Say

section Draw

variable {S T : Type} {ι : Type} {O : ι → Type}
  {relIn : Set ((S × ∀ i, O i) × Unit)} {relOut : Set ((T × ∀ i, O i) × Unit)}

open Classical in
/-- **A challenge leaves the invalid state** with probability at most `L₀` times the fraction
`N / |E|` of bad challenges, over at most `L₀` candidates, when for every oracle at most `N`
challenges carry the statement from outside the input relation into the output relation. -/
theorem challenge_error_le (f : S → E → T) {N : ℕ} {s : S}
    (hN : ∀ o, Nat.card {c // ∃ w, ((s, o), w) ∉ relIn ∧ ((f s c, o), w) ∈ relOut} ≤ N)
    {C : Set (∀ i, O i)} (hfin : C.Finite) {L₀ : ℕ} (hcard : C.ncard ≤ L₀)
    (hpre : InvalidState C relIn s) :
    (Fintype.card E : ℝ≥0∞)⁻¹ *
        ((Finset.univ.filter fun c ↦ ¬ InvalidState C relOut (f s c)).card : ℝ≥0∞) ≤
      L₀ * (((N : ℝ≥0) / (Nat.card E : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hev : (Finset.univ.filter fun c ↦ ¬ InvalidState C relOut (f s c)) =
      Finset.univ.filter fun c ↦ ∃ o ∈ C, ((f s c, o), ()) ∈ relOut := by
    ext c
    simp [InvalidState]
  rw [hev]
  refine card_exists_le hfin hcard (fun o c ↦ ((f s c, o), ()) ∈ relOut) fun o ho ↦ ?_
  have hle : (Finset.univ.filter fun c ↦ ((f s c, o), ()) ∈ relOut).card ≤ N := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Finite.card_le_of_embedding (Subtype.impEmbedding _ _ fun c hc ↦
      ⟨(), hpre o ho, hc⟩)).trans (hN o)
  rw [ENNReal.coe_div (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero),
    Nat.card_eq_fintype_card, ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv, mul_comm]
  gcongr

/-- **The count of bad combiners** of batching by powers: at most `k - 1`, whenever the statement
has true values fixed before the challenge and the witness, which every bad combiner makes the
combined claim's and which differ from the claimed values. -/
theorem card_badBatch_le {F W : Type} [Field F] [Finite F] {k : ℕ} {value : S → Fin k → F}
    {out : S → F → F → T} {relIn : Set ((S × ∀ i, O i) × W)} {relOut : Set ((T × ∀ i, O i) × W)}
    (s : S) (o : ∀ i, O i)
    (h : ∃ a : Fin k → F, ∀ w ρ, ((s, o), w) ∉ relIn →
      ((out s ρ (powerBatch (value s) ρ), o), w) ∈ relOut →
        a ≠ value s ∧ powerBatch (value s) ρ = powerBatch a ρ) :
    Nat.card {ρ // ∃ w, ((s, o), w) ∉ relIn ∧
      ((out s ρ (powerBatch (value s) ρ), o), w) ∈ relOut} ≤ k - 1 := by
  have := Fintype.ofFinite F
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨a, ha⟩ := h
  by_cases hgood : ∃ ρ w, ((s, o), w) ∉ relIn ∧
      ((out s ρ (powerBatch (value s) ρ), o), w) ∈ relOut
  · obtain ⟨ρ₀, w₀, hin₀, hρ₀⟩ := hgood
    refine (Finset.card_le_card fun ρ hρ ↦ ?_).trans
      (card_false_batch_le (value s) a (Function.ne_iff.mp (ha w₀ ρ₀ hin₀ hρ₀).1.symm))
    obtain ⟨w', hw', hout⟩ := (Finset.mem_filter.mp hρ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ha w' ρ hw' hout).2⟩
  · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ρ - ⟨w', hw', hout⟩
    exact hgood ⟨ρ, w', hw', hout⟩

open Classical in
/-- **A batching challenge leaves the invalid state** with probability at most
`L₀ · (k - 1) / |E|`, over at most `L₀` candidates, under the hypothesis of `card_badBatch_le` at
every statement. -/
theorem batch_escape_le {k : ℕ} (value : S → Fin k → E) (out : S → E → E → T)
    (h : ∀ s o, ∃ a : Fin k → E, ∀ w ρ, ((s, o), w) ∉ relIn →
      ((out s ρ (powerBatch (value s) ρ), o), w) ∈ relOut →
        a ≠ value s ∧ powerBatch (value s) ρ = powerBatch a ρ)
    {C : Set (∀ i, O i)} (hfin : C.Finite) {L₀ : ℕ} (hcard : C.ncard ≤ L₀) {s : S}
    (hpre : InvalidState C relIn s) :
    (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c ↦
        ¬ InvalidState C relOut (out s c (powerBatch (value s) c))).card : ℝ≥0∞) ≤
      L₀ * ((((k - 1 : ℕ) : ℝ≥0) / (Nat.card E : ℝ≥0) : ℝ≥0) : ℝ≥0∞) :=
  challenge_error_le (fun s ρ ↦ out s ρ (powerBatch (value s) ρ))
    (fun o ↦ card_badBatch_le s o (h s o)) hfin hcard hpre

end Draw

end
end Snark.Gadgets
