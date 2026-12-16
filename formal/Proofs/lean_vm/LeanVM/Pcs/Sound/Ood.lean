module

public import LeanVM.Protocol.Whir.Sound.Sumcheck
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import ToMathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# The out-of-domain step with the pad

ZOOK (ePrint 2026/391) Lemma 9.4, for leanPCS's code switch: the next level's message is
`(F, pad)`, `F` on `μ` cell bits and the pad `r_ood` of `p` cells, and the verifier samples the
point `o` and the pad weights `β` together, then reads `Σ_e eq(o, e) F_e + ⟨β, pad⟩`
(`oodPadValue`). As a polynomial in `(o, β)` it has total degree at most `max μ 1`, and two
distinct messages give distinct polynomials, so by Schwartz-Zippel they agree at at most
`max μ 1 · |E|^(μ + p - 1)` of the `|E|^(μ + p)` samples (`card_oodPad_eq_le`). Over a list of
`L` members, at most `C(L, 2) max μ 1 |E|^(μ + p - 1)` samples let two members with distinct
messages agree (`card_oodPadEsc_le`): probability `C(L, 2) max μ 1 / |E|`.

`eqB o e` is the Lagrange weight `Π_b (e_b ? o_b : 1 - o_b)`; the verifier's `eqEval` at a cube
point is it (`eqEval_bitsL`).
-/

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Whir.Sound Finset

@[expose] public section

/-- The Lagrange weight `eq(o, e) = Π_b (e_b ? o_b : 1 - o_b)` of the cube point `e`. -/
def eqB {μ : ℕ} (o : Fin μ → E) (e : Fin μ → Bool) : E :=
  ∏ b, if e b then o b else 1 - o b

/-- The out-of-domain value of `(F, pad)` at the point `o` with pad weights `β`:
`Σ_e eq(o, e) F_e + Σ_j β_j pad_j`. -/
def oodPadValue {μ p : ℕ} (F : (Fin μ → Bool) → E) (pad : Fin p → E) (o : Fin μ → E)
    (β : Fin p → E) : E :=
  ∑ e, eqB o e * F e + ∑ j, β j * pad j

/-- **Schwartz-Zippel for the out-of-domain value with the pad.** Two distinct messages `(F, pad)`
and `(F', pad')` have equal values at at most `max μ 1 · |E|^(μ + p - 1)` samples `(o, β)`. -/
theorem card_oodPad_eq_le {μ p : ℕ} {F F' : (Fin μ → Bool) → E} {pad pad' : Fin p → E}
    (hne : (F, pad) ≠ (F', pad')) :
    (univ.filter fun ob : (Fin μ → E) × (Fin p → E) ↦
        oodPadValue F pad ob.1 ob.2 = oodPadValue F' pad' ob.1 ob.2).card ≤
      max μ 1 * Fintype.card E ^ (μ + p - 1) := by
  sorry

open Classical in
/-- **A collision over a list**: if any two distinct keys agree at at most `N` samples, at most
`C(|L|, 2) N` samples let two members of `L` with distinct keys agree. -/
theorem card_collision_le {X K Z Y : Type*} [Fintype Z] (L : Finset X)
    (key : X → K) (val : K → Z → Y) {N : ℕ}
    (h : ∀ k k', k ≠ k' → (univ.filter fun z ↦ val k z = val k' z).card ≤ N) :
    (univ.filter fun z ↦ ∃ U ∈ L, ∃ U' ∈ L, key U ≠ key U' ∧ val (key U) z = val (key U') z).card ≤
      L.card.choose 2 * N := by
  sorry

open Classical in
/-- **The out-of-domain step with the pad** (ZOOK Lemma 9.4, count form). For a list `L` whose
members decode to next-level messages `dec U = (F, pad)`, at most
`C(|L|, 2) max μ 1 |E|^(μ + p - 1)` samples `(o, β)` let two members with distinct messages have
equal out-of-domain values. -/
theorem card_oodPadEsc_le {X : Type*} {μ p : ℕ} (L : Finset X)
    (dec : X → ((Fin μ → Bool) → E) × (Fin p → E)) :
    (univ.filter fun ob : (Fin μ → E) × (Fin p → E) ↦ ∃ U ∈ L, ∃ U' ∈ L, dec U ≠ dec U' ∧
        oodPadValue (dec U).1 (dec U).2 ob.1 ob.2 =
          oodPadValue (dec U').1 (dec U').2 ob.1 ob.2).card ≤
      L.card.choose 2 * (max μ 1 * Fintype.card E ^ (μ + p - 1)) := by
  sorry

end
end LeanPcs
