import LeanVM.Protocol.ToArkLib.Whir.Counting
import Mathlib.Algebra.Field.ZMod
import LeanVM.Protocol.ToArkLib.Whir.Interleaved
import LeanVM.Protocol.ToArkLib.Whir.Johnson
import LeanVM.Protocol.ToArkLib.Whir.JohnsonCount
import LeanVM.Protocol.ToArkLib.Whir.Ood

-- tests/LeanVMTests/Protocol/Whir/Counting.lean
section

/-!
# Counting controls

* Two queries into `Fin 3` landing in a two-element set: `2² = 4` of the `9` query vectors.
* The discrepancy `(1, -1)` batches to `1 - λ`, zero at the single value `λ = 1 = J - 1`.
* `x²` and `1` agree at `x = ±1`: two points, attaining the bound `2`.

**Negative controls.** The zero discrepancy batches to zero at all `5` challenges, beyond
`J - 1 = 1`; equal coefficient vectors agree at all `5` points, beyond `2`. The nonvanishing and
distinctness hypotheses carry the bounds.
-/

namespace LeanVMTests.Protocol.Whir

open LeanVM.Protocol.Whir Finset

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

#guard (univ.filter fun x : Fin 2 → Fin 3 ↦ ∀ q, x q ∈ ({0, 1} : Finset (Fin 3))).card = 4

example : (univ.filter fun x : Fin 2 → Fin 3 ↦ ∀ q, x q ∈ ({0, 1} : Finset (Fin 3))).card =
    2 ^ 2 := by
  rw [card_forall_mem_fin]
  rfl

#guard (univ.filter fun l : ZMod 5 ↦
  ∑ t : Fin 2, (![1, -1] : Fin 2 → ZMod 5) t * l ^ t.val = 0).card = 1

example : (univ.filter fun l : ZMod 5 ↦
    ∑ t : Fin 2, (![1, -1] : Fin 2 → ZMod 5) t * l ^ t.val = 0).card ≤ 2 - 1 :=
  card_powerBatch_eq_zero_le _ ⟨0, by decide⟩

-- Negative control: the zero discrepancy vanishes at every challenge.
#guard (univ.filter fun l : ZMod 5 ↦
  ∑ t : Fin 2, (0 : Fin 2 → ZMod 5) t * l ^ t.val = 0).card = 5

#guard (univ.filter fun x : ZMod 5 ↦
  (![0, 0, 1] : Fin 3 → ZMod 5) 0 + x * ((![0, 0, 1] : Fin 3 → ZMod 5) 1 +
    x * (![0, 0, 1] : Fin 3 → ZMod 5) 2) =
  (![1, 0, 0] : Fin 3 → ZMod 5) 0 + x * ((![1, 0, 0] : Fin 3 → ZMod 5) 1 +
    x * (![1, 0, 0] : Fin 3 → ZMod 5) 2)).card = 2

example : (univ.filter fun x : ZMod 5 ↦
    (![0, 0, 1] : Fin 3 → ZMod 5) 0 + x * ((![0, 0, 1] : Fin 3 → ZMod 5) 1 +
      x * (![0, 0, 1] : Fin 3 → ZMod 5) 2) =
    (![1, 0, 0] : Fin 3 → ZMod 5) 0 + x * ((![1, 0, 0] : Fin 3 → ZMod 5) 1 +
      x * (![1, 0, 0] : Fin 3 → ZMod 5) 2)).card ≤ 2 :=
  card_quadratic_eq_le _ _ (by decide)

-- Negative control: equal quadratics agree everywhere.
#guard (univ.filter fun x : ZMod 5 ↦
  (![0, 0, 1] : Fin 3 → ZMod 5) 0 + x * ((![0, 0, 1] : Fin 3 → ZMod 5) 1 +
    x * (![0, 0, 1] : Fin 3 → ZMod 5) 2) =
  (![0, 0, 1] : Fin 3 → ZMod 5) 0 + x * ((![0, 0, 1] : Fin 3 → ZMod 5) 1 +
    x * (![0, 0, 1] : Fin 3 → ZMod 5) 2)).card = 5

/-- The union bound over a two-member list, each member with at most one bad challenge. -/
example (bad : Fin 2 → ZMod 5 → Prop) [∀ U, DecidablePred (bad U)]
    [DecidablePred fun s ↦ ∃ U ∈ (univ : Finset (Fin 2)), bad U s]
    (h : ∀ U ∈ (univ : Finset (Fin 2)), (univ.filter (bad U)).card ≤ 1) :
    (univ.filter fun s ↦ ∃ U ∈ (univ : Finset (Fin 2)), bad U s).card ≤ 2 := by
  simpa using card_filter_exists_le univ bad h

end LeanVMTests.Protocol.Whir

end

-- tests/LeanVMTests/Protocol/Whir/Interleaved.lean
section

/-!
# Interleaved words and lists

A two-row word on three points of `ZMod 5`, against the code of polynomials of degree below `2`
(lines). The interleaved codeword with rows `X + 1` and `0` agrees with it on the two first
coordinates, so it is in the list at threshold `2` and not at threshold `3`.

Negative control for the uniqueness threshold: the lines `X` and `2X` are distinct codewords
agreeing at one point, so `eq_of_mem_code_of_agreeOn` fails with `k - 1 = 1` agreements in
place of `k = 2`.
-/

namespace LeanVMTests.Protocol.Whir

open LeanVM.Protocol.Whir Polynomial

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Three evaluation points `0, 1, 2` of `ZMod 5`. -/
private def dom3 : Fin 3 ↪ ZMod 5 := ⟨![0, 1, 2], by decide⟩

private def word : Fin 2 → Fin 3 → ZMod 5 := ![![1, 2, 3], ![0, 0, 4]]
private def cw : Fin 2 → Fin 3 → ZMod 5 := ![![1, 2, 3], ![0, 0, 0]]

#guard (agreeSet word cw).card = 2
#guard decide (∀ x, x ∈ agreeSet word cw ↔ x.val < 2)

private theorem cw_isInterleavedCodeword :
    IsInterleavedCodeword (ReedSolomon.code dom3 2) cw := by
  intro r
  fin_cases r
  · refine ReedSolomon.mem_code_iff_eval.mpr ⟨X + C 1, ?_, fun x ↦ ?_⟩
    · rw [degree_X_add_C]; decide
    · fin_cases x <;> simp [dom3, cw] <;> decide
  · have h0 : cw 1 = 0 := by funext x; fin_cases x <;> rfl
    exact h0 ▸ (ReedSolomon.code dom3 2).zero_mem

/-- The codeword is in the list at threshold `2`. -/
example : cw ∈ iList (ReedSolomon.code dom3 2) 2 word := by
  rw [mem_iList, isClose_iff_le_card_agreeSet]
  exact ⟨cw_isInterleavedCodeword, by decide⟩

/-- It is not in the list at threshold `3`: the words differ at the last coordinate. -/
example : cw ∉ iList (ReedSolomon.code dom3 2) 3 word := by
  rw [mem_iList, isClose_iff_le_card_agreeSet]
  exact fun h ↦ absurd h.2 (by decide)

/-- The relative-radius list at `γ = 1/3` asks for `2` agreements out of `3`. -/
example : radiusThreshold 3 (1 / 3) = 2 := by
  rw [radiusThreshold, show (1 - (1 / 3 : ℝ)) * (3 : ℕ) = 2 by norm_num]
  exact Nat.ceil_natCast 2

/-- Uniqueness of lines on two points, and its interleaved form. -/
example (U V : Fin 2 → Fin 3 → ZMod 5) (hU : IsInterleavedCodeword (ReedSolomon.code dom3 2) U)
    (hV : IsInterleavedCodeword (ReedSolomon.code dom3 2) V)
    (h : AgreeOn U V {0, 1}) : U = V :=
  eq_of_isInterleavedCodeword_of_agreeOn dom3 hU hV _ (by decide) h

/-- **Negative control.** One agreement does not determine a line. -/
example : ¬ ∀ u ∈ ReedSolomon.code dom3 2, ∀ v ∈ ReedSolomon.code dom3 2,
    ∀ S : Finset (Fin 3), 1 ≤ S.card → (∀ x ∈ S, u x = v x) → u = v := by
  intro h
  have hX : (fun x ↦ dom3 x) ∈ ReedSolomon.code dom3 2 :=
    ReedSolomon.mem_code_iff_eval.mpr ⟨X, by rw [degree_X]; decide, fun x ↦ by simp⟩
  have h2X : (fun x ↦ 2 * dom3 x) ∈ ReedSolomon.code dom3 2 :=
    ReedSolomon.mem_code_iff_eval.mpr ⟨C 2 * X, by
      rw [degree_C_mul_X (by decide)]; decide, fun x ↦ by simp⟩
  have := congrFun (h _ hX _ h2X {0} (by decide) (by simp [dom3])) 1
  revert this
  decide

end LeanVMTests.Protocol.Whir

end

-- tests/LeanVMTests/Protocol/Whir/Johnson.lean
section

/-!
# Johnson bound controls

* The two disjoint pairs `{0,1}, {2,3}` of `Fin 4` attain the integer bound
  `jl 4 2 0 = 4·2 / 4 = 2`.
* On four points of `ZMod 5` with `D = 1` (lines) and `η = 1/4`, `ρ₋ = 1/4`, ArkLib's Johnson
  threshold is `⌈(1/2 + 1/4) 4⌉₊ = 3` and every list has at most `1 / (2 · 1/4 · 1/2) = 4`
  members.
* **Negative control.** Without the pairwise agreement hypothesis the bound fails: five copies
  of the whole of `Fin 4` each have `(√(1/4) + 1/4) · 4 = 3` points, and `5 > 4`.
-/

namespace LeanVMTests.Protocol.Whir

open LeanVM.Protocol.Whir Finset ReedSolomon.HiddenDerivative

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private def pairs : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]

example : (univ : Finset (Fin 2)).card ≤ jl (Fintype.card (Fin 4)) 2 0 :=
  card_le_jl (univ : Finset (Fin 2)) pairs 2 0 (by decide) (by decide) (by simp)

#guard jl 4 2 0 = 2

private theorem sqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Four evaluation points of `ZMod 5`. -/
private def dom4 : Fin 4 ↪ ZMod 5 := ⟨![0, 1, 2, 3], by decide⟩

/-- **Interleaved Reed-Solomon instance.** Lines on four points, `η = 1/4`: at most four list
members at ArkLib's Johnson threshold, which is `3`. -/
example (O : Fin 2 → Fin 4 → ZMod 5) :
    ((iList (ReedSolomon.code dom4 2) ⌈johnsonAgreement 4 1 (1 / 4) * 4⌉₊ O).card : ℝ) ≤ 4 := by
  have h := card_iList_johnsonAgreement_le dom4 (D := 1) (η := 1 / 4) (by decide) (by decide)
    (by norm_num) O
  have hρ : johnsonRhoMinus 4 1 = 1 / 4 := by norm_num [johnsonRhoMinus]
  rw [hρ, sqrt_quarter] at h
  refine h.trans (le_of_eq ?_)
  norm_num

example : ⌈johnsonAgreement 4 1 (1 / 4) * 4⌉₊ = 3 := by
  have : johnsonAgreement 4 1 (1 / 4) * 4 = 3 := by
    rw [johnsonAgreement, johnsonRhoMinus, show ((1 : ℕ) : ℝ) / (4 : ℕ) = 1 / 4 by norm_num,
      sqrt_quarter]
    norm_num
  rw [this]
  exact Nat.ceil_natCast 3

/-- **Negative control.** Dropping the pairwise agreement hypothesis breaks the bound. -/
example : ¬ ∀ (L : Finset (Fin 5)) (T : Fin 5 → Finset (Fin 4)),
    (∀ b ∈ L, (√(1 / 4 : ℝ) + 1 / 4) * Fintype.card (Fin 4) ≤ (T b).card) →
    (L.card : ℝ) ≤ 1 / (2 * (1 / 4) * √(1 / 4 : ℝ)) := by
  intro h
  have := h univ (fun _ ↦ univ) fun b _ ↦ by rw [sqrt_quarter]; norm_num
  rw [sqrt_quarter] at this
  norm_num at this

end LeanVMTests.Protocol.Whir

end

-- tests/LeanVMTests/Protocol/Whir/Ood.lean
section

/-!
# Out-of-domain separation controls

The tables of `0` and of `x₀ x₁` on two variables over `ZMod 5` have equal extensions at the
`9` points with `x₀ = 0` or `x₁ = 0`, within the bound `κ |F|^(κ-1) = 2 · 5 = 10`. The tables of
`0` and `x₀` on one variable meet at the single point `0`, attaining the bound `1 · 5⁰ = 1`.
A three-table list collides at at most `C(3, 2) · 10 = 30` of the `25` points.

**Negative control.** Equal tables agree at all `25` points, beyond `10`: the distinctness
hypothesis of `card_evalMle_eq_le` is load-bearing.
-/

namespace LeanVMTests.Protocol.Whir

open LeanVM.Protocol.Whir Finset CompPoly CMlPolynomialEval

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private def zero2 : CMlPolynomialEval (ZMod 5) 2 := #v[0, 0, 0, 0]
private def prod2 : CMlPolynomialEval (ZMod 5) 2 := #v[0, 0, 0, 1]
private def x0 : CMlPolynomialEval (ZMod 5) 2 := #v[0, 1, 0, 1]

#guard (univ.filter fun z : Vector (ZMod 5) 2 ↦ evalMle zero2 z = evalMle prod2 z).card = 9
#guard (univ.filter fun z : Vector (ZMod 5) 1 ↦
  evalMle (#v[0, 0] : CMlPolynomialEval (ZMod 5) 1) z = evalMle #v[0, 1] z).card = 1
#guard (univ.filter fun z : Vector (ZMod 5) 2 ↦
  ∃ g ∈ ({zero2, prod2, x0} : Finset (CMlPolynomialEval (ZMod 5) 2)),
    ∃ g' ∈ ({zero2, prod2, x0} : Finset (CMlPolynomialEval (ZMod 5) 2)),
      g ≠ g' ∧ evalMle g z = evalMle g' z).card = 13
-- Negative control: equal tables meet everywhere.
#guard (univ.filter fun z : Vector (ZMod 5) 2 ↦ evalMle prod2 z = evalMle prod2 z).card = 25

example : (univ.filter fun z : Vector (ZMod 5) 2 ↦ evalMle zero2 z = evalMle prod2 z).card ≤
    2 * Fintype.card (ZMod 5) ^ (2 - 1) :=
  card_evalMle_eq_le fun h ↦ by
    have := congrArg (·[3]) h
    simp [zero2, prod2] at this

example (L : Finset (CMlPolynomialEval (ZMod 5) 2)) :
    (univ.filter fun z : Vector (ZMod 5) 2 ↦
      ∃ g ∈ L, ∃ g' ∈ L, g ≠ g' ∧ evalMle g z = evalMle g' z).card ≤
    L.card.choose 2 * (2 * Fintype.card (ZMod 5) ^ (2 - 1)) :=
  card_ood_collision_le L

/-- **Negative control.** Without distinctness the Schwartz-Zippel count fails. -/
example : ¬ ∀ g g' : CMlPolynomialEval (ZMod 5) 2,
    (univ.filter fun z : Vector (ZMod 5) 2 ↦ evalMle g z = evalMle g' z).card ≤
      2 * Fintype.card (ZMod 5) ^ (2 - 1) := by
  intro h
  have h1 := h prod2 prod2
  have hall : (univ.filter fun z : Vector (ZMod 5) 2 ↦ evalMle prod2 z = evalMle prod2 z) =
      univ := by simp
  rw [hall, Finset.card_univ, card_vector_eq_pow, ZMod.card] at h1
  norm_num at h1

end LeanVMTests.Protocol.Whir

end
