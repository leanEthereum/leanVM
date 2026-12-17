module

public import LeanVM.Privacy.PositionTrace
public import LeanVM.Privacy.PositionWeights
import LeanVM.Prover.Mle
import Mathlib.Algebra.CharP.Two

/-!
# Three roots for the first position sumcheck

The `posStart` weights in the first label come from the verifier's output
windows. Within a byte, the scale of a shift doubles in exponent at each
`posFold`. The corresponding linear weight in every term of `posRound`
vanishes at one public point. This proof works for an arbitrary data row.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

noncomputable section

/-- A shift of `d` positions in one block moves `stride * d` source bits. -/
private def Scaled (st : PosState) (block stride : ℕ) : Prop :=
  st.wt.size = st.t0.size ∧ ∀ i d, i + d < st.wt.size → i % block + d < block →
    st.wt.getD (i + d) 0 = eOfNat (2 ^ (stride * d)) * st.wt.getD i 0

private theorem scaled_start (row : ℕ → E) (words : List E) :
    Scaled (posStart row (keccakOutputWeights words).toArray) 8 1 := by
  refine ⟨by simp only [posStart, Array.size_ofFn], fun i d hi hd ↦ ?_⟩
  simp only [posStart, Array.size_ofFn] at hi
  simp only [posStart, array_getD_ofFn_lt _ hi, array_getD_ofFn_lt _ (show i < 2048 by omega),
    one_mul]
  by_cases hlive : i + d < 1600
  · rw [ite_eq_left hlive, ite_eq_left (by omega)]
    exact output_weight_shift words hlive hd
  · rw [ite_eq_right hlive, ite_eq_right (by omega), mul_zero]

private theorem scaled_fold {st : PosState} {n stride : ℕ}
    (h : Scaled st (2 * n) stride) (x : E) :
    Scaled (posFold st x) n (2 * stride) := by
  refine ⟨by simp only [posFold, foldPairsA, Array.size_ofFn, h.1], fun i d hi hd ↦ ?_⟩
  simp only [posFold, foldPairsA, Array.size_ofFn] at hi
  have he : 2 * i % (2 * n) + 2 * d < 2 * n := by
    rw [Nat.mul_mod_mul_left]
    omega
  have ho : (2 * i + 1) % (2 * n) + 2 * d < 2 * n := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * n by omega), Nat.mul_mod_mul_left,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h₀ := h.2 (2 * i) (2 * d) (by omega) he
  have h₁ := h.2 (2 * i + 1) (2 * d) (by omega) ho
  rw [show 2 * i + 2 * d = 2 * (i + d) by omega] at h₀
  rw [show 2 * i + 1 + 2 * d = 2 * (i + d) + 1 by omega] at h₁
  dsimp only [posFold]
  rw [getD_foldPairsA _ _ hi, getD_foldPairsA _ _ (show i < st.wt.size / 2 by omega), h₀, h₁,
    show stride * (2 * d) = 2 * stride * d by rw [← Nat.mul_assoc, Nat.mul_comm stride 2]]
  simp only [mul_assoc, ← mul_add]

private theorem weight_zero (d w : E) (hd : 1 + d ≠ 0) :
    w + 1 / (1 + d) * (w + d * w) = 0 := by
  rw [show w + d * w = (1 + d) * w by rw [add_mul, one_mul], ← mul_assoc,
    div_mul_cancel₀ _ hd, one_mul, CharTwo.add_self_eq_zero]

private theorem round_zero {st : PosState} {n stride : ℕ}
    (h : Scaled st (2 * n) stride) (hn : 0 < n)
    (hd : 1 + eOfNat (2 ^ stride) ≠ 0) (κ : E) :
    polyEval (posRound κ st) (1 / (1 + eOfNat (2 ^ stride))) = 0 := by
  rw [posRound, polyEval_sumCoeffs_eq]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hpair := h.2 (2 * i) 1 (by rw [h.1]; omega) (by
    rw [Nat.mul_mod_mul_left]
    have := Nat.mod_lt i hn
    omega)
  rw [Nat.mul_one] at hpair
  rw [polyEval_posTerm, hpair, weight_zero _ _ hd, zero_mul]

/-- The first three publicly known weight denominators are invertible. -/
theorem first_denominators : ∀ j < 3, 1 + eOfNat (2 ^ (2 ^ j)) ≠ 0 := by
  decide +kernel

/-- In the translated polynomial `t ↦ F(x + t)`, the weight vanishes here. -/
def shiftedRoot (j : ℕ) (x : E) : E := x + 1 / (1 + eOfNat (2 ^ (2 ^ j)))

/-- Exactly one challenge value per bit would put the translated root at zero. -/
theorem shiftedRoot_ne_zero_iff (j : ℕ) (x : E) :
    shiftedRoot j x ≠ 0 ↔ x ≠ 1 / (1 + eOfNat (2 ^ (2 ^ j))) := by
  rw [shiftedRoot, ne_eq, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

private theorem shifted_zero {st : PosState} {n j : ℕ}
    (h : Scaled st (2 * n) (2 ^ j)) (hn : 0 < n) (hj : j < 3) (κ x : E) :
    polyEval (posRound κ st) (x + shiftedRoot j x) = 0 := by
  rw [shiftedRoot, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  exact round_zero h hn (first_denominators j hj) κ

/-- The three actual position polynomials vanish at the indicated arguments,
including on tapes where a translated root happens to be zero. -/
theorem first_position_zeros (row : ℕ → E) (words : List E) (κ x₀ x₁ x₂ : E) :
    let st := posStart row (keccakOutputWeights words).toArray
    let st₁ := posFold st x₀
    let st₂ := posFold st₁ x₁
    polyEval (posRound κ st) (x₀ + shiftedRoot 0 x₀) = 0 ∧
    polyEval (posRound κ st₁) (x₁ + shiftedRoot 1 x₁) = 0 ∧
    polyEval (posRound κ st₂) (x₂ + shiftedRoot 2 x₂) = 0 := by
  have h₀ := scaled_start row words
  have h₁ := scaled_fold (n := 4) h₀ x₀
  have h₂ := scaled_fold (n := 2) h₁ x₁
  exact ⟨shifted_zero (n := 4) (j := 0) h₀ (by decide) (by decide) κ x₀,
    shifted_zero (n := 2) (j := 1) h₁ (by decide) (by decide) κ x₁,
    shifted_zero (n := 1) (j := 2) h₂ (by decide) (by decide) κ x₂⟩

/-- The first label keeps only the two higher powers at each of these splits. -/
def firstSplits (x₀ x₁ x₂ : E) : List (E × Option E) :=
  [(x₀, some (shiftedRoot 0 x₀)), (x₁, some (shiftedRoot 1 x₁)), (x₂, some (shiftedRoot 2 x₂))]

/-- The root obligation of `recover_pos` for the first label follows from
three public scalar checks, independently of the row and word coefficients. -/
theorem first_position_roots (row : ℕ → E) (words : List E) (κ x₀ x₁ x₂ : E)
    (h₀ : shiftedRoot 0 x₀ ≠ 0) (h₁ : shiftedRoot 1 x₁ ≠ 0) (h₂ : shiftedRoot 2 x₂ ≠ 0) :
    Roots κ (posStart row (keccakOutputWeights words).toArray) (firstSplits x₀ x₁ x₂) := by
  obtain ⟨hz₀, hz₁, hz₂⟩ := first_position_zeros row words κ x₀ x₁ x₂
  simp only [firstSplits, Roots, Option.mem_some_iff, forall_eq']
  exact ⟨⟨h₀, hz₀⟩, ⟨h₁, hz₁⟩, ⟨h₂, hz₂⟩, True.intro⟩

/-- For the first label, the six retained higher powers and the value after
the third fold recover the nine scalars on the wire and the incoming claim. -/
theorem recover_first_positions {T : States} {P : ℕ} {s : E} {r c : List E} {pack : PackState}
    (hp : PackInv T P s r c pack) (hc : c.length = P + 1) (words : List E) (x₀ x₁ x₂ : E)
    (h₀ : shiftedRoot 0 x₀ ≠ 0) (h₁ : shiftedRoot 1 x₁ ≠ 0) (h₂ : shiftedRoot 2 x₂ ≠ 0) :
    let w := keccakOutputWeights words
    let st := posStart (pack.get 0) w.toArray
    recover (posPackets (kappaAt s) st (firstSplits x₀ x₁ x₂)) (FX T P s w c [x₀, x₁, x₂]) =
      (FX T P s w c [], posWires (kappaAt s) st [x₀, x₁, x₂]) := by
  have hz := first_position_roots (pack.get 0) words (kappaAt s) x₀ x₁ x₂ h₀ h₁ h₂
  have hr := recover_pos (firstSplits x₀ x₁ x₂)
    (posInv_start (w := keccakOutputWeights words) hp hc) (by simp [firstSplits]) hz
  simpa only [firstSplits, List.nil_append, List.map_cons, List.map_nil] using hr

end

end LeanVM.Privacy.Coordinates

end
