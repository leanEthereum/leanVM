module

public import XmssSecurity.Proof.TableHashGame
public import Common.Message
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Independent chain starts and randomizer bases in the ROM forgery game

The uniform row table first supplies a public parameter. For each possible parameter, the
private addresses select distinct entries from the remaining rows. Marginalizing over the
unused rows leaves one independent uniform digest at each of these addresses.
-/

public section
namespace LeanXmss.DerivationTable

open scoped BigOperators

private theorem expect_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa only [Finset.univ_product_univ] using Finset.expect_product Finset.univ Finset.univ f

private theorem expect_restrict {I J D : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype D] [Nonempty D]
    (g : I → J) (hg : Function.Injective g) (f : (I → D) → ℝ) :
    (𝔼 y : J → D, f (y ∘ g)) = 𝔼 u, f u := by
  classical
  let C := {j : J // j ∉ Set.range g}
  let e : I ⊕ C ≃ J := (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl C)).trans
    (Equiv.sumCompl (· ∈ Set.range g))
  let split := (e.symm.arrowCongr (Equiv.refl D)).trans (Equiv.sumArrowEquivProdArrow I C D)
  calc
    _ = 𝔼 z : (I → D) × (C → D), f z.1 := Fintype.expect_equiv split _ _ fun _ ↦ rfl
    _ = _ := by rw [expect_prod]; simp only [Fintype.expect_const]

/-- The exact ROM advantage is the mean over an independently drawn parameter and independent
private digests, with one private digest per chain start or leaf/message randomizer base. -/
theorem averageRomWin_eq_independent (a : HashAdversary) :
    averageRomWin a = 𝔼 p : Digest, 𝔼 x : PrivateAddress → Digest,
      (romWin ⟨p, fun k i ↦ x (.inl (k,i)), fun k m ↦ x (.inr (k,m))⟩ a).toReal := by
  classical
  let F (p : Digest) (x : PrivateAddress → Digest) :=
    (romWin ⟨p, fun k i ↦ x (.inl (k,i)), fun k m ↦ x (.inr (k,m))⟩ a).toReal
  let J := {j : Row // j ≠ parameterRow}
  let addr (p : Digest) (i : PrivateAddress) : J := ⟨privateRow p i, privateRow_ne_parameterRow p i⟩
  have inj p : Function.Injective (addr p) :=
    fun _ _ h ↦ privateRow_injective p (congrArg Subtype.val h)
  calc
    averageRomWin a = 𝔼 y : Row → Digest, (romWin (fromRows y) a).toReal := by
      rw [Fintype.expect_eq_sum_div_card]
      rfl
    _ = 𝔼 z : Digest × (J → Digest), F z.1 (z.2 ∘ addr z.1) := by
      apply Fintype.expect_equiv (Equiv.funSplitAt parameterRow Digest)
      intro y
      rw [fromRows_eq]
      rfl
    _ = _ := by
      rw [expect_prod]
      apply Finset.expect_congr rfl
      intro p _
      exact expect_restrict (addr p) (inj p) (F p)

/-- Address of the randomizer base used to start the signing search. -/
@[expose] def randomizerAddress (k : LeafIndex) (m : HashSig.Message) : PrivateAddress := .inr (k,m)

open Classical in
/-- If the choice of message at a leaf uses only rows outside its randomizer table, the
chosen starting randomizer has exactly the uniform distribution even given those rows.
The score may depend on the entire outside table and on the chosen message. -/
theorem mean_chosen_randomizer (k : LeafIndex)
    (choose : ({a // a ∉ Set.range (randomizerAddress k)} → Digest) → HashSig.Message)
    (score : ({a // a ∉ Set.range (randomizerAddress k)} → Digest) → HashSig.Message → Digest → ℝ) :
    (𝔼 t : PrivateAddress → Digest,
      let rest := fun a : {a // a ∉ Set.range (randomizerAddress k)} ↦ t a.val
      score rest (choose rest) (t (randomizerAddress k (choose rest)))) =
    𝔼 rest, 𝔼 base : Digest, score rest (choose rest) base := by
  classical
  let g := randomizerAddress k
  let C := {a // a ∉ Set.range g}
  have inj : Function.Injective g := fun a b eq ↦ congrArg Prod.snd (Sum.inr.inj eq)
  let e : HashSig.Message ⊕ C ≃ PrivateAddress :=
    (Equiv.sumCongr (Equiv.ofInjective g inj) (Equiv.refl C)).trans (Equiv.sumCompl (· ∈ Set.range g))
  let split := (e.symm.arrowCongr (Equiv.refl Digest)).trans
    (Equiv.sumArrowEquivProdArrow HashSig.Message C Digest)
  calc
    _ = 𝔼 z : (HashSig.Message → Digest) × (C → Digest), score z.2 (choose z.2) (z.1 (choose z.2)) := by
      apply Fintype.expect_equiv split
      intro t
      rfl
    _ = _ := by
      rw [expect_prod, Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro rest _
      let m := choose rest
      calc
        _ = 𝔼 z : Digest × ({x : HashSig.Message // x ≠ m} → Digest), score rest m z.1 := by
          apply Fintype.expect_equiv (Equiv.funSplitAt m Digest)
          intro t
          rfl
        _ = _ := by rw [expect_prod]; simp only [Fintype.expect_const, m]

end LeanXmss.DerivationTable
end
