module

public import LeanXmss.PrunedFullRange
public import XmssSecurity.PackedBounds

/-! # The single-key forgery game for a packed leanXMSS range -/

public section

namespace LeanXmss.Pruned

open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning
open RandomPermutationModel
open LeanVM.Semantics (KeccakState)

/-- An inclusive, nonempty leaf range fixed before the secret key is sampled. -/
structure LeafRange where
  first : LeafIndex
  last : LeafIndex
  ordered : first.val ≤ last.val

/-- The signature game uses a range-restricted signer and the ordinary packed verifier.
Every request is logged. The submitted forgery may name any leaf, including one outside the range. -/
def scheme (r : LeafRange) : Rpm.SufCma.Scheme SecretKey PublicKey SecretKey SigningRequest
    (Option Signature) Forgery :=
  { sufCmaScheme with
    generateKeys := fun sk ↦ (·, sk) <$> prunedKeygen Rpm.queryPermutation sk r.first r.last
    sign := fun sk req ↦ prunedSign Rpm.queryPermutation sk r.first r.last req.leafIndex req.message }

/-- Full-range specialization preserves the entire interactive game, including oracle requests. -/
theorem scheme_full : scheme ⟨fullFirst, fullLast, Nat.zero_le _⟩ = sufCmaScheme := by
  simp only [scheme, prunedKeygen_full, prunedSign_full]
  rfl

/-- The direct-query bound on the range game specialized to the entire tree. -/
theorem fullRange_direct_bits (q : Nat) (hq : 1 ≤ q)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame (scheme ⟨fullFirst, fullLast, Nat.zero_le _⟩) a))
      (· = true) ≤ (q : Rat) / 2 ^ 138 := by
  rw [scheme_full]
  exact XmssSecurity.packed_direct_bits_138 q hq a hd

/-- Every authentication path from outside the range crosses from a surrogate child to a real
parent. The child computation is exactly the addressed surrogate, in any oracle monad. -/
theorem surrogate_on_outside_path {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (p : PublicParameter) (sk : SecretKey) (r : LeafRange) (key : LeafIndex)
    (outside : ¬(r.first.val ≤ key.val ∧ key.val ≤ r.last.val)) :
    ∃ l < logLifetime, IsReal r.first r.last (l+1) (key.val / 2^(l+1)) ∧
      ¬ IsReal r.first r.last l (key.val / 2^l) ∧
      prunedNode π p sk r.first r.last l (key.val / 2^l) = surrogate π p sk l (key.val / 2^l) := by
  let real (l : Nat) := IsReal r.first r.last l (key.val / 2^l)
  have base : ¬real 0 := by simpa only [real, IsReal, Nat.pow_zero, Nat.div_one] using outside
  have top : real logLifetime := by
    simp only [real, IsReal, Nat.div_eq_of_lt (show r.first.val < 2^logLifetime from r.first.isLt),
      Nat.div_eq_of_lt (show r.last.val < 2^logLifetime from r.last.isLt),
      Nat.div_eq_of_lt (show key.val < 2^logLifetime from key.isLt), Nat.le_refl, and_self]
  have crossing (h : Nat) (active : real h) : ∃ l < h, real (l+1) ∧ ¬real l := by
    induction h with
    | zero => exact (base active).elim
    | succ h ih =>
      by_cases below : real h
      · obtain ⟨l,lt,par,absent⟩ := ih below
        exact ⟨l, Nat.lt_succ_of_lt lt, par, absent⟩
      · exact ⟨h, Nat.lt_succ_self _, active, below⟩
  obtain ⟨l,lt,par,absent⟩ := crossing logLifetime top
  refine ⟨l,lt,par,absent,?_⟩
  cases l <;> rw [prunedNode, ite_eq_right absent]

end LeanXmss.Pruned

end
