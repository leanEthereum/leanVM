module

public import LeanSphincs.Proof.Scheme.DigestView
public import LeanSphincs.Proof.Scheme.Landing

@[expose] public section

section

/-! Uniform digest calls give a uniform digest, and the law of a uniform digest that lands. -/

open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 512

namespace leanSphincs.Security

variable [Params]
open Concrete

theorem evalDist_digestBlock_uniform :
    (truncateMessageDigest <$> ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))) =ᵈ
      ($ᵗ MessageDigest : ProbComp MessageDigest) :=
  evalDist_truncateMessageDigest_uniform

/-- The input of a digest call (the digest has one call). -/
abbrev digestInput (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (_call : DigestCall) : HashInput :=
  messageDigestInput parameter root message randomness

end leanSphincs.Security

end

section

/-! The kept view of a digest: its local index in the kept subtree and the leaves of the `k` trees. -/

namespace leanSphincs.Lifetime

variable [Params]

set_option exponentiation.threshold 512

open OracleComp OracleSpec ENNReal Concrete


abbrev KeptDigestView := Fin (2 ^ subtreeHeight) × (FTree → FLeaf)

/-- The local index and the `k` leaves, defined even for a rejected global index. -/
def localFullView (view : FullDigestView) : KeptDigestView :=
  (⟨view.1.val % 2 ^ subtreeHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩, view.2)

def keptViewEquiv :
    KeptDigestView ≃ {view : FullDigestView // Landed view.1} where
  toFun view := ⟨((keptLeafEquiv view.1).val, view.2),
    (keptLeafEquiv view.1).property⟩
  invFun view := localFullView view.val
  left_inv view := by
    apply Prod.ext
    · exact (keptLeafEquiv).left_inv view.1
    · rfl
  right_inv view := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((keptLeafEquiv).right_inv ⟨view.val.1, view.property⟩)
    · rfl

theorem local_keptView (view : KeptDigestView) :
    localFullView (keptViewEquiv view).val = view :=
  (keptViewEquiv).left_inv view

def keptFilteredEquiv (P : KeptDigestView → Prop) :
    {view : KeptDigestView // P view} ≃
      {view : FullDigestView // Landed view.1 ∧ P (localFullView view)} where
  toFun view := ⟨(keptViewEquiv view.val).val,
    (keptViewEquiv view.val).property, by simpa only [local_keptView] using view.property⟩
  invFun view := ⟨localFullView view.val, view.property.2⟩
  left_inv view := by apply Subtype.ext; exact local_keptView view.val
  right_inv view := by
    exact Subtype.ext (congrArg
      (fun v : {view : FullDigestView // Landed view.1} => v.val)
      ((keptViewEquiv).right_inv ⟨view.val, view.property.1⟩))

theorem fullDigestView_card_factor :
    Fintype.card FullDigestView = 2 ^ (totalHeight - subtreeHeight) *
      Fintype.card KeptDigestView := by
  simp only [FullDigestView, KeptDigestView, Fintype.card_prod, Fintype.card_fin,
    mul_assoc, ← subtree_size_mul]

def localDigestView (digest : MessageDigest) : KeptDigestView :=
  localFullView (fullDigestView digest)

/-- A uniform digest lands with its kept view in a set with the uniform probability of that set
divided by the number `2^(h - r)` of subtrees. -/
theorem probEvent_landed_localDigest
    (P : KeptDigestView → Prop) [DecidablePred P] :
    Pr{let digest ← ($ᵗ MessageDigest : ProbComp MessageDigest)}[Landed (digestIndex digest) ∧ P (localDigestView digest)] =
        ((2 ^ (totalHeight - subtreeHeight) : Nat) : ℝ≥0∞)⁻¹ *
          Pr{let x ← ($ᵗ KeptDigestView : ProbComp KeptDigestView)}[P x] := by
  have hpush := evalDist_fullDigestView_uniform.prEvent_eq
    (fun view : FullDigestView => Landed view.1 ∧ P (localFullView view))
  simp only [prEvent_map] at hpush
  refine hpush.trans ?_
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample, ← Fintype.card_subtype,
    ← Fintype.card_subtype, ← Fintype.card_congr (keptFilteredEquiv P),
    fullDigestView_card_factor, Nat.cast_mul]
  simp only [div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  ring

end leanSphincs.Lifetime

end
