module

public import LeanVM.Pcs.Sound.Extractor

/-!
# The extractor is correct given the static condition

`extractOn_of_static`: on a log of the oracles whose prefix of length `k` holds the answers known
at the commitment, if the word under the committed root is the same at the commitment, at every
answer to a coordinate of the committed out-of-domain point and at the end, with no out-of-domain
collision (iv) and no non-constant fit after `k` (v), if the log answers the out-of-domain point
of the root and the static condition holds at the word under the root (`Static`), the extractor
on the answers of the prefix returns words of which the claim holds.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd

variable (rd : WordReading)

/-- **Correctness of the extractor given the static condition, for a stable word.** On a log `ℓ`
whose prefix of length `k` holds the answers at the commitment, if the word under the root at the
commitment (`hstab`) and at every answer to a coordinate of the root's out-of-domain point
(`hood`) is the word at the end, with no out-of-domain collision (iv) and no non-constant fit
after `k` (v), if the log answers the out-of-domain point `o` of the root and the static condition
holds at the word under the root, the extractor returns words of which the claim holds. -/
theorem extractOn_of_static {shape : Shape} (hv : shape.Valid) {commitment : Commitment}
    {claim : PcsClaim shape.n} {ℓ : PcsLog} {k : ℕ} (hk : k ≤ ℓ.length)
    (hstab : rd (Rom.lookL (ℓ.take k)) shape commitment.root =
      rd (Rom.lookL ℓ) shape commitment.root)
    (hood : ∀ (t : ℕ) (ht : t < ℓ.length) (b : ℕ) (u : Digest320),
      ℓ[t] = .inl (oodInput shape.n commitment.root b ++ [keccakTag], u) →
        rd (Rom.lookL (ℓ.take t)) shape commitment.root = rd (Rom.lookL ℓ) shape commitment.root)
    (hcoll : ¬ OodColl rd shape.logInvRate ℓ) (hfit : ¬ NonConstFit rd shape commitment k ℓ)
    {o : List E} (hp : pointAt ℓ shape.n commitment.root = o.map some)
    (hst : Static shape (rd (Rom.lookL ℓ) shape commitment.root) claim.point.toList o claim.value
      commitment.oodValue) :
    ∃ words, extractOn rd shape commitment (Rom.lookL (ℓ.take k)) = some words ∧
      claim.Holds words := by
  rw [extractOn, hstab]
  refine extractAt_of_static (p := fun t ↦ pointAt (ℓ.take t) shape.n commitment.root)
    (T := ℓ.length) hk ?_ ?_ ?_ ?_ hst
  · rw [List.take_zero]
    exact pointAt_nil _ _
  · rw [List.take_length]
    exact hp
  · intro t _ q hq q' hq' hnt ht
    obtain ⟨htl, u, b, hb, het⟩ := pointAt_take_succ fun he ↦ hnt (he ▸ ht)
    refine hcoll ⟨t, htl, ?_⟩
    rw [het]
    have hW := hood t htl b u het
    refine ⟨shape.n, commitment.root, b, hv, hb, rfl, q, ?_, q', ?_, hnt, ?_⟩
    · show q ∈ Candidates shape.n shape.logInvRate (thr0 shape) _
      rw [hW]
      exact hq
    · show q' ∈ Candidates shape.n shape.logInvRate (thr0 shape) _
      rw [hW]
      exact hq'
    · rw [← het, ← take_succ_eq htl]
      exact ht
  · intro t hkt _ q hq hnt ht
    obtain ⟨htl, u, b, hb, het⟩ := pointAt_take_succ fun he ↦ hnt (he ▸ ht)
    refine hfit ⟨hv, t, htl, hkt, ?_⟩
    rw [het]
    refine ⟨b, hb, rfl, q, by rw [candsAt, hstab]; exact hq, hnt, ?_⟩
    rw [← het, ← take_succ_eq htl]
    exact ht

end LeanPcs

end
