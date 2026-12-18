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

`extract_of_static` is the same for leanPCS's reading of the word (`wordUnder`), on a log without
the engine's failure (`Compile.Rom.Fail`, for a reading `R` of the hash inputs that gives the
root's offset in the out-of-domain inputs) and without a root hit after `k` (iii): the word under
the root is then stable from the commitment on, no entry of the root's tree coming after it
(`Compile.Rom.extract_take_eq_off`), and from the first answer to a coordinate of the root's
out-of-domain point on, the input of that answer holding the root (`Compile.Rom.lt_of_chunk`).
The failure condition does not read the answers at programmed inputs, and the tree is read off
the SHAKE256-320 answers alone.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd

section Reading

variable (rd : WordReading)

/-- **Correctness of the extractor given the static condition, for a stable word.** On a log `ℓ`
whose prefix of length `k` holds the answers at the commitment, if the word under the root at the
commitment (`hstab`) and at every answer to a coordinate of the root's out-of-domain point
(`hood`) is the word at the end, with no out-of-domain collision (iv) and no non-constant fit
after `k` (v), if the log answers the out-of-domain point `o` of the root and the static condition
holds at the word under the root, the extractor returns words of which the claim holds. -/
theorem extractOn_of_static {shape : Shape} (hv : shape.Valid) {commitment : Commitment}
    {claim : PcsClaim shape.n} {ℓ : Rom.Log 5} {k : ℕ} (hk : k ≤ ℓ.length)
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

end Reading

/-! ## leanPCS's reading of the word -/

/-- The root sits at byte `13` of the hash oracle's input for an out-of-domain coordinate. -/
theorem chunkAt_oodInput (n : ℕ) (root : Digest320) (b : ℕ) :
    Rom.chunkAt 5 13 (oodInput n root b ++ [keccakTag]) = Merkle.digestBytes root := by
  have h40 : (digestBytes root).length = 8 * 5 := length_digestBytes root
  rw [Rom.chunkAt, oodInput, List.append_assoc, List.append_assoc,
    List.drop_left' (length_oodHeader n), List.take_left' h40]
  rfl

/-- **Correctness of the extractor given the static condition.** On a log `ℓ` without the
engine's failure whose prefix of length `k` holds the answers at the commitment, with no root hit
after `k` (iii), no out-of-domain collision (iv) and no non-constant fit after `k` (v), if the log
answers the out-of-domain point `o` of the root and the static condition holds at the word under
the root, the extractor returns words of which the claim holds. The reading `R` of the hash inputs
gives the root's offset in the out-of-domain inputs. -/
theorem extract_of_static {R : Rom.HashRefs kit}
    (hR : ∀ (n : ℕ) (root : Digest320) (b : ℕ),
      13 ∈ R.offsOf (oodInput n root b ++ [keccakTag]))
    {shape : Shape} (hv : shape.Valid) {commitment : Commitment} {claim : PcsClaim shape.n}
    {ℓ : Rom.Log 5} {k : ℕ} (hk : k ≤ ℓ.length) (hfail : ¬ Rom.Fail R ℓ)
    (hroot : ¬ RootHit commitment.root k ℓ) (hcoll : ¬ OodColl wordUnder shape.logInvRate ℓ)
    (hfit : ¬ NonConstFit wordUnder shape commitment k ℓ) {o : List E}
    (hp : pointAt ℓ shape.n commitment.root = o.map some)
    (hst : Static shape
      (Rom.extract (kit.hashAt ℓ) commitment.root (rootHeight shape) (2 ^ laneBits))
      claim.point.toList o claim.value commitment.oodValue) :
    ∃ words, extractOn wordUnder shape commitment (Rom.lookL (ℓ.take k)) = some words ∧
      claim.Holds words := by
  refine extractOn_of_static wordUnder hv hk ?_ (fun t ht b u het ↦ ?_) hcoll hfit hp hst
  · refine Rom.extract_take_eq_off hfail (fun i hi x hei _ ↦ ?_) _ _
    by_contra hki
    exact hroot ⟨i, hi, Nat.le_of_not_lt hki, x, hei⟩
  · exact Rom.extract_take_eq_off hfail (fun i hi x hei hx ↦
      Rom.lt_of_chunk hfail hi ht hei het (hR _ _ _) (chunkAt_oodInput _ _ _) hx) _ _

end LeanPcs

end
