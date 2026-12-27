/-
  LeanVM.Guest.Binding

  The statement's digest binds the IV and the statement, unless one of the named pairs of byte
  strings is a Keccak-256 collision.
-/

module

public import Security.GuestSoundness
import LeanVM.Protocol.KeccakHash
import LeanVM.Guest.ClaimCells
import Common.Codec
import LeanVM.Semantics.Lemmas
import Common.FieldLaws

/-!
# The statement's digest binds

`statementDigest iv s` hashes the IV, the two claim lists' digests, the leanPCS statements' digest,
the DA digest and the deferred claim's words, each as its three limbs (`statement_digest`,
`crates/aggregation/src/statement.rs`). Every encoding on the way is injective at a fixed width
(`digestBytes`, 32 bytes; a claim's bytes, 80, `LeanXmssClaim.bytes_injective`; a leanPCS statement's,
48, `leanPcsStatementBytes_injective`; `E.toBytes`, 24),
and the deferred words' zero padding is fixed by their count (`deferredBytes_inj`).
So two statements with the same digest are equal, or one of the Keccak-256 hashes on the way was
given two different inputs with the same output: the pairs `collisionCandidates` lists
(`statementDigest_binds`, and `digest_binds : StatementDigestBinds`). Nothing is assumed of the
statements: the deferred claim's words end in one value, so they determine the point.

A consumer compares the public input's digest with that of its own statement under the deployed
IV, while the guest's execution decodes an IV and a statement of that digest (`decoded_binds`).
-/

namespace LeanVM.Guest.Binding

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Fixed-width encodings are injective -/

/-- A concatenation of encodings of one positive width is injective. -/
theorem flatMap_inj {α β : Type} {f : α → List β} {n : ℕ} (hn : 0 < n)
    (hlen : ∀ a, (f a).length = n) (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l l' : List α}, l.flatMap f = l'.flatMap f → l = l'
  | [], [], _ => rfl
  | [], b :: l', h => by
    have := congrArg List.length h
    rw [List.flatMap_nil, List.flatMap_cons, List.length_append, hlen] at this
    simp at this
    omega
  | a :: l, [], h => by
    have := congrArg List.length h
    rw [List.flatMap_nil, List.flatMap_cons, List.length_append, hlen] at this
    simp at this
    omega
  | a :: l, b :: l', h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hlen, hlen])
    rw [hf a b h1, flatMap_inj hn hlen hf h2]

theorem kBytes_inj {a b : K} (h : K.toBytes a = K.toBytes b) : a = b :=
  K.lane_injective (wordBytes_injective h)

theorem length_eBytes (x : E) : (E.toBytes x).length = 24 := by
  simp [E.toBytes, K.toBytes, wordBytes_length]

private theorem length_flatMap_eBytes : ∀ l : List E, (l.flatMap E.toBytes).length = 24 * l.length
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_eBytes l, length_eBytes,
      List.length_cons]
    omega

theorem eBytes_inj {x y : E} (h : E.toBytes x = E.toBytes y) : x = y := by
  obtain ⟨h01, h2⟩ := List.append_inj h (by simp [K.toBytes, wordBytes_length])
  obtain ⟨h0, h1⟩ := List.append_inj h01 (by simp [K.toBytes, wordBytes_length])
  apply E.ext
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact kBytes_inj h0
  | 1, _ => exact kBytes_inj h1
  | 2, _ => exact kBytes_inj h2
  | n + 3, hi => exact absurd hi (show ¬ (n + 3 < 3) by omega)

/-- The deferred words' bytes are `24` a word, then `8` zeros after an odd count. -/
theorem length_deferredBytes (l : List E) :
    (deferredBytes l).length = 24 * l.length + 8 * (l.length % 2) := by
  simp only [deferredBytes, List.length_append, List.length_replicate, length_flatMap_eBytes]
  omega

/-- The deferred words' bytes determine them. -/
theorem deferredBytes_inj {l l' : List E} (h : deferredBytes l = deferredBytes l') : l = l' := by
  have hn : l.length = l'.length := by
    have := congrArg List.length h
    rw [length_deferredBytes, length_deferredBytes] at this
    omega
  simp only [deferredBytes] at h
  obtain ⟨hb, -⟩ := List.append_inj h (by rw [length_flatMap_eBytes, length_flatMap_eBytes, hn])
  exact flatMap_inj (n := 24) (by decide) length_eBytes (fun _ _ ↦ eBytes_inj) hb

/-- **A list of claims' bytes determine it**, for claims whose bytes have one positive length and
determine the claim. -/
theorem claimListPreimage_inj {Claim : Type} {f : Claim → List UInt8} {n : ℕ} (hn : 0 < n)
    (hlen : ∀ c, (f c).length = n) (hf : Function.Injective f) {l l' : List Claim}
    (h : claimListPreimage f l = claimListPreimage f l') : l = l' :=
  flatMap_inj hn hlen (fun _ _ h ↦ hf h) h

theorem xmssPreimage_inj {l l' : List LeanXmssClaim}
    (h : claimListPreimage LeanXmssClaim.bytes l = claimListPreimage LeanXmssClaim.bytes l') : l = l' :=
  claimListPreimage_inj (by decide) LeanXmssClaim.length_bytes LeanXmssClaim.bytes_injective h

theorem sphincsPreimage_inj {l l' : List LeanSphincsClaim}
    (h : claimListPreimage LeanSphincsClaim.bytes l = claimListPreimage LeanSphincsClaim.bytes l') :
    l = l' :=
  claimListPreimage_inj (by decide) LeanSphincsClaim.length_bytes LeanSphincsClaim.bytes_injective h

theorem leanPcsPreimage_inj {l l' : List LeanPcs.Statement}
    (h : claimListPreimage leanPcsStatementBytes l = claimListPreimage leanPcsStatementBytes l') : l = l' :=
  claimListPreimage_inj (by decide) length_leanPcsStatementBytes leanPcsStatementBytes_injective h

/-- Two deferred claims with the same words are equal. -/
theorem toWords_inj {c c' : BytecodeClaim} (h : c.toWords = c'.toWords) : c = c' := by
  obtain ⟨b, v⟩ := c
  obtain ⟨b', v'⟩ := c'
  simp only [BytecodeClaim.toWords] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at h2
  subst h1 h2
  rfl

/-- The outer preimage determines the IV, the three lists' digests, the DA digest and the deferred
claim. -/
theorem statementPreimage_inj {iv iv' : Digest256} {s s' : NodeStatement}
    (h : statementPreimage iv s = statementPreimage iv' s') :
    iv = iv' ∧
      claimListDigest LeanXmssClaim.bytes s.claims.xmss = claimListDigest LeanXmssClaim.bytes s'.claims.xmss ∧
      claimListDigest LeanSphincsClaim.bytes s.claims.sphincs =
        claimListDigest LeanSphincsClaim.bytes s'.claims.sphincs ∧
      claimListDigest leanPcsStatementBytes s.claims.leanPcs =
        claimListDigest leanPcsStatementBytes s'.claims.leanPcs ∧
      s.claims.daDigest = s'.claims.daDigest ∧ s.deferredClaim = s'.deferredClaim := by
  unfold statementPreimage at h
  obtain ⟨h12345, h6⟩ := List.append_inj h (by simp [digestBytes_length])
  obtain ⟨h1234, h5⟩ := List.append_inj h12345 (by simp [digestBytes_length])
  obtain ⟨h123, h4⟩ := List.append_inj h1234 (by simp [digestBytes_length])
  obtain ⟨h12, h3⟩ := List.append_inj h123 (by simp [digestBytes_length])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp [digestBytes_length])
  exact ⟨digestBytes_injective h1, digestBytes_injective h2, digestBytes_injective h3,
    digestBytes_injective h4, digestBytes_injective h5, toWords_inj (deferredBytes_inj h6)⟩

/-! ## The binding -/

/-- **The statement's digest binds the IV and the statement**: the IVs and the statements are
equal, or a candidate pair is a Keccak-256 collision. -/
theorem statementDigest_binds {iv iv' : Digest256} {s s' : NodeStatement}
    (h : statementDigest iv s = statementDigest iv' s') :
    (iv = iv' ∧ s = s') ∨ ∃ p ∈ collisionCandidates iv s iv' s', Collides p.1 p.2 := by
  by_cases h0 : statementPreimage iv s = statementPreimage iv' s'
  swap
  · exact Or.inr ⟨(statementPreimage iv s, statementPreimage iv' s'),
      by simp [collisionCandidates], And.intro h0 h⟩
  obtain ⟨hiv, hx, hp, hq, hda, hdef⟩ := statementPreimage_inj h0
  by_cases h2 : claimListPreimage LeanXmssClaim.bytes s.claims.xmss =
      claimListPreimage LeanXmssClaim.bytes s'.claims.xmss
  swap
  · exact Or.inr ⟨(claimListPreimage LeanXmssClaim.bytes s.claims.xmss,
      claimListPreimage LeanXmssClaim.bytes s'.claims.xmss), by simp [collisionCandidates], And.intro h2 hx⟩
  by_cases h3 : claimListPreimage LeanSphincsClaim.bytes s.claims.sphincs =
      claimListPreimage LeanSphincsClaim.bytes s'.claims.sphincs
  swap
  · exact Or.inr ⟨(claimListPreimage LeanSphincsClaim.bytes s.claims.sphincs,
      claimListPreimage LeanSphincsClaim.bytes s'.claims.sphincs), by simp [collisionCandidates],
      And.intro h3 hp⟩
  by_cases h4 : claimListPreimage leanPcsStatementBytes s.claims.leanPcs =
      claimListPreimage leanPcsStatementBytes s'.claims.leanPcs
  swap
  · exact Or.inr ⟨(claimListPreimage leanPcsStatementBytes s.claims.leanPcs,
      claimListPreimage leanPcsStatementBytes s'.claims.leanPcs), by simp [collisionCandidates],
      And.intro h4 hq⟩
  have e1 := xmssPreimage_inj h2
  have e2 := sphincsPreimage_inj h3
  have e3 := leanPcsPreimage_inj h4
  left
  refine ⟨hiv, ?_⟩
  obtain ⟨⟨x, p, q, d⟩, c⟩ := s
  obtain ⟨⟨x', p', q', d'⟩, c'⟩ := s'
  dsimp only at e1 e2 e3 hda hdef
  subst e1 e2 e3 hda hdef
  rfl

/-- **`StatementDigestBinds`** (`Security/GuestSoundness.lean`): `statementDigest_binds`. -/
theorem digest_binds : StatementDigestBinds :=
  fun _ _ _ _ h ↦ statementDigest_binds h

/-! ## What a consumer learns -/

/-- **A consumer learns the decoded statement**: it checks that the public input's digest is its
statement `s₀`'s under the deployed IV `iv`; an execution decodes an IV and a statement `s` of
the same digest. Then the decoded IV is `iv` and `s` is `s₀`, or a candidate pair is a
Keccak-256 collision. -/
theorem decoded_binds {iv iv' : Digest256} {s₀ s : NodeStatement} {input : PublicInput}
    (hpub : publicInputDigest input = statementDigest iv s₀)
    (hdec : statementDigest iv' s = publicInputDigest input) :
    (iv' = iv ∧ s = s₀) ∨ ∃ p ∈ collisionCandidates iv' s iv s₀, Collides p.1 p.2 :=
  statementDigest_binds (hdec.trans hpub)

end
end LeanVM.Guest.Binding
