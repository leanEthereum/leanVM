/-
  LeanVM.Guest.Binding

  The statement's digest binds the IV and the statement, unless one of the named pairs of byte
  strings is a Keccak-256 collision.
-/

module

public import Statement.LeanVmGuest
import LeanVM.Protocol.KeccakHash
import Common.Codec
import LeanVM.Semantics.Lemmas
import Common.FieldLaws

/-!
# The statement's digest binds

`statementDigest iv s` hashes the IV, the two claim lists' digests, the DA digest and the
deferred claim's cells, each as its two lanes (`statement_digest`,
`crates/aggregation/src/statement.rs`). Every encoding on the way is injective at a fixed width
(`digestBytes`, 32 bytes; `claimBytes`, 80; `E.toBytes`, 16). So two statements with the same digest
are equal, or one of the Keccak-256 hashes on the way was given two different inputs with the
same output: the pairs `collisionCandidates` lists (`statementDigest_binds`, and
`digest_binds : StatementDigestBinds`). Nothing is assumed of the statements: the deferred
claim's words end in one value, so they determine the point.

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

theorem length_eBytes (x : E) : (E.toBytes x).length = 16 := rfl

theorem eBytes_inj {x y : E} (h : E.toBytes x = E.toBytes y) : x = y := by
  obtain ⟨h1, h2⟩ := List.append_inj h rfl
  apply E.ext
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact kBytes_inj h1
  | 1, _ => exact kBytes_inj h2
  | n + 2, hi => exact absurd hi (show ¬ (n + 2 < 2) by omega)

/-- A claim's bytes are 80. -/
theorem length_claimBytes (c : Claim) : (claimBytes c).length = 80 := by
  rw [claimBytes, List.length_flatMap]
  simp [length_eBytes]

/-- **A list of claims' bytes determine it.** -/
theorem claimListPreimage_inj {l l' : List Claim} (h : claimListPreimage l = claimListPreimage l') :
    l = l' :=
  flatMap_inj (n := 80) (by decide) length_claimBytes
    (fun _ _ h ↦ Vector.toList_inj.mp (flatMap_inj (n := 16) (by decide) length_eBytes
      (fun _ _ ↦ eBytes_inj) h)) h

/-- Two deferred claims with the same words are equal. -/
theorem toWords_inj {c c' : BytecodeClaim} (h : c.toWords = c'.toWords) : c = c' := by
  obtain ⟨b, v⟩ := c
  obtain ⟨b', v'⟩ := c'
  simp only [BytecodeClaim.toWords] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at h2
  subst h1 h2
  rfl

/-- The outer preimage determines the IV, the two claim lists' digests, the DA digest and the
deferred claim. -/
theorem statementPreimage_inj {iv iv' : Digest256} {s s' : NodeStatement}
    (h : statementPreimage iv s = statementPreimage iv' s') :
    iv = iv' ∧
      claimListDigest s.claims.xmss = claimListDigest s'.claims.xmss ∧
      claimListDigest s.claims.sphincs = claimListDigest s'.claims.sphincs ∧
      s.claims.daDigest = s'.claims.daDigest ∧ s.deferredClaim = s'.deferredClaim := by
  unfold statementPreimage at h
  obtain ⟨h1234, h5⟩ := List.append_inj h (by simp [digestBytes_length])
  obtain ⟨h123, h4⟩ := List.append_inj h1234 (by simp [digestBytes_length])
  obtain ⟨h12, h3⟩ := List.append_inj h123 (by simp [digestBytes_length])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp [digestBytes_length])
  have hcells := flatMap_inj (n := 16) (by decide) length_eBytes (fun _ _ ↦ eBytes_inj) h5
  exact ⟨digestBytes_injective h1, digestBytes_injective h2, digestBytes_injective h3,
    digestBytes_injective h4, toWords_inj hcells⟩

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
  obtain ⟨hiv, hx, hp, hda, hdef⟩ := statementPreimage_inj h0
  by_cases h2 : claimListPreimage s.claims.xmss = claimListPreimage s'.claims.xmss
  swap
  · exact Or.inr ⟨(claimListPreimage s.claims.xmss, claimListPreimage s'.claims.xmss),
      by simp [collisionCandidates], And.intro h2 hx⟩
  by_cases h3 : claimListPreimage s.claims.sphincs = claimListPreimage s'.claims.sphincs
  swap
  · exact Or.inr ⟨(claimListPreimage s.claims.sphincs, claimListPreimage s'.claims.sphincs),
      by simp [collisionCandidates], And.intro h3 hp⟩
  have e1 := claimListPreimage_inj h2
  have e2 := claimListPreimage_inj h3
  left
  refine ⟨hiv, ?_⟩
  obtain ⟨⟨x, p, d⟩, c⟩ := s
  obtain ⟨⟨x', p', d'⟩, c'⟩ := s'
  dsimp only at e1 e2 hda hdef
  subst e1 e2 hda hdef
  rfl

/-- **`StatementDigestBinds`** (`Statement/LeanVmGuest.lean`): `statementDigest_binds`. -/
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
