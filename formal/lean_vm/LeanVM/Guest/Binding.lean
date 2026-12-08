/-
  LeanVM.Guest.Binding

  The statement's digest binds the IV and the statement, unless one of three named pairs of
  byte strings is a Keccak-256 collision.
-/

module

public import Statement.LeanVmGuest
public import Statement.LeanSphincs
import LeanVM.Protocol.KeccakHash
import Common.Codec
import LeanXmss.Codec
import Sphincs.Codec
import LeanVM.Semantics.Lemmas
import Common.FieldLaws

/-!
# The statement's digest binds

`statementDigest iv s` hashes the IV, the two claim lists' digests, the DA digest and the
deferred claim's cells, each as its two lanes (`statement_digest`,
`crates/aggregation/src/statement.rs`). Every encoding on the way is injective at a fixed width
(`digestBytes`, 32 bytes; `claimBytes`, 96; `E.toBytes`, 16). So
two statements with the same digest are equal, or one of the three Keccak-256
hashes on the way was given two different inputs with the same output: the pairs
`collisionCandidates` lists (`statementDigest_binds`, and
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

/-- A value's cells' bytes are 32. -/
theorem length_valueCellBytes (v : BitVec 144) : (valueCellBytes v).length = 32 := by
  simp [valueCellBytes, HashSig.length_littleEndianBytes 18]

/-- A value's cells' bytes determine the value. -/
theorem valueCellBytes_inj {a b : BitVec 144} (h : valueCellBytes a = valueCellBytes b) : a = b := by
  obtain ⟨h1, -⟩ := List.append_inj h (by
    rw [HashSig.length_littleEndianBytes 18, HashSig.length_littleEndianBytes 18])
  have := congrArg (HashSig.ofLittleEndianBytes 18) h1
  rwa [HashSig.ofLittleEndianBytes_littleEndianBytes, HashSig.ofLittleEndianBytes_littleEndianBytes]
    at this

/-- A claim's bytes determine the claim, for a key read as its two values injectively. -/
theorem claimBytes_inj {PublicKey : Type} {f : PublicKey → BitVec 144 × BitVec 144}
    (hf : Function.Injective f) {c c' : PublicKey × HashSig.Message}
    (h : claimBytes f c = claimBytes f c') : c = c' := by
  obtain ⟨k, ⟨m⟩⟩ := c
  obtain ⟨k', ⟨m'⟩⟩ := c'
  simp only [claimBytes] at h
  obtain ⟨h12, h3⟩ := List.append_inj h (by simp [length_valueCellBytes])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp [length_valueCellBytes])
  obtain rfl := hf (Prod.ext (valueCellBytes_inj h1) (valueCellBytes_inj h2))
  rw [Vector.toList_inj.mp h3]

/-- A claim's bytes are 96. -/
theorem length_claimBytes {PublicKey : Type} (f : PublicKey → BitVec 144 × BitVec 144)
    (c : PublicKey × HashSig.Message) : (claimBytes f c).length = 96 := by
  simp [claimBytes, length_valueCellBytes]

/-- A list of claims' bytes determine the list, for a key read as its two values injectively. -/
theorem claimListPreimage_inj {PublicKey : Type} {f : PublicKey → BitVec 144 × BitVec 144}
    (hf : Function.Injective f) {l l' : List (PublicKey × HashSig.Message)}
    (h : claimListPreimage f l = claimListPreimage f l') : l = l' :=
  flatMap_inj (n := 96) (by decide) (length_claimBytes f) (fun _ _ ↦ claimBytes_inj hf) h

/-- A leanXMSS key's two values determine it. -/
theorem xmssClaimValues_injective : Function.Injective xmssClaimValues := fun k k' h ↦ by
  have h1 : k.fields.parameter = k'.fields.parameter := congrArg Prod.fst h
  have h2 : k.fields.root = k'.fields.root := congrArg Prod.snd h
  calc k = k.fields.toPublicKey := (LeanXmss.PublicKey.fields_toPublicKey k).symm
    _ = (⟨k'.fields.root, k'.fields.parameter⟩ : LeanXmss.PublicKeyFields).toPublicKey := by
      rw [← h1, ← h2]
    _ = k' := LeanXmss.PublicKey.fields_toPublicKey k'

/-- A leanSPHINCS key's two values determine it. -/
theorem sphincsClaimValues_injective : Function.Injective sphincsClaimValues := fun k k' h ↦ by
  have h1 : k.fields.publicSeed = k'.fields.publicSeed := congrArg Prod.fst h
  have h2 : k.fields.root = k'.fields.root := congrArg Prod.snd h
  calc k = k.fields.toPublicKey := (Sphincs.PublicKey.fields_toPublicKey k).symm
    _ = (⟨k'.fields.publicSeed, k'.fields.root⟩ : Sphincs.PublicKeyFields).toPublicKey := by
      rw [← h1, ← h2]
    _ = k' := Sphincs.PublicKey.fields_toPublicKey k'

/-- A list of leanXMSS claims' bytes determine the list. -/
theorem xmssPreimage_inj {l l' : List LeanXmssClaim}
    (h : claimListPreimage xmssClaimValues l = claimListPreimage xmssClaimValues l') : l = l' :=
  claimListPreimage_inj xmssClaimValues_injective h

/-- A list of leanSPHINCS claims' bytes determine the list. -/
theorem sphincsPreimage_inj {l l' : List LeanSphincsClaim}
    (h : claimListPreimage sphincsClaimValues l = claimListPreimage sphincsClaimValues l') :
    l = l' :=
  claimListPreimage_inj sphincsClaimValues_injective h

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
      claimListDigest xmssClaimValues s.claims.xmss =
        claimListDigest xmssClaimValues s'.claims.xmss ∧
      claimListDigest sphincsClaimValues s.claims.sphincs =
        claimListDigest sphincsClaimValues s'.claims.sphincs ∧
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
  by_cases h2 : claimListPreimage xmssClaimValues s.claims.xmss =
      claimListPreimage xmssClaimValues s'.claims.xmss
  swap
  · exact Or.inr ⟨(claimListPreimage xmssClaimValues s.claims.xmss,
      claimListPreimage xmssClaimValues s'.claims.xmss), by simp [collisionCandidates],
      And.intro h2 hx⟩
  by_cases h3 : claimListPreimage sphincsClaimValues s.claims.sphincs =
      claimListPreimage sphincsClaimValues s'.claims.sphincs
  swap
  · exact Or.inr ⟨(claimListPreimage sphincsClaimValues s.claims.sphincs,
      claimListPreimage sphincsClaimValues s'.claims.sphincs),
      by simp [collisionCandidates], And.intro h3 hp⟩
  left
  refine ⟨hiv, ?_⟩
  have e1 := xmssPreimage_inj h2
  have e2 := sphincsPreimage_inj h3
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
