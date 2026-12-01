/-
  LeanVM.Guest.Binding

  The statement's digest binds the seed and the statement, unless one of three named pairs of
  byte strings is a Keccak-256 collision.
-/

module

public import Statement.LeanVmGuest
import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
public import Statement.LeanSphincs
public import LeanDa.Scheme
public import Statement.Field
public import FastFields.QuadExt
public import FastFields.FieldWords
public import LeanVM.Facts.Verifier
public import LeanVM.Protocol.KeccakHash
public import LeanVM.Facts.ClaimBytes
public import LeanVM.Facts.BytecodeShape

open EthLib.Cryptography.Hash.Keccak (Lanes4 toLEBytes)

/-!
# The statement's digest binds

`statementDigest seed s` hashes the seed, the two claim lists' digests, the DA digest and the
deferred claim's cells, each as its two lanes (`statement_digest`,
`crates/aggregation/src/statement.rs`). Every encoding on the way is injective at a fixed width
(`Lanes4.bytes`, 32 bytes; `claimBytesOf`, 64; `E.toBytes`, 16). So
two statements with the same digest are equal, or one of the three Keccak-256
hashes on the way was given two different inputs with the same output: the pairs
`collisionCandidates` lists (`statementDigest_binds_of_length`, and
`digest_binds : StatementDigestBinds`).

The deferred claim's cells carry no lengths: `[x] ++ [y]` and `[x, y] ++ []` are the same cells.
The binding needs the two deferred claims' points to have the same length, which
`BytecodeClaim.HasBytecodeShape` gives at one bytecode (`statementDigest_binds`). Nothing
else is assumed of the statements.

A consumer compares the public input's digest with that of its own statement under the deployed
seed, while the guest's execution decodes a seed and a statement of that digest
(`decoded_binds`; the decoded statement's shape is `NodeRelation.hasBytecodeShape`'s).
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

theorem kBytes_inj {a b : K} (h : K.toBytes a = K.toBytes b) : a = b := by
  have h' : toLEBytes a.lane = toLEBytes b.lane := Vector.toList_inj.mp h
  have := congrArg EthLib.Cryptography.Hash.Keccak.ofLEBytes h'
  simp only [EthLib.Cryptography.Hash.Keccak.ofLEBytes_toLEBytes] at this
  exact K.lane_injective this

theorem length_eBytes (x : E) : (E.toBytes x).length = 16 := rfl

theorem eBytes_inj {x y : E} (h : E.toBytes x = E.toBytes y) : x = y := by
  obtain ⟨h1, h2⟩ := List.append_inj h rfl
  apply CompPoly.Extension.Ext.ext
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact kBytes_inj h1
  | 1, _ => exact kBytes_inj h2
  | n + 2, hi => exact absurd hi (show ¬ (n + 2 < 2) by omega)

theorem length_bytesLE (n : ℕ) (v : BitVec (8 * n)) : (HashSig.littleEndianBytes n v).length = n :=
  List.length_ofFn

theorem bytesLE_inj {n : ℕ} {v v' : BitVec (8 * n)}
    (h : HashSig.littleEndianBytes n v = HashSig.littleEndianBytes n v') : v = v' := by
  have hf := List.ofFn_injective h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrArg (fun f ↦ (f ⟨j / 8, by omega⟩ : UInt8).toBitVec.getLsbD (j % 8)) hf
  have hj' : 8 * (j / 8) + j % 8 = j := by omega
  simpa [BitVec.getLsbD_extractLsb', hj', Nat.mod_lt] using e

theorem claimBytes_inj {r p r' p' : BitVec 128} {m m' : BitVec 256}
    (h : claimBytesOf r p m = claimBytesOf r' p' m') : r = r' ∧ p = p' ∧ m = m' := by
  obtain ⟨h12, h3⟩ := List.append_inj h (by simp [length_bytesLE])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp [length_bytesLE])
  exact ⟨bytesLE_inj (n := 16) h1, bytesLE_inj (n := 16) h2, bytesLE_inj (n := 32) h3⟩

theorem length_claimBytes (r p : BitVec 128) (m : BitVec 256) :
    (claimBytesOf r p m).length = 64 := by
  simp [claimBytesOf, length_bytesLE]

theorem xmssPreimage_inj {l l' : List LeanXmssClaim}
    (h : claimListPreimage xmssPublicKeyBytes l = claimListPreimage xmssPublicKeyBytes l') :
    l = l' := by
  rw [claimListPreimage_xmss, claimListPreimage_xmss] at h
  exact flatMap_inj (n := 64) (by decide) (fun _ ↦ length_claimBytes _ _ _)
    (fun ⟨⟨r, p⟩, m⟩ ⟨⟨r', p'⟩, m'⟩ h ↦ by
      obtain ⟨h1, h2, h3⟩ := claimBytes_inj h
      have e1 := lanes_inj_of_ofNat h1
      have e2 := lanes_inj_of_ofNat h2
      subst e1 e2 h3
      rfl) h

theorem sphincsPreimage_inj {l l' : List LeanSphincsClaim}
    (h : claimListPreimage sphincsPublicKeyBytes l =
      claimListPreimage sphincsPublicKeyBytes l') : l = l' := by
  rw [claimListPreimage_sphincs, claimListPreimage_sphincs] at h
  exact flatMap_inj (n := 64) (by decide) (fun _ ↦ length_claimBytes _ _ _)
    (fun ⟨⟨s, r⟩, _⟩ ⟨⟨s', r'⟩, _⟩ h ↦ by
      obtain ⟨h1, h2, rfl⟩ := claimBytes_inj h
      have bits_inj {v w : EthLib.Cryptography.Sphincs.Digest} (h : bits128 v = bits128 w) :
          v = w :=
        Vector.toList_inj.mp (by rw [← littleEndianBytes_bits128, h, littleEndianBytes_bits128])
      have e1 : s = s' := bits_inj h1
      have e2 : r = r' := bits_inj h2
      subst e1 e2
      rfl) h

/-- Two deferred claims with the same cells and points of the same length are equal. -/
theorem cells_inj {c c' : BytecodeClaim}
    (hb : c.bytecodePoint.length = c'.bytecodePoint.length) (h : c.cells = c'.cells) : c = c' := by
  obtain ⟨b, v⟩ := c
  obtain ⟨b', v'⟩ := c'
  simp only [BytecodeClaim.cells] at h hb
  obtain ⟨h1, h2⟩ := List.append_inj h hb
  simp only [List.cons.injEq, and_true] at h2
  subst h1 h2
  rfl

/-- The outer preimage determines the seed, the two claim lists' digests, the DA digest and, at a
fixed point length, the deferred claim. -/
theorem statementPreimage_inj {seed seed' : Lanes4} {s s' : NodeStatement}
    (hb : s.deferredClaim.bytecodePoint.length = s'.deferredClaim.bytecodePoint.length)
    (h : statementPreimage seed s = statementPreimage seed' s') :
    seed = seed' ∧
      claimListDigest xmssPublicKeyBytes s.claims.xmss =
        claimListDigest xmssPublicKeyBytes s'.claims.xmss ∧
      claimListDigest sphincsPublicKeyBytes s.claims.sphincs =
        claimListDigest sphincsPublicKeyBytes s'.claims.sphincs ∧
      s.claims.daDigest = s'.claims.daDigest ∧ s.deferredClaim = s'.deferredClaim := by
  unfold statementPreimage at h
  obtain ⟨h1234, h5⟩ := List.append_inj h (by simp)
  obtain ⟨h123, h4⟩ := List.append_inj h1234 (by simp)
  obtain ⟨h12, h3⟩ := List.append_inj h123 (by simp)
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp)
  have hcells := flatMap_inj (n := 16) (by decide) length_eBytes (fun _ _ ↦ eBytes_inj) h5
  exact ⟨Lanes4.bytes_injective (Vector.toList_inj.mp h1), Lanes4.bytes_injective (Vector.toList_inj.mp h2), Lanes4.bytes_injective (Vector.toList_inj.mp h3),
    Lanes4.bytes_injective (Vector.toList_inj.mp h4), cells_inj hb hcells⟩

/-! ## The binding -/

/-- **The statement's digest binds**, at point lengths equal on both sides: the seeds and the
statements are equal, or a candidate pair is a Keccak-256 collision. -/
theorem statementDigest_binds_of_length {seed seed' : Lanes4} {s s' : NodeStatement}
    (hb : s.deferredClaim.bytecodePoint.length = s'.deferredClaim.bytecodePoint.length)
    (h : statementDigest seed s = statementDigest seed' s') :
    (seed = seed' ∧ s = s') ∨ ∃ p ∈ collisionCandidates seed s seed' s', Collides p.1 p.2 := by
  by_cases h0 : statementPreimage seed s = statementPreimage seed' s'
  swap
  · exact Or.inr ⟨(statementPreimage seed s, statementPreimage seed' s'),
      by simp [collisionCandidates], And.intro h0 h⟩
  obtain ⟨hseed, hx, hp, hda, hdef⟩ := statementPreimage_inj hb h0
  by_cases h2 : claimListPreimage xmssPublicKeyBytes s.claims.xmss =
      claimListPreimage xmssPublicKeyBytes s'.claims.xmss
  swap
  · exact Or.inr ⟨(claimListPreimage xmssPublicKeyBytes s.claims.xmss,
      claimListPreimage xmssPublicKeyBytes s'.claims.xmss), by simp [collisionCandidates], And.intro h2 hx⟩
  by_cases h3 : claimListPreimage sphincsPublicKeyBytes s.claims.sphincs =
      claimListPreimage sphincsPublicKeyBytes s'.claims.sphincs
  swap
  · exact Or.inr ⟨(claimListPreimage sphincsPublicKeyBytes s.claims.sphincs,
      claimListPreimage sphincsPublicKeyBytes s'.claims.sphincs),
      by simp [collisionCandidates], And.intro h3 hp⟩
  left
  refine ⟨hseed, ?_⟩
  have e1 := xmssPreimage_inj h2
  have e2 := sphincsPreimage_inj h3
  obtain ⟨⟨x, p, d⟩, c⟩ := s
  obtain ⟨⟨x', p', d'⟩, c'⟩ := s'
  dsimp only at e1 e2 hda hdef
  subst e1 e2 hda hdef
  rfl

/-- **The statement's digest binds the seed and the statement**, for two statements whose
deferred claims have the shape of one bytecode: the seeds and the statements are equal, or one
of the candidate pairs is a Keccak-256 collision. The shape fixes the length of the deferred
claim's point, which its cells do not record. -/
theorem statementDigest_binds {b : List K} {seed seed' : Lanes4} {s s' : NodeStatement}
    (hs : s.deferredClaim.HasBytecodeShape b) (hs' : s'.deferredClaim.HasBytecodeShape b)
    (h : statementDigest seed s = statementDigest seed' s') :
    (seed = seed' ∧ s = s') ∨ ∃ p ∈ collisionCandidates seed s seed' s', Collides p.1 p.2 :=
  statementDigest_binds_of_length (hs.trans hs'.symm) h

/-- **`StatementDigestBinds`** (`Statement/LeanVmGuest.lean`): `statementDigest_binds_of_length`. -/
theorem digest_binds : StatementDigestBinds :=
  fun _ _ _ _ hb h ↦ statementDigest_binds_of_length hb h

/-! ## What a consumer learns -/

/-- **A consumer learns the decoded statement**: it checks that the public input's digest is its
statement `s₀`'s under the deployed seed `iv`; an execution decodes a seed and a statement `s` of
the same digest. Then the decoded seed is `iv` and `s` is `s₀`, or a candidate pair is a
Keccak-256 collision. -/
theorem decoded_binds {b : List K} {iv seed : Lanes4} {s₀ s : NodeStatement}
    {input : PublicInput} (hs₀ : s₀.deferredClaim.HasBytecodeShape b) (hs : s.deferredClaim.HasBytecodeShape b)
    (hpub : publicInputDigest input = statementDigest iv s₀)
    (hdec : statementDigest seed s = publicInputDigest input) :
    (seed = iv ∧ s = s₀) ∨ ∃ p ∈ collisionCandidates seed s iv s₀, Collides p.1 p.2 :=
  statementDigest_binds hs hs₀ (hdec.trans hpub)

end
end LeanVM.Guest.Binding
