module

public import LeanCircuitFormal.Spec.Theorems

/-!
# A leanXMSS leaf's statement digest binds its claims

The statement's bytes hold the claim list's digest at a fixed place, so one statement preimage has
one claim-list digest; a claim is `64` bytes, injectively, so one claim-list preimage has one
claim list. Otherwise one of the two preimages differs under one digest: a Keccak-256 collision.
-/

@[expose] public section

namespace LeanCircuitFormal

open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (keccak256 digestBytes wordBytes)

/-- Concatenating images of one positive length is injective when the map is. -/
theorem flatMap_injective {α β : Type} {f : α → List β} {n : Nat} (hn : 0 < n)
    (hlen : ∀ a, (f a).length = n) (hf : Function.Injective f) :
    Function.Injective fun l : List α ↦ l.flatMap f := by
  intro l l' h
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons a l' =>
      have := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_append, List.length_nil,
        hlen] at this
      omega
  | cons a l ih =>
    cases l' with
    | nil =>
      have := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_append, List.length_nil,
        hlen] at this
      omega
    | cons a' l' =>
      simp only [List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hlen, hlen])
      rw [hf h1, ih h2]

/-- The word of eight little-endian bytes. -/
private def bytesWord (b : List UInt8) : UInt64 :=
  UInt64.ofNat ((List.range 8).foldr (fun i acc ↦ (b.getD i 0).toNat + 256 * acc) 0)

private theorem bytesWord_wordBytes (w : UInt64) : bytesWord (wordBytes w) = w := by
  apply UInt64.toNat_inj.mp
  have hw := w.toNat_lt
  simp only [bytesWord, wordBytes, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, List.foldr_cons,
    List.foldr_nil, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow]
  norm_num
  omega

theorem wordBytes_injective : Function.Injective wordBytes := fun a b h ↦ by
  rw [← bytesWord_wordBytes a, h, bytesWord_wordBytes]

theorem digestBytes_injective : Function.Injective digestBytes := fun a b h ↦
  Vector.toList_inj.1 (flatMap_injective (n := 8) (by decide) (fun _ ↦ rfl) wordBytes_injective h)

theorem littleEndianBytes_injective (n : Nat) : Function.Injective (HashSig.littleEndianBytes n) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : i / 8 < n := by omega
  have h' := congrArg (fun l ↦ (l.getD (i / 8) 0).toBitVec.getLsbD (i % 8)) h
  simp [HashSig.littleEndianBytes, List.getD_eq_getElem?_getD, hk, Nat.mod_lt] at h'
  rwa [Nat.div_add_mod] at h'

theorem xmssClaimBytes_injective : Function.Injective xmssClaimBytes := by
  rintro ⟨⟨r, p⟩, m⟩ ⟨⟨r', p'⟩, m'⟩ h
  simp only [xmssClaimBytes, HashSig.PublicKey.toBytes, List.append_assoc] at h
  obtain ⟨hr, h⟩ := List.append_inj h (by simp [HashSig.littleEndianBytes])
  obtain ⟨hp, hm⟩ := List.append_inj h (by simp [HashSig.littleEndianBytes])
  rw [littleEndianBytes_injective _ hr, littleEndianBytes_injective _ hp,
    littleEndianBytes_injective _ hm]

theorem xmssClaimListPreimage_injective : Function.Injective xmssClaimListPreimage :=
  flatMap_injective (n := 64) (by decide)
    (fun _ ↦ by simp [xmssClaimBytes, HashSig.PublicKey.toBytes, HashSig.littleEndianBytes])
    xmssClaimBytes_injective

/-- **A leanXMSS leaf's statement digest binds its claims.** -/
theorem xmssStatementBinds : XmssStatementBinds := by
  intro claims claims' h
  by_cases hp : xmssStatementPreimage claims = xmssStatementPreimage claims'
  · by_cases hq : xmssClaimListPreimage claims = xmssClaimListPreimage claims'
    · exact Or.inl (xmssClaimListPreimage_injective hq)
    · refine Or.inr (Or.inr ⟨hq, ?_⟩)
      simp only [xmssStatementPreimage, statementPreimage] at hp
      exact digestBytes_injective
        (List.append_cancel_left (List.append_cancel_right (List.append_cancel_right hp)))
  · exact Or.inr (Or.inl ⟨hp, h⟩)

end LeanCircuitFormal

end
