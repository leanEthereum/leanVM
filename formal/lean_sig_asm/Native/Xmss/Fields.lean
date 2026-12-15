module

public import Native.Xmss.Layout

/-!
# The decoders are the statement's readers

`verifyFieldsWithKeccak`: leanXMSS verification on a key's and a signature's fields, over
Keccak-f[1600]. `LeanXmss.verifyWithKeccak` runs it on the fields its byte inputs hold, which are
`decodePk`'s and `decodeSig`'s (`fields_publicKey`, `fields_signature`); a message's bytes are
`decodeMsg`'s (`decodeMsg_toList`). So `verifyWithKeccak` on bytes is `verifyFieldsWithKeccak` on
the decoded inputs (`verifyWithKeccak_mk`).
-/

namespace Native.XmssVerifier

open LeanXmss HashSig

@[expose] public section

/-- leanXMSS verification on the key's and the signature's fields, over Keccak-f[1600]. -/
def verifyFieldsWithKeccak (pk : PublicKeyFields) (leafIndex : LeafIndex) (msg : Message)
    (sig : SignatureFields) : Bool :=
  Id.run (Verification.verifyFields (m := Id) LeanVM.Semantics.keccakF1600 pk leafIndex msg sig)

end

public section

/-- Two slices with the same bounds are equal. -/
private theorem take_drop_congr (l : List UInt8) {a a' b b' : Nat} (ha : a = a') (hb : b = b') :
    (l.drop b).take a = (l.drop b').take a' := by
  rw [ha, hb]

private theorem ofLittleEndianBytes_eq (n : Nat) (l : List UInt8) :
    ofLittleEndianBytes n l = BitVec.ofNat (8 * n) (leNatBytes l) := rfl

/-- The statement's reader of a public key is `decodePk`. -/
theorem fields_publicKey (pk : Vector UInt8 40) : (PublicKey.mk pk).fields = decodePk pk.toList := by
  have hd : (pk.toList.drop 20).take 20 = pk.toList.drop 20 :=
    List.take_of_length_le (by simp)
  simp only [PublicKey.fields, decodePk, sliceBytes, List.drop_zero, hd]
  rfl

/-- The bytes of a message are `decodeMsg`'s. -/
theorem decodeMsg_toList (msg : Vector UInt8 40) : decodeMsg msg.toList = ⟨msg⟩ := by
  rw [decodeMsg]
  apply congrArg Message.mk
  apply Vector.ext
  intro i hi
  simp

/-- The statement's reader of a signature is `decodeSig`. -/
theorem fields_signature (sig : Vector UInt8 2260) :
    (Signature.mk sig).fields = decodeSig sig.toList := by
  simp only [Signature.fields, decodeSig, chainCount]
  congr 1
  · funext i
    have hi : i.val < 80 := i.isLt
    simp only [digestsOfPayload, ofLittleEndianBytes_eq, sliceBytes, List.take_take, List.drop_take,
      List.drop_drop]
    exact congrArg _ (congrArg _ (take_drop_congr _ (by omega) (by omega)))
  · funext j
    simp only [digestsOfPayload, ofLittleEndianBytes_eq, sliceBytes, List.drop_drop]
    exact congrArg _ (congrArg _ (take_drop_congr _ rfl (by omega)))

/-- **`verifyWithKeccak` on bytes** is `verifyFieldsWithKeccak` on the decoded inputs, at the leaf index beside them. -/
theorem verifyWithKeccak_mk (pk msg : Vector UInt8 40) (e : LeafIndex) (sig : Vector UInt8 2260) :
    verifyWithKeccak ⟨pk⟩ e ⟨msg⟩ ⟨sig⟩ =
      verifyFieldsWithKeccak (decodePk pk.toList) e (decodeMsg msg.toList) (decodeSig sig.toList) := by
  rw [decodeMsg_toList, ← fields_publicKey, ← fields_signature]
  rfl

end

end Native.XmssVerifier
