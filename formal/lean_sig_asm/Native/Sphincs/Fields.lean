module

public import Native.Sphincs.Layout

/-!
# The decoders are the statement's readers

`verifyFieldsWithKeccak`: leanSPHINCS verification on a key's and a signature's fields, over
Keccak-f[1600]. `Sphincs.verifyWithKeccak` runs it on the fields its byte inputs hold, which are
`decodePk`'s and `decodeSig`'s (`fields_publicKey`, `fields_signature`); a message's bytes are
`decodeMsg`'s (`decodeMsg_toList`). So `verifyWithKeccak` on bytes is `verifyFieldsWithKeccak` on
the decoded inputs (`verifyWithKeccak_mk`).
-/

namespace Native.SphincsVerifier

open _root_.Sphincs HashSig

@[expose] public section

/-- leanSPHINCS verification on the key's and the signature's fields, over Keccak-f[1600]. -/
def verifyFieldsWithKeccak (pk : PublicKeyFields) (msg : Message) (sig : SignatureFields) : Bool :=
  Id.run (Verification.verifyFields (m := Id) LeanVM.Semantics.keccakF1600 pk msg sig)

end

public section

/-- Two slices with the same bounds are equal. -/
private theorem take_drop_congr (l : List UInt8) {a a' b b' : Nat} (ha : a = a') (hb : b = b') :
    (l.drop b).take a = (l.drop b').take a' := by
  rw [ha, hb]

private theorem ofLittleEndianBytes_eq (l : List UInt8) :
    ofLittleEndianBytes 16 l = BitVec.ofNat 128 (leNatBytes l) := rfl

/-- The statement's reader of a public key is `decodePk`. -/
theorem fields_publicKey (pk : Vector UInt8 32) : (PublicKey.mk pk).fields = decodePk pk.toList := by
  have hd : (pk.toList.drop 16).take 16 = pk.toList.drop 16 :=
    List.take_of_length_le (by simp)
  simp only [PublicKey.fields, decodePk, sliceBytes, List.drop_zero, hd]
  rfl

/-- The bytes of a message are `decodeMsg`'s. -/
theorem decodeMsg_toList (msg : Vector UInt8 32) : decodeMsg msg.toList = ⟨msg⟩ := by
  rw [decodeMsg]
  apply congrArg Message.mk
  apply Vector.ext
  intro i hi
  simp

/-- The statement's reader of a signature is `decodeSig`. -/
theorem fields_signature (sig : Vector UInt8 7740) :
    (Signature.mk sig).fields = decodeSig sig.toList := by
  simp only [Signature.fields, decodeSig]
  congr 1
  · funext tree
    have ht := tree.isLt
    simp only [forsTreeCount] at ht
    simp only [ForsTreeOpening.ofBytes, sliceBytes, ofLittleEndianBytes_eq, List.take_take,
      List.drop_take, List.drop_drop, forsOpeningByteCount, forsTreeOpeningByteCount, forsTreeHeight,
      forsTreeCount]
    congr 1
    · exact congrArg _ (congrArg _ (take_drop_congr _ (by omega) (by omega)))
    · funext z
      have hz : z.val < 10 := z.isLt
      simp only [digestsOfPayload, ofLittleEndianBytes_eq, List.take_take, List.drop_take,
        List.drop_drop]
      exact congrArg _ (congrArg _ (take_drop_congr _ (by omega) (by omega)))
  · funext layer
    have hoff : sigByteLayerOff layer.val = 16 + forsOpeningByteCount + layerSignatureOffset layer := by
      fin_cases layer <;> decide
    have hlen : layerSignatureByteCount layer = 4 + 16 * (64 + layerHeight layer) := rfl
    have hc : chainCount = 64 := rfl
    simp only [LayerSignature.ofBytes, ofBigEndianBytes, sliceBytes, hoff, hlen, hc, List.take_take,
      List.drop_take, List.drop_drop]
    congr 1
    · rw [Nat.min_eq_left (by omega)]
      rfl
    · funext i
      have hi : i.val < 64 := i.isLt
      simp only [digestsOfPayload, ofLittleEndianBytes_eq, List.take_take, List.drop_take,
        List.drop_drop]
      exact congrArg _ (congrArg _ (take_drop_congr _ (by omega) (by omega)))
    · funext j
      simp only [digestsOfPayload, ofLittleEndianBytes_eq, List.take_take, List.drop_take,
        List.drop_drop]
      exact congrArg _ (congrArg _ (take_drop_congr _ (by omega) (by omega)))

/-- **`verifyWithKeccak` on bytes** is `verifyFieldsWithKeccak` on the decoded inputs. -/
theorem verifyWithKeccak_mk (pk msg : Vector UInt8 32) (sig : Vector UInt8 7740) :
    verifyWithKeccak ⟨pk⟩ ⟨msg⟩ ⟨sig⟩ =
      verifyFieldsWithKeccak (decodePk pk.toList) (decodeMsg msg.toList) (decodeSig sig.toList) := by
  rw [decodeMsg_toList, ← fields_publicKey, ← fields_signature]
  rfl

end

end Native.SphincsVerifier
