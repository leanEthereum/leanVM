module

public import NativeRustc.Xmss.Spec
public import Native.Xmss.Layout

/-!
# `xmss_verify` is leanXMSS verification

The Rust model of `xmss_verify` on raw byte buffers (`xmssVerifyBytes`) parses the key and the
signature and the leaf index beside it (`PublicKey.fromBytes`, `Signature.fromBytes`) into the bytes of the statement's decoded
values (`decodePk`, `decodeMsg`, `decodeSig`), so it is `verifyFieldsWithKeccak` of them for every
40-byte key, 40-byte message and 2260-byte signature and every leaf index `e` (`verify_decode_bytes`), which is
`LeanXmss.verifyWithKeccak` of the bytes (`Native.XmssVerifier.verifyWithKeccak_mk`).
-/

@[expose] public section

namespace NativeRustc.Xmss

open HashSig LeanXmss LeanVM.Protocol.KeccakHash Native Native.Keccak

private theorem leNatBytes_eq (b : List UInt8) : XmssVerifier.leNatBytes b = leNat b := rfl
private theorem sliceBytes_eq (b : List UInt8) (off len : Nat) :
    XmssVerifier.sliceBytes b off len = slice b off len := rfl

private theorem length_slice_le {b : List UInt8} {off len : Nat} (h : off + len ≤ b.length) :
    (slice b off len).length = len := by
  simp only [slice, List.length_take, List.length_drop]
  omega

private theorem pk_fromBytes_raw (pk : List UInt8) (hpk : pk.length = 40) :
    PublicKey.fromBytes pk =
      ⟨le20 (XmssVerifier.decodePk pk).root,
        littleEndianBytes 20 (XmssVerifier.decodePk pk).parameter⟩ := by
  have hp1 : (pk.take 20).length = 20 := by simp [hpk]
  have hp2 : (pk.drop 20).length = 20 := by simp [hpk]
  rw [PublicKey.fromBytes, XmssVerifier.decodePk]
  dsimp only
  rw [sliceBytes_eq, sliceBytes_eq, leNatBytes_eq, leNatBytes_eq]
  have hs1 : slice pk 0 20 = pk.take 20 := by simp [slice]
  have hs2 : slice pk 20 20 = pk.drop 20 := by
    rw [slice, List.take_of_length_le (by omega : (pk.drop 20).length ≤ 20)]
  rw [hs1, hs2, le20_ofLeNat (pk.take 20) hp1, littleEndianBytes_ofLeNat 20 (pk.drop 20) hp2]

private theorem msg_fromBytes_raw (msg : List UInt8) (hmsg : msg.length = 40) :
    msg = (XmssVerifier.decodeMsg msg).bytes.toList := by
  apply List.ext_getElem (by simp [hmsg])
  intro i h1 h2
  simp [XmssVerifier.decodeMsg, h1]

private theorem randomizer_fromBytes_raw (e : UInt32) (sig : List UInt8) (hsig : sig.length = 2260) :
    (Signature.fromBytes e sig).randomizer = le20 (XmssVerifier.decodeSig sig).randomizer := by
  rw [Signature.fromBytes, XmssVerifier.decodeSig]
  dsimp only
  rw [sliceBytes_eq, leNatBytes_eq]
  exact (le20_ofLeNat (slice sig 0 20) (length_slice_le (by omega))).symm

private theorem chainValues_fromBytes_raw (e : UInt32) (sig : List UInt8) (hsig : sig.length = 2260) :
    (Signature.fromBytes e sig).chainValues =
      List.ofFn fun i ↦ le20 ((XmssVerifier.decodeSig sig).chainValues i) := by
  apply List.ext_getElem (by simp [Signature.fromBytes, chainCount])
  intro i h1 _
  have hi : i < 80 := by simpa [Signature.fromBytes] using h1
  simp only [Signature.fromBytes, XmssVerifier.decodeSig, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, sliceBytes_eq, leNatBytes_eq]
  exact (le20_ofLeNat (slice sig (20 + 20 * i) 20) (length_slice_le (by omega))).symm

private theorem path_fromBytes_raw (e : UInt32) (sig : List UInt8) (hsig : sig.length = 2260) :
    (Signature.fromBytes e sig).path =
      List.ofFn fun j ↦ le20 ((XmssVerifier.decodeSig sig).authenticationPath j) := by
  apply List.ext_getElem (by simp [Signature.fromBytes, logLifetime])
  intro j h1 _
  have hj : j < 32 := by simpa [Signature.fromBytes] using h1
  simp only [Signature.fromBytes, XmssVerifier.decodeSig, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, sliceBytes_eq, leNatBytes_eq]
  exact (le20_ofLeNat (slice sig (1620 + 20 * j) 20) (length_slice_le (by omega))).symm

/-- **Raw-byte `xmss_verify` is leanXMSS verification** against
`decodePk`/`decodeMsg`/`decodeSig`, at the leaf index `e` beside the signature. -/
theorem verify_decode_bytes (pk msg sig : List UInt8) (e : UInt32)
    (hpk : pk.length = 40) (hmsg : msg.length = 40) (hsig : sig.length = 2260) :
    xmssVerifyBytes pk msg sig e =
      Native.XmssVerifier.verifyFieldsWithKeccak (Native.XmssVerifier.decodePk pk)
        (Native.XmssVerifier.leafOf e) (Native.XmssVerifier.decodeMsg msg)
        (Native.XmssVerifier.decodeSig sig) := by
  have h := verify_spec (XmssVerifier.decodePk pk) (XmssVerifier.leafOf e)
    (XmssVerifier.decodeMsg msg) (XmssVerifier.decodeSig sig) (Signature.fromBytes e sig) rfl
    (randomizer_fromBytes_raw e sig hsig) (chainValues_fromBytes_raw e sig hsig)
    (path_fromBytes_raw e sig hsig)
  rw [← pk_fromBytes_raw pk hpk, ← msg_fromBytes_raw msg hmsg] at h
  exact h

end NativeRustc.Xmss
