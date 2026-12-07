module

public import NativeRustc.Xmss.Spec
public import Native.Xmss.Layout

/-!
# `xmss_verify` is leanXMSS verification

The Rust model of `xmss_verify` on raw byte buffers (`xmssVerifyBytes`) parses the key and the
signature (`PublicKey.fromBytes`, `Signature.fromBytes`) into the bytes of the statement's decoded
values (`decodePk`, `decodeMsg`, `decodeSig`), so it is `verifyFieldsWithKeccak` of them for every
32-byte key, 32-byte message and 1556-byte signature (`verify_decode_bytes`), which is
`LeanXmss.verifyWithKeccak` of the bytes (`Native.XmssVerifier.verifyWithKeccak_mk`).
-/

@[expose] public section

namespace NativeRustc.Xmss

open HashSig LeanXmss LeanVM.Protocol.KeccakHash Native Native.Keccak

theorem littleEndianBytes_ofLeNat (n : Nat) (b : List UInt8) (hb : b.length = n) :
    HashSig.littleEndianBytes n (BitVec.ofNat (8 * n) (leNat b)) = b := by
  rw [littleEndianBytes_eq_leBytes]
  apply List.ext_getElem (by simp [leBytes, hb])
  intro k h1 h2
  have hk : k < b.length := h2
  have hlt : leNat b < 2 ^ (8 * n) := by
    have := leNat_lt b
    rw [hb, show 256 ^ n = 2 ^ (8 * n) by rw [pow_mul]; rfl] at this
    exact this
  apply UInt8.toNat_inj.mp
  simp only [leBytes, List.getElem_map, List.getElem_range, UInt8.toNat_ofNat',
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact leNat_div_mod b hk

theorem le16_ofLeNat (b : List UInt8) (hb : b.length = 16) :
    le16 (BitVec.ofNat 128 (leNat b)) = b :=
  littleEndianBytes_ofLeNat 16 b hb

private theorem leNatBytes_eq (b : List UInt8) : XmssVerifier.leNatBytes b = leNat b := rfl
private theorem sliceBytes_eq (b : List UInt8) (off len : Nat) :
    XmssVerifier.sliceBytes b off len = slice b off len := rfl

private theorem length_slice_le {b : List UInt8} {off len : Nat} (h : off + len ≤ b.length) :
    (slice b off len).length = len := by
  simp only [slice, List.length_take, List.length_drop]
  omega

private theorem pk_fromBytes_raw (pk : List UInt8) (hpk : pk.length = 32) :
    PublicKey.fromBytes pk =
      ⟨le16 (XmssVerifier.decodePk pk).root,
        littleEndianBytes 16 (XmssVerifier.decodePk pk).parameter⟩ := by
  have hp1 : (pk.take 16).length = 16 := by simp [hpk]
  have hp2 : (pk.drop 16).length = 16 := by simp [hpk]
  rw [PublicKey.fromBytes, XmssVerifier.decodePk]
  dsimp only
  rw [sliceBytes_eq, sliceBytes_eq, leNatBytes_eq, leNatBytes_eq]
  have hs1 : slice pk 0 16 = pk.take 16 := by simp [slice]
  have hs2 : slice pk 16 16 = pk.drop 16 := by
    rw [slice, List.take_of_length_le (by omega : (pk.drop 16).length ≤ 16)]
  rw [hs1, hs2, le16_ofLeNat (pk.take 16) hp1, littleEndianBytes_ofLeNat 16 (pk.drop 16) hp2]

private theorem msg_fromBytes_raw (msg : List UInt8) (hmsg : msg.length = 32) :
    msg = (XmssVerifier.decodeMsg msg).bytes.toList := by
  apply List.ext_getElem (by simp [hmsg])
  intro i h1 h2
  simp [XmssVerifier.decodeMsg, h1]

private theorem leafIndex_fromBytes_raw (sig : List UInt8) :
    (Signature.fromBytes sig).leafIndex.toNat = (XmssVerifier.decodeSig sig).leafIndex.val := by
  simp only [Signature.fromBytes, u32Of, XmssVerifier.decodeSig, UInt32.toNat_ofNat',
    BitVec.toNat_ofNat, sliceBytes_eq, leNatBytes_eq, slice, List.drop_zero, List.take_take,
    Nat.min_self]

private theorem randomizer_fromBytes_raw (sig : List UInt8) (hsig : sig.length = 1556) :
    (Signature.fromBytes sig).randomizer = le16 (XmssVerifier.decodeSig sig).randomizer := by
  rw [Signature.fromBytes, XmssVerifier.decodeSig]
  dsimp only
  rw [sliceBytes_eq, leNatBytes_eq]
  exact (le16_ofLeNat (slice sig 4 16) (length_slice_le (by omega))).symm

private theorem chainValues_fromBytes_raw (sig : List UInt8) (hsig : sig.length = 1556) :
    (Signature.fromBytes sig).chainValues =
      List.ofFn fun i ↦ le16 ((XmssVerifier.decodeSig sig).chainValues i) := by
  apply List.ext_getElem (by simp [Signature.fromBytes, chainCount])
  intro i h1 _
  have hi : i < 64 := by simpa [Signature.fromBytes] using h1
  simp only [Signature.fromBytes, XmssVerifier.decodeSig, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, sliceBytes_eq, leNatBytes_eq]
  exact (le16_ofLeNat (slice sig (20 + 16 * i) 16) (length_slice_le (by omega))).symm

private theorem path_fromBytes_raw (sig : List UInt8) (hsig : sig.length = 1556) :
    (Signature.fromBytes sig).path =
      List.ofFn fun j ↦ le16 ((XmssVerifier.decodeSig sig).authenticationPath j) := by
  apply List.ext_getElem (by simp [Signature.fromBytes, logLifetime])
  intro j h1 _
  have hj : j < 32 := by simpa [Signature.fromBytes] using h1
  simp only [Signature.fromBytes, XmssVerifier.decodeSig, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, sliceBytes_eq, leNatBytes_eq]
  exact (le16_ofLeNat (slice sig (1044 + 16 * j) 16) (length_slice_le (by omega))).symm

/-- **Raw-byte `xmss_verify` is leanXMSS verification** against
`decodePk`/`decodeMsg`/`decodeSig`. -/
theorem verify_decode_bytes (pk msg sig : List UInt8)
    (hpk : pk.length = 32) (hmsg : msg.length = 32) (hsig : sig.length = 1556) :
    xmssVerifyBytes pk msg sig =
      Native.XmssVerifier.verifyFieldsWithKeccak (Native.XmssVerifier.decodePk pk)
        (Native.XmssVerifier.decodeMsg msg) (Native.XmssVerifier.decodeSig sig) := by
  have h := verify_spec (XmssVerifier.decodePk pk) (XmssVerifier.decodeMsg msg)
    (XmssVerifier.decodeSig sig) (Signature.fromBytes sig) (leafIndex_fromBytes_raw sig)
    (randomizer_fromBytes_raw sig hsig) (chainValues_fromBytes_raw sig hsig)
    (path_fromBytes_raw sig hsig)
  rw [← pk_fromBytes_raw pk hpk, ← msg_fromBytes_raw msg hmsg] at h
  exact h

end NativeRustc.Xmss
