module

public import NativeRustc.Xmss.Spec

/-!
# `xmss_verify` is leanXMSS verification

The Rust model of `xmss_verify` on raw byte buffers (`xmssVerifyBytes`) is the statement's
verification for every 40-byte key, 40-byte message and 2264-byte signature
(`xmssVerifyBytes_eq_verify`): the parsed signature's fields are the statement's, slices of the
bytes (`fromBytes_chainValues`, `fromBytes_path`).
-/

@[expose] public section

namespace NativeRustc.Xmss

open NativeRustc.Keccak Native.Keccak

/-- The statement's big-endian number of the reversed bytes is the little-endian number. -/
theorem ofBigEndian_reverse (b : List UInt8) :
    _root_.HashSig.ofBigEndian b.reverse = leNat b := by
  rw [_root_.HashSig.ofBigEndian, List.foldl_reverse, leNat]
  congr 1
  funext x acc
  omega

/-- **The parsed chain values** are the statement's. -/
theorem fromBytes_chainValues (sig : Vector UInt8 _root_.LeanXmss.signatureByteCount) :
    (Signature.fromBytes sig.toList).chainValues =
      (⟨sig⟩ : _root_.LeanXmss.Signature).chainValues := by
  simp only [Signature.fromBytes, _root_.LeanXmss.Signature.chainValues, _root_.HashSig.chunks,
    slice, List.drop_drop]
  refine List.map_congr_left fun i _ ↦ ?_
  rfl

/-- **The parsed path** is the statement's. -/
theorem fromBytes_path (sig : Vector UInt8 _root_.LeanXmss.signatureByteCount) :
    (Signature.fromBytes sig.toList).path = (⟨sig⟩ : _root_.LeanXmss.Signature).path := by
  simp only [Signature.fromBytes, _root_.LeanXmss.Signature.path, _root_.HashSig.chunks,
    slice, List.drop_drop]
  refine List.map_congr_left fun i _ ↦ ?_
  rfl

/-- **`xmss_verify` is leanXMSS verification**: on the raw bytes of a key, a message and a
signature, the Rust model is the statement's `verify`. -/
theorem xmssVerifyBytes_eq_verify (pk msg : Vector UInt8 40)
    (sig : Vector UInt8 _root_.LeanXmss.signatureByteCount) :
    xmssVerifyBytes pk.toList msg.toList sig.toList =
      _root_.LeanXmss.verify ⟨pk⟩ ⟨msg⟩ ⟨sig⟩ := by
  have hlen : sig.toList.length = 2264 := Vector.length_toList.trans rfl
  have he : (Signature.fromBytes sig.toList).leafIndex =
      (⟨sig⟩ : _root_.LeanXmss.Signature).leafIndex.toUInt32 := by
    simp only [Signature.fromBytes, u32Of, _root_.LeanXmss.Signature.leafIndex]
    rw [List.take_of_length_le (by simp [hlen]), ← ofBigEndian_reverse, List.reverse_reverse]
  have hlt : (⟨sig⟩ : _root_.LeanXmss.Signature).leafIndex < 2 ^ 32 := by
    simp only [_root_.LeanXmss.Signature.leafIndex]
    rw [← List.reverse_reverse (sig.toList.take 4), ofBigEndian_reverse]
    have := leNat_lt (sig.toList.take 4).reverse
    rwa [show (sig.toList.take 4).reverse.length = 4 by simp [hlen],
      show (256 : Nat) ^ 4 = 2 ^ 32 by norm_num] at this
  have hrand : (Signature.fromBytes sig.toList).randomizer =
      (⟨sig⟩ : _root_.LeanXmss.Signature).randomizer := rfl
  have hv : (⟨sig⟩ : _root_.LeanXmss.Signature).chainValues.length = 80 := by
    simp [_root_.LeanXmss.Signature.chainValues, _root_.HashSig.chunks]
    rfl
  have hroot : pk.toList.drop 20 = (⟨pk⟩ : _root_.LeanXmss.PublicKey).root := rfl
  have hpar : pk.toList.take 20 = (⟨pk⟩ : _root_.LeanXmss.PublicKey).parameter := rfl
  have hmsg : msg.toList = (⟨msg⟩ : _root_.HashSig.Message).bytes.toList := rfl
  unfold xmssVerifyBytes verify _root_.LeanXmss.verify
  simp only [PublicKey.fromBytes, he, hrand, fromBytes_chainValues, fromBytes_path, hroot, hpar]
  rw [hmsg, wotsLeaf_eq _ _ _ _ ⟨msg⟩ _ hv]
  dsimp only
  split_ifs with hx
  · rfl
  · rw [root_eq _ _ hlt]

end NativeRustc.Xmss
