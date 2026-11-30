/-
  LeanVM.Facts.ClaimBytes

  A claim's `64` bytes as its key's two `16`-byte halves and its message, for both schemes.
-/

module

public import Statement.LeanVmGuest
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
public import EthLib.Base.Proofs.ByteList

/-!
# A claim's bytes in halves

The statement hashes a claim as its key's bytes (`xmssPublicKeyBytes`: root, then parameter;
`sphincsPublicKeyBytes`: `PK.seed`, then `PK.root`) and its message (`claimBytes`). The guest
holds either scheme's claim as four cells, the key's two halves then the message's two
(`claim_cells`, `crates/aggregation/src/statement.rs`); `claimBytesOf a b m` is those bytes, and
`claimBytes_xmss`, `claimBytes_sphincs` restate the statement's at each scheme. A key's halves are
EthLib's lanes (leanXMSS) or bytes (leanSPHINCS), held as the `128`-bit numbers of their bytes
(`xmssRoot`, `xmssParam`, `bytes_eq_littleEndianBytes`; `sphincsSeed`, `sphincsRoot`,
`littleEndianBytes_bits128`).
-/

namespace LeanVM.Node

@[expose] public section

/-- A claim's `64` bytes: two `16`-byte halves of its key, then its `32`-byte message. -/
def claimBytesOf (a b : BitVec 128) (message : BitVec 256) : List UInt8 :=
  HashSig.littleEndianBytes 16 a ++ HashSig.littleEndianBytes 16 b ++
    HashSig.littleEndianBytes 32 message

/-- Two lanes' `16` bytes are the little-endian bytes of their number. -/
theorem bytes_eq_littleEndianBytes (w : EthLib.Cryptography.Hash.Keccak.Lanes2) :
    w.bytes.toList = HashSig.littleEndianBytes 16 (BitVec.ofNat 128 w.toNat) := by
  rw [EthLib.Cryptography.Hash.Keccak.Lanes2.bytes_eq_toLE]
  simp only [HashSig.littleEndianBytes, EthLib.Base.ByteOrder.toLE, Vector.toList_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  apply UInt8.toNat_inj.mp
  have hlt := w.toNat_lt
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hlt, UInt8.toNat_ofNat']

/-- Two lanes are determined by their `128`-bit number. -/
theorem lanes_inj_of_ofNat {a b : EthLib.Cryptography.Hash.Keccak.Lanes2}
    (h : BitVec.ofNat 128 a.toNat = BitVec.ofNat 128 b.toNat) : a = b := by
  apply EthLib.Cryptography.Hash.Keccak.Lanes2.toNat_injective
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt a.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt] at this

/-- A leanXMSS claim's root, as a `128`-bit number. -/
def xmssRoot (c : LeanXmssClaim) : BitVec 128 := BitVec.ofNat 128 c.1.root.toNat

/-- A leanXMSS claim's parameter, as a `128`-bit number. -/
def xmssParam (c : LeanXmssClaim) : BitVec 128 := BitVec.ofNat 128 c.1.publicParam.toNat

/-- A leanXMSS claim's bytes: its root, its parameter, its message. -/
theorem claimBytes_xmss (c : LeanXmssClaim) :
    claimBytes xmssPublicKeyBytes c = claimBytesOf (xmssRoot c) (xmssParam c) c.2 := by
  unfold claimBytes xmssPublicKeyBytes claimBytesOf xmssRoot xmssParam
  rw [bytes_eq_littleEndianBytes, bytes_eq_littleEndianBytes]

theorem claimListPreimage_xmss (l : List LeanXmssClaim) :
    claimListPreimage xmssPublicKeyBytes l =
      l.flatMap fun c ↦ claimBytesOf (xmssRoot c) (xmssParam c) c.2 := by
  unfold claimListPreimage
  congr 1
  funext c
  exact claimBytes_xmss c

/-- The little-endian number of bytes. -/
def bytesNat (bytes : List UInt8) : Nat := bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0

theorem bytesNat_lt : ∀ bytes : List UInt8, bytesNat bytes < 256 ^ bytes.length
  | [] => by simp [bytesNat]
  | b :: bytes => by
      have := bytesNat_lt bytes
      have hb := b.toNat_lt
      simp only [bytesNat, List.foldr_cons, List.length_cons, pow_succ] at this ⊢
      omega

theorem bytesNat_byte : ∀ (bytes : List UInt8) (i : Nat) (hi : i < bytes.length),
    bytesNat bytes / 256 ^ i % 256 = bytes[i].toNat
  | [], i, hi => absurd hi (by simp)
  | b :: bytes, 0, _ => by
      have hb := b.toNat_lt
      simp only [bytesNat, List.foldr_cons, pow_zero, Nat.div_one, List.getElem_cons_zero]
      omega
  | b :: bytes, i + 1, hi => by
      have := bytesNat_byte bytes i (by simpa using hi)
      have hb := b.toNat_lt
      simp only [bytesNat, List.foldr_cons, List.getElem_cons_succ, pow_succ',
        ← Nat.div_div_eq_div_mul] at this ⊢
      rw [show (b.toNat + 256 * List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 bytes) / 256 =
        List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 bytes by omega]
      exact this

/-- `16` bytes as the `128`-bit number they encode, the low first. -/
def bits128 (v : EthLib.Cryptography.Sphincs.Digest) : BitVec 128 := BitVec.ofNat 128 (bytesNat v.toList)

theorem toNat_bits128 (v : EthLib.Cryptography.Sphincs.Digest) : (bits128 v).toNat = bytesNat v.toList := by
  have := bytesNat_lt v.toList
  rw [Vector.length_toList] at this
  rw [bits128, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    simpa [EthLib.Cryptography.Sphincs.Constants.N] using this)]

/-- **`16` bytes are the bytes of their number.** -/
theorem littleEndianBytes_bits128 (v : EthLib.Cryptography.Sphincs.Digest) :
    HashSig.littleEndianBytes 16 (bits128 v) = v.toList := by
  apply List.ext_getElem
    (by simp only [HashSig.littleEndianBytes, List.length_ofFn]; exact (Vector.length_toList (xs := v)).symm)
  intro i h1 h2
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show (bits128 v).toNat = bytesNat v.toList from toNat_bits128 v, pow_mul]
  exact bytesNat_byte v.toList i h2

/-- A leanSPHINCS claim's `PK.seed`, as a `128`-bit number. -/
def sphincsSeed (c : LeanSphincsClaim) : BitVec 128 := bits128 c.1.pkSeed

/-- A leanSPHINCS claim's `PK.root`, as a `128`-bit number. -/
def sphincsRoot (c : LeanSphincsClaim) : BitVec 128 := bits128 c.1.root

/-- A leanSPHINCS claim's bytes: `PK.seed`, `PK.root`, its message. -/
theorem claimBytes_sphincs (c : LeanSphincsClaim) :
    claimBytes sphincsPublicKeyBytes c = claimBytesOf (sphincsSeed c) (sphincsRoot c) c.2 := by
  unfold claimBytes sphincsPublicKeyBytes claimBytesOf sphincsSeed sphincsRoot
  rw [littleEndianBytes_bits128, littleEndianBytes_bits128, EthLib.Base.toList_eq_data_toList,
    EthLib.Cryptography.Sphincs.encodePublicKey, ByteArray.data_append, Array.toList_append]
  rfl

theorem claimListPreimage_sphincs (l : List LeanSphincsClaim) :
    claimListPreimage sphincsPublicKeyBytes l =
      l.flatMap fun c ↦ claimBytesOf (sphincsSeed c) (sphincsRoot c) c.2 := by
  unfold claimListPreimage
  congr 1
  funext c
  exact claimBytes_sphincs c

end
end LeanVM.Node
