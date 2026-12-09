module

public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Ram.Lang.Flat.Encode
import Common.Codec
import LeanXmss.Codec
import Sphincs.Codec

/-!
# Signatures as bytes, as the decoder's program writes them

The program writes a signature's bytes onto a tail with `bytesOnto k n` (the `k` low bytes of `n`,
little-endian) and `be4Onto` (a counter's 4 bytes, big-endian). The equations
(`xmssToSignature_eq`, `sphincsToSignature_eq`) are the compiler's rewrites
(`Ram/Decoder/Lib.lean`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Guest

@[expose] public section

/-! ## A value's bytes -/

/-- The `k` low bytes of `n`, little-endian, before `tl`. -/
def bytesOnto : ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | k + 1, n, tl => UInt8.ofNat n :: bytesOnto k (n >>> 8) tl

/-- A 32-bit number's four bytes, big-endian, before `tl`. -/
def be4Onto (n : ℕ) (tl : List UInt8) : List UInt8 :=
  UInt8.ofNat (n >>> 24) :: UInt8.ofNat (n >>> 16) :: UInt8.ofNat (n >>> 8) :: UInt8.ofNat n :: tl

theorem length_bytesOnto : ∀ (k n : ℕ) (tl : List UInt8),
    (bytesOnto k n tl).length = k + tl.length
  | 0, _, _ => by simp [bytesOnto]
  | k + 1, n, tl => by rw [bytesOnto, List.length_cons, length_bytesOnto k]; omega

/-- **`bytesOnto` writes `B1.Sig.leBytes`.** -/
theorem bytesOnto_eq_leBytes : ∀ (k n : ℕ) (tl : List UInt8),
    bytesOnto k n tl = B1.Sig.leBytes n k ++ tl
  | 0, _, _ => by simp [bytesOnto, B1.Sig.leBytes]
  | k + 1, n, tl => by
    have h1 : B1.Sig.leBytes n 1 = [UInt8.ofNat n] := by simp [B1.Sig.leBytes]
    rw [bytesOnto, bytesOnto_eq_leBytes k, Nat.add_comm k 1, ← B1.Sig.leBytes_append, h1,
      Nat.shiftRight_eq_div_pow, pow_one]
    rfl

/-- **`bytesOnto` writes a bit vector's little-endian bytes.** -/
theorem bytesOnto_eq (k : ℕ) (v : BitVec (8 * k)) (tl : List UInt8) :
    bytesOnto k v.toNat tl = HashSig.littleEndianBytes k v ++ tl := by
  rw [bytesOnto_eq_leBytes, B1.Sig.bytesLE_eq]

/-- The `18` low bytes of `n`, little-endian, before `tl`, written out: each byte off `n`
itself, no loop. -/
def digest18Onto (n : ℕ) (tl : List UInt8) : List UInt8 :=
  UInt8.ofNat n :: UInt8.ofNat (n >>> 8) :: UInt8.ofNat (n >>> 16) :: UInt8.ofNat (n >>> 24) ::
    UInt8.ofNat (n >>> 32) :: UInt8.ofNat (n >>> 40) :: UInt8.ofNat (n >>> 48) ::
    UInt8.ofNat (n >>> 56) :: UInt8.ofNat (n >>> 64) :: UInt8.ofNat (n >>> 72) ::
    UInt8.ofNat (n >>> 80) :: UInt8.ofNat (n >>> 88) :: UInt8.ofNat (n >>> 96) ::
    UInt8.ofNat (n >>> 104) :: UInt8.ofNat (n >>> 112) :: UInt8.ofNat (n >>> 120) ::
    UInt8.ofNat (n >>> 128) :: UInt8.ofNat (n >>> 136) :: tl

theorem digest18Onto_eq (n : ℕ) (tl : List UInt8) : digest18Onto n tl = bytesOnto 18 n tl := by
  simp only [digest18Onto, bytesOnto, ← Nat.shiftRight_add]

/-- A digest's bytes. -/
theorem bytesOnto_digest (d : HashSig.Digest) (tl : List UInt8) :
    digest18Onto d.toNat tl = HashSig.littleEndianBytes 18 d ++ tl :=
  (digest18Onto_eq _ tl).trans (bytesOnto_eq 18 d tl)

/-- A cell's bytes: its number's. -/
theorem bytesOnto_cell (a : E) (tl : List UInt8) :
    bytesOnto 16 (B1.Sig.cellNat a) tl = Value.Keccak.cellBytes a ++ tl := by
  rw [bytesOnto_eq_leBytes, B1.Sig.cellBytes_eq_leBytes]

/-- **`be4Onto` writes a counter's big-endian bytes.** -/
theorem be4Onto_eq (c : Sphincs.EncodingCounter) (tl : List UInt8) :
    be4Onto c.toNat tl = HashSig.bigEndianBytes 4 c ++ tl := by
  simp only [be4Onto, HashSig.bigEndianBytes, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- The vector of a list's `n` bytes, read with `getD`, is the list's array. -/
theorem ofFn_getD_eq {n : ℕ} (l : List UInt8) (h : l.length = n) :
    (Vector.ofFn fun i : Fin n ↦ l.getD i 0) = ⟨l.toArray, by simpa using h⟩ :=
  Vector.toList_inj.mp (by rw [HashSig.toList_ofFn_getD l 0 h]; rfl)

/-! ## Signatures -/

/-- Digests `f i, …, f (n - 1)`, `18` bytes each, then `tl`. -/
def digestsBytesFrom {n : ℕ} (f : Fin n → HashSig.Digest) (i : ℕ) (tl : List UInt8) :
    List UInt8 :=
  if h : i < n then digest18Onto (f ⟨i, h⟩).toNat (digestsBytesFrom f (i + 1) tl) else tl
termination_by n - i

theorem digestsBytes_eq {n : ℕ} (f : Fin n → HashSig.Digest) (tl : List UInt8) :
    digestsBytesFrom f 0 tl = HashSig.digestsPayload f ++ tl := by
  rw [Lang.Flat.finLoop_eq (fun i ↦ HashSig.littleEndianBytes 18 (f i)) tl
    (digestsBytesFrom f · tl) (fun i ↦ by rw [digestsBytesFrom]; simp only [bytesOnto_digest]) 0,
    List.drop_zero, HashSig.digestsPayload]
  exact congrArg (· ++ tl) (congrArg List.flatten (List.map_ofFn (f := f)
    (g := HashSig.littleEndianBytes 18))).symm

/-- A leanXMSS signature's bytes: the leaf index, the randomizer, the chains' values, the path. -/
def xmssSigBytes (σ : LeanXmss.SignatureFields) (tl : List UInt8) : List UInt8 :=
  bytesOnto 4 σ.leafIndex.val (digest18Onto σ.randomizer.toNat
    (digestsBytesFrom σ.chainValues 0 (digestsBytesFrom σ.authenticationPath 0 tl)))

theorem xmssSigBytes_eq (σ : LeanXmss.SignatureFields) (tl : List UInt8) :
    xmssSigBytes σ tl = σ.toBytes ++ tl := by
  have hi : (BitVec.ofNat 32 σ.leafIndex.val).toNat = σ.leafIndex.val := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt σ.leafIndex.isLt
  have h4 : ∀ tl, bytesOnto 4 σ.leafIndex.val tl =
      HashSig.littleEndianBytes 4 (BitVec.ofNat 32 σ.leafIndex.val) ++ tl := fun tl ↦
    (congrArg (bytesOnto 4 · tl) hi.symm).trans (bytesOnto_eq 4 _ tl)
  rw [xmssSigBytes, digestsBytes_eq, digestsBytes_eq, bytesOnto_digest, h4,
    LeanXmss.SignatureFields.toBytes]
  simp only [List.append_assoc]

theorem length_xmssSigBytes (σ : LeanXmss.SignatureFields) :
    (xmssSigBytes σ []).length = LeanXmss.signatureByteCount := by
  rw [xmssSigBytes_eq, List.append_nil, LeanXmss.SignatureFields.length_toBytes]

/-- **A leanXMSS signature of fields**: their bytes. -/
theorem xmssToSignature_eq (f : LeanXmss.SignatureFields) :
    f.toSignature = ⟨⟨(xmssSigBytes f []).toArray, by
      rw [List.size_toArray, xmssSigBytes_eq, List.append_nil,
        LeanXmss.SignatureFields.length_toBytes]⟩⟩ := by
  have e : xmssSigBytes f [] = f.toBytes := by rw [xmssSigBytes_eq, List.append_nil]
  rw [LeanXmss.SignatureFields.toSignature,
    ofFn_getD_eq _ (LeanXmss.SignatureFields.length_toBytes f), LeanXmss.Signature.mk.injEq,
    Vector.mk.injEq, e]

/-- A leanSPHINCS digest's bytes. -/
theorem bytesOnto_spDigest (d : Sphincs.Digest) (tl : List UInt8) :
    digest18Onto d.toNat tl = HashSig.littleEndianBytes 18 d ++ tl :=
  (digest18Onto_eq _ tl).trans (bytesOnto_eq 18 d tl)

/-- leanSPHINCS digests `f i, …, f (n - 1)`, `18` bytes each, then `tl`. -/
def spDigestsBytesFrom {n : ℕ} (f : Fin n → Sphincs.Digest) (i : ℕ) (tl : List UInt8) :
    List UInt8 :=
  if h : i < n then digest18Onto (f ⟨i, h⟩).toNat (spDigestsBytesFrom f (i + 1) tl) else tl
termination_by n - i

theorem spDigestsBytes_eq {n : ℕ} (f : Fin n → Sphincs.Digest) (tl : List UInt8) :
    spDigestsBytesFrom f 0 tl = Sphincs.digestsPayload f ++ tl := by
  rw [Lang.Flat.finLoop_eq (fun i ↦ HashSig.littleEndianBytes 18 (f i)) tl
    (spDigestsBytesFrom f · tl) (fun i ↦ by rw [spDigestsBytesFrom]; simp only [bytesOnto_spDigest])
    0, List.drop_zero, Sphincs.digestsPayload]
  exact congrArg (· ++ tl) (congrArg List.flatten (List.map_ofFn (f := f)
    (g := HashSig.littleEndianBytes 18))).symm

/-- A FORS tree's opening's bytes: its secret, its path. -/
def forsOpeningBytes (o : Sphincs.ForsTreeOpening) (tl : List UInt8) : List UInt8 :=
  digest18Onto o.secret.toNat (spDigestsBytesFrom o.path 0 tl)

theorem forsOpeningBytes_eq (o : Sphincs.ForsTreeOpening) (tl : List UInt8) :
    forsOpeningBytes o tl = o.toBytes ++ tl := by
  rw [forsOpeningBytes, spDigestsBytes_eq, bytesOnto_spDigest, Sphincs.ForsTreeOpening.toBytes,
    List.append_assoc]

/-- FORS openings `i, …`, then `tl`. -/
def forsBytesFrom (f : Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening) (i : ℕ)
    (tl : List UInt8) : List UInt8 :=
  if h : i < Sphincs.forsTreeCount then forsOpeningBytes (f ⟨i, h⟩) (forsBytesFrom f (i + 1) tl)
  else tl
termination_by Sphincs.forsTreeCount - i

/-- A layer's signature's bytes: its counter, big-endian, its chains' values, its path. -/
def layerBytes {layer : Sphincs.Layer} (s : Sphincs.LayerSignature layer) (tl : List UInt8) :
    List UInt8 :=
  be4Onto s.counter.toNat (spDigestsBytesFrom s.chainValues 0
    (spDigestsBytesFrom s.authenticationPath 0 tl))

theorem layerBytes_eq {layer : Sphincs.Layer} (s : Sphincs.LayerSignature layer)
    (tl : List UInt8) : layerBytes s tl = s.toBytes ++ tl := by
  rw [layerBytes, spDigestsBytes_eq, spDigestsBytes_eq, be4Onto_eq, Sphincs.LayerSignature.toBytes]
  simp only [List.append_assoc]

/-- A leanSPHINCS signature's layers `i, …`, then `tl`. -/
def layersBytesFrom (σ : Sphincs.SignatureFields) (i : ℕ) (tl : List UInt8) : List UInt8 :=
  if h : i < Sphincs.layerCount then layerBytes (σ.layers ⟨i, h⟩) (layersBytesFrom σ (i + 1) tl)
  else tl
termination_by Sphincs.layerCount - i

/-- A leanSPHINCS signature's bytes: the randomizer, the FORS openings, the layers. -/
def sphincsSigBytes (σ : Sphincs.SignatureFields) (tl : List UInt8) : List UInt8 :=
  digest18Onto σ.randomizer.toNat (forsBytesFrom σ.forsOpening 0 (layersBytesFrom σ 0 tl))

theorem sphincsSigBytes_eq (σ : Sphincs.SignatureFields) (tl : List UInt8) :
    sphincsSigBytes σ tl = σ.toBytes ++ tl := by
  have hl := Lang.Flat.finLoop_eq (fun i ↦ (σ.layers i).toBytes) tl (layersBytesFrom σ · tl)
    (fun i ↦ by rw [layersBytesFrom]; simp only [layerBytes_eq]) 0
  have hf := Lang.Flat.finLoop_eq (fun i ↦ (σ.forsOpening i).toBytes)
    (layersBytesFrom σ 0 tl) (forsBytesFrom σ.forsOpening · (layersBytesFrom σ 0 tl))
    (fun i ↦ by rw [forsBytesFrom]; simp only [forsOpeningBytes_eq]) 0
  rw [sphincsSigBytes, hf, hl, List.drop_zero, List.drop_zero, bytesOnto_spDigest,
    Sphincs.SignatureFields.toBytes]
  simp only [List.append_assoc]

theorem length_sphincsSigBytes (σ : Sphincs.SignatureFields) :
    (sphincsSigBytes σ []).length = Sphincs.signatureByteCount := by
  rw [sphincsSigBytes_eq, List.append_nil, Sphincs.SignatureFields.length_toBytes]

/-- **A leanSPHINCS signature of fields**: their bytes. -/
theorem sphincsToSignature_eq (f : Sphincs.SignatureFields) :
    f.toSignature = ⟨⟨(sphincsSigBytes f []).toArray, by
      rw [List.size_toArray, sphincsSigBytes_eq, List.append_nil,
        Sphincs.SignatureFields.length_toBytes]⟩⟩ := by
  have e : sphincsSigBytes f [] = f.toBytes := by rw [sphincsSigBytes_eq, List.append_nil]
  rw [Sphincs.SignatureFields.toSignature,
    ofFn_getD_eq _ (Sphincs.SignatureFields.length_toBytes f), Sphincs.Signature.mk.injEq,
    Vector.mk.injEq, e]

end

end LeanVM.Ram.Decoder
