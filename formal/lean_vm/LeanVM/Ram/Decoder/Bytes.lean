module

public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Ram.Lang.Flat.Encode
import LeanVM.Guest.B1.Main.Basic
import Common.Codec
import LeanXmss.Codec
import Sphincs.Codec

/-!
# Keys, messages and signatures as bytes, as the decoder's program writes them

The program writes a claim's and a signature's bytes onto a tail with `bytesOnto k n` (the `k` low
bytes of `n`, little-endian) and `be4Onto` (a counter's 4 bytes, big-endian). The equations
(`xmssClaimOf_eq`, `sphincsClaimOf_eq`, `xmssToSignature_eq`, `sphincsToSignature_eq`) are the
compiler's rewrites (`Ram/Decoder/Lib.lean`).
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

/-- An 18-byte value's bytes, at any width equal to `144` (the schemes' digests). -/
theorem bytesOnto_value {w : ℕ} (hw : w = 8 * 18) (d : BitVec w) (tl : List UInt8) :
    bytesOnto 18 d.toNat tl = HashSig.littleEndianBytes 18 (hw ▸ d) ++ tl := by
  subst hw; exact bytesOnto_eq 18 d tl

/-- A cell's bytes: its number's. -/
theorem bytesOnto_cell (a : E) (tl : List UInt8) :
    bytesOnto 16 (B1.Sig.cellNat a) tl = Value.Keccak.cellBytes a ++ tl := by
  rw [bytesOnto_eq_leBytes, B1.Sig.cellBytes_eq_leBytes]

/-- **`be4Onto` writes a counter's big-endian bytes.** -/
theorem be4Onto_eq (c : Sphincs.EncodingCounter) (tl : List UInt8) :
    be4Onto c.toNat tl = Sphincs.bigEndianBytes 4 c ++ tl := by
  simp only [be4Onto, Sphincs.bigEndianBytes, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- The vector of a list's `n` bytes, read with `getD`, is the list's array. -/
theorem ofFn_getD_eq {n : ℕ} (l : List UInt8) (h : l.length = n) :
    (Vector.ofFn fun i : Fin n ↦ l.getD i 0) = ⟨l.toArray, by simpa using h⟩ :=
  Vector.toList_inj.mp (by rw [HashSig.toList_ofFn_getD l 0 h]; rfl)

/-! ## Claims -/

/-- Two cells' `32` bytes: each cell's value, little-endian, the first's first. -/
def cellPairBytes (a b : E) : Vector UInt8 32 :=
  ⟨(bytesOnto 16 (B1.Sig.cellNat a) (bytesOnto 16 (B1.Sig.cellNat b) [])).toArray, by
    simp [length_bytesOnto]⟩

theorem cellPairBytes_eq (a b : E) :
    cellPairBytes a b = Vector.ofFn fun i : Fin 32 ↦
      (Value.Keccak.cellBytes a ++ Value.Keccak.cellBytes b).getD i 0 := by
  rw [ofFn_getD_eq _ (by
    rw [List.length_append, B1.Sig.cellBytes_eq_leBytes, B1.Sig.cellBytes_eq_leBytes,
      B1.Sig.length_leBytes, B1.Sig.length_leBytes]), cellPairBytes]
  simp only [bytesOnto_cell, List.append_nil]

/-- An 18-byte value's bytes, held in two cells (`B1.Sig.valueOf`): the first cell's `16`, then the
second's low two, before `tl`. -/
def valueBytesOnto (lo tail : E) (tl : List UInt8) : List UInt8 :=
  bytesOnto 16 (B1.Sig.cellNat lo) (bytesOnto 2 (B1.Sig.cellNat tail) tl)

theorem valueBytesOnto_eq (lo tail : E) (tl : List UInt8) :
    valueBytesOnto lo tail tl = HashSig.littleEndianBytes 18 (B1.Sig.valueOf lo tail) ++ tl := by
  have hlo := B1.Sig.cellNat_lt lo
  have hs := B1.Sig.leBytes_add_mul (B1.Sig.cellNat lo) (B1.Sig.cellNat tail % 256 ^ 2) 16 2
    (by norm_num at hlo ⊢; omega)
  rw [show (16 : ℕ) + 2 = 18 from rfl, B1.Sig.leBytes_mod] at hs
  rw [valueBytesOnto, bytesOnto_eq_leBytes, bytesOnto_eq_leBytes, B1.Sig.bytesLE_eq,
    B1.Sig.toNat_valueOf, show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num,
    show (2 : ℕ) ^ 16 = 256 ^ 2 by norm_num, hs, List.append_assoc]

/-- A key's `36` bytes: two 18-byte values, each held in two cells. -/
def keyBytes (a b c d : E) : Vector UInt8 36 :=
  ⟨(valueBytesOnto a b (valueBytesOnto c d [])).toArray, by
    simp [valueBytesOnto, length_bytesOnto]⟩

theorem keyBytes_eq (a b c d : E) :
    keyBytes a b c d = Vector.ofFn fun i : Fin 36 ↦
      (HashSig.littleEndianBytes 18 (B1.Sig.valueOf a b) ++
        HashSig.littleEndianBytes 18 (B1.Sig.valueOf c d)).getD i 0 := by
  rw [ofFn_getD_eq _ (by simp [HashSig.littleEndianBytes]), keyBytes]
  simp only [valueBytesOnto_eq, List.append_nil]

/-- **A leanXMSS claim of six cells**: the key's bytes, root then parameter, and the message's. -/
theorem xmssClaimOf_eq (p0 p1 r0 r1 m0 m1 : E) :
    B1.Sig.xmssClaimOf p0 p1 r0 r1 m0 m1 = (⟨keyBytes r0 r1 p0 p1⟩, ⟨cellPairBytes m0 m1⟩) := by
  simp only [B1.Sig.xmssClaimOf, LeanXmss.PublicKeyFields.toPublicKey,
    LeanXmss.PublicKeyFields.toBytes, HashSig.Message.ofValue, B1.Main.bytes32_cellPairVal,
    cellPairBytes_eq, keyBytes_eq]

/-- **A leanSPHINCS claim of six cells**: the key's bytes, `PK.seed` then `PK.root`, and the
message's. -/
theorem sphincsClaimOf_eq (s0 s1 r0 r1 m0 m1 : E) :
    B1.Sig.sphincsClaimOf s0 s1 r0 r1 m0 m1 = (⟨keyBytes s0 s1 r0 r1⟩, ⟨cellPairBytes m0 m1⟩) := by
  simp only [B1.Sig.sphincsClaimOf, Sphincs.PublicKeyFields.toPublicKey,
    Sphincs.PublicKeyFields.toBytes, HashSig.Message.ofValue, B1.Main.bytes32_cellPairVal,
    cellPairBytes_eq, keyBytes_eq]

/-! ## Signatures -/

/-- Values `f i, …, f (n - 1)`, `18` bytes each, then `tl`. -/
def digestsBytesFrom {n w : ℕ} (f : Fin n → BitVec w) (i : ℕ) (tl : List UInt8) :
    List UInt8 :=
  if h : i < n then bytesOnto 18 (f ⟨i, h⟩).toNat (digestsBytesFrom f (i + 1) tl) else tl
termination_by n - i

theorem digestsBytes_eq' {n : ℕ} (f : Fin n → BitVec (8 * 18)) (tl : List UInt8) :
    digestsBytesFrom f 0 tl = (List.ofFn f).flatMap (HashSig.littleEndianBytes 18) ++ tl := by
  rw [Lang.Flat.finLoop_eq (fun i ↦ HashSig.littleEndianBytes 18 (f i)) tl
    (digestsBytesFrom f · tl) (fun i ↦ by rw [digestsBytesFrom]; simp only [bytesOnto_eq]) 0,
    List.drop_zero, List.flatMap_def]
  exact congrArg (· ++ tl) (congrArg List.flatten (List.map_ofFn (f := f)
    (g := HashSig.littleEndianBytes 18))).symm

/-- leanXMSS's digests' bytes. -/
theorem digestsBytes_eq {n : ℕ} (f : Fin n → HashSig.Digest) (tl : List UInt8) :
    digestsBytesFrom f 0 tl = HashSig.digestsPayload f ++ tl :=
  digestsBytes_eq' f tl

/-- leanSPHINCS's hash values' bytes. -/
theorem digestsBytes_eq_sphincs {n : ℕ} (f : Fin n → Sphincs.Digest) (tl : List UInt8) :
    digestsBytesFrom f 0 tl = Sphincs.digestsPayload f ++ tl :=
  digestsBytes_eq' f tl

/-- A leanXMSS signature's bytes: the leaf index, the randomizer, the chains' values, the path. -/
def xmssSigBytes (σ : LeanXmss.SignatureFields) (tl : List UInt8) : List UInt8 :=
  bytesOnto 4 σ.leafIndex.val (bytesOnto 18 σ.randomizer.toNat
    (digestsBytesFrom σ.chainValues 0 (digestsBytesFrom σ.authenticationPath 0 tl)))

theorem xmssSigBytes_eq (σ : LeanXmss.SignatureFields) (tl : List UInt8) :
    xmssSigBytes σ tl = σ.toBytes ++ tl := by
  have hi : (BitVec.ofNat 32 σ.leafIndex.val).toNat = σ.leafIndex.val := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt σ.leafIndex.isLt
  have h4 : ∀ tl, bytesOnto 4 σ.leafIndex.val tl =
      HashSig.littleEndianBytes 4 (BitVec.ofNat 32 σ.leafIndex.val) ++ tl := fun tl ↦
    (congrArg (bytesOnto 4 · tl) hi.symm).trans (bytesOnto_eq 4 _ tl)
  rw [xmssSigBytes, digestsBytes_eq, digestsBytes_eq, bytesOnto_value (w := HashSig.digestBits) rfl,
    h4, LeanXmss.SignatureFields.toBytes]
  simp only [List.append_assoc]

theorem length_xmssSigBytes (σ : LeanXmss.SignatureFields) :
    (xmssSigBytes σ []).length = LeanXmss.signatureByteCount := by
  rw [xmssSigBytes_eq, List.append_nil, LeanXmss.SignatureFields.length_toBytes]

/-- **A leanXMSS signature of fields**: their bytes. -/
theorem xmssToSignature_eq (f : LeanXmss.SignatureFields) :
    f.toSignature = ⟨⟨(xmssSigBytes f []).toArray, by
      rw [List.size_toArray, xmssSigBytes_eq, List.append_nil,
        LeanXmss.SignatureFields.length_toBytes]⟩⟩ := by
  rw [LeanXmss.SignatureFields.toSignature,
    ofFn_getD_eq _ (LeanXmss.SignatureFields.length_toBytes f)]
  simp only [xmssSigBytes_eq, List.append_nil]

/-- A FORS tree's opening's bytes: its secret, its path. -/
def forsOpeningBytes (o : Sphincs.ForsTreeOpening) (tl : List UInt8) : List UInt8 :=
  bytesOnto 18 o.secret.toNat (digestsBytesFrom o.path 0 tl)

theorem forsOpeningBytes_eq (o : Sphincs.ForsTreeOpening) (tl : List UInt8) :
    forsOpeningBytes o tl = o.toBytes ++ tl := by
  rw [forsOpeningBytes, digestsBytes_eq_sphincs, bytesOnto_value (w := Sphincs.digestBits) rfl,
    Sphincs.ForsTreeOpening.toBytes, List.append_assoc]

/-- FORS openings `i, …`, then `tl`. -/
def forsBytesFrom (f : Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening) (i : ℕ)
    (tl : List UInt8) : List UInt8 :=
  if h : i < Sphincs.forsTreeCount then forsOpeningBytes (f ⟨i, h⟩) (forsBytesFrom f (i + 1) tl)
  else tl
termination_by Sphincs.forsTreeCount - i

/-- A layer's signature's bytes: its counter, big-endian, its chains' values, its path. -/
def layerBytes {layer : Sphincs.Layer} (s : Sphincs.LayerSignature layer) (tl : List UInt8) :
    List UInt8 :=
  be4Onto s.counter.toNat (digestsBytesFrom s.chainValues 0
    (digestsBytesFrom s.authenticationPath 0 tl))

theorem layerBytes_eq {layer : Sphincs.Layer} (s : Sphincs.LayerSignature layer)
    (tl : List UInt8) : layerBytes s tl = s.toBytes ++ tl := by
  rw [layerBytes, digestsBytes_eq_sphincs, digestsBytes_eq_sphincs, be4Onto_eq,
    Sphincs.LayerSignature.toBytes]
  simp only [List.append_assoc]

/-- A leanSPHINCS signature's layers `i, …`, then `tl`. -/
def layersBytesFrom (σ : Sphincs.SignatureFields) (i : ℕ) (tl : List UInt8) : List UInt8 :=
  if h : i < Sphincs.layerCount then layerBytes (σ.layers ⟨i, h⟩) (layersBytesFrom σ (i + 1) tl)
  else tl
termination_by Sphincs.layerCount - i

/-- A leanSPHINCS signature's bytes: the randomizer, the FORS openings, the layers. -/
def sphincsSigBytes (σ : Sphincs.SignatureFields) (tl : List UInt8) : List UInt8 :=
  bytesOnto 18 σ.randomizer.toNat (forsBytesFrom σ.forsOpening 0 (layersBytesFrom σ 0 tl))

theorem sphincsSigBytes_eq (σ : Sphincs.SignatureFields) (tl : List UInt8) :
    sphincsSigBytes σ tl = σ.toBytes ++ tl := by
  have hl := Lang.Flat.finLoop_eq (fun i ↦ (σ.layers i).toBytes) tl (layersBytesFrom σ · tl)
    (fun i ↦ by rw [layersBytesFrom]; simp only [layerBytes_eq]) 0
  have hf := Lang.Flat.finLoop_eq (fun i ↦ (σ.forsOpening i).toBytes)
    (layersBytesFrom σ 0 tl) (forsBytesFrom σ.forsOpening · (layersBytesFrom σ 0 tl))
    (fun i ↦ by rw [forsBytesFrom]; simp only [forsOpeningBytes_eq]) 0
  rw [sphincsSigBytes, hf, hl, List.drop_zero, List.drop_zero,
    bytesOnto_value (w := Sphincs.digestBits) rfl,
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
  rw [Sphincs.SignatureFields.toSignature,
    ofFn_getD_eq _ (Sphincs.SignatureFields.length_toBytes f)]
  simp only [sphincsSigBytes_eq, List.append_nil]

end

end LeanVM.Ram.Decoder
