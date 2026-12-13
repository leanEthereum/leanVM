module

public import LeanSphincs.Proof.Spec.Codec

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Decoders for the byte encoding of `Proof/Spec/Codec.lean`: every 32-byte seed, 36-byte message and
5,646-byte signature is the encoding of one of the proofs' seeds, messages and signatures. -/

open OracleComp OracleSpec

namespace leanSphincs

/-! ## Bytes as a bit vector -/

/-- The bit vector of `n` bytes read as a little-endian number. -/
def ofBytesLE (n : ℕ) (bytes : List UInt8) : BitVec (8 * n) :=
  BitVec.ofNat (8 * n) (bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- The bit vector of `n` bytes read as a big-endian number. -/
def ofBytesBE (n : ℕ) (bytes : List UInt8) : BitVec (8 * n) := ofBytesLE n bytes.reverse

/-- Byte `i` of a little-endian number is the list's byte `i`. -/
theorem foldr_bytes_byte : ∀ (l : List UInt8) (i : ℕ) (h : i < l.length),
    l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 / 256 ^ i % 256 = l[i].toNat
  | [], i, h => absurd h (by simp)
  | b :: l, 0, _ => by
    have hb := b.toNat_lt
    simp only [List.foldr_cons, pow_zero, Nat.div_one, List.getElem_cons_zero]
    omega
  | b :: l, i + 1, h => by
    have hb := b.toNat_lt
    have ih := foldr_bytes_byte l i (by simpa using h)
    simp only [List.foldr_cons, List.getElem_cons_succ]
    rw [pow_succ, Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul]
    have h2 : (b.toNat + 256 * List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l) / 256 =
        List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l := by
      omega
    rw [h2, ih]

/-- The little-endian bytes of the number of `n` bytes are these bytes. -/
theorem bytesLE_ofBytesLE {n : ℕ} {bytes : List UInt8} (h : bytes.length = n) :
    bytesLE n (ofBytesLE n bytes) = bytes := by
  refine List.ext_getElem (by rw [h]; simp [bytesLE]) fun i h1 h2 ↦ ?_
  have hi : i < n := h ▸ h2
  have hlt := Rpm.foldr_bytes_lt bytes
  have hpow : (256 : ℕ) ^ bytes.length = 2 ^ (8 * n) := by rw [h, pow_mul]; norm_num
  have hmod : bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 % 2 ^ (8 * n) =
      bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 := by
    rw [← hpow]; exact Nat.mod_eq_of_lt hlt
  apply UInt8.toNat_inj.mp
  rw [← foldr_bytes_byte bytes i h2]
  simp only [bytesLE, ofBytesLE, List.getElem_ofFn, UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [hmod, pow_mul]
  norm_num

/-- The number of the little-endian bytes of a bit vector is this bit vector. -/
theorem ofBytesLE_bytesLE {n : ℕ} (v : BitVec (8 * n)) : ofBytesLE n (bytesLE n v) = v :=
  @bytesLE_injective (Spec.Profile.params .standard) n _ _
    (bytesLE_ofBytesLE (by simp [bytesLE]))

/-- The big-endian bytes of the number of `n` bytes are these bytes. -/
theorem bytesBE_ofBytesBE {n : ℕ} {bytes : List UInt8} (h : bytes.length = n) :
    bytesBE n (ofBytesBE n bytes) = bytes := by
  rw [bytesBE, ofBytesBE, bytesLE_ofBytesLE (by simpa using h), List.reverse_reverse]

/-! ## A list cut into chunks -/

/-- Chunk `i` of a list cut into consecutive chunks of `size 0`, `size 1`, … elements. -/
def chunkAt {α : Type} (size : ℕ → ℕ) (l : List α) (i : ℕ) : List α :=
  (l.drop (∑ j ∈ Finset.range i, size j)).take (size i)

/-- A chunk within the list has its size. -/
theorem chunkAt_length {α : Type} {size : ℕ → ℕ} {l : List α} {n i : ℕ}
    (h : ∑ j ∈ Finset.range n, size j ≤ l.length) (hi : i < n) :
    (chunkAt size l i).length = size i := by
  have hle : ∑ j ∈ Finset.range (i + 1), size j ≤ ∑ j ∈ Finset.range n, size j :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hi)
  rw [Finset.sum_range_succ] at hle
  simp only [chunkAt, List.length_take, List.length_drop]
  omega

/-- The first `n` chunks of a list make its first elements. -/
theorem flatten_chunkAt_take {α : Type} (size : ℕ → ℕ) (l : List α) : ∀ n : ℕ,
    (List.ofFn fun i : Fin n ↦ chunkAt size l i.val).flatten =
      l.take (∑ j ∈ Finset.range n, size j)
  | 0 => by simp
  | n + 1 => by
    rw [List.ofFn_succ_last, List.flatten_append, Finset.sum_range_succ, List.take_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [flatten_chunkAt_take size l n]
    simp [chunkAt]

/-- A list of `size 0 + … + size (n - 1)` elements is its `n` chunks. -/
theorem flatten_chunkAt {α : Type} {size : ℕ → ℕ} {l : List α} {n : ℕ}
    (h : l.length = ∑ j ∈ Finset.range n, size j) :
    (List.ofFn fun i : Fin n ↦ chunkAt size l i.val).flatten = l := by
  rw [flatten_chunkAt_take, ← h, List.take_length]

/-! ## The byte layout of a signature, decoded -/

variable [Params]

/-- `n` hash values of `n * hashBytes` bytes. -/
def decDigests (n : ℕ) (bytes : List UInt8) (i : Fin n) : Digest :=
  ofBytesLE hashBytes (chunkAt (fun _ ↦ hashBytes) bytes i.val)

theorem flatMap_decDigests {n : ℕ} {bytes : List UInt8} (h : bytes.length = n * hashBytes) :
    (List.ofFn (decDigests n bytes)).flatMap (bytesLE hashBytes) = bytes := by
  have hsum : ∑ _j ∈ Finset.range n, hashBytes = n * hashBytes := by simp
  rw [List.flatMap_def, List.map_ofFn]
  refine Eq.trans (congrArg List.flatten (congrArg List.ofFn (funext fun i ↦ ?_)))
    (flatten_chunkAt (size := fun _ ↦ hashBytes) (h.trans hsum.symm))
  exact bytesLE_ofBytesLE (chunkAt_length (n := n) (by rw [hsum, h]) i.isLt)

/-- The opening of a FORS tree of its bytes: the secret, then the path. -/
def decTree (bytes : List UInt8) : TreeOpening where
  secret := ofBytesLE hashBytes (bytes.take hashBytes)
  path := decDigests forsHeight (bytes.drop hashBytes)

theorem serializeTree_decTree {bytes : List UInt8}
    (h : bytes.length = hashBytes * (forsHeight + 1)) : serializeTree (decTree bytes) = bytes := by
  have h' : bytes.length = forsHeight * hashBytes + hashBytes := by rw [h]; ring
  have h1 : (bytes.take hashBytes).length = hashBytes := by rw [List.length_take]; omega
  have h2 : (bytes.drop hashBytes).length = forsHeight * hashBytes := by
    rw [List.length_drop]; omega
  rw [serializeTree]
  simp only [decTree]
  rw [bytesLE_ofBytesLE h1, flatMap_decDigests h2, List.take_append_drop]

/-- A layer's part of its bytes: the counter, the chain values, the path. -/
def decLayer (lay : Layer) (bytes : List UInt8) : LayerSignature lay where
  counter := ofBytesBE 4 (bytes.take 4)
  chainValues := decDigests numChains ((bytes.drop 4).take (numChains * hashBytes))
  path := decDigests (layerHeight lay) (bytes.drop (4 + numChains * hashBytes))

theorem serializeLayer_decLayer {lay : Layer} {bytes : List UInt8}
    (h : bytes.length = 4 + hashBytes * numChains + hashBytes * layerHeight lay) :
    serializeLayer (decLayer lay bytes) = bytes := by
  have h' : bytes.length = 4 + numChains * hashBytes + layerHeight lay * hashBytes := by
    rw [h]; ring
  have h1 : (bytes.take 4).length = 4 := by rw [List.length_take]; omega
  have h2 : ((bytes.drop 4).take (numChains * hashBytes)).length = numChains * hashBytes := by
    rw [List.length_take, List.length_drop]; omega
  have h3 : (bytes.drop (4 + numChains * hashBytes)).length = layerHeight lay * hashBytes := by
    rw [List.length_drop]; omega
  rw [serializeLayer]
  simp only [decLayer]
  rw [bytesBE_ofBytesBE h1, flatMap_decDigests h2, flatMap_decDigests h3, ← List.take_add,
    List.take_append_drop]

/-- The bytes of the layer `k` steps above the bottom one. -/
def layerSize (k : ℕ) : ℕ := 4 + hashBytes * numChains + hashBytes * layerHeight (layerUp k)

theorem sum_layerSize :
    ∑ k ∈ Finset.range numLayers, layerSize k =
      (4 + hashBytes * numChains) * numLayers + hashBytes * totalHeight := by
  rw [Finset.sum_range]
  simp only [layerSize]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum,
    Function.Bijective.sum_comp layerUp_bijective (fun lay => layerHeight lay), sum_layerHeight]
  ring

/-- The signature of its bytes: the randomizer, the FORS openings, the layers from the bottom up. -/
def deserializeSignature (bytes : List UInt8) : Signature where
  randomness := ofBytesBE hashBytes (bytes.take hashBytes)
  fors κ := decTree (chunkAt (fun _ ↦ hashBytes * (forsHeight + 1)) (bytes.drop hashBytes) κ.val)
  layers lay := decLayer lay
    (chunkAt layerSize (bytes.drop (hashBytes + forsTrees * (hashBytes * (forsHeight + 1))))
      (numLayers - 1 - lay.val))

/-- A byte string of the length of a signature is the bytes of a signature. -/
theorem serializeSignature_deserializeSignature {bytes : List UInt8}
    (h : bytes.length =
      hashBytes + hashBytes * forsTrees * (forsHeight + 1) + (4 + hashBytes * numChains) * numLayers +
        hashBytes * totalHeight) :
    serializeSignature (deserializeSignature bytes) = bytes := by
  have hF : ∑ _j ∈ Finset.range forsTrees, hashBytes * (forsHeight + 1) =
      forsTrees * (hashBytes * (forsHeight + 1)) := by simp
  have hlen : bytes.length = hashBytes + forsTrees * (hashBytes * (forsHeight + 1)) +
      ∑ k ∈ Finset.range numLayers, layerSize k := by
    rw [sum_layerSize, h]; ring
  have hfors : (List.ofFn fun κ : FTree ↦
      serializeTree ((deserializeSignature bytes).fors κ)).flatten =
        (bytes.drop hashBytes).take (forsTrees * (hashBytes * (forsHeight + 1))) := by
    rw [← hF, ← flatten_chunkAt_take]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun κ ↦ ?_))
    exact serializeTree_decTree
      (chunkAt_length (n := forsTrees) (by rw [hF, List.length_drop]; omega) κ.isLt)
  have hdrop : (bytes.drop (hashBytes + forsTrees * (hashBytes * (forsHeight + 1)))).length =
      ∑ k ∈ Finset.range numLayers, layerSize k := by
    rw [List.length_drop]; omega
  have hlayers : (List.ofFn fun k : Fin numLayers ↦
      serializeLayer ((deserializeSignature bytes).layers (layerUp k.val))).flatten =
        bytes.drop (hashBytes + forsTrees * (hashBytes * (forsHeight + 1))) := by
    refine Eq.trans (congrArg List.flatten (congrArg List.ofFn (funext fun k ↦ ?_)))
      (flatten_chunkAt hdrop)
    have hk : numLayers - 1 - (layerUp k.val).val = k.val := by
      have := k.isLt
      show numLayers - 1 - (numLayers - 1 - k.val) = k.val
      omega
    show serializeLayer (decLayer (layerUp k.val) (chunkAt layerSize _
      (numLayers - 1 - (layerUp k.val).val))) = _
    rw [hk]
    exact serializeLayer_decLayer (chunkAt_length (n := numLayers) hdrop.ge k.isLt)
  rw [serializeSignature, hfors, hlayers]
  show bytesBE hashBytes (ofBytesBE hashBytes (bytes.take hashBytes)) ++ _ ++ _ = bytes
  rw [bytesBE_ofBytesBE (by rw [List.length_take]; omega), ← List.take_add, List.take_append_drop]

end leanSphincs

namespace leanSphincs.Spec

/-- The proofs' seed of 32 bytes. -/
def decSeed (seed : Vector UInt8 32) : MasterSeed := ofBytesLE 32 seed.toList

theorem encSeed_decSeed (seed : Vector UInt8 32) : encSeed (decSeed seed) = seed.toList :=
  bytesLE_ofBytesLE (by simp)

theorem decSeed_bijective : Function.Bijective decSeed := by
  refine ⟨fun a b h ↦ ?_, fun v ↦ ⟨⟨(bytesLE 32 v).toArray, by simp [bytesLE]⟩, ?_⟩⟩
  · have h' := congrArg encSeed h
    rw [encSeed_decSeed, encSeed_decSeed] at h'
    exact Vector.toList_inj.mp h'
  · rw [decSeed, Vector.toList_mk]
    exact ofBytesLE_bytesLE (n := 32) v

/-- A uniform 32-byte seed decodes to a uniform seed of the proofs. -/
theorem decSeed_uniform :
    decSeed <$> ($ᵗ Vector UInt8 32 : ProbComp _) =ᵈ sampleMasterSeed := by
  let := SampleableType.ofFintype MasterSeed
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective decSeed_bijective

/-- The proofs' message of 36 bytes. -/
def decMessage (m : Vector UInt8 MSG_LEN) : Message := ofBytesLE 36 m.toList

theorem encMessage_decMessage (m : Vector UInt8 MSG_LEN) :
    encMessage (decMessage m) = m.toList :=
  bytesLE_ofBytesLE m.length_toList

/-- The proofs' signature of a byte string (any signature when it is not 5,646 bytes). -/
def decSignature (p : Profile) (sig : Bytes) : @Signature p.params :=
  @deserializeSignature p.params sig

theorem encSignature_decSignature (p : Profile) (sig : Bytes) (h : sig.length = SIG) :
    @encSignature p.params (decSignature p sig) = sig := by
  cases p
  · exact @serializeSignature_deserializeSignature (Profile.params .standard) sig (h.trans rfl)
  · exact @serializeSignature_deserializeSignature (Profile.params .automated) sig (h.trans rfl)

end leanSphincs.Spec
