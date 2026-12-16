module

public import Common.LeanSphincs.OverPermutation

/-!
# leanSPHINCS's statement verifier is its form over a permutation

`Sphincs.verify` of a key, a message and a signature is `Sphincs.OverPermutation.verifyWithKeccak`,
the form over Keccak-f[1600] in `Id` (`Sphincs.verify_eq_verifyWithKeccak`), routine by routine:
the chains, the climbs, the digits, a layer's root, the digest and the FORS key
(`sphincs_chain_eq`, `climb_eq`, `sphincs_digits_eq`, `layer_eq`, `messageDigest_eq`,
`forsKey_eq`).
-/

@[expose] public section


open HashSig LeanVM.Semantics

namespace Sphincs.Bridge

/-! ## Bytes -/

/-- The form over a permutation's chunks are the statement's, as many as cover the bytes. -/
theorem overPermutationChunks_eq (x : List UInt8) (size : Nat) :
    Sphincs.OverPermutation.chunks x size = chunks ((x.length + size - 1) / size) size x := rfl

/-- A chunk read below `n` bytes is the same with the bytes past `n` dropped. -/
theorem chunks_take (count size n : Nat) (x : List UInt8) (h : size * count ≤ n) :
    chunks count size (x.take n) = chunks count size x := by
  unfold chunks
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [List.drop_take, List.take_take]
  congr 1
  have : size * i + size ≤ n := by
    have := Nat.mul_le_mul_left size (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at this; omega
  omega

private theorem chunks_drop_take (count size k n : Nat) (x : List UInt8) (h : size * count ≤ n) :
    chunks count size ((x.drop k).take n) = chunks count size (x.drop k) :=
  chunks_take count size n _ h

private theorem ofBigEndian_foldl (acc : Nat) (b : List UInt8) :
    b.foldl (fun value byte ↦ 256 * value + byte.toNat) acc = acc * 256 ^ b.length + ofBigEndian b := by
  induction b generalizing acc with
  | nil => simp [ofBigEndian]
  | cons x b ih =>
    simp only [List.foldl_cons, ofBigEndian, List.length_cons]
    rw [ih, ih (256 * 0 + x.toNat), Nat.pow_succ]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_mul, Nat.mul_comm 256 acc, Nat.mul_assoc]
    rw [Nat.mul_comm 256 (256 ^ b.length)]; omega

/-- The number of `a ++ b` is `a`'s shifted past `b`'s bytes, plus `b`'s. -/
theorem ofBigEndian_append (a b : List UInt8) :
    ofBigEndian (a ++ b) = ofBigEndian a * 256 ^ b.length + ofBigEndian b := by
  rw [ofBigEndian, List.foldl_append]; exact ofBigEndian_foldl _ b

/-- A byte string's number is below `256` to its length. -/
theorem ofBigEndian_lt (b : List UInt8) : ofBigEndian b < 256 ^ b.length := by
  induction b with
  | nil => simp [ofBigEndian]
  | cons x b ih =>
    rw [show x :: b = [x] ++ b from rfl, ofBigEndian_append, List.length_append]
    have hx : ofBigEndian [x] = x.toNat := by simp [ofBigEndian]
    have hx' : x.toNat < 256 := x.toNat_lt
    simp only [List.length_singleton, hx, Nat.pow_add, Nat.pow_one]
    have := Nat.mul_le_mul_right (256 ^ b.length) (Nat.succ_le_of_lt hx')
    rw [Nat.succ_mul] at this; rw [Nat.mul_comm 256]; omega

/-! ## Keccak -/

private theorem keccak_eq (x : List UInt8) :
    Id.run (Sphincs.OverPermutation.keccak (m := Id) keccakF1600 x) = keccak x := rfl

private theorem tweakableHash_eq (P A x : List UInt8) :
    Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 P A x) = th P A x := rfl


private theorem mem_chunks_length {count size : Nat} {x o : List UInt8} (h : size * count ≤ x.length)
    (ho : o ∈ chunks count size x) : o.length = size := by
  simp only [chunks, List.mem_map, List.mem_range] at ho
  obtain ⟨i, hi, rfl⟩ := ho
  have := Nat.mul_le_mul_left size (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at this
  simp only [List.length_take, List.length_drop]; omega

/-! ## leanSPHINCS -/

/-- A chain over Keccak-f[1600] is the statement's `chain`. -/
theorem sphincs_chain_eq (P : List UInt8) (layer tree leaf i : Nat) (v : List UInt8) (start stop : Nat) :
    Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 P layer tree leaf i v start stop) =
      chain P layer tree leaf i v start stop := by
  rw [Sphincs.OverPermutation.chain, List.idRun_foldlM]; rfl

/-- A climb in `Id` is the statement's `climb` of its nodes. -/
theorem climb_eq (node : Nat → Nat → List UInt8 → Id (List UInt8)) (v : List UInt8) (index : Nat)
    (path : List (List UInt8)) :
    Id.run (Sphincs.OverPermutation.climb node v index path) = climb (fun z i x ↦ Id.run (node z i x)) v index path := by
  rw [Sphincs.OverPermutation.climb, List.idRun_foldlM]; rfl

/-- A layer's digits over Keccak-f[1600] are the statement's `Sphincs.digits`. -/
theorem sphincs_digits_eq (P : List UInt8) (layer tree leaf : Nat) (M c : List UInt8) :
    Id.run (Sphincs.OverPermutation.digits (m := Id) keccakF1600 P layer tree leaf M c) =
      Sphincs.digits P layer tree leaf M c := by
  simp only [Sphincs.OverPermutation.digits, Sphincs.digits, base2b, Id.run_bind, Id.run_map, keccak_eq,
    Sphincs.OverPermutation.AddressType.encoding, Id.run_pure]
  generalize hk : keccak _ = d
  have hd : d.length = 32 := hk ▸ length_keccak _
  rw [hd]

private theorem wotsPk_eq (P : List UInt8) (layer tree leaf : Nat) (M sig : List UInt8)
    (h : 804 ≤ sig.length) :
    Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) keccakF1600 P layer tree leaf M
      (sig.take 804)) =
      let x := Sphincs.digits P layer tree leaf M (sig.take 4)
      if x.sum ≠ Sphincs.targetSum then none
      else some (wotsLeaf P layer tree leaf Sphincs.chainLength x (chunks 40 20 (sig.drop 4))) := by
  simp only [Sphincs.OverPermutation.wotsPublicKeyFromSignature, Id.run_bind, List.take_take, sphincs_digits_eq]
  rw [show min 4 804 = 4 from rfl]
  generalize Sphincs.digits P layer tree leaf M (sig.take 4) = x
  simp only [Sphincs.targetSum, valueBytes, Sphincs.chainLength]
  by_cases hx : x.sum = 375
  · simp only [hx, ne_eq, not_true_eq_false, ite_false, Id.run_bind, Id.run_map, List.idRun_mapM,
      overPermutationChunks_eq, List.length_drop, List.length_take, List.drop_take, sphincs_chain_eq,
      tweakableHash_eq, Sphincs.OverPermutation.AddressType.wotsPublicKey]
    rw [show (min (804 - 4) (sig.length - 4) + 20 - 1) / 20 = 40 by omega,
      chunks_take 40 20 _ _ (by omega)]
    rfl
  · simp only [hx, ne_eq, not_false_eq_true, ite_true]; rfl

/-- A tree's nodes over Keccak-f[1600] are the statement's `treeNode`. -/
theorem treeNode_eq (P : List UInt8) (layer tree : Nat) :
    (fun z i x ↦ Id.run (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P layer tree z i x)) =
      treeNode P layer tree := rfl

private theorem layer_eq (P : List UInt8) (index layer : Nat) (M sig : List UInt8)
    (hl : sig.length = 804 + 20 * Sphincs.layerHeights.getD layer 0) :
    Id.run (Sphincs.OverPermutation.verifyLayer (m := Id) keccakF1600 P index layer M sig) =
      Sphincs.layerRoot P index layer M sig := by
  simp only [Sphincs.OverPermutation.verifyLayer, Sphincs.layerRoot]
  generalize Sphincs.position index layer = q
  obtain ⟨tree, leaf⟩ := q
  simp only [Id.run_bind]
  rw [show 4 + Sphincs.chainCount * valueBytes = 804 from rfl, wotsPk_eq _ _ _ _ _ _ (by omega)]
  generalize Sphincs.digits P layer tree leaf M (sig.take 4) = x
  by_cases hx : x.sum = Sphincs.targetSum
  · simp only [hx, ne_eq, not_true_eq_false, ite_false, Id.run_map, climb_eq, treeNode_eq,
      overPermutationChunks_eq, List.length_drop, show valueBytes = 20 from rfl]
    rw [show (sig.length - 804 + 20 - 1) / 20 = Sphincs.layerHeights.getD layer 0 by omega]
    rfl
  · simp only [hx, ne_eq, not_false_eq_true, ite_true]; rfl

/-- The message digest over Keccak-f[1600] is the statement's `Sphincs.messageDigest`. -/
theorem messageDigest_eq (R P root : List UInt8) (msg : Message) :
    Id.run (Sphincs.OverPermutation.messageDigest (m := Id) keccakF1600 R P root msg.bytes.toList) =
      Sphincs.messageDigest R P root msg := by
  simp only [Sphincs.OverPermutation.messageDigest, Sphincs.messageDigest, Id.run_bind, keccak_eq,
    Id.run_pure]
  rw [show Sphincs.OverPermutation.messageDigestInput R P root msg.bytes.toList =
    Sphincs.messageDigestInput R P root msg from rfl]
  generalize hk : keccak _ = d
  have hd : d.length = 32 := hk ▸ length_keccak _
  refine Prod.ext rfl ?_
  simp only [base2b, hd, Sphincs.forsTreeHeight, Sphincs.forsTreeCount, Sphincs.forsTreeCount,
    Sphincs.forsTreeHeight]
  apply List.map_congr_left
  intro c hc
  simp only [List.mem_range] at hc
  have hlt : ofBigEndian (d.drop 22) < 2 ^ 80 := by
    have := ofBigEndian_lt (d.drop 22)
    rwa [List.length_drop, hd, show (256 : Nat) ^ (32 - 22) = 2 ^ 80 from rfl] at this
  have hsplit : ofBigEndian d = ofBigEndian (d.drop 22) + ofBigEndian (d.take 22) * 2 ^ 80 := by
    conv => lhs; rw [← List.take_append_drop 22 d]
    rw [ofBigEndian_append, List.length_drop, hd, show (256 : Nat) ^ (32 - 22) = 2 ^ 80 from rfl,
      Nat.add_comm]
  rw [hsplit, show 8 * 32 - 10 * (c + 1) = 80 + (176 - 10 * (c + 1)) by omega, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 80),
    Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- A FORS tree's nodes over Keccak-f[1600] are the statement's `Sphincs.forsNode`. -/
theorem forsNode_eq (P : List UInt8) (tree leaf c : Nat) :
    (fun z i x ↦ Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf c z i x)) =
      Sphincs.forsNode P tree leaf c := rfl

private theorem forsKey_eq (P : List UInt8) (tree leaf : Nat) (indices : List Nat) (sig : List UInt8)
    (h : 20 + 3740 ≤ sig.length) :
    Id.run (Sphincs.OverPermutation.forsPublicKeyFromSignature (m := Id) keccakF1600 P tree leaf indices
      ((sig.drop 20).take 3740)) =
      Sphincs.forsKey P tree leaf indices (chunks 17 220 (sig.drop 20)) := by
  simp only [Sphincs.OverPermutation.forsPublicKeyFromSignature, Sphincs.forsKey, Id.run_bind, List.idRun_mapM,
    overPermutationChunks_eq, tweakableHash_eq, Sphincs.OverPermutation.AddressType.forsRoots,
    show (Sphincs.forsTreeHeight + 1) * valueBytes = 220 from rfl, List.length_take,
    List.length_drop]
  rw [show (min 3740 (sig.length - 20) + 220 - 1) / 220 = 17 by omega,
    chunks_drop_take 17 220 20 3740 sig (by omega)]
  congr 2
  apply List.map_congr_left
  intro ⟨⟨s, opening⟩, c⟩ hm
  have ho : opening ∈ chunks 17 220 (sig.drop 20) :=
    (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hm)).2
  have hlen := mem_chunks_length (by simp only [List.length_drop]; omega) ho
  simp only [climb_eq, forsNode_eq, hlen, show valueBytes = 20 from rfl]
  rfl

private theorem sphincs_verify_eq (pk msg : Vector UInt8 40) (sig : Vector UInt8 6772) :
    Sphincs.verify ⟨pk⟩ ⟨msg⟩ ⟨sig⟩ = Sphincs.OverPermutation.verifyWithKeccak ⟨pk⟩ ⟨msg⟩ ⟨sig⟩ := by
  have hm := messageDigest_eq (sig.toList.take 20) (pk.toList.take 20) (pk.toList.drop 20) ⟨msg⟩
  simp only [Sphincs.OverPermutation.verifyWithKeccak, Sphincs.OverPermutation.verify, Sphincs.OverPermutation.verifyBytes,
    Sphincs.verify, Sphincs.PublicKey.seed, Sphincs.PublicKey.root,
    Sphincs.Signature.randomizer, Sphincs.Signature.forsOpenings, Sphincs.Signature.layer] at hm ⊢
  obtain ⟨⟨l⟩, hl⟩ := sig
  have hs : l.length = 6772 := by simpa using hl
  simp only [Vector.toList] at hm ⊢
  have hpk : pk.toArray.toList.length = 40 := by simp
  have hmsg : msg.toArray.toList.length = 40 := by simp
  simp only [show valueBytes = 20 from rfl,
    show Sphincs.signatureByteCount = 6772 from rfl, hs, hpk, hmsg,
    show Sphincs.forsTreeHeight = 10 from rfl, show Sphincs.chainCount = 40 from rfl,
    List.drop_drop,
    show Sphincs.forsOpeningBytes = 220 from rfl, show Sphincs.forsTreeCount = 17 from rfl,
    show List.range Sphincs.layerHeights.length = [0, 1, 2] from rfl, List.foldlM_cons,
    List.foldlM_nil, show Sphincs.layerBytes 0 = 904 from rfl,
    show Sphincs.layerBytes 1 = 904 from rfl, show Sphincs.layerBytes 2 = 1204 from rfl,
    show ((List.range 0).map Sphincs.layerBytes).sum = 0 from rfl,
    show ((List.range 1).map Sphincs.layerBytes).sum = 904 from rfl,
    show ((List.range 2).map Sphincs.layerBytes).sum = 1808 from rfl, Nat.reduceAdd, Nat.reduceMul,
    ne_eq, not_true_eq_false, or_self, ite_false, Id.run_bind, hm]
  generalize Sphincs.messageDigest _ _ _ _ = q
  obtain ⟨index, indices⟩ := q
  generalize List.take 20 pk.toArray.toList = P
  rw [forsKey_eq _ _ _ _ _ (by omega)]
  generalize Sphincs.forsKey _ _ _ _ _ = F
  have h2 : (l.drop 5568).take 1204 = l.drop 5568 := List.take_of_length_le (by simp [hs])
  rw [h2, layer_eq _ _ _ _ _ (by simp [hs]; rfl)]
  cases Sphincs.layerRoot P index 0 F (List.take 904 (List.drop 3760 l)) with
  | none => rfl
  | some M1 =>
    simp only [Option.bind_eq_bind, Option.bind_some, Id.run_bind]
    rw [layer_eq _ _ _ _ _ (by simp [hs]; rfl)]
    cases Sphincs.layerRoot P index 1 M1 (List.take 904 (List.drop 4664 l)) with
    | none => rfl
    | some M2 =>
      simp only [Option.bind_some, Id.run_bind]
      rw [layer_eq _ _ _ _ _ (by simp [hs]; rfl)]
      cases Sphincs.layerRoot P index 2 M2 (List.drop 5568 l) with
      | none => rfl
      | some M3 =>
        simp only [Option.bind_some]
        cases h : M3 == List.drop 20 pk.toArray.toList <;> simp [h]

end Sphincs.Bridge

/-- **The statement's leanSPHINCS verifier is the form over a permutation** at Keccak-f[1600]. -/
theorem Sphincs.verify_eq_verifyWithKeccak (publicKey : Sphincs.PublicKey)
    (message : HashSig.Message) (signature : Sphincs.Signature) :
    Sphincs.verify publicKey message signature =
      Sphincs.OverPermutation.verifyWithKeccak publicKey message signature := by
  obtain ⟨pk⟩ := publicKey
  obtain ⟨m⟩ := message
  obtain ⟨sig⟩ := signature
  exact Sphincs.Bridge.sphincs_verify_eq pk m sig
