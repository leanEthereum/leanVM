module

public import LeanSphincs.Proof.Spec.Codec
import all Batteries.Data.List.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Rpm

/-! Key generation of `Scheme/Spec.lean`, with fixed hash functions, is the proofs' key generation,
encoded. -/

/-! ### Lists -/

/-- The chunking loop: the chunk under way is completed, then the rest is chunked. -/
private theorem toChunks_go {α : Type} (n : ℕ) (hn : 0 < n) : ∀ (xs : List α) (acc₁ : Array α)
    (acc₂ : Array (List α)), acc₁.size ≤ n →
    List.toChunks.go n xs acc₁ acc₂ =
      acc₂.toList ++ (acc₁.toList ++ xs.take (n - acc₁.size)) ::
        List.toChunks n (xs.drop (n - acc₁.size))
  | [], acc₁, acc₂, _ => by simp [List.toChunks.go, List.toChunks]
  | x :: xs, acc₁, acc₂, h => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [List.toChunks.go]
      split
      · next heq =>
        have heq' : acc₁.size = k + 1 := by simpa using heq
        rw [toChunks_go (k + 1) hn xs _ _ (by simp)]
        rw [heq', Nat.sub_self, List.take_zero, List.drop_zero, List.toChunks,
          toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
        · simp
        · exact Nat.succ_ne_zero k
      · next hne =>
        have hne' : acc₁.size ≠ k + 1 := by simpa using hne
        rw [toChunks_go (k + 1) hn xs _ _ (by simp; omega)]
        obtain ⟨j, hj⟩ : ∃ j, k + 1 - acc₁.size = j + 1 := ⟨k - acc₁.size, by omega⟩
        have hj' : k + 1 - (acc₁.size + 1) = j := by omega
        simp [hj, hj']

/-- A nonempty list in chunks: its first `n` elements, then the chunks of the rest. -/
theorem toChunks_eq_cons {α : Type} (n : ℕ) (hn : 0 < n) (l : List α) (hl : l ≠ []) :
    l.toChunks n = l.take n :: (l.drop n).toChunks n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [List.toChunks, toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
    · simp
    · exact Nat.succ_ne_zero k

/-- A list of `c` chunks of `n` elements in chunks. -/
theorem toChunks_mul {α : Type} (n : ℕ) (hn : 0 < n) : ∀ (c : ℕ) (l : List α), l.length = c * n →
    l.toChunks n = (List.range c).map fun i ↦ (l.drop (i * n)).take n
  | 0, l, hl => by
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simp [List.toChunks]
  | c + 1, l, hl => by
      have hne : l ≠ [] := by
        rintro rfl
        simp at hl
        omega
      rw [toChunks_eq_cons n hn l hne, toChunks_mul n hn c (l.drop n) (by
        rw [List.length_drop, hl, Nat.succ_mul, Nat.add_sub_cancel]), List.range_succ_eq_map]
      simp [List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- The indexed list of a list given by a function on `0 … n - 1`. -/
theorem zipIdx_map_range {α : Type} (g : ℕ → α) (n : ℕ) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i ↦ (g i, i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp

section Generic

/-! ### Bytes -/

variable [Params]

omit [Params] in
/-- A byte of a bit vector. -/
theorem getElem_bytesLE {n : ℕ} (x : BitVec (8 * n)) (i : ℕ) (h : i < (bytesLE n x).length) :
    (bytesLE n x)[i] = UInt8.ofBitVec (x.extractLsb' (8 * i) 8) := by
  simp [bytesLE]

/-- Bytes `s … s + k - 1` of a bit vector are the bytes of its bits from `8 s`. -/
theorem bytesLE_slice {n k s : ℕ} (x : BitVec (8 * n)) (o : ℕ) (ho : o = 8 * s) (hle : s + k ≤ n) :
    ((bytesLE n x).drop s).take k = bytesLE k (x.extractLsb' o (8 * k)) := by
  subst ho
  refine List.ext_getElem (by simp [bytesLE_length]; omega) fun i h1 h2 ↦ ?_
  rw [List.getElem_take, List.getElem_drop, getElem_bytesLE, getElem_bytesLE]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hi : i < k := by simpa [bytesLE_length] using h2
  simp only [BitVec.getLsbD_extractLsb']
  have h1 : 8 * i + j < 8 * k := by omega
  simp [hj, h1, Nat.mul_add, Nat.add_assoc]

/-- A big-endian integer of the spec is the big-endian bytes of the bit vector of the proofs. -/
theorem be_eq (width x : ℕ) : be width x = bytesBE width (BitVec.ofNat (8 * width) x) := by
  rw [be, bytesBE, List.map_reverse]
  congr 1
  refine List.ext_getElem (by simp [bytesLE_length]) fun i h1 h2 ↦ ?_
  have hi : i < width := by simpa using h1
  rw [getElem_bytesLE, List.getElem_map, List.getElem_range]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 8 * i + 8 ≤ 8 * width by omega)
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [hd, show 8 * i + 8 + d = 8 * i + (8 + d) by omega, pow_add, Nat.mod_mul_right_div_self,
    pow_add, Nat.mod_mul_right_mod, pow_mul]
  simp

/-- An address of the spec is the address of the proofs: the layer is counted from the bottom. -/
theorem adrs_treeFields (typ : ℕ) (lay : Layer) (tree : TreeIndex) (keypair word2 word3 : ℕ) :
    adrs (layerAddress lay) tree.val typ keypair word2 word3 =
      fieldBytes (treeFields typ lay tree keypair word2 word3) := by
  simp only [adrs, be_eq]
  rfl

/-- An address outside the hypertree. -/
theorem adrs_globalFields (typ word2 word3 : ℕ) :
    adrs 0 0 typ 0 word2 word3 = fieldBytes (globalFields typ word2 word3) := by
  simp only [adrs, be_eq]
  rfl

/-- The address of a chain step. -/
theorem adrs_chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (c : ChainIndex)
    (step : ChainStep) :
    adrs (layerAddress lay) tree.val CHAIN leaf.val c.val step.val =
      tweakBytes (.chain lay tree leaf c step) :=
  adrs_treeFields 0 lay tree leaf.val c.val step.val

/-- The address of a one-time public key. -/
theorem adrs_leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    adrs (layerAddress lay) tree.val WOTS_PK leaf.val = tweakBytes (.leaf lay tree leaf) :=
  adrs_treeFields 1 lay tree leaf.val 0 0

/-- The address of a tree node. -/
theorem adrs_node (lay : Layer) (tree : TreeIndex) (z i : ℕ) :
    adrs (layerAddress lay) tree.val TREE 0 z i = tweakBytes (.node lay tree z i) :=
  adrs_treeFields 2 lay tree 0 z i

/-- The address of the chain starts of a one-time key. -/
theorem adrs_ots (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    adrs (layerAddress lay) tree.val WOTS_PRF leaf.val =
      fieldBytes (keygenDomainFields (.ots lay tree leaf)) :=
  adrs_treeFields 5 lay tree leaf.val 0 0

/-- The address of the surrogates. -/
theorem adrs_surrogates :
    adrs (layerAddress topLayer) 0 SURROGATE = fieldBytes (keygenDomainFields .surrogates) :=
  adrs_treeFields 8 topLayer ⟨0, Nat.two_pow_pos _⟩ 0 0 0

/-- The address of the key derivation. -/
theorem adrs_keys : adrs 0 0 KEYS = fieldBytes (keygenDomainFields .keys) :=
  adrs_globalFields 9 0 0

/-! ### Evaluation in `Id` -/

omit [Params] in
/-- A bind in `Id` is an application. -/
theorem id_bind {α β : Type} (x : Id α) (g : α → Id β) : x >>= g = g x := rfl

omit [Params] in
/-- A `pure` in `Id` is its value. -/
theorem id_pure {α : Type} (a : α) : (pure a : Id α) = a := rfl

omit [Params] in
/-- A map in `Id` is an application. -/
theorem id_map {α β : Type} (g : α → β) (x : Id α) : g <$> x = g x := rfl

omit [Params] in
/-- `mapM` in `Id` is `map`. -/
theorem mapM_id {α β : Type} (g : α → Id β) (l : List α) : l.mapM g = l.map g :=
  List.idRun_mapM

omit [Params] in
/-- `foldlM` in `Id` is `foldl`. -/
theorem foldlM_id {α β : Type} (g : β → α → Id β) (b : β) (l : List α) :
    l.foldlM g b = l.foldl g b :=
  List.idRun_foldlM

omit [Params] in
/-- `sequenceFin` in `Id` is the function itself. -/
theorem sequenceFin_id {α : Type} : ∀ {n : ℕ} (g : Fin n → Id α), Concrete.sequenceFin g = g
  | 0, g => funext fun i ↦ i.elim0
  | n + 1, g => by
      rw [Concrete.sequenceFin]
      simp only [id_bind, id_pure]
      rw [sequenceFin_id]
      funext i
      cases i using Fin.cases <;> rfl

/-! ### The hashes -/

variable {H : Hashes Id} {f : QueryImpl HashSpec Id} {T : HashInput → ShakeOutput}

/-- The tweakable hash. -/
theorem th_bridge (hH : HashesAgree H f T) (par : PublicParameter) (d : HashDomain) (x : Bytes) :
    Gen.th H (bytesLE hashBytes par) (tweakBytes d) x =
      bytesLE hashBytes (@Concrete.tweakableHash _ Id _ (idHash f) par d x) := by
  have h := bytesLE_slice (n := 32) (k := hashBytes) (s := 0) (f (tweakableHashInput par d x)) 0 rfl
    (by rw [hashBytes_eq]; omega)
  rw [List.drop_zero] at h
  show (H.keccak256 (tweakableHashInput par d x)).take N = _
  rw [hH.1, show N = hashBytes from hashBytes_eq.symm]
  exact h

/-- The secrets of one SHAKE256 call: the parts of its answer. -/
theorem secrets_bridge (hH : HashesAgree H f T) (par : PublicParameter) (d : KeygenDomain)
    (seed : MasterSeed) (count : ℕ) (hcount : count * hashBytes ≤ shakeBytes) :
    Gen.secrets H (bytesLE hashBytes par) (bytesLE 32 seed) count
        (fieldBytes (keygenDomainFields d)) =
      (List.range count).map fun i ↦
        bytesLE hashBytes (secretOf i (T (keygenHashInput par d seed))) := by
  have hN : N = hashBytes := hashBytes_eq.symm
  show chunks (H.shake256 (keygenHashInput par d seed) (count * N)) N = _
  rw [hN, hH.2 _ _ hcount, chunks, toChunks_mul hashBytes (by rw [hashBytes_eq]; omega) count _
    (by rw [List.length_take, bytesLE_length]; omega)]
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' : i < count := List.mem_range.mp hi
  have hle : (i + 1) * hashBytes ≤ count * hashBytes := Nat.mul_le_mul_right _ hi'
  rw [List.drop_take, List.take_take, min_eq_left (by rw [Nat.succ_mul] at hle; omega)]
  refine bytesLE_slice _ _ ?_ (by rw [Nat.succ_mul] at hle; omega)
  show 8 * hashBytes * i = 8 * (i * hashBytes)
  rw [Nat.mul_assoc, Nat.mul_comm hashBytes]

/-! ### WOTS+C -/

/-- A step of a chain walk below the end of the chain. -/
theorem chainWalk_succ (par : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (c : ChainIndex) (start steps : ℕ) (value : Digest) (hlt : start + steps < chainLength - 1) :
    @Concrete.chainWalk _ Id _ (idHash f) par lay tree leaf c start (steps + 1) value =
      @Concrete.tweakableHash _ Id _ (idHash f) par (.chain lay tree leaf c ⟨start + steps, hlt⟩)
        (bytesLE hashBytes
          (@Concrete.chainWalk _ Id _ (idHash f) par lay tree leaf c start steps value)) := by
  show (if hstep : start + steps < chainLength - 1 then
    @Concrete.tweakableHash _ Id _ (idHash f) par (.chain lay tree leaf c ⟨start + steps, hstep⟩)
      (bytesLE hashBytes
        (@Concrete.chainWalk _ Id _ (idHash f) par lay tree leaf c start steps value))
    else pure 0) = _
  exact dite_eq_left_of_eq_true (eq_true hlt)

/-- A chain of the spec is the chain walk of the proofs. -/
theorem chain_bridge (hH : HashesAgree H f T) (par : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (c : ChainIndex) (value : Digest) (start : ℕ) :
    ∀ steps, start + steps ≤ chainLength - 1 →
      Gen.chain H (bytesLE hashBytes par) (layerAddress lay) tree.val leaf.val c.val
          (bytesLE hashBytes value) start (start + steps) =
        bytesLE hashBytes
          (@Concrete.chainWalk _ Id _ (idHash f) par lay tree leaf c start steps value)
  | 0, _ => by
      simp only [Gen.chain, Nat.add_zero, Nat.sub_self, List.range'_zero, foldlM_id, List.foldl_nil]
      rfl
  | steps + 1, h => by
      have ih := chain_bridge hH par lay tree leaf c value start steps (by omega)
      have hlt : start + steps < chainLength - 1 := by omega
      simp only [Gen.chain, foldlM_id] at ih ⊢
      rw [show start + steps - start = steps by omega] at ih
      rw [show start + (steps + 1) - start = steps + 1 by omega, List.range'_concat,
        List.foldl_append, ih, Nat.one_mul]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [adrs_chain lay tree leaf c ⟨start + steps, hlt⟩, th_bridge hH]
      exact congrArg (bytesLE hashBytes)
        (chainWalk_succ par lay tree leaf c start steps value hlt).symm

/-- A one-time public key of the spec is the leaf of the proofs. -/
theorem wotsPk_bridge (hH : HashesAgree H f T) (par : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    Gen.wotsPk H (bytesLE hashBytes par) (bytesLE 32 seed) (layerAddress lay) tree.val leaf.val =
      bytesLE hashBytes (@Concrete.leafHash _ Id _ (idHash f) par lay tree leaf
        (@Seeded.oneTimePublicKey _ Id _ (idHash f) (idShake T) par lay tree leaf seed)) := by
  have hV : V * hashBytes ≤ shakeBytes := by
    have := ShakeRead.bytes_le .chains
    rw [show V = numChains from numChains_eq.symm, Nat.mul_comm]
    exact this
  have hsec := secrets_bridge hH par (.ots lay tree leaf) seed V hV
  have hW : W - 1 = 0 + (chainLength - 1) := by rw [chainLength_eq]; rfl
  simp only [Gen.wotsPk, Gen.wotsSecrets, id_bind, mapM_id]
  rw [adrs_ots, hsec, zipIdx_map_range, List.map_map, adrs_leaf, th_bridge hH]
  show _ = bytesLE hashBytes (@Concrete.tweakableHash _ Id _ (idHash f) par (.leaf lay tree leaf)
    (Concrete.leafPayload _))
  congr 2
  rw [Concrete.leafPayload, List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp [numChains_eq, V]) fun i h1 h2 ↦ ?_
  have hi : i < numChains := by simpa using h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
  rw [hW, chain_bridge hH par lay tree leaf ⟨i, hi⟩ _ 0 _ (by omega)]
  simp only [Seeded.oneTimePublicKey, Seeded.otsSecrets, id_bind, id_pure, sequenceFin_id]
  congr 2
  exact (secretOf_shakePrefix_chains _ ⟨i, hi⟩).symm

/-! ### Trees -/

omit [Params] in
/-- An element of a list given by a function on `0 … n - 1`. -/
theorem getD_map_range {α : Type} (g : ℕ → α) (n i : ℕ) (d : α) (h : i < n) :
    ((List.range n).map g).getD i d = g i := by
  simp [List.getD_eq_getElem?_getD, h]

omit [Params] in
/-- The levels that `merkle` returns over the leaves `v 0`, when `node` computes `v` level by
level: level `z` holds the `2^(h₀ - z)` values `v z`. -/
theorem merkle_levels (node : ℕ → ℕ → Bytes → Id Bytes) (v : ℕ → ℕ → Bytes) (h₀ : ℕ)
    (hv : ∀ z i, z < h₀ → i < 2 ^ (h₀ - (z + 1)) →
      node (z + 1) i (v z (2 * i) ++ v z (2 * i + 1)) = v (z + 1) i) :
    ∀ h, h ≤ h₀ → Gen.merkle node h ((List.range (2 ^ h₀)).map (v 0)) =
      (List.range (h + 1)).map fun z ↦ (List.range (2 ^ (h₀ - z))).map (v z)
  | 0, _ => by
      simp [Gen.merkle, id_pure]
  | h + 1, hh => by
      have hpow : 2 ^ (h₀ - h) = 2 * 2 ^ (h₀ - (h + 1)) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [Gen.merkle]
      simp only [id_bind, id_pure, mapM_id]
      rw [merkle_levels node v h₀ hv h (by omega), List.range_succ (n := h + 1), List.map_append,
        List.range_succ (n := h), List.map_append, List.map_singleton, List.getLastD_concat]
      congr 1
      rw [List.map_singleton, List.length_map, List.length_range, hpow,
        Nat.mul_div_cancel_left _ (by decide)]
      congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      have hi' : i < 2 ^ (h₀ - (h + 1)) := List.mem_range.mp hi
      rw [← hpow, getD_map_range _ _ _ _ (by omega), getD_map_range _ _ _ _ (by omega)]
      exact hv h i (by omega) hi'

/-- A node of a tree above the leaves is the hash of its two children. -/
theorem treeNode_bridge (hH : HashesAgree H f T) (par : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (seed : MasterSeed) (z i : ℕ) :
    Gen.treeNode H (bytesLE hashBytes par) (layerAddress lay) tree.val (z + 1) i
        (bytesLE hashBytes
            (@Seeded.treeNode _ Id _ (idHash f) (idShake T) par lay tree seed z (2 * i)) ++
          bytesLE hashBytes
            (@Seeded.treeNode _ Id _ (idHash f) (idShake T) par lay tree seed z (2 * i + 1))) =
      bytesLE hashBytes
        (@Seeded.treeNode _ Id _ (idHash f) (idShake T) par lay tree seed (z + 1) i) := by
  rw [Gen.treeNode, adrs_node, th_bridge hH]
  rfl

/-- The levels that `merkle` returns over the one-time public keys of a tree are the nodes of the
proofs: level `z` holds the nodes `i < 2^(h - z)` at height `z`. -/
theorem merkle_bridge (hH : HashesAgree H f T) (par : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (seed : MasterSeed) (h : ℕ) (hh : h ≤ maxLayerHeight) :
    Gen.merkle (Gen.treeNode H (bytesLE hashBytes par) (layerAddress lay) tree.val) h
        ((List.range (2 ^ h)).map fun j ↦
          Gen.wotsPk H (bytesLE hashBytes par) (bytesLE 32 seed) (layerAddress lay) tree.val j) =
      (List.range (h + 1)).map fun z ↦ (List.range (2 ^ (h - z))).map fun i ↦
        bytesLE hashBytes
          (@Seeded.treeNode _ Id _ (idHash f) (idShake T) par lay tree seed z i) := by
  have hleaves : ((List.range (2 ^ h)).map fun j ↦
      Gen.wotsPk H (bytesLE hashBytes par) (bytesLE 32 seed) (layerAddress lay) tree.val j) =
      (List.range (2 ^ h)).map fun j ↦ bytesLE hashBytes
        (@Seeded.treeNode _ Id _ (idHash f) (idShake T) par lay tree seed 0 j) := by
    refine List.map_congr_left fun j hj ↦ ?_
    have hj' : j < 2 ^ maxLayerHeight :=
      lt_of_lt_of_le (List.mem_range.mp hj) (Nat.pow_le_pow_right (by decide) hh)
    have hval : (Concrete.leafOfNat j).val = j := Nat.mod_eq_of_lt hj'
    have hw := wotsPk_bridge hH par lay tree (Concrete.leafOfNat j) seed
    rw [hval] at hw
    exact hw
  rw [hleaves]
  exact merkle_levels _ (fun z i ↦ bytesLE hashBytes
    (@Seeded.treeNode _ Id _ (idHash f) (idShake T) par lay tree seed z i)) h
    (fun z i _ _ ↦ treeNode_bridge hH par lay tree seed z i) h (le_refl h)

/-- The first component of `treeNodes` is `treeNode`. -/
theorem treeNodes_fst_id (par : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx,
      (@Seeded.treeNodes _ Id _ (idHash f) (idShake T) par lay tree seed level nodeIdx).1 =
        @Seeded.treeNode _ Id _ (idHash f) (idShake T) par lay tree seed level nodeIdx
  | 0, nodeIdx => rfl
  | level + 1, nodeIdx => by
      have hl := treeNodes_fst_id par lay tree seed level (2 * nodeIdx)
      have hr := treeNodes_fst_id par lay tree seed level (2 * nodeIdx + 1)
      show @Concrete.tweakableHash _ Id _ (idHash f) par (.node lay tree (level + 1) nodeIdx)
        (Concrete.nodePayload
          (@Seeded.treeNodes _ Id _ (idHash f) (idShake T) par lay tree seed level (2 * nodeIdx)).1
          (@Seeded.treeNodes _ Id _ (idHash f) (idShake T) par lay tree seed level
            (2 * nodeIdx + 1)).1) = _
      rw [hl, hr]
      rfl

/-- The nodes that `treeNodes` stores are the nodes of the tree. -/
theorem treeNodes_snd_id (par : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx z i, z ≤ level → i / 2 ^ (level - z) = nodeIdx →
      (@Seeded.treeNodes _ Id _ (idHash f) (idShake T) par lay tree seed level nodeIdx).2 z i =
        @Seeded.treeNode _ Id _ (idHash f) (idShake T) par lay tree seed z i
  | 0, nodeIdx, z, i, hz, hi => by
      obtain rfl : z = 0 := by omega
      simp only [Nat.sub_zero, pow_zero, Nat.div_one] at hi
      subst hi
      rfl
  | level + 1, nodeIdx, z, i, hz, hi => by
      by_cases hzl : z = level + 1
      · subst hzl
        simp only [Nat.sub_self, pow_zero, Nat.div_one] at hi
        subst hi
        rw [← treeNodes_fst_id (f := f) (T := T) par lay tree seed (level + 1) i]
        show (if level + 1 = level + 1 then _ else _) = _
        rw [ite_eq_left rfl]
        rfl
      · have hz' : z ≤ level := by omega
        have hpow : 2 ^ (level + 1 - z) = 2 ^ (level - z) * 2 := by
          rw [← pow_succ]; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul] at hi
        show (if z = level + 1 then _ else if i / 2 ^ (level - z) = 2 * nodeIdx then
          (@Seeded.treeNodes _ Id _ (idHash f) (idShake T) par lay tree seed level
            (2 * nodeIdx)).2 z i
          else (@Seeded.treeNodes _ Id _ (idHash f) (idShake T) par lay tree seed level
            (2 * nodeIdx + 1)).2 z i) = _
        rw [ite_eq_right hzl]
        by_cases hleft : i / 2 ^ (level - z) = 2 * nodeIdx
        · rw [ite_eq_left hleft]
          exact treeNodes_snd_id par lay tree seed level (2 * nodeIdx) z i hz' hleft
        · rw [ite_eq_right hleft]
          exact treeNodes_snd_id par lay tree seed level (2 * nodeIdx + 1) z i hz' (by omega)

/-- The root of the kept part folded with the surrogates is the spine of the proofs. -/
theorem spine_bridge (hH : HashesAgree H f T) (par : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (sibling : ℕ → Digest) (keptRoot : Digest) : ∀ steps,
      (List.range steps).foldl (fun (root : Bytes) j ↦
          Gen.treeNode H (bytesLE hashBytes par) (layerAddress lay) tree.val
            (keptHeight lay + j + 1) 0 (root ++ bytesLE hashBytes (sibling (keptHeight lay + j))))
        (bytesLE hashBytes keptRoot) =
      bytesLE hashBytes
        (@Seeded.spineNode _ Id _ (idHash f) par lay tree sibling keptRoot steps)
  | 0 => rfl
  | steps + 1 => by
      rw [List.range_succ, List.foldl_append, spine_bridge hH par lay tree sibling keptRoot steps]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Gen.treeNode, adrs_node, th_bridge hH]
      rfl

/-! ### Key generation -/

/-- Key generation of the proofs, as a value. -/
theorem keygenFromSeed_id (seed : MasterSeed) :
    @Seeded.keygenFromSeed _ Id _ (idHash f) (idShake T) seed =
      (let keys := shakePrefix .keys (T (keygenHashInput keyTag .keys seed))
       let par := keyParameter keys
       let sibling := @Seeded.surrogates _ Id _ (idShake T) par seed topLayer
       let nodes := @Seeded.treeNodes _ Id _ (idHash f) (idShake T) par topLayer Concrete.rootTree
         seed (keptHeight topLayer) 0
       let root := @Seeded.spineNode _ Id _ (idHash f) par topLayer Concrete.rootTree sibling
         nodes.1 (layerHeight topLayer - keptHeight topLayer)
       (⟨root, par⟩, ⟨seed, par, root, keyPrf keys, nodes.2, sibling⟩)) :=
  rfl

/-- The surrogates of the top layer, as the spec stores them. -/
theorem surrogates_bridge (hH : HashesAgree H f T) (par : PublicParameter) (seed : MasterSeed)
    (b : ℕ) (hL : layerAddress topLayer = 2) (hb : keptHeight topLayer = b)
    (hh : layerHeight topLayer = 18) (hsur : totalHeight - subtreeHeight = 18 - b) :
    (if b < 18 then Gen.secrets H (bytesLE hashBytes par) (bytesLE 32 seed) (18 - b)
        (adrs 2 0 SURROGATE) else []) =
      (List.range (18 - b)).map fun j ↦ bytesLE hashBytes
        (@Seeded.surrogates _ Id _ (idShake T) par seed topLayer (b + j)) := by
  have hadrs : adrs 2 0 SURROGATE = fieldBytes (keygenDomainFields .surrogates) := by
    rw [← hL]
    exact adrs_surrogates
  split
  · next hlt =>
    have hcount : (18 - b) * hashBytes ≤ shakeBytes := by
      have := ShakeRead.bytes_le .surrogates
      rw [← hsur, Nat.mul_comm]
      exact this
    rw [hadrs, secrets_bridge hH par .surrogates seed _ hcount]
    refine List.map_congr_left fun j hj ↦ ?_
    have hj' : j < 18 - b := List.mem_range.mp hj
    congr 1
    show _ = (if keptHeight topLayer < layerHeight topLayer then
      (fun level ↦ secretOf (level - keptHeight topLayer)
        (shakePrefix .surrogates (T (keygenHashInput par .surrogates seed))))
      else fun _ ↦ 0) (b + j)
    rw [ite_eq_left (by omega)]
    show _ = secretOf (b + j - keptHeight topLayer) _
    rw [hb, Nat.add_sub_cancel_left, secretOf_shakePrefix_surrogates _ (by omega)]
  · next hge =>
    rw [show 18 - b = 0 by omega]
    rfl

omit [Params] in
/-- Key generation of the spec, as a value. -/
theorem keygen_id (S : Bytes) (b : ℕ) :
    Gen.keygen H S b =
      (let o := H.shake256 (TAG ++ List.replicate 6 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S) (N + 32)
       let P := o.take N
       let kept := Gen.merkle (Gen.treeNode H P 2 0) b
         ((List.range (2 ^ b)).map fun j ↦ Gen.wotsPk H P S 2 0 j)
       let surrogates := if b < 18 then Gen.secrets H P S (18 - b) (adrs 2 0 SURROGATE) else []
       let root := surrogates.zipIdx.foldl (fun (root : Bytes) (x : Bytes × ℕ) ↦
         Gen.treeNode H P 2 0 (b + x.2 + 1) 0 (root ++ x.1)) ((kept.getD b []).getD 0 [])
       (P ++ root, ⟨S, P, o.drop N, root, b, kept, surrogates⟩)) := by
  by_cases h : b < 18 <;>
    simp only [Gen.keygen, id_bind, id_pure, mapM_id, foldlM_id, h, ↓reduceIte]

/-- Key generation of the spec is key generation of the proofs, encoded, for parameters with the
spec's top layer: three layers, height 18, the first `2^b` leaves kept. -/
theorem keygen_value (hH : HashesAgree H f T) (seed : MasterSeed) (b : ℕ)
    (hL : layerAddress topLayer = 2) (hb : keptHeight topLayer = b)
    (hh : layerHeight topLayer = 18) (hsur : totalHeight - subtreeHeight = 18 - b)
    (htag : TAG ++ List.replicate 6 0 ++ be 1 b = bytesLE hashBytes keyTag) :
    Gen.keygen H (encSeed seed) b =
      (encPublicKey (@Seeded.keygenFromSeed _ Id _ (idHash f) (idShake T) seed).1,
        encSecretKey b (@Seeded.keygenFromSeed _ Id _ (idHash f) (idShake T) seed).2) := by
  have hN : N = hashBytes := hashBytes_eq.symm
  have hkeys : hashBytes + 32 ≤ shakeBytes := ShakeRead.bytes_le .keys
  have hb18 : b ≤ 18 := by
    have := Completeness.keptHeight_le topLayer
    omega
  have hbmax : b ≤ maxLayerHeight := by
    have := layerHeight_le topLayer
    omega
  have ho : H.shake256 (TAG ++ List.replicate 6 0 ++ be 1 b ++ adrs 0 0 KEYS ++ bytesLE 32 seed)
      (N + 32) =
      (bytesLE shakeBytes (T (keygenHashInput keyTag .keys seed))).take (hashBytes + 32) := by
    rw [htag, adrs_keys, hN]
    exact hH.2 _ _ hkeys
  have hP :
      ((bytesLE shakeBytes (T (keygenHashInput keyTag .keys seed))).take (hashBytes + 32)).take N =
      bytesLE hashBytes (keyParameter (T (keygenHashInput keyTag .keys seed))) := by
    have h := bytesLE_slice (k := hashBytes) (s := 0) (T (keygenHashInput keyTag .keys seed)) 0 rfl
      (by omega)
    rw [List.drop_zero] at h
    rw [hN, List.take_take, min_eq_left (by omega)]
    exact h
  have hprf :
      ((bytesLE shakeBytes (T (keygenHashInput keyTag .keys seed))).take (hashBytes + 32)).drop N =
      bytesLE 32 (keyPrf (T (keygenHashInput keyTag .keys seed))) := by
    rw [hN, List.drop_take, Nat.add_sub_cancel_left]
    exact bytesLE_slice (k := 32) (s := hashBytes) _ _ rfl hkeys
  rw [keygen_id, keygenFromSeed_id]
  simp only [encSeed, ho, hP, hprf, keyParameter_shakePrefix, keyPrf_shakePrefix, hb, hh]
  generalize keyParameter (T (keygenHashInput keyTag .keys seed)) = par
  have hm := merkle_bridge hH par topLayer Concrete.rootTree seed b hbmax
  have hs := surrogates_bridge hH par seed b hL hb hh hsur
  have hsp := spine_bridge hH par topLayer Concrete.rootTree
    (@Seeded.surrogates _ Id _ (idShake T) par seed topLayer)
    (@Seeded.treeNode _ Id _ (idHash f) (idShake T) par topLayer Concrete.rootTree seed b 0)
    (18 - b)
  rw [hL, show (Concrete.rootTree : TreeIndex).val = 0 from rfl] at hm hsp
  rw [hb] at hsp
  have hkept : ((List.range (b + 1)).map fun z ↦ (List.range (2 ^ (b - z))).map fun i ↦
      bytesLE hashBytes
        (@Seeded.treeNode _ Id _ (idHash f) (idShake T) par topLayer Concrete.rootTree seed z i)) =
      (List.range (b + 1)).map fun z ↦ (List.range (2 ^ (b - z))).map fun i ↦
        bytesLE hashBytes ((@Seeded.treeNodes _ Id _ (idHash f) (idShake T) par topLayer
          Concrete.rootTree seed b 0).2 z i) := by
    refine List.map_congr_left fun z hz ↦ List.map_congr_left fun i hi ↦ ?_
    rw [treeNodes_snd_id par topLayer Concrete.rootTree seed b 0 z i
      (Nat.lt_succ_iff.mp (List.mem_range.mp hz)) (Nat.div_eq_of_lt (List.mem_range.mp hi))]
  rw [hm, hs, zipIdx_map_range, List.foldl_map, getD_map_range _ _ _ _ (Nat.lt_succ_self b),
    Nat.sub_self, pow_zero, getD_map_range _ _ _ _ Nat.one_pos]
  simp only []
  rw [hsp, hkept, treeNodes_fst_id]
  rfl

end Generic

/-- Key generation of the spec, with fixed hash functions, is that of the proofs, encoded. -/
theorem keygen_bridge (p : Profile) (H : Hashes Id) (f : QueryImpl HashSpec Id)
    (T : @HashInput → @ShakeOutput p.params) (hH : @HashesAgree p.params H f T) (seed : MasterSeed) :
    Gen.keygen H (encSeed seed) p.b =
      (@encPublicKey p.params (@Seeded.keygenFromSeed p.params Id _ (idHash f)
          (@idShake p.params T) seed).1,
        @encSecretKey p.params p.b (@Seeded.keygenFromSeed p.params Id _ (idHash f)
          (@idShake p.params T) seed).2) :=
  @keygen_value p.params H f T hH seed p.b (by cases p <;> rfl) (by cases p <;> rfl)
    (by cases p <;> rfl) (by cases p <;> rfl) (by cases p <;> decide +kernel)

end leanSphincs.Spec
