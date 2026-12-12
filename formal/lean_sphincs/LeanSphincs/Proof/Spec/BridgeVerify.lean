module

public import LeanSphincs.Proof.Spec.BridgeKeygen
import all Batteries.Data.List.Basic

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Rpm

set_option backward.isDefEq.respectTransparency false

/-! The verifier of `Scheme/Spec.lean`, with fixed hash functions, is the proofs' verifier on the
decoded key, message and signature. -/

section Generic

/-! ### Lists -/

/-- A list of `n` values mapped with their positions. -/
theorem map_zipIdx_ofFn {α β : Type} {n : ℕ} (g : Fin n → α) (F : α × ℕ → β) :
    (List.ofFn g).zipIdx.map F = List.ofFn fun i ↦ F (g i, i.val) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp

/-- A list of `n` values as a map over the positions. -/
theorem ofFn_eq_map_range {α : Type} {n : ℕ} (g : ℕ → α) :
    (List.ofFn fun i : Fin n ↦ g i.val) = (List.range n).map g := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp

/-- An entry of a list of `n` values. -/
theorem getD_ofFn {α : Type} {n : ℕ} (g : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn g).getD i.val d = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

/-! ### Chunks -/

/-- The loop of `toChunks` fills its current chunk, then starts the next one. -/
private theorem toChunks_go_fill {α : Type} (n : ℕ) : ∀ (a : List α) (acc₁ : Array α) (acc₂ : Array (List α)),
    acc₁.size + a.length = n →
      List.toChunks.go n a acc₁ acc₂ = acc₂.toList ++ [acc₁.toList ++ a] ∧
        ∀ (y : α) (ys : List α), List.toChunks.go n (a ++ y :: ys) acc₁ acc₂ =
          List.toChunks.go n ys #[y] (acc₂.push (acc₁.toList ++ a))
  | [], acc₁, acc₂, h => by
    have h : acc₁.size = n := by simpa using h
    refine ⟨by simp [List.toChunks.go], fun y ys ↦ ?_⟩
    simp [List.toChunks.go, h]
  | x :: a, acc₁, acc₂, h => by
    have hne : acc₁.size ≠ n := by simp at h; omega
    obtain ⟨h1, h2⟩ := toChunks_go_fill n a (acc₁.push x) acc₂ (by simp at h ⊢; omega)
    refine ⟨?_, fun y ys ↦ ?_⟩
    · rw [List.toChunks.go]
      simp [hne, h1]
    · rw [List.cons_append, List.toChunks.go]
      simp [hne, h2]

/-- The loop of `toChunks` on a partial chunk followed by full chunks. -/
private theorem toChunks_go_flatten {α : Type} (n : ℕ) : ∀ (L : List (List α)) (x : α) (a : List α)
    (acc₂ : Array (List α)), (∀ l ∈ L, l.length = n) → a.length + 1 = n →
      List.toChunks.go n (a ++ L.flatten) #[x] acc₂ = acc₂.toList ++ (x :: a) :: L
  | [], x, a, acc₂, _, ha => by
    have := (toChunks_go_fill n a #[x] acc₂ (by simp; omega)).1
    simpa using this
  | [] :: L, x, a, acc₂, hL, ha => by
    have := hL [] (by simp)
    simp at this
    omega
  | (y :: l) :: L, x, a, acc₂, hL, ha => by
    have h2 := (toChunks_go_fill n a #[x] acc₂ (by simp; omega)).2 y (l ++ L.flatten)
    have hl := hL (y :: l) (by simp)
    rw [List.flatten_cons, List.cons_append, h2,
      toChunks_go_flatten n L y l _ (fun l' hl' ↦ hL l' (by simp [hl'])) (by simpa using hl)]
    simp

/-- The concatenation of lists of `n > 0` elements, cut in chunks of `n`, is the lists. -/
theorem toChunks_flatten {α : Type} {n : ℕ} (hn : 0 < n) (L : List (List α))
    (hL : ∀ l ∈ L, l.length = n) : L.flatten.toChunks n = L := by
  match L, hL with
  | [], _ => simp [List.toChunks]
  | [] :: L, hL =>
    have := hL [] (by simp)
    simp at this
    omega
  | (x :: a) :: L, hL =>
    have ha := hL (x :: a) (by simp)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [List.flatten_cons, List.cons_append, List.toChunks]
    · simpa using toChunks_go_flatten (k + 1) L x a #[] (fun l' hl' ↦ hL l' (by simp [hl']))
        (by simpa using ha)
    · simp

/-- The bytes of `n` values, cut in chunks of a value's size, are the values' bytes. -/
theorem chunks_flatMap_ofFn {k size : ℕ} (hsize : 0 < size) (g : Fin k → Bytes)
    (hg : ∀ i, (g i).length = size) : chunks (List.ofFn g).flatten size = List.ofFn g := by
  refine toChunks_flatten hsize _ fun l hl ↦ ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hl
  exact hg i

/-! ### Bytes -/

/-- Byte `i` of the little-endian bytes of a bit vector, as a number. -/
theorem toNat_getElem_bytesLE (n : ℕ) (v : BitVec (8 * n)) (i : ℕ) (h : i < (bytesLE n v).length) :
    ((bytesLE n v)[i]).toNat = v.toNat / 2 ^ (8 * i) % 256 := by
  simp [bytesLE, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- The big-endian number of a byte string with one more byte. -/
theorem toNat_concat (l : Bytes) (b : UInt8) : toNat (l ++ [b]) = 256 * toNat l + b.toNat := by
  simp [toNat, List.foldl_append]

/-- The big-endian number of `count` bytes from `start`, as a sum. -/
theorem toNat_take_drop (l : Bytes) (start : ℕ) : ∀ count, start + count ≤ l.length →
    toNat ((l.drop start).take count) =
      ∑ i : Fin count, (l.getD (start + (count - 1 - i.val)) 0).toNat * 256 ^ i.val
  | 0, _ => by simp [toNat]
  | count + 1, h => by
    have hlt : start + count < l.length := by omega
    rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem hlt, Option.toList_some,
      toNat_concat, toNat_take_drop l start count (by omega), Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Nat.sub_zero, Nat.add_sub_cancel]
    rw [add_comm]
    congr 1
    · simp [List.getD_eq_getElem?_getD, hlt]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show count - (i.val + 1) = count - 1 - i.val by omega, pow_succ]
      ring

variable [Params]

/-- A hash output as a big-endian number. -/
theorem toNat_bytesLE_output (u : HashOutput) : toNat (bytesLE 32 u) = TargetSum.outputValue u := by
  have h := toNat_take_drop (bytesLE 32 u) 0 32 (by simp [bytesLE_length])
  rw [List.drop_zero, List.take_of_length_le (by simp [bytesLE_length])] at h
  rw [h, TargetSum.outputValue,
    Fin.sum_univ_eq_sum_range (fun i ↦ ((bytesLE 32 u).getD (0 + (32 - 1 - i)) 0).toNat * 256 ^ i) 32,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj : j < 32 := Finset.mem_range.mp hj
  have hlen : j < (bytesLE 32 u).length := by simp [bytesLE_length]; omega
  rw [show 32 - 1 - (32 - 1 - j) = j by omega, Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, Option.getD_some,
    toNat_getElem_bytesLE, show 32 - 1 - j = 31 - j by omega, pow_mul]
  rfl

variable {H : Hashes Id} {f : QueryImpl HashSpec Id} {sh : HashInput → ShakeOutput}

/-! ### Addresses -/

/-- An address of a FORS instance: layer 0, its tree and its key pair. -/
theorem adrs_instanceFields (typ : ℕ) (index : Index) (word2 word3 : ℕ) :
    adrs 0 (instanceTree index).val typ (instanceKeypair index).val word2 word3 =
      fieldBytes (instanceFields typ index word2 word3) := by
  rw [instanceFields, ← adrs_treeFields]
  simp [layerAddress, bottomLayer]

/-- The address of the WOTS+C encoding. -/
theorem adrs_encoding (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    adrs (layerAddress lay) tree.val ENCODING leaf.val = tweakBytes (.encoding lay tree leaf) :=
  adrs_treeFields ..

/-- The address of a FORS leaf. -/
theorem adrs_forsLeaf (index : Index) (κ : FTree) (leaf : FLeaf) :
    adrs 0 (instanceTree index).val FORS_TREE (instanceKeypair index).val 0
      (κ.val * 2 ^ (forsHeight - 0) + leaf.val) = tweakBytes (.forsLeaf index κ leaf) :=
  adrs_instanceFields ..

/-- The address of a FORS node. -/
theorem adrs_forsNode (index : Index) (κ : FTree) (level : FLevel) (node : FLeaf) :
    adrs 0 (instanceTree index).val FORS_TREE (instanceKeypair index).val (level.val + 1)
      (κ.val * 2 ^ (forsHeight - (level.val + 1)) + node.val) =
        tweakBytes (.forsNode index κ level node) :=
  adrs_instanceFields ..

/-- The address of the hash of the FORS roots. -/
theorem adrs_forsRoots (index : Index) :
    adrs 0 (instanceTree index).val FORS_ROOTS (instanceKeypair index).val =
      tweakBytes (.forsRoots index) :=
  adrs_instanceFields ..

/-! ### WOTS+C -/

/-- `chain` from `start` to `stop` is the proofs' chain walk of `stop - start` steps. -/
theorem chain_stop (hH : HashesAgree H f sh) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (i : ChainIndex) (value : Digest) (start stop : ℕ) (hle : start ≤ stop)
    (hstop : stop ≤ chainLength - 1) :
    Gen.chain H (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val i.val (encDigest value)
        start stop =
      encDigest (@Concrete.chainWalk _ Id _ (idHash f) P lay tree leaf i start (stop - start) value) := by
  have h := chain_bridge hH P lay tree leaf i value start (stop - start) (by omega)
  rw [Nat.add_sub_cancel' hle] at h
  exact h

/-- The proofs' encoding with a fixed hash function. -/
theorem encode_id (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (M : HashInput) (counter : Counter) :
    @Concrete.encode _ Id _ (idHash f) P lay tree leaf M counter =
      TargetSum.decodeOutput (f (tweakableHashInput P (.encoding lay tree leaf) (M ++ bytesBE 4 counter))) :=
  rfl

/-- `digits` is the digits of the proofs' encoding hash. -/
theorem digits_bridge (hH : HashesAgree H f sh) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (M : Bytes) (counter : Counter) :
    Gen.digits H (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val M (bytesBE 4 counter) =
      List.ofFn fun i : ChainIndex ↦ (TargetSum.outputEncoding
        (f (tweakableHashInput P (.encoding lay tree leaf) (M ++ bytesBE 4 counter))) i).val := by
  show (List.range V).map (fun i ↦ toNat (H.keccak256 (bytesLE hashBytes P ++
    adrs (layerAddress lay) tree.val ENCODING leaf.val ++ M ++ bytesBE 4 counter)) /
      2 ^ (256 - 4 * (i + 1)) % 16) = _
  rw [hH.1, toNat_bytesLE_output, adrs_encoding, List.append_assoc _ M, ← ofFn_eq_map_range,
    show V = numChains from numChains_eq.symm]
  simp only [TargetSum.outputEncoding, winternitzBits_eq, chainLength_eq, tweakableHashInput]

/-- The digits sum to `T` exactly when the proofs' encoding hash decodes. -/
theorem digits_sum (u : HashOutput) :
    (List.ofFn fun i : ChainIndex ↦ (TargetSum.outputEncoding u i).val).sum = Spec.T ↔
      TargetSum.Valid (TargetSum.outputEncoding u) := by
  rw [List.sum_ofFn, TargetSum.Valid, TargetSum.sum, targetSum_eq]
  rfl

/-- The bytes of `k` hash values, cut in chunks of `N`, are the values' bytes. -/
theorem chunks_digests {k : ℕ} (values : Fin k → Digest) :
    chunks ((List.ofFn values).flatMap (bytesLE hashBytes)) N = List.ofFn fun i ↦ encDigest (values i) := by
  rw [List.flatMap_def, List.map_ofFn]
  exact chunks_flatMap_ofFn (by decide) _ fun i ↦ (bytesLE_length _ _).trans hashBytes_eq

/-- The bytes of `k` hash values, one after the other. -/
theorem flatten_digests {k : ℕ} (values : Fin k → Digest) :
    (List.ofFn fun i ↦ encDigest (values i)).flatten = (List.ofFn values).flatMap (bytesLE hashBytes) := by
  rw [List.flatMap_def, List.map_ofFn]
  rfl

/-- The proofs' WOTS+C public key from a signature, with a fixed hash function. -/
theorem otsLeaf_id (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (M : HashInput) (counter : Counter) (values : ChainIndex → Digest) :
    @Concrete.otsLeaf _ Id _ (idHash f) P lay tree leaf M counter values =
      (TargetSum.decodeOutput
        (f (tweakableHashInput P (.encoding lay tree leaf) (M ++ bytesBE 4 counter)))).map fun x ↦
          @Concrete.leafHash _ Id _ (idHash f) P lay tree leaf fun i ↦
            @Concrete.recoverChain _ Id _ (idHash f) P lay tree leaf i (x i) (values i) := by
  unfold Concrete.otsLeaf
  rw [encode_id]
  cases TargetSum.decodeOutput _ with
  | none => rfl
  | some x =>
    simp only [sequenceFin_id]
    rfl

/-- `wotsPkFromSig` is the proofs' WOTS+C public key from a signature. -/
theorem wotsPkFromSig_bridge (hH : HashesAgree H f sh) (P : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (M : Bytes) (counter : Counter)
    (values : ChainIndex → Digest) :
    Gen.wotsPkFromSig H (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val M
        (bytesBE 4 counter ++ (List.ofFn values).flatMap (bytesLE hashBytes)) =
      (@Concrete.otsLeaf _ Id _ (idHash f) P lay tree leaf M counter values).map encDigest := by
  rw [otsLeaf_id]
  unfold Gen.wotsPkFromSig
  rw [List.take_left' (bytesBE_length 4 counter), List.drop_left' (bytesBE_length 4 counter),
    digits_bridge hH, chunks_digests]
  simp only [id_bind, id_pure, id_map, mapM_id, map_zipIdx_ofFn]
  set u := f (tweakableHashInput P (.encoding lay tree leaf) (M ++ bytesBE 4 counter)) with hu
  by_cases hv : TargetSum.Valid (TargetSum.outputEncoding u)
  · rw [ite_eq_right (not_not.mpr ((digits_sum u).mpr hv)), TargetSum.decodeOutput, ite_eq_left hv, Option.map_some,
      Option.map_some]
    congr 1
    have hends : (List.ofFn fun i : ChainIndex ↦ Gen.chain H (bytesLE hashBytes P) (layerAddress lay)
        tree.val leaf.val i.val (encDigest (values i))
        ((List.ofFn fun i : ChainIndex ↦ (TargetSum.outputEncoding u i).val).getD i.val 0) (W - 1)) =
        List.ofFn fun i : ChainIndex ↦ encDigest (@Concrete.recoverChain _ Id _ (idHash f) P lay tree
          leaf i (TargetSum.outputEncoding u i) (values i)) := by
      congr 1
      funext i
      have hd := (TargetSum.outputEncoding u i).isLt
      have hw : W - 1 = chainLength - 1 := by rw [chainLength_eq]; rfl
      rw [getD_ofFn (fun i : ChainIndex ↦ (TargetSum.outputEncoding u i).val) i, hw]
      exact chain_stop hH P lay tree leaf i (values i) _ _ (by omega) le_rfl
    rw [hends, flatten_digests, adrs_leaf]
    exact th_bridge hH P _ _
  · rw [ite_eq_left (fun h ↦ hv ((digits_sum u).mp h)), TargetSum.decodeOutput, ite_eq_right hv]
    rfl

/-! ### Trees -/

omit [Params] in
/-- `climb` on one more sibling. -/
theorem climb_range_succ (node : ℕ → ℕ → Bytes → Id Bytes) (value : Bytes) (index : ℕ)
    (g : ℕ → Bytes) (n : ℕ) (below : Bytes)
    (hbelow : Gen.climb node value index ((List.range n).map g) = below) :
    Gen.climb node value index ((List.range (n + 1)).map g) =
      node (n + 1) (index / 2 ^ (n + 1)) (if index / 2 ^ n % 2 = 0 then below ++ g n else g n ++ below) := by
  subst hbelow
  simp only [Gen.climb, foldlM_id, List.range_succ, List.map_append, List.zipIdx_append,
    List.foldl_append, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons,
    List.foldl_nil, List.length_map, List.length_range, Nat.zero_add]

/-- The proofs' fold of a path with a fixed hash function, one level unfolded. -/
theorem treeFold_succ_id (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : ℕ → Digest) (levels : ℕ) (value : Digest) :
    @Concrete.treeFold _ Id _ (idHash f) P lay tree leaf path (levels + 1) value =
      if leaf.val.testBit levels then
        @Concrete.tweakableHash _ Id _ (idHash f) P (.node lay tree (levels + 1) (leaf.val / 2 ^ (levels + 1)))
          (Concrete.nodePayload (path levels)
            (@Concrete.treeFold _ Id _ (idHash f) P lay tree leaf path levels value))
      else
        @Concrete.tweakableHash _ Id _ (idHash f) P (.node lay tree (levels + 1) (leaf.val / 2 ^ (levels + 1)))
          (Concrete.nodePayload (@Concrete.treeFold _ Id _ (idHash f) P lay tree leaf path levels value)
            (path levels)) :=
  rfl

/-- `climb` in a tree of a layer is the proofs' fold of the path. -/
theorem climb_treeFold (hH : HashesAgree H f sh) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (path : ℕ → Digest) (value : Digest) : ∀ n : ℕ,
    Gen.climb (Gen.treeNode H (bytesLE hashBytes P) (layerAddress lay) tree.val) (encDigest value)
        leaf.val ((List.range n).map fun z ↦ encDigest (path z)) =
      encDigest (@Concrete.treeFold _ Id _ (idHash f) P lay tree leaf path n value)
  | 0 => rfl
  | n + 1 => by
    rw [climb_range_succ _ _ _ _ _ _ (climb_treeFold hH P lay tree leaf path value n), treeFold_succ_id,
      Nat.testBit_eq_decide_div_mod_eq]
    by_cases hbit : leaf.val / 2 ^ n % 2 = 0
    · rw [ite_eq_left hbit, ite_eq_right (by simp [hbit])]
      exact (congrArg (fun a ↦ Gen.th H _ a _) (adrs_node lay tree (n + 1) _)).trans (th_bridge hH P _ _)
    · have h1 : leaf.val / 2 ^ n % 2 = 1 := by omega
      rw [ite_eq_right hbit, ite_eq_left (by simp [h1])]
      exact (congrArg (fun a ↦ Gen.th H _ a _) (adrs_node lay tree (n + 1) _)).trans (th_bridge hH P _ _)

/-! ### FORS -/

/-- The shape of the keys of the specification: three layers, the lower ones of height 5, 28 index
bits, `K` FORS trees of height `A`. -/
structure Shape : Prop where
  numLayers_eq : numLayers = 3
  lowerHeight_eq : lowerHeight = 5
  totalHeight_eq : totalHeight = 28
  forsTrees_eq : forsTrees = K
  forsHeight_eq : forsHeight = A

/-- The proofs' fold of a FORS path with a fixed hash function, one level unfolded. -/
theorem forsFold_succ_id (P : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) (levels : ℕ) (value : Digest) :
    @Concrete.forsFold _ Id _ (idHash f) P index κ leaf path (levels + 1) value =
      if hlevel : levels < forsHeight then
        if leaf.val.testBit levels then
          @Concrete.tweakableHash _ Id _ (idHash f) P (.forsNode index κ ⟨levels, hlevel⟩
              ⟨leaf.val / 2 ^ (levels + 1), Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩)
            (Concrete.nodePayload (path ⟨levels, hlevel⟩)
              (@Concrete.forsFold _ Id _ (idHash f) P index κ leaf path levels value))
        else
          @Concrete.tweakableHash _ Id _ (idHash f) P (.forsNode index κ ⟨levels, hlevel⟩
              ⟨leaf.val / 2 ^ (levels + 1), Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩)
            (Concrete.nodePayload (@Concrete.forsFold _ Id _ (idHash f) P index κ leaf path levels value)
              (path ⟨levels, hlevel⟩))
      else (0 : Digest) :=
  rfl

/-- `climb` in a FORS tree is the proofs' fold of the path. -/
theorem climb_forsFold (hH : HashesAgree H f sh) (hs : Shape) (P : PublicParameter) (index : Index)
    (κ : FTree) (leaf : FLeaf) (path : Fin forsHeight → Digest) (value : Digest) : ∀ n : ℕ,
    n ≤ forsHeight →
      Gen.climb (Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val
          (instanceKeypair index).val κ.val) (encDigest value) leaf.val
          ((List.range n).map fun z ↦ encDigest (if h : z < forsHeight then path ⟨z, h⟩ else 0)) =
        encDigest (@Concrete.forsFold _ Id _ (idHash f) P index κ leaf path n value)
  | 0, _ => rfl
  | n + 1, hn => by
    have hlevel : n < forsHeight := hn
    rw [climb_range_succ _ _ _ _ _ _ (climb_forsFold hH hs P index κ leaf path value n (by omega)),
      forsFold_succ_id, dite_eq_left hlevel, dite_eq_left hlevel, Nat.testBit_eq_decide_div_mod_eq]
    have hadrs := adrs_forsNode index κ ⟨n, hlevel⟩
      ⟨leaf.val / 2 ^ (n + 1), Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩
    rw [show forsHeight - (n + 1) = A - (n + 1) by rw [hs.forsHeight_eq]] at hadrs
    by_cases hbit : leaf.val / 2 ^ n % 2 = 0
    · rw [ite_eq_left hbit, ite_eq_right (by simp [hbit])]
      exact (congrArg (fun a ↦ Gen.th H _ a _) hadrs).trans (th_bridge hH P _ _)
    · have h1 : leaf.val / 2 ^ n % 2 = 1 := by omega
      rw [ite_eq_right hbit, ite_eq_left (by simp [h1])]
      exact (congrArg (fun a ↦ Gen.th H _ a _) hadrs).trans (th_bridge hH P _ _)

/-- The root that the bytes of an opening reach is the proofs' root of the opening. -/
theorem treeRecover_bridge (hH : HashesAgree H f sh) (hs : Shape) (P : PublicParameter) (index : Index)
    (κ : FTree) (leaf : FLeaf) (opening : TreeOpening) :
    Gen.climb (Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val
        (instanceKeypair index).val κ.val)
        (Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val (instanceKeypair index).val κ.val
          0 leaf.val ((serializeTree opening).take N))
        leaf.val (chunks ((serializeTree opening).drop N) N) =
      encDigest (@Concrete.treeRecover _ Id _ (idHash f) P index κ leaf opening) := by
  have hlen : (bytesLE hashBytes opening.secret).length = N := (bytesLE_length _ _).trans hashBytes_eq
  have hadrs := adrs_forsLeaf index κ leaf
  rw [show forsHeight - 0 = A - 0 by rw [hs.forsHeight_eq]] at hadrs
  have hleaf : Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val (instanceKeypair index).val
      κ.val 0 leaf.val (bytesLE hashBytes opening.secret) =
      encDigest (@Concrete.forsLeafHash _ Id _ (idHash f) P index κ leaf opening.secret) :=
    (congrArg (fun a ↦ Gen.th H _ a _) hadrs).trans (th_bridge hH P _ _)
  have hpath : (List.ofFn fun i ↦ encDigest (opening.path i)) =
      (List.range forsHeight).map fun z ↦
        encDigest (if h : z < forsHeight then opening.path ⟨z, h⟩ else 0) := by
    rw [← ofFn_eq_map_range]
    congr 1
    funext i
    rw [dite_eq_left i.isLt]
  rw [serializeTree, List.take_left' hlen, List.drop_left' hlen, chunks_digests, hleaf, hpath]
  exact climb_forsFold hH hs P index κ leaf opening.path _ forsHeight le_rfl

omit [Params] in
/-- Two lists of `n` values, zipped. -/
theorem zip_ofFn {α β : Type} {n : ℕ} (g : Fin n → α) (h : Fin n → β) :
    (List.ofFn g).zip (List.ofFn h) = List.ofFn fun i ↦ (g i, h i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp

/-- The proofs' FORS key from a signature, with a fixed hash function. -/
theorem forsRecover_id (P : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (openings : FTree → TreeOpening) :
    @Concrete.forsRecover _ Id _ (idHash f) P index leaves openings =
      @Concrete.forsRootsHash _ Id _ (idHash f) P index fun κ ↦
        @Concrete.treeRecover _ Id _ (idHash f) P index κ (leaves κ) (openings κ) := by
  unfold Concrete.forsRecover
  rw [sequenceFin_id]
  rfl

/-- `forsPkFromSig` is the proofs' FORS key from a signature. -/
theorem forsPkFromSig_bridge (hH : HashesAgree H f sh) (hs : Shape) (P : PublicParameter)
    (index : Index) (leaves : FTree → FLeaf) (openings : FTree → TreeOpening) :
    Gen.forsPkFromSig H (bytesLE hashBytes P) (instanceTree index).val (instanceKeypair index).val
        (List.ofFn fun κ ↦ (leaves κ).val) (List.ofFn fun κ ↦ serializeTree (openings κ)).flatten =
      encDigest (@Concrete.forsRecover _ Id _ (idHash f) P index leaves openings) := by
  have hsize : ∀ κ, (serializeTree (openings κ)).length = (A + 1) * N := fun κ ↦ by
    rw [serializeTree_length, hs.forsHeight_eq, hashBytes_eq]
    rfl
  unfold Gen.forsPkFromSig
  rw [chunks_flatMap_ofFn (by decide) _ hsize, zip_ofFn]
  simp only [id_bind, mapM_id, map_zipIdx_ofFn]
  rw [show (List.ofFn fun κ : FTree ↦ Gen.climb (Gen.forsNode H (bytesLE hashBytes P)
        (instanceTree index).val (instanceKeypair index).val κ.val)
        (Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val (instanceKeypair index).val κ.val
          0 (leaves κ).val ((serializeTree (openings κ)).take N))
        (leaves κ).val (chunks ((serializeTree (openings κ)).drop N) N)) =
      List.ofFn fun κ : FTree ↦ encDigest (@Concrete.treeRecover _ Id _ (idHash f) P index κ (leaves κ)
        (openings κ)) from congrArg List.ofFn (funext fun κ ↦ treeRecover_bridge hH hs P index κ _ _),
    flatten_digests, adrs_forsRoots, forsRecover_id]
  exact th_bridge hH P _ _

/-! ### The digest -/

omit [Params] in
/-- The context of a message is the proofs' context. -/
theorem context_eq : CONTEXT = messageContext := by decide +kernel

/-- The proofs' digest with a fixed hash function. -/
theorem messageDigest_id (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness) :
    @Concrete.messageDigest _ Id _ (idHash f) P root m R =
      truncateMessageDigest fun _ ↦ f (messageDigestInput P root m R) := by
  unfold Concrete.messageDigest
  rw [sequenceFin_id]
  rfl

/-- A byte of the digest is a byte of the hash output. -/
theorem digestByte_truncate (u : HashOutput) (i : ℕ) (hi : i < digestBytes) :
    Concrete.digestByte (truncateMessageDigest fun _ ↦ u) i = u.toNat / 2 ^ (8 * i) % 256 := by
  have h32 := Concrete.digestBytes_le
  have hdb : 8 * i + 8 ≤ messageDigestBits := by unfold messageDigestBits; omega
  have hmod := Concrete.digestValue_mod fun _ : DigestCall ↦ u
  simp only [Concrete.digestByte, truncateMessageDigest, BitVec.toNat_ofNat]
  rw [Concrete.byte_mod_pow _ _ _ hdb, ← hmod,
    Concrete.byte_mod_pow _ _ hashOutputBits (by unfold hashOutputBits; omega)]

/-- A big-endian integer of digest bytes is the number of the bytes of the hash output. -/
theorem digestInt_truncate (u : HashOutput) (start count : ℕ) (h : start + count ≤ digestBytes) :
    Concrete.digestInt (truncateMessageDigest fun _ ↦ u) start count =
      toNat (((bytesLE 32 u).drop start).take count) := by
  have h32 := Concrete.digestBytes_le
  rw [toNat_take_drop _ _ _ (by simp [bytesLE_length]; omega), Concrete.digestInt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := i.isLt
  have hlen : start + (count - 1 - i.val) < (bytesLE 32 u).length := by simp [bytesLE_length]; omega
  rw [digestByte_truncate u _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
    Option.getD_some, toNat_getElem_bytesLE]

omit [Params] in
/-- The number of one byte. -/
theorem toNat_take_one (l : Bytes) (start : ℕ) (h : start < l.length) :
    toNat ((l.drop start).take 1) = (l.getD start 0).toNat := by
  rw [toNat_take_drop l start 1 (by omega)]
  simp

/-- The bottom layer has height 5. -/
theorem Shape.bottomHeight_eq (hs : Shape) : bottomHeight = 5 := by
  simp [bottomHeight, layerHeight, bottomLayer, hs.numLayers_eq, hs.lowerHeight_eq]

/-- The leaf indices take 20 bytes of the digest. -/
theorem Shape.forsMessageBytes_eq (hs : Shape) : forsMessageBytes = 20 := by
  simp [forsMessageBytes, hs.forsTrees_eq, hs.forsHeight_eq, K, A]

/-- The bottom layer's tree takes 3 bytes of the digest. -/
theorem Shape.treeIndexBytes_eq (hs : Shape) : treeIndexBytes = 3 := by
  simp [treeIndexBytes, hs.totalHeight_eq, hs.bottomHeight_eq]

/-- The bottom layer's leaf takes 1 byte of the digest. -/
theorem Shape.leafIndexBytes_eq (hs : Shape) : leafIndexBytes = 1 := by
  simp [leafIndexBytes, hs.bottomHeight_eq]

/-- The digest has 24 bytes. -/
theorem Shape.digestBytes_eq (hs : Shape) : digestBytes = 24 := by
  simp [digestBytes, hs.forsMessageBytes_eq, hs.treeIndexBytes_eq, hs.leafIndexBytes_eq]

/-- `digest` is the index and the leaf indices of the proofs' digest. -/
theorem digest_bridge (hH : HashesAgree H f sh) (hs : Shape) (P : PublicParameter) (root : Digest)
    (m : Message) (R : Randomness) :
    Gen.digest H (bytesBE hashBytes R) (bytesLE hashBytes P) (bytesLE hashBytes root) (bytesLE 36 m) =
      ((Concrete.digestIndex (@Concrete.messageDigest _ Id _ (idHash f) P root m R)).val,
        List.ofFn fun κ : FTree ↦
          (Concrete.digestLeaves (@Concrete.messageDigest _ Id _ (idHash f) P root m R) κ).val) := by
  have hinput : bytesBE hashBytes R ++ bytesLE hashBytes P ++ bytesLE hashBytes root ++ FRAME ++
      bytesLE 36 m = messageDigestInput P root m R := by
    rw [messageDigestInput, framedMessage, FRAME, context_eq]
    simp only [List.append_assoc]
  have hdb := hs.digestBytes_eq
  rw [messageDigest_id]
  unfold Gen.digest
  simp only [id_bind, id_pure]
  rw [hinput, hH.1]
  generalize f (messageDigestInput P root m R) = u
  have hlen : (bytesLE 32 u).length = 32 := bytesLE_length _ _
  refine Prod.ext ?_ ?_
  · simp only [Concrete.digestIndex, Concrete.digestTree, Concrete.digestKeypair]
    rw [hs.forsMessageBytes_eq, hs.treeIndexBytes_eq, hs.leafIndexBytes_eq, hs.bottomHeight_eq,
      hs.totalHeight_eq, digestInt_truncate u 20 3 (by omega), digestInt_truncate u (20 + 3) 1 (by omega),
      toNat_take_one _ _ (by omega)]
  · simp only [Concrete.digestLeaves]
    rw [ofFn_eq_map_range fun c ↦ Concrete.digestInt (truncateMessageDigest fun _ ↦ u) 0 forsMessageBytes /
        2 ^ (8 * forsMessageBytes - forsHeight * (c + 1)) % 2 ^ forsHeight,
      hs.forsTrees_eq, hs.forsMessageBytes_eq, hs.forsHeight_eq, digestInt_truncate u 0 20 (by omega),
      List.drop_zero]

/-! ### The index -/

/-- `position` at a layer is the proofs' tree and leaf of the layer. -/
theorem position_bridge (hs : Shape) (index : Index) (lay : Layer) :
    position index.val (layerAddress lay) =
      ((Concrete.treeIndexAt index lay).val, (Concrete.leafIndexAt index lay).val) := by
  have h1 := hs.numLayers_eq
  have h2 := hs.lowerHeight_eq
  have h3 := hs.totalHeight_eq
  have hl := lay.isLt
  have hcases : lay.val = 0 ∨ lay.val = 1 ∨ lay.val = 2 := by omega
  simp only [position, Concrete.treeIndexAt, Concrete.leafIndexAt, heightBelow, layerHeight,
    maxLayerHeight, layerAddress, h1, h2, h3, LAYERS]
  rcases hcases with h | h | h <;> simp [h, Nat.div_div_eq_div_mul]

/-- `position` at the bottom layer is the tree and the key pair of the FORS instance. -/
theorem position_zero (hs : Shape) (index : Index) :
    position index.val 0 = ((instanceTree index).val, (instanceKeypair index).val) := by
  have h := hs.bottomHeight_eq
  unfold bottomHeight at h
  simp [position, instanceTree, instanceKeypair, h, LAYERS]

/-- The layer `k` steps above the bottom has the address `k`. -/
theorem layerAddress_layerUp (k : ℕ) (hk : k < numLayers) : layerAddress (layerUp k) = k := by
  simp only [layerAddress, layerUp]
  omega

/-! ### The layers -/

/-- One layer of the proofs' verifier with a fixed hash function: the root that the layer's
signature reaches from `M`. -/
def layerRoot (f : QueryImpl HashSpec Id) (P : PublicParameter) (index : Index) (σ : Signature)
    (lay : Layer) (M : HashInput) : Option Digest :=
  (@Concrete.otsLeaf _ Id _ (idHash f) P lay (Concrete.treeIndexAt index lay)
    (Concrete.leafIndexAt index lay) M (σ.layers lay).counter (σ.layers lay).chainValues).map fun value ↦
      @Concrete.treeFold _ Id _ (idHash f) P lay (Concrete.treeIndexAt index lay)
        (Concrete.leafIndexAt index lay) (Concrete.signaturePath σ lay) (layerHeight lay) value

/-- The proofs' walk up the layers with a fixed hash function, one layer unfolded. -/
theorem verifyLayers_succ_id (P : PublicParameter) (index : Index) (σ : Signature) (r : ℕ)
    (M : HashInput) (hr : r < numLayers) :
    @Concrete.verifyLayers _ Id _ (idHash f) P index σ (r + 1) M =
      (layerRoot f P index σ ⟨r, hr⟩ M).bind fun root ↦
        if r = 0 then some root
        else @Concrete.verifyLayers _ Id _ (idHash f) P index σ r (Concrete.rootPayload root) := by
  simp only [Concrete.verifyLayers, hr, ↓reduceDIte, id_bind, id_pure]
  unfold layerRoot
  cases @Concrete.otsLeaf _ Id _ (idHash f) P ⟨r, hr⟩ (Concrete.treeIndexAt index ⟨r, hr⟩)
    (Concrete.leafIndexAt index ⟨r, hr⟩) M (σ.layers ⟨r, hr⟩).counter (σ.layers ⟨r, hr⟩).chainValues with
  | none => rfl
  | some value => rfl

/-- The proofs' walk up the three layers with a fixed hash function. -/
theorem verifyLayers_id (hs : Shape) (P : PublicParameter) (index : Index) (σ : Signature)
    (M : HashInput) :
    @Concrete.verifyLayers _ Id _ (idHash f) P index σ numLayers M =
      (layerRoot f P index σ (layerUp 0) M).bind fun r0 ↦
        (layerRoot f P index σ (layerUp 1) (Concrete.rootPayload r0)).bind fun r1 ↦
          layerRoot f P index σ (layerUp 2) (Concrete.rootPayload r1) := by
  have h3 := hs.numLayers_eq
  have e0 : (⟨2, by omega⟩ : Layer) = layerUp 0 := Fin.ext (by simp only [layerUp]; omega)
  have e1 : (⟨1, by omega⟩ : Layer) = layerUp 1 := Fin.ext (by simp only [layerUp]; omega)
  have e2 : (⟨0, by omega⟩ : Layer) = layerUp 2 := Fin.ext (by simp only [layerUp]; omega)
  rw [congrArg (fun n ↦ @Concrete.verifyLayers _ Id _ (idHash f) P index σ n M) h3,
    verifyLayers_succ_id P index σ 2 M (by omega), e0]
  cases layerRoot f P index σ (layerUp 0) M with
  | none => rfl
  | some r0 =>
    rw [Option.bind_some, Option.bind_some, ite_eq_right (by decide),
      verifyLayers_succ_id P index σ 1 _ (by omega), e1]
    cases layerRoot f P index σ (layerUp 1) (Concrete.rootPayload r0) with
    | none => rfl
    | some r1 =>
      rw [Option.bind_some, Option.bind_some, ite_eq_right (by decide),
        verifyLayers_succ_id P index σ 0 _ (by omega), e2]
      cases layerRoot f P index σ (layerUp 2) (Concrete.rootPayload r1) with
      | none => rfl
      | some r2 => rfl

/-- `verifyLayer` is one layer of the proofs' verifier. -/
theorem verifyLayer_bridge (hH : HashesAgree H f sh) (hs : Shape) (P : PublicParameter) (index : Index)
    (σ : Signature) (lay : Layer) (M : Bytes) :
    Gen.verifyLayer H (bytesLE hashBytes P) index.val (layerAddress lay) M
        (serializeLayer (σ.layers lay)) =
      (layerRoot f P index σ lay M).map encDigest := by
  have hlen : (bytesBE 4 (σ.layers lay).counter ++
      (List.ofFn (σ.layers lay).chainValues).flatMap (bytesLE hashBytes)).length = 4 + V * N := by
    rw [List.length_append, bytesBE_length, digest_vector_length, numChains_eq, hashBytes_eq]
    rfl
  have hpath : (List.ofFn fun i ↦ encDigest ((σ.layers lay).path i)) =
      (List.range (layerHeight lay)).map fun z ↦ encDigest (Concrete.signaturePath σ lay z) := by
    rw [← ofFn_eq_map_range]
    congr 1
    funext i
    rw [Concrete.signaturePath, dite_eq_left i.isLt]
  unfold Gen.verifyLayer layerRoot
  rw [position_bridge hs index lay]
  simp only [id_bind, id_pure, id_map]
  rw [serializeLayer, List.take_left' hlen, List.drop_left' hlen, chunks_digests, hpath,
    wotsPkFromSig_bridge hH]
  cases @Concrete.otsLeaf _ Id _ (idHash f) P lay (Concrete.treeIndexAt index lay)
    (Concrete.leafIndexAt index lay) M (σ.layers lay).counter (σ.layers lay).chainValues with
  | none => rfl
  | some value =>
    simp only [Option.map_some]
    exact congrArg some (climb_treeFold hH P lay _ _ _ value _)

/-! ### The verifier -/

/-- What a layer's key signs is the bytes of the root below. -/
theorem rootPayload_eq (d : Digest) : Concrete.rootPayload d = encDigest d :=
  rfl

/-- Two hash values have the same bytes exactly when they are equal. -/
theorem encDigest_beq (a b : Digest) : (encDigest a == encDigest b) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · have hne : encDigest a ≠ encDigest b := fun e ↦ h (bytesLE_injective e)
    simp [h, hne]

/-- The verifier of the specification, with fixed hash functions, is the proofs' verifier, for
parameters of the specification's shape. -/
theorem verify_bridge_of_shape (hH : HashesAgree H f sh) (hs : Shape) (pk : PublicKey) (m : Message)
    (σ : Signature) :
    Gen.verify H (encPublicKey pk) (encMessage m) (encSignature σ) =
      @Concrete.verify _ Id _ (idHash f) pk m σ := by
  have hn := hashBytes_eq
  have hsizes : ¬((encPublicKey pk).length ≠ 2 * N ∨ (encMessage m).length ≠ MSG_LEN ∨
      (encSignature σ).length ≠ SIG) := by
    simp only [encPublicKey, encMessage, encSignature, List.length_append, bytesLE_length,
      signature_size, hashBytes_eq, numChains_eq, hs.numLayers_eq, hs.totalHeight_eq, hs.forsTrees_eq,
      hs.forsHeight_eq]
    decide
  have hP : (encPublicKey pk).take N = bytesLE hashBytes pk.parameter :=
    List.take_left' ((bytesLE_length _ _).trans hn)
  have hroot : (encPublicKey pk).drop N = bytesLE hashBytes pk.root :=
    List.drop_left' ((bytesLE_length _ _).trans hn)
  have hlayers : (List.ofFn fun k : Fin numLayers ↦ serializeLayer (σ.layers (layerUp k.val))).flatten =
      serializeLayer (σ.layers (layerUp 0)) ++
        (serializeLayer (σ.layers (layerUp 1)) ++ serializeLayer (σ.layers (layerUp 2))) := by
    rw [ofFn_eq_map_range fun k ↦ serializeLayer (σ.layers (layerUp k)), hs.numLayers_eq]
    simp [List.range_succ]
  have hR : (bytesBE hashBytes σ.randomness).length = N := (bytesBE_length _ _).trans hn
  have hF : ((List.ofFn fun κ : FTree ↦ serializeTree (σ.fors κ)).flatten).length = K * (A + 1) * N := by
    simp only [List.length_flatten, List.map_ofFn, Function.comp_def, serializeTree_length,
      List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hn,
      hs.forsTrees_eq, hs.forsHeight_eq]
    rfl
  have hL : ∀ k, k < 2 → (serializeLayer (σ.layers (layerUp k))).length = 4 + V * N + 5 * N := by
    intro k hk
    have h3 := hs.numLayers_eq
    have hh : layerHeight (layerUp k) = 5 := by
      simp only [layerHeight, layerUp, hs.lowerHeight_eq]
      rw [ite_eq_right (by omega)]
    rw [serializeLayer_length, hh, hn, numChains_eq]
    rfl
  have hsig : encSignature σ = bytesBE hashBytes σ.randomness ++
      ((List.ofFn fun κ : FTree ↦ serializeTree (σ.fors κ)).flatten ++
        (serializeLayer (σ.layers (layerUp 0)) ++
          (serializeLayer (σ.layers (layerUp 1)) ++ serializeLayer (σ.layers (layerUp 2))))) := by
    rw [encSignature, serializeSignature, hlayers, List.append_assoc]
  have h1 : (encSignature σ).take N = bytesBE hashBytes σ.randomness := by
    rw [hsig]
    exact List.take_left' hR
  have h2 : ((encSignature σ).drop N).take (K * (A + 1) * N) =
      (List.ofFn fun κ : FTree ↦ serializeTree (σ.fors κ)).flatten := by
    rw [hsig, List.drop_left' hR]
    exact List.take_left' hF
  have h3 : (encSignature σ).drop (N + K * (A + 1) * N) = serializeLayer (σ.layers (layerUp 0)) ++
      (serializeLayer (σ.layers (layerUp 1)) ++ serializeLayer (σ.layers (layerUp 2))) := by
    rw [hsig, ← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, hR, hF])
  unfold Gen.verify
  rw [ite_eq_right hsizes]
  simp only [id_bind, id_pure, hP, hroot, h1, h2, h3, List.take_left' (hL 0 (by omega)),
    List.drop_left' (hL 0 (by omega)), List.take_left' (hL 1 (by omega)),
    List.drop_left' (hL 1 (by omega)), encMessage]
  rw [digest_bridge hH hs]
  set D := @Concrete.messageDigest _ Id _ (idHash f) pk.parameter pk.root m σ.randomness
  set index := Concrete.digestIndex D
  have hv : ∀ k, k < 3 → ∀ M, Gen.verifyLayer H (bytesLE hashBytes pk.parameter) index.val k M
      (serializeLayer (σ.layers (layerUp k))) =
      (layerRoot f pk.parameter index σ (layerUp k) M).map encDigest := by
    intro k hk M
    have h := verifyLayer_bridge hH hs pk.parameter index σ (layerUp k) M
    rwa [layerAddress_layerUp k (by rw [hs.numLayers_eq]; exact hk)] at h
  have hright : @Concrete.verify _ Id _ (idHash f) pk m σ =
      ((@Concrete.verifyLayers _ Id _ (idHash f) pk.parameter index σ numLayers
        (Concrete.rootPayload (@Concrete.forsRecover _ Id _ (idHash f) pk.parameter index
          (Concrete.digestLeaves D) σ.fors))).map fun root ↦ decide (root = pk.root)).getD false := by
    unfold Concrete.verify
    simp only [id_bind, id_pure]
    cases @Concrete.verifyLayers _ Id _ (idHash f) pk.parameter index σ numLayers
      (Concrete.rootPayload (@Concrete.forsRecover _ Id _ (idHash f) pk.parameter index
        (Concrete.digestLeaves D) σ.fors)) <;> rfl
  simp only [position_zero hs]
  rw [forsPkFromSig_bridge hH hs, hright, verifyLayers_id hs, hv 0 (by omega)]
  simp only [rootPayload_eq]
  cases layerRoot f pk.parameter index σ (layerUp 0) (encDigest (@Concrete.forsRecover _ Id _ (idHash f)
    pk.parameter index (Concrete.digestLeaves D) σ.fors)) with
  | none => rfl
  | some r0 =>
    simp only [Option.map_some, Option.bind_some]
    rw [hv 1 (by omega)]
    cases layerRoot f pk.parameter index σ (layerUp 1) (encDigest r0) with
    | none => rfl
    | some r1 =>
      simp only [Option.map_some, Option.bind_some]
      rw [hv 2 (by omega)]
      cases layerRoot f pk.parameter index σ (layerUp 2) (encDigest r1) with
      | none => rfl
      | some r2 =>
        simp only [Option.map_some, Option.getD_some]
        exact encDigest_beq r2 pk.root

end Generic

/-- The parameters of a profile have the specification's shape. -/
theorem Profile.shape : (p : Profile) → @Shape p.params
  | .standard => @Shape.mk (Profile.params .standard) rfl rfl rfl rfl rfl
  | .automated => @Shape.mk (Profile.params .automated) rfl rfl rfl rfl rfl

/-- The verifier of the specification, with fixed hash functions, is the proofs' verifier. -/
theorem verify_bridge (p : Profile) (H : Hashes Id) (f : QueryImpl HashSpec Id)
    (T : @HashInput → @ShakeOutput p.params) (hH : @HashesAgree p.params H f T)
    (pk : @PublicKey p.params) (m : Message) (σ : @Signature p.params) :
    Gen.verify H (@encPublicKey p.params pk) (encMessage m) (@encSignature p.params σ) =
      @Concrete.verify p.params Id _ (idHash f) pk m σ :=
  @verify_bridge_of_shape p.params H f T hH p.shape pk m σ

end leanSphincs.Spec
