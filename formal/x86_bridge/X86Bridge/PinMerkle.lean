module

public import X86Bridge.PinProof
public import X86Bridge.WireBytes
public import X86.Model.Pcs.Merkle
public import Mathlib.Data.Nat.Bitwise

/-!
# P6b: the Merkle tree and the leaf hasher are `formal/`'s

The model `X86.Model.Pcs.Merkle` against `formal/`'s `buildTreeM kf` (`Statement/Prover/Run.lean`), digests related by
`RootOk` (a model digest's four words are the lanes of `formal/`'s):

- `hash_ok`, `hashPair_ok`: Keccak-256 and a pair's hash (`Hash.keccak256_eq`); `hashBytes_eq`: a related digest's
  bytes are `digestBytes`;
- `leafHash_ok`: `LeafHasher`'s leaf, from the shared state of the leading zero blocks, is Keccak-256 of the whole
  leaf, `zeros(leaf_words - row_words) ‖ row` (`digestL_prefix`);
- `node_ok`: given related leaves, every node of the model's tree is the node `buildTreeM` keeps (its `levels`), so
  `root_ok` (the root) and `siblings_ok` (a path's siblings are `Tree.opening`'s, for O1).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Prover
open X86.Model.Keccak (KeccakState lane keccakF1600)
open X86.Pilot.HasherModel (absorbL laneL)
open X86.Pilot.HashFromState (xorBlock)
open X86.Pilot.HashBytesModel (digestL)
open X86.Pilot.StackOpenModel (Hash)
open X86.Model.Pcs.Merkle (digestOf hashBytes leafHash fromLeaves siblings zeroPrefix zeroBlocks)
open LeanVM.Protocol.Compile (Word)
open X86Bridge.Hash (kf)

/-! ## Digests -/

theorem getD_digestOf (S : KeccakState) {j : Nat} (hj : j < 4) : (digestOf S).getD j 0 = (lane S j).toBitVec := by
  unfold digestOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]

/-- **Keccak-256**: the model's digest is `formal/`'s. -/
theorem hash_ok (bs : List UInt8) : RootOk (X86.Model.Pcs.Merkle.hash bs) (keccak256 bs) := by
  intro j hj
  unfold X86.Model.Pcs.Merkle.hash
  rw [getD_digestOf _ hj, X86Bridge.Hash.keccak256_eq bs]
  interval_cases j <;> rfl

theorem hashBytes_length (h : Hash) : (hashBytes h).length = 32 := by
  have e : hashBytes h = X86.leBytesOf 8 (h.getD 0 0) ++ (X86.leBytesOf 8 (h.getD 1 0) ++
      (X86.leBytesOf 8 (h.getD 2 0) ++ (X86.leBytesOf 8 (h.getD 3 0) ++ []))) := rfl
  rw [e]
  simp only [List.length_append, leBytesOf_length, List.length_nil]

/-- **A related digest's bytes** are `formal/`'s. -/
theorem hashBytes_eq {h : Hash} {d : Digest} (hr : RootOk h d) : hashBytes h = digestBytes d := by
  have e1 : digestOfBytes (hashBytes h) = d := digestOfBytes_hashBytes hr
  rw [← e1, X86Bridge.Wire.digestBytes_digestOfBytes _ (hashBytes_length h)]

/-- **`hash_pair`** of related digests. -/
theorem hashPair_ok {a b : Hash} {da db : Digest} (ha : RootOk a da) (hb : RootOk b db) :
    RootOk (X86.Model.Pcs.Merkle.hashPair a b) (keccak256 (digestBytes da ++ digestBytes db)) := by
  unfold X86.Model.Pcs.Merkle.hashPair
  rw [hashBytes_eq ha, hashBytes_eq hb]
  exact hash_ok _

/-! ## The leaf hasher -/

theorem xorBlock_zero (S : KeccakState) : xorBlock S (fun _ => 0) = S := by
  unfold xorBlock
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn, X86.Model.Keccak.lane_eq hj]
  split <;> simp

theorem getD_replicate_append (k : Nat) (Y : List UInt8) {i : Nat} (hi : i < k) :
    (List.replicate k (0 : UInt8) ++ Y).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi), List.getElem?_replicate,
    ite_eq_left (by omega : i < k)]
  rfl

theorem absorbL_zeros (z : Nat) (Y : List UInt8) :
    ∀ n ≤ z, absorbL X86.Pilot.HasherModel.zeroState (List.replicate (136 * z) 0 ++ Y) n = zeroPrefix n
  | 0, _ => rfl
  | n + 1, hn => by
    have hx : xorBlock (zeroPrefix n) (laneL (List.replicate (136 * z) 0 ++ Y) n) = zeroPrefix n := by
      rw [X86.Pilot.HasherModel.xorBlock_congr (b' := fun _ => 0) fun j hj => ?_, xorBlock_zero]
      unfold laneL
      have hm : ((List.range 8).map fun u => (List.replicate (136 * z) 0 ++ Y).getD (136 * n + 8 * j + u) 0) =
          (List.range 8).map fun _ => (0 : UInt8) :=
        List.map_congr_left fun u hu => getD_replicate_append _ _ (by have := List.mem_range.mp hu; omega)
      rw [hm]
      rfl
    rw [absorbL.eq_2, absorbL_zeros z Y n (by omega), hx]
    rfl

theorem absorbL_add (S : KeccakState) (T : List UInt8) :
    ∀ n t, absorbL S T (n + t) = absorbL (absorbL S T n) (T.drop (136 * n)) t := by
  intro n
  induction n generalizing S T with
  | zero => intro t; rw [Nat.zero_add, Nat.mul_zero, List.drop_zero]; rfl
  | succ n ih =>
    intro t
    have hd : (T.drop 136).drop (136 * n) = T.drop (136 * (n + 1)) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [show n + 1 + t = (n + t) + 1 by omega, ← X86Bridge.Hash.absorbL_shift S T (n + t), ih,
      X86Bridge.Hash.absorbL_shift S T n, hd]

/-- **The shared state**: Keccak-256 from `zero_prefix_state(z)` is Keccak-256 behind `136 z` zero bytes. -/
theorem digestL_prefix (z : Nat) (Y : List UInt8) :
    digestL (zeroPrefix z) Y = digestL X86.Pilot.HasherModel.zeroState (List.replicate (136 * z) 0 ++ Y) := by
  unfold digestL
  have hl : (List.replicate (136 * z) (0 : UInt8) ++ Y).length / 136 = z + Y.length / 136 := by
    rw [List.length_append, List.length_replicate]
    omega
  have hd : (List.replicate (136 * z) (0 : UInt8) ++ Y).drop (136 * z) = Y :=
    List.drop_left' (List.length_replicate ..)
  rw [hl, absorbL_add, absorbL_zeros z Y z (Nat.le_refl z), hd, Nat.mul_add, ← List.drop_drop, hd]

/-- **`LeafHasher`'s leaf** is Keccak-256 of `zeros(leaf_words - row_words) ‖ row`. -/
theorem leafHash_ok (rowWords leafWords : Nat) (row : List (BitVec 64)) :
    RootOk (leafHash rowWords leafWords row)
      (keccak256 (List.replicate (8 * leafWords - 8 * rowWords) 0 ++ row.flatMap (X86.leBytesOf 8))) := by
  unfold leafHash X86.Model.Pcs.Merkle.image
  have hz := Nat.div_mul_le_self (8 * leafWords - 8 * rowWords) 136
  have e : 8 * leafWords - 8 * rowWords =
      136 * zeroBlocks rowWords leafWords + (8 * leafWords - 136 * zeroBlocks rowWords leafWords - 8 * rowWords) := by
    unfold zeroBlocks
    omega
  rw [digestL_prefix, ← List.append_assoc, List.replicate_append_replicate, ← e]
  exact hash_ok _

/-! ## The tree -/

/-- `Id.run` of Keccak-256 over `kf` is Keccak-256. -/
theorem keccak256With_kf (bs : List UInt8) : Id.run (keccak256With kf bs) = keccak256 bs := rfl

theorem toArray_getD {α : Type} (l : List α) (i : Nat) (d : α) : l.toArray.getD i d = l.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem leaves_getD (h : Nat) (word : Word) {t : Nat} (ht : t < 2 ^ h) :
    (Id.run (leafDigestsM kf h word)).getD t default = keccak256 ((word t).flatMap K.toBytes) := by
  unfold leafDigestsM
  simp [Array.idRun_mapM, Array.getD_eq_getD_getElem?, ht, keccak256With_kf]

theorem parents_getD (L : Array Digest) {n t : Nat} (ht : t < n) :
    (Id.run (parentsM kf L n)).getD t default =
      keccak256 (digestBytes (L.getD (2 * t) default) ++ digestBytes (L.getD (2 * t + 1) default)) := by
  unfold parentsM
  simp [Array.idRun_mapM, Array.getD_eq_getD_getElem?, ht, keccak256With_kf]

theorem levelsM_zero (L : Array Digest) : Id.run (levelsM kf 0 L) = [L] := rfl

theorem levelsM_succ (k : Nat) (L : Array Digest) :
    Id.run (levelsM kf (k + 1) L) = L :: Id.run (levelsM kf k (Id.run (parentsM kf L (2 ^ k)))) := rfl

/-- The levels from a related level `l` of `2^k` nodes. -/
theorem levels_ok (leaf : Nat → Hash) : ∀ (k l : Nat) (L : Array Digest),
    (∀ t < 2 ^ k, RootOk (fromLeaves leaf l t) (L.getD t default)) →
    ∀ i ≤ k, ∀ t < 2 ^ (k - i),
      RootOk (fromLeaves leaf (l + i) t) (((Id.run (levelsM kf k L)).getD i #[]).getD t default)
  | 0, l, L, h, i, hi, t, ht => by
    obtain rfl : i = 0 := by omega
    rw [levelsM_zero]
    exact h t ht
  | k + 1, l, L, h, i, hi, t, ht => by
    rw [levelsM_succ]
    rcases i with _ | i
    · exact h t ht
    · have hp : ∀ t < 2 ^ k, RootOk (fromLeaves leaf (l + 1) t)
          ((Id.run (parentsM kf L (2 ^ k))).getD t default) := fun t ht => by
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
        rw [parents_getD L ht]
        exact hashPair_ok (h (2 * t) (by omega)) (h (2 * t + 1) (by omega))
      have hk := levels_ok leaf k (l + 1) _ hp i (by omega) t (by rwa [show k + 1 - (i + 1) = k - i by omega] at ht)
      rw [show l + (i + 1) = l + 1 + i by omega, List.getD_cons_succ]
      exact hk

/-- `formal/`'s tree over `word`. -/
abbrev treeOf (h : Nat) (word : Word) : Tree := Id.run (buildTreeM kf h word)

theorem treeOf_levels (h : Nat) (word : Word) :
    (treeOf h word).levels = (Id.run (levelsM kf h (Id.run (leafDigestsM kf h word)))).toArray := rfl

theorem treeOf_height (h : Nat) (word : Word) : (treeOf h word).height = h := rfl

/-- The leaves are related: leaf `t` is Keccak-256 of row `t`'s bytes. -/
def LeavesOk (leaf : Nat → Hash) (h : Nat) (word : Word) : Prop :=
  ∀ t < 2 ^ h, RootOk (leaf t) (keccak256 ((word t).flatMap K.toBytes))

/-- **Every node of the model's tree** is the node `buildTreeM` keeps. -/
theorem node_ok {leaf : Nat → Hash} {h : Nat} {word : Word} (hl : LeavesOk leaf h word) :
    ∀ l ≤ h, ∀ t < 2 ^ (h - l),
      RootOk (fromLeaves leaf l t) (((treeOf h word).levels.getD l #[]).getD t default) := by
  intro l hlh t ht
  rw [treeOf_levels, toArray_getD (Id.run (levelsM kf h (Id.run (leafDigestsM kf h word)))) l]
  have := levels_ok leaf h 0 _ (fun t ht => by rw [leaves_getD h word ht]; exact hl t ht) l hlh t ht
  rwa [Nat.zero_add] at this

/-- **The root.** -/
theorem root_ok {leaf : Nat → Hash} {h : Nat} {word : Word} (hl : LeavesOk leaf h word) :
    RootOk (X86.Model.Pcs.Merkle.root leaf h) (treeOf h word).root := by
  have := node_ok hl h (Nat.le_refl h) 0 (by rw [Nat.sub_self]; decide)
  exact this

theorem xor_one_lt {n P : Nat} (hn : n < P) (hP : P % 2 = 0) : n ^^^ 1 < P := by
  rcases Nat.even_or_odd n with he | ho
  · rw [Nat.xor_one_of_even he]
    have := Nat.even_iff.mp he
    omega
  · rw [Nat.xor_one_of_odd ho]
    omega

theorem xor_one_eq (n : Nat) : n ^^^ 1 = sibling n := by
  unfold sibling
  rcases Nat.even_or_odd n with he | ho
  · rw [Nat.xor_one_of_even he, ite_eq_left (Nat.even_iff.mp he)]
  · rw [Nat.xor_one_of_odd ho, ite_eq_right (by have := Nat.odd_iff.mp ho; omega)]

/-- **A path's siblings** are those of `formal/`'s opening at a position below the leaves' count. -/
theorem siblings_ok {leaf : Nat → Hash} {h : Nat} {word : Word} (hl : LeavesOk leaf h word) {q : Nat}
    (hq : q < 2 ^ h) : List.Forall₂ RootOk (siblings leaf h q) ((treeOf h word).opening q).path := by
  unfold siblings Tree.opening
  rw [treeOf_height, Nat.mod_eq_of_lt hq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun l hl' => ?_
  have hl2 := List.mem_range.mp hl'
  have hlt : q / 2 ^ l < 2 ^ (h - l) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l), ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hl2)]
    exact hq
  have hP : 2 ^ (h - l) % 2 = 0 := by
    rw [show h - l = (h - l - 1) + 1 by omega, Nat.pow_succ, Nat.mul_mod_left]
  rw [← xor_one_eq]
  exact node_ok hl l (Nat.le_of_lt hl2) _ (xor_one_lt hlt hP)

end X86Bridge.Pin

end
