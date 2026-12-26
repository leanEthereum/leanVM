/-
  LeanVM.Protocol.OpenPruned

  The pruned opening of a labelled tree is read back: `openWithHash` accepts its bytes and returns
  the tree's leaves and paths.
-/

module

public import LeanVM.Protocol.OpenWithHash
public import Spec.Prover.Run
import LeanVM.Protocol.KeccakHash
import LeanVM.Parameters.Field
import LeanVM.Facts.Lanes
import LeanVM.Semantics.Lemmas
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The pruned opening of a labelled tree

A labelling `node level index` of a tree's nodes, consistent along the paths of the positions
opened (each node the hash of its two children, the leaves' the hashes of their leaves, the
`height`-th the root), has a pruned opening, `prunedTokens`: the rows at the distinct positions,
then a level at a time the siblings no path gives (`prunedSiblings`), as `Tree.openingTokens` writes
them (`Tree.openingTokens_eq`). Its bytes, `prunedBytes`, are the tokens last first, the verifier
reading them from the back.

* the bytes read back: `takeWord_toBytes_append`, `takeScalar_toBytes_append`,
  `takeWords_toBytes_append` from the front, `takeBytesBack_append`, `takeRowBack_toBytes`,
  `Merkle.takeDigestBack_digestBytes` from the back, `takeDigest_digestBytes_append` from the front;
* `Merkle.pairUp_pruned`: one level's siblings are read back, pairing the level's nodes;
* `climbLevelsWithHash_pruned`: the levels' siblings are read back, the climb reaching the
  labelling's top nodes;
* **`openWithHash_pruned`**: `openWithHash` accepts `prunedBytes` and returns, at each position, the
  leaf and the siblings of the labelling (`pathAt`), with the bytes before them.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open LeanVM.Prover (sibling Tree)

variable {w : ℕ}

/-! ## Bytes read back -/

theorem takeBytes_append {pre : Bytes} (rest : Bytes) :
    takeBytes pre.length (pre ++ rest) = some (pre, rest) := by
  simp [takeBytes]

theorem takeWord_toBytes_append (w : K) (rest : Bytes) :
    takeWord (K.toBytes w ++ rest) = some (w, rest) := by
  have h := takeBytes_append (pre := K.toBytes w) rest
  rw [show (K.toBytes w).length = 8 from wordBytes_length _] at h
  rw [takeWord, h, Option.map_some]
  have hl := littleEndianLane_wordBytes_append w.lane []
  rw [List.append_nil] at hl
  simp only [K.toBytes, hl]

theorem takeScalar_toBytes_append (x : E) (rest : Bytes) :
    takeScalar (x.toBytes ++ rest) = some (x, rest) := by
  simp only [takeScalar, E.toBytes, List.append_assoc, takeWord_toBytes_append, bind,
    Option.bind_some, pure, ofLimbs_limb]

theorem takeWords_toBytes_append : ∀ (ws : List K) (rest : Bytes),
    takeWords ws.length (ws.flatMap K.toBytes ++ rest) = some (ws, rest)
  | [], rest => rfl
  | w :: ws, rest => by
    simp only [List.length_cons, takeWords, List.flatMap_cons, List.append_assoc,
      takeWord_toBytes_append, takeWords_toBytes_append ws rest, bind, Option.bind_some, pure]

private theorem lane_flatMap_wordBytes : ∀ (ws : List UInt64) (rest : Bytes) (k : ℕ)
    (hk : k < ws.length), littleEndianLane (ws.flatMap wordBytes ++ rest) k = ws[k]
  | w :: ws, rest, 0, _ => by
    rw [List.flatMap_cons, List.append_assoc, littleEndianLane_wordBytes_append]
    rfl
  | w :: ws, rest, k + 1, hk => by
    rw [littleEndianLane_eq_drop, List.flatMap_cons, List.append_assoc,
      show 8 * (k + 1) = (wordBytes w).length + 8 * k by rw [wordBytes_length]; ring,
      ← List.drop_drop, List.drop_left, ← littleEndianLane_eq_drop,
      lane_flatMap_wordBytes ws rest k (by simpa using hk)]
    rfl

theorem takeBytesBack_append {pre : Bytes} {n : ℕ} (rest : Bytes) (h : pre.length = n) :
    takeBytesBack n (rest ++ pre) = some (pre, rest) := by
  subst h
  simp [takeBytesBack]

theorem length_flatMap_toBytes (ws : List K) : (ws.flatMap K.toBytes).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, show (K.toBytes w).length = 8 from
      wordBytes_length _, List.length_cons]
    ring

theorem takeRowBack_toBytes (ws : List K) (rest : Bytes) :
    takeRowBack ws.length (rest ++ ws.flatMap K.toBytes) = some (ws, rest) := by
  have h := takeWords_toBytes_append ws []
  rw [List.append_nil] at h
  simp only [takeRowBack, takeBytesBack_append rest (length_flatMap_toBytes ws), bind,
    Option.bind_some, h, pure]

/-- A digest's four lanes, read back off its bytes. -/
private theorem lanes_digestBytes (d : Digest256) :
    #v[littleEndianLane (digestBytes d) 0, littleEndianLane (digestBytes d) 1,
      littleEndianLane (digestBytes d) 2, littleEndianLane (digestBytes d) 3] = d := by
  have hl (k : ℕ) (hk : k < 4) : littleEndianLane (digestBytes d) k = d[k] := by
    have := lane_flatMap_wordBytes d.toList [] k (by simpa using hk)
    rwa [List.append_nil, Vector.getElem_toList] at this
  refine Vector.ext fun i hi ↦ ?_
  match i, hi with
  | 0, _ => exact hl 0 (by norm_num)
  | 1, _ => exact hl 1 (by norm_num)
  | 2, _ => exact hl 2 (by norm_num)
  | 3, _ => exact hl 3 (by norm_num)

/-- A digest of `w` words has `8 w` bytes. -/
theorem Merkle.digestBytes_length (d : Digest w) : (Merkle.digestBytes d).length = 8 * w := by
  have h : ∀ ws : List UInt64, (ws.flatMap wordBytes).length = 8 * ws.length := fun ws ↦ by
    induction ws with
    | nil => rfl
    | cons a ws ih =>
      rw [List.flatMap_cons, List.length_append, ih, wordBytes_length, List.length_cons]
      ring
  rw [Merkle.digestBytes, h, Vector.length_toList]

/-- A digest's lanes, read back off its bytes. -/
private theorem ofFn_lanes_digestBytes (d : Digest w) :
    (Vector.ofFn fun i : Fin w ↦ littleEndianLane (Merkle.digestBytes d) i) = d := by
  refine Vector.ext fun i hi ↦ ?_
  have h := lane_flatMap_wordBytes d.toList [] i (by simpa using hi)
  rw [List.append_nil, Vector.getElem_toList] at h
  rw [Vector.getElem_ofFn]
  exact h

theorem Merkle.takeDigestBack_digestBytes (d : Digest w) (rest : Bytes) :
    Merkle.takeDigestBack (rest ++ Merkle.digestBytes d) = some (d, rest) := by
  rw [Merkle.takeDigestBack, takeBytesBack_append rest (Merkle.digestBytes_length d),
    Option.map_some]
  dsimp only
  rw [ofFn_lanes_digestBytes]

/-- A root's 32 bytes, read off the front of the proof as it is sent. -/
theorem takeDigest_digestBytes_append (d : Digest256) (rest : Bytes) :
    takeDigest (digestBytes d ++ rest) = some (d, rest) := by
  have h := takeBytes_append (pre := digestBytes d) rest
  rw [digestBytes_length] at h
  rw [takeDigest, h, Option.map_some]
  dsimp only
  rw [lanes_digestBytes]

/-! ## The pruned opening -/

/-- One level's siblings: of each node whose sibling is not among the nodes. -/
def levelSiblings (lookup : ℕ → Digest w) (is : List ℕ) : List Bytes :=
  (is.filter fun i ↦ sibling i ∉ is).map fun i ↦ Merkle.digestBytes (lookup (sibling i))

/-- The positions of a level's parents. -/
def parentsOf (is : List ℕ) : List ℕ := (is.map (· / 2)).eraseDups

/-- The siblings of `h` levels from level `l` up, the nodes at `is`: a level at a time, the sibling
of each node that no other node gives. -/
def prunedSiblings (node : ℕ → ℕ → Digest w) : ℕ → ℕ → List ℕ → List Bytes
  | _, 0, _ => []
  | l, h + 1, is => levelSiblings (node l) is ++ prunedSiblings node (l + 1) h (parentsOf is)

/-- The rows of the leaves at `qs`: the last `row` words of each. -/
def leafRows (leafAt : ℕ → List K) (row : ℕ) (qs : List ℕ) : List Bytes :=
  qs.map fun q ↦ ((leafAt q).drop ((leafAt q).length - row)).flatMap K.toBytes

/-- **The pruned opening of a labelled tree** at `positions`, in the order it is read: the last
`row` words of the leaf at each distinct position, ascending, then the siblings. -/
def prunedTokens (node : ℕ → ℕ → Digest w) (leafAt : ℕ → List K) (height row : ℕ)
    (positions : List ℕ) : List Bytes :=
  leafRows leafAt row (distinctPositions positions) ++
    prunedSiblings node 0 height (distinctPositions positions)

/-- The pruned opening's bytes: its tokens, the last read first. -/
def prunedBytes (node : ℕ → ℕ → Digest w) (leafAt : ℕ → List K) (height row : ℕ)
    (positions : List ℕ) : Bytes :=
  (prunedTokens node leafAt height row positions).reverse.flatten

/-- The path of position `q` in a labelled tree: its nodes' siblings, from the leaf up. -/
def pathAt (node : ℕ → ℕ → Digest w) (height q : ℕ) : List (Digest w) :=
  (List.range height).map fun l ↦ node l (sibling (q / 2 ^ l))

/-- `Tree.openingTokens`' fold over the levels is `prunedSiblings`. -/
private theorem foldl_siblings (node : ℕ → ℕ → Digest256) : ∀ (h l : ℕ) (acc : List Bytes)
    (is : List ℕ),
    ((List.range' l h).foldl (fun (acc : List Bytes × List ℕ) l ↦
        (acc.1 ++ (acc.2.filter fun i ↦ sibling i ∉ acc.2).map fun i ↦
            digestBytes (node l (sibling i)),
          (acc.2.map (· / 2)).eraseDups)) (acc, is)).1 = acc ++ prunedSiblings node l h is
  | 0, l, acc, is => by simp [prunedSiblings]
  | h + 1, l, acc, is => by
    rw [List.range'_succ, List.foldl_cons, foldl_siblings node h (l + 1), prunedSiblings,
      List.append_assoc]
    rfl

/-- **A tree's pruned opening** is `prunedTokens` of its levels and its word. -/
theorem Tree.openingTokens_eq (t : Tree) (row : ℕ) (positions : List ℕ) :
    t.openingTokens row positions =
      prunedTokens (fun l i ↦ (t.levels.getD l #[]).getD i default)
        (fun q ↦ t.word (q % 2 ^ t.height)) t.height row positions := by
  unfold Tree.openingTokens prunedTokens
  dsimp only
  rw [List.range_eq_range', foldl_siblings (fun l i ↦ (t.levels.getD l #[]).getD i default),
    List.nil_append]
  rfl

/-- **A tree's pruned opening's bytes** are `prunedBytes` of its levels and its word. -/
theorem Tree.openingBytes_eq (t : Tree) (row : ℕ) (positions : List ℕ) :
    t.openingBytes row positions =
      prunedBytes (fun l i ↦ (t.levels.getD l #[]).getD i default)
        (fun q ↦ t.word (q % 2 ^ t.height)) t.height row positions := by
  rw [Tree.openingBytes, Tree.openingTokens_eq, prunedBytes]

/-! ## One level -/

private theorem sibling_ne (i : ℕ) : sibling i ≠ i := by unfold sibling; split <;> omega

/-- The sibling of an even index is the index above it. -/
theorem sibling_even {i : ℕ} (h : i % 2 = 0) : sibling i = i + 1 := by simp [sibling, h]

/-- The sibling of an odd index is the index below it. -/
theorem sibling_odd {i : ℕ} (h : ¬ i % 2 = 0) : sibling i = i - 1 := by simp [sibling, h]

/-- A node beside its sibling in a labelled level is its parent's two children. -/
private theorem beside_lookup (lookup : ℕ → Digest w) (i : ℕ) :
    Merkle.beside i (lookup i) (lookup (sibling i)) =
      (i / 2, lookup (2 * (i / 2)), lookup (2 * (i / 2) + 1)) := by
  unfold Merkle.beside
  split
  · next h => rw [sibling_even h, show 2 * (i / 2) = i by omega]
  · next h => rw [sibling_odd h, show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega]

/-- A position whose parent is below the rest's adds its parent to theirs. -/
theorem parentsOf_cons_of_lt {i : ℕ} {tl : List ℕ} (h : ∀ k ∈ tl, i / 2 < k / 2) :
    parentsOf (i :: tl) = i / 2 :: parentsOf tl := by
  unfold parentsOf
  rw [List.map_cons, List.eraseDups_cons, List.filter_eq_self.mpr]
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
  have := h k hk
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
  omega

/-- **A labelled level's siblings are read back**: its nodes, in ascending positions, are paired
into its parents' children. -/
theorem Merkle.pairUp_pruned (lookup : ℕ → Digest w) : ∀ (is : List ℕ) (rest : Bytes),
    is.Pairwise (· < ·) →
    Merkle.pairUp (is.map fun i ↦ (i, lookup i))
        (rest ++ (levelSiblings lookup is).reverse.flatten) =
      some ((parentsOf is).map fun p ↦ (p, lookup (2 * p), lookup (2 * p + 1)), rest)
  | [], rest, _ => by
    rw [List.map_nil, Merkle.pairUp]
    simp [levelSiblings, parentsOf]
  | [i], rest, _ => by
    have hs : levelSiblings lookup [i] = [Merkle.digestBytes (lookup (sibling i))] := by
      simp [levelSiblings, sibling_ne]
    rw [List.map_singleton, Merkle.pairUp, hs, List.reverse_singleton, List.flatten_singleton,
      Merkle.takeDigestBack_digestBytes]
    show some ([Merkle.beside i (lookup i) (lookup (sibling i))], rest) = _
    rw [beside_lookup]
    rfl
  | i :: j :: tl, rest, hasc => by
    have hasc' := hasc
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hasc'
    obtain ⟨⟨hij, hitl⟩, hjtl, htl⟩ := hasc'
    rw [List.map_cons, List.map_cons, Merkle.pairUp]
    split
    · next hc =>
      obtain ⟨hi, rfl⟩ := hc
      have hs : levelSiblings lookup (i :: (i + 1) :: tl) = levelSiblings lookup tl := by
        unfold levelSiblings
        congr 1
        rw [List.filter_cons_of_neg (by simp [sibling_even hi]),
          List.filter_cons_of_neg (by simp [sibling_odd (show ¬ (i + 1) % 2 = 0 by omega)])]
        refine List.filter_congr fun k hk ↦ ?_
        have hk1 := hjtl k hk
        have h1 : sibling k ≠ i := by unfold sibling; split <;> omega
        have h2 : sibling k ≠ i + 1 := by unfold sibling; split <;> omega
        simp [h1, h2]
      have hp : parentsOf (i :: (i + 1) :: tl) = i / 2 :: parentsOf tl := by
        unfold parentsOf
        rw [List.map_cons, List.map_cons, List.eraseDups_cons,
          List.filter_cons_of_neg (by simp; omega), List.filter_eq_self.mpr]
        intro a ha
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
        have := hjtl k hk
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
        omega
      rw [hs, Merkle.pairUp_pruned lookup tl rest htl, Option.map_some, hp, List.map_cons,
        show 2 * (i / 2) = i by omega]
    · next hc =>
      have hsi : sibling i ∉ i :: j :: tl := by
        intro hm
        rcases List.mem_cons.mp hm with h | hm
        · exact sibling_ne i h
        · have hk : j ≤ sibling i := by
            rcases List.mem_cons.mp hm with h | hm
            · exact h.ge
            · exact (hjtl _ hm).le
          have hne : sibling i ≠ j := by
            intro h
            unfold sibling at h
            split at h
            · next hi => exact hc ⟨hi, h.symm⟩
            · omega
          unfold sibling at hk hne
          split at hk <;> omega
      have hs : levelSiblings lookup (i :: j :: tl) =
          Merkle.digestBytes (lookup (sibling i)) :: levelSiblings lookup (j :: tl) := by
        unfold levelSiblings
        rw [List.filter_cons_of_pos (by simpa using hsi), List.map_cons]
        congr 2
        refine List.filter_congr fun k hk ↦ ?_
        have hki : i < k := by
          rcases List.mem_cons.mp hk with rfl | hk
          · exact hij
          · exact hitl k hk
        have hne : sibling k ≠ i := by
          intro h
          apply hsi
          have : sibling i = k := by
            unfold sibling at h ⊢
            split at h <;> split <;> omega
          rw [this]
          exact List.mem_cons_of_mem _ hk
        simp [hne]
      have hp : parentsOf (i :: j :: tl) = i / 2 :: parentsOf (j :: tl) := by
        refine parentsOf_cons_of_lt fun k hk ↦ ?_
        have hjk : j ≤ k := by
          rcases List.mem_cons.mp hk with rfl | hk
          · exact le_rfl
          · exact (hjtl k hk).le
        by_cases hi : i % 2 = 0
        · have : j ≠ i + 1 := fun h ↦ hc ⟨hi, h⟩
          omega
        · omega
      rw [hs, List.reverse_cons, List.flatten_append, List.flatten_singleton,
        ← List.append_assoc, Merkle.takeDigestBack_digestBytes]
      simp only [bind, Option.bind_some, pure]
      rw [← List.map_cons (f := fun i ↦ (i, lookup i)),
        Merkle.pairUp_pruned lookup (j :: tl) rest (List.pairwise_cons.mp hasc).2,
        Option.bind_some, hp,
        List.map_cons, beside_lookup]
termination_by is => is.length

/-- The positions of pairs made from positions. -/
theorem map_fst_map {β : Type} (f : ℕ → β) : ∀ l : List ℕ,
    (l.map fun i ↦ (i, f i)).map (·.1) = l
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.map_cons, map_fst_map f l]

theorem mem_parentsOf {is : List ℕ} {p : ℕ} : p ∈ parentsOf is ↔ ∃ q ∈ is, q / 2 = p := by
  simp [parentsOf, List.mem_eraseDups]

/-- A level's parents are in ascending positions. -/
theorem parentsOf_pairwise {is : List ℕ} (hasc : is.Pairwise (· < ·)) :
    (parentsOf is).Pairwise (· < ·) := by
  have h := Merkle.pairUp_paired _ _ (by rwa [map_fst_map])
    (Merkle.pairUp_pruned (w := 0) (fun _ ↦ default) is [] hasc)
  have := h.ascending
  rwa [map_fst_map] at this

/-! ## The levels -/

/-- The pairs of `h` levels from level `l` up, the nodes at `is`, and the positions reached. -/
def prunedLevels (node : ℕ → ℕ → Digest w) :
    ℕ → ℕ → List ℕ → List (List (ℕ × Digest w × Digest w)) × List ℕ
  | _, 0, is => ([], is)
  | l, h + 1, is =>
    (((parentsOf is).map fun p ↦ (p, node l (2 * p), node l (2 * p + 1))) ::
        (prunedLevels node (l + 1) h (parentsOf is)).1,
      (prunedLevels node (l + 1) h (parentsOf is)).2)

theorem mem_prunedLevels_snd (node : ℕ → ℕ → Digest w) : ∀ (h l : ℕ) (is : List ℕ) (p : ℕ),
    p ∈ (prunedLevels node l h is).2 → ∃ q ∈ is, q / 2 ^ h = p
  | 0, l, is, p, hp => ⟨p, hp, by simp⟩
  | h + 1, l, is, p, hp => by
    obtain ⟨q', hq', rfl⟩ := mem_prunedLevels_snd node h (l + 1) (parentsOf is) p hp
    obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hq'
    exact ⟨q, hq, by rw [pow_succ', Nat.div_div_eq_div_mul]⟩

variable (H : Bytes → Id Digest256)

/-- **A labelled tree's siblings are read back**: from the nodes at `is`, in ascending positions,
each parent on the way the hash of its children, the climb reads the levels' pairs and reaches the
labelling's nodes `h` levels up. -/
theorem climbLevelsWithHash_pruned (H : Bytes → Id (Digest w)) (node : ℕ → ℕ → Digest w) :
    ∀ (h l : ℕ) (is : List ℕ) (rest : Bytes), is.Pairwise (· < ·) →
    (∀ k < h, ∀ q ∈ is, node (l + k + 1) (q / 2 ^ (k + 1)) =
      H (Merkle.digestBytes (node (l + k) (2 * (q / 2 ^ (k + 1)))) ++
        Merkle.digestBytes (node (l + k) (2 * (q / 2 ^ (k + 1)) + 1)))) →
    climbLevelsWithHash (m := Id) H h (is.map fun i ↦ (i, node l i))
        (rest ++ (prunedSiblings node l h is).reverse.flatten) =
      some ((prunedLevels node l h is).1,
        (prunedLevels node l h is).2.map fun i ↦ (i, node (l + h) i), rest)
  | 0, l, is, rest, _, _ => by simp [prunedSiblings, prunedLevels, climbLevelsWithHash]; rfl
  | h + 1, l, is, rest, hasc, hnode => by
    have hup : ((parentsOf is).map fun p ↦ (p, node l (2 * p), node l (2 * p + 1))).map
        (fun p ↦ (p.1, H (Merkle.digestBytes p.2.1 ++ Merkle.digestBytes p.2.2))) =
        (parentsOf is).map fun p ↦ (p, node (l + 1) p) := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp ↦ ?_
      obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hp
      have := hnode 0 (Nat.succ_pos h) q hq
      simp only [Nat.add_zero] at this
      exact congrArg (Prod.mk (q / 2)) this.symm
    have ih := climbLevelsWithHash_pruned H node h (l + 1) (parentsOf is) rest
      (parentsOf_pairwise hasc) (fun k hk q' hq' ↦ by
        obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hq'
        have := hnode (k + 1) (Nat.succ_lt_succ hk) q hq
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        rw [show l + 1 + k = l + (k + 1) by ring]
        exact this)
    rw [climbLevelsWithHash_succ_id, prunedSiblings, List.reverse_append, List.flatten_append,
      ← List.append_assoc, Merkle.pairUp_pruned (node l) is _ hasc]
    dsimp only
    rw [hup, ih, prunedLevels, show l + 1 + h = l + (h + 1) by ring]

/-- The path of a node among the labelled levels' pairs is its siblings in the labelling. -/
theorem siblingsOf_prunedLevels (node : ℕ → ℕ → Digest w) : ∀ (h l : ℕ) (is : List ℕ) (i : ℕ),
    is.Pairwise (· < ·) → i ∈ is →
    siblingsOf (prunedLevels node l h is).1 i =
      (List.range h).map fun k ↦ node (l + k) (sibling (i / 2 ^ k))
  | 0, l, is, i, _, _ => rfl
  | h + 1, l, is, i, hasc, hi => by
    have hpa := parentsOf_pairwise hasc
    have hmem : i / 2 ∈ parentsOf is := mem_parentsOf.mpr ⟨i, hi, rfl⟩
    have hfind : ((parentsOf is).map fun p ↦ (p, node l (2 * p), node l (2 * p + 1))).find?
        (·.1 = i / 2) = some (i / 2, node l (2 * (i / 2)), node l (2 * (i / 2) + 1)) :=
      find?_of_pairwise (x := (i / 2, node l (2 * (i / 2)), node l (2 * (i / 2) + 1)))
        (by rwa [map_fst_map]) (List.mem_map.mpr ⟨i / 2, hmem, rfl⟩)
    have hsib : Merkle.siblingIn
        ((parentsOf is).map fun p ↦ (p, node l (2 * p), node l (2 * p + 1))) i =
        node l (sibling i) := by
      unfold Merkle.siblingIn
      rw [hfind]
      dsimp only
      split
      · next h0 => rw [sibling_even h0, show 2 * (i / 2) + 1 = i + 1 by omega]
      · next h0 => rw [sibling_odd h0, show 2 * (i / 2) = i - 1 by omega]
    rw [prunedLevels, siblingsOf_cons, hsib,
      siblingsOf_prunedLevels node h (l + 1) (parentsOf is) (i / 2) hpa hmem,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, pow_zero, Nat.div_one, List.cons.injEq, true_and]
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ', Nat.div_div_eq_div_mul]
    rw [show l + 1 + k = l + (k + 1) by ring]

/-! ## The opening -/

/-- The rows of the leaves of a labelled tree are read back. -/
theorem readLeaves_pruned {width row : ℕ} (leafAt : ℕ → List K) : ∀ (qs : List ℕ)
    (acc : List (ℕ × List K)) (rest : Bytes),
    (∀ q ∈ qs, ∃ words : List K, words.length = row ∧
      leafAt q = List.replicate (width - row) 0 ++ words) →
    readLeaves width row qs acc (rest ++ (leafRows leafAt row qs).reverse.flatten) =
      some (acc ++ qs.map fun q ↦ (q, leafAt q), rest)
  | [], acc, rest, _ => by simp [readLeaves, leafRows]
  | q :: qs, acc, rest, hleaf => by
    obtain ⟨words, hw, he⟩ := hleaf q List.mem_cons_self
    have hd : (leafAt q).drop ((leafAt q).length - row) = words := by
      rw [he, List.length_append, List.length_replicate, hw, Nat.add_sub_cancel,
        List.drop_left' (List.length_replicate ..)]
    have ht := takeRowBack_toBytes words (rest ++ (leafRows leafAt row qs).reverse.flatten)
    rw [hw] at ht
    have ih := readLeaves_pruned leafAt qs (acc ++ [(q, leafAt q)]) rest
      fun q' hq' ↦ hleaf q' (List.mem_cons_of_mem _ hq')
    unfold readLeaves at ih ⊢
    have hr : leafRows leafAt row (q :: qs) =
        ((leafAt q).drop ((leafAt q).length - row)).flatMap K.toBytes :: leafRows leafAt row qs :=
      rfl
    rw [hr, hd, List.reverse_cons, List.flatten_append,
      List.flatten_singleton, ← List.append_assoc, List.foldlM_cons]
    dsimp only
    rw [ht]
    simp only [Option.map_some, bind, Option.bind_some]
    rw [← he, ih, List.append_assoc]
    rfl

/-- **The pruned opening of a labelled tree is accepted**: for a labelling consistent along the
paths of the positions (the leaves' nodes the hashes of the leaves, each parent the hash of its
children, the `height`-th nodes the root) and leaves of `width - row` zeros then `row` words,
`openWithHash` reads `prunedBytes` and returns, at each position, the leaf and the labelling's
path, with the bytes before them. -/
theorem openWithHash_pruned (node : ℕ → ℕ → Digest256) (leafAt : ℕ → List K) (root : Digest256)
    (height width row : ℕ) (ps : List ℕ) (rest : Bytes)
    (hleaf : ∀ q ∈ ps, ∃ words : List K, words.length = row ∧
      leafAt q = List.replicate (width - row) 0 ++ words)
    (h0 : ∀ q ∈ ps, node 0 q = H ((leafAt q).flatMap K.toBytes))
    (hnode : ∀ k < height, ∀ q ∈ ps, node (k + 1) (q / 2 ^ (k + 1)) =
      H (digestBytes (node k (2 * (q / 2 ^ (k + 1)))) ++
        digestBytes (node k (2 * (q / 2 ^ (k + 1)) + 1))))
    (hroot : ∀ q ∈ ps, node height (q / 2 ^ height) = root) :
    openWithHash (m := Id) H root height width row ps
        (rest ++ prunedBytes node leafAt height row ps) =
      some (ps.map fun q ↦ ⟨q, leafAt q, pathAt node height q⟩, rest) := by
  have hasc := distinctPositions_pairwise ps
  have hmem {q : ℕ} : q ∈ distinctPositions ps ↔ q ∈ ps := mem_distinctPositions
  have hleaves := readLeaves_pruned (width := width) (row := row) leafAt (distinctPositions ps) []
    (rest ++ (prunedSiblings node 0 height (distinctPositions ps)).reverse.flatten)
    fun q hq ↦ hleaf q (hmem.mp hq)
  have hnodes : ((distinctPositions ps).map fun q ↦ (q, leafAt q)).map
      (fun p ↦ (p.1, H (p.2.flatMap K.toBytes))) =
      (distinctPositions ps).map fun q ↦ (q, node 0 q) := by
    rw [List.map_map]
    exact List.map_congr_left fun q hq ↦ congrArg (Prod.mk q) (h0 q (hmem.mp hq)).symm
  have hclimb := climbLevelsWithHash_pruned H node height 0 (distinctPositions ps) rest hasc
    fun k hk q hq ↦ by simpa [digestBytes_eq_merkle] using hnode k hk q (hmem.mp hq)
  have htop : ((prunedLevels node 0 height (distinctPositions ps)).2.map
      fun i ↦ (i, node (0 + height) i)).all (·.2 = root) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_prunedLevels_snd node height 0 _ p hp
    simpa using hroot q (hmem.mp hq)
  rw [openWithHash_id_eq, prunedBytes, prunedTokens, List.reverse_append, List.flatten_append,
    ← List.append_assoc, hleaves]
  dsimp only
  rw [List.nil_append, hnodes, hclimb]
  dsimp only
  simp only [htop, ↓reduceIte]
  refine congrArg some (Prod.ext (List.map_congr_left fun q hq ↦ ?_) rfl)
  have hq' := hmem.mpr hq
  have hfind : ((distinctPositions ps).map fun q ↦ (q, leafAt q)).find? (·.1 = q) =
      some (q, leafAt q) :=
    find?_of_pairwise (x := (q, leafAt q)) (by rwa [map_fst_map])
      (List.mem_map.mpr ⟨q, hq', rfl⟩)
  rw [hfind, siblingsOf_prunedLevels node height 0 _ q hasc hq']
  simp [pathAt]

end LeanVM.Protocol.Compile

end
