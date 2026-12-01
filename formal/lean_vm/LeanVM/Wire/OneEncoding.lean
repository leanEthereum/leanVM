module

public import LeanVM.Wire.Encoding
public import LeanVM.Wire.Spec
public import LeanVM.Facts.MerkleLeaf
public import LeanVM.Wire.ReadWrite
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import LeanVM.ToMathlib.List

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 keccak256ToLanesWith)

-- LeanVM/Wire/PruneList.lean
section

/-!
# List facts for the pruning

`dedupByKey` (`LeanVM.Wire.Encoding`) keeps a sublist of its input, a member of each key
it meets (`dedupByKey_sublist`, `exists_mem_dedupByKey`), and commutes with a map along its key
(`map_dedupByKey`). `takeWhile` of the zero words gives the leading zeros of a leaf
(`take_eq_replicate_of_le_takeWhile`, `getD_ne_zero_of_takeWhile`).
-/

@[expose] public section

namespace LeanVM.Wire.PruneList

open LeanVM.Protocol.Compile

variable {α β γ : Type}

theorem dedupByKey_sublist [DecidableEq β] (key : α → β) :
    ∀ l : List α, (dedupByKey key l).Sublist l
  | [] => by simp [dedupByKey]
  | a :: rest => by
    have ih := dedupByKey_sublist key rest
    unfold dedupByKey
    split
    · exact List.Sublist.cons_cons a (List.nil_sublist _)
    · rename_i b kept heq
      rw [heq] at ih
      split
      · exact List.Sublist.cons_cons a (List.sublist_of_cons_sublist ih)
      · exact List.Sublist.cons_cons a ih

theorem mem_of_mem_dedupByKey [DecidableEq β] {key : α → β} {l : List α} {a : α}
    (h : a ∈ dedupByKey key l) : a ∈ l :=
  (dedupByKey_sublist key l).subset h

theorem exists_mem_dedupByKey [DecidableEq β] (key : α → β) :
    ∀ (l : List α), ∀ a ∈ l, ∃ b ∈ dedupByKey key l, key b = key a
  | [], a, h => by simp at h
  | c :: rest, a, h => by
    have ih := exists_mem_dedupByKey key rest
    unfold dedupByKey
    split
    · rename_i heq
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨a, by simp⟩
      · obtain ⟨b, hb, _⟩ := ih a h
        rw [heq] at hb
        simp at hb
    · rename_i b kept heq
      rcases List.mem_cons.1 h with rfl | h
      · split <;> exact ⟨a, by simp, rfl⟩
      · obtain ⟨d, hd, hkey⟩ := ih a h
        rw [heq] at hd
        split
        · rename_i hcb
          rcases List.mem_cons.1 hd with rfl | hd
          · exact ⟨c, by simp, hcb.trans hkey⟩
          · exact ⟨d, by simp [hd], hkey⟩
        · exact ⟨d, List.mem_cons_of_mem _ hd, hkey⟩

theorem dedupByKey_ne_nil [DecidableEq β] (key : α → β) {l : List α} (h : l ≠ []) :
    dedupByKey key l ≠ [] := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l h
  obtain ⟨b, hb, _⟩ := exists_mem_dedupByKey key l a ha
  exact List.ne_nil_of_mem hb

/-- `dedupByKey` along `key` then a map `g` is `dedupByKey` along `key'` after `g`, where `key`
factors through `g`. -/
theorem map_dedupByKey [DecidableEq β] {δ : Type} (key : α → β) (key' : δ → β)
    (g : α → δ) (hkey : ∀ a, key a = key' (g a)) :
    ∀ l : List α, (dedupByKey key l).map g = dedupByKey key' (l.map g)
  | [] => by simp [dedupByKey]
  | a :: rest => by
    have ih := map_dedupByKey key key' g hkey rest
    simp only [dedupByKey, List.map_cons]
    rw [← ih]
    split
    · rename_i heq
      rw [heq]
      rfl
    · rename_i b kept heq
      rw [heq]
      simp only [List.map_cons, hkey]
      split <;> rfl

/-- The first `n` words of a list whose `takeWhile` of the zero words has at least `n` words are
zero. -/
theorem take_eq_replicate_of_le_takeWhile {M : Type} [Zero M] [DecidableEq M] (l : List M) (n : ℕ)
    (hn : n ≤ (l.takeWhile fun word ↦ decide (word = 0)).length) :
    l.take n = List.replicate n 0 := by
  have hsplit := List.takeWhile_append_dropWhile (p := fun word : M ↦ decide (word = 0)) (l := l)
  have htake : l.take n = (l.takeWhile fun word ↦ decide (word = 0)).take n := by
    conv_lhs => rw [← hsplit]
    exact List.take_append_of_le_length hn
  rw [htake, List.eq_replicate_iff]
  refine ⟨by simp [Nat.min_eq_left hn], fun b hb ↦ ?_⟩
  have hall := List.all_takeWhile (p := fun word : M ↦ decide (word = 0)) (l := l)
  rw [List.all_eq_true] at hall
  simpa using hall b (List.mem_of_mem_take hb)

/-- The leaf of `paddedLeaf`: a leaf with at least `n` leading zero words is its words after the
first `n`, padded back. -/
theorem replicate_append_drop {M : Type} [Zero M] [DecidableEq M] (l : List M) (n : ℕ)
    (hn : n ≤ (l.takeWhile fun word ↦ decide (word = 0)).length) :
    List.replicate n 0 ++ l.drop n = l := by
  rw [← take_eq_replicate_of_le_takeWhile l n hn, List.take_append_drop]

/-- The word after the leading zeros is nonzero. -/
theorem getD_ne_zero_of_takeWhile {M : Type} [Zero M] [DecidableEq M] (l : List M)
    (hlt : (l.takeWhile fun word ↦ decide (word = 0)).length < l.length) :
    l.getD (l.takeWhile fun word ↦ decide (word = 0)).length 0 ≠ 0 := by
  have hsplit := List.takeWhile_append_dropWhile (p := fun word : M ↦ decide (word = 0)) (l := l)
  have hne : l.dropWhile (fun word ↦ decide (word = 0)) ≠ [] := by
    intro h
    rw [h, List.append_nil] at hsplit
    rw [hsplit] at hlt
    exact Nat.lt_irrefl _ hlt
  have hhead := List.head_dropWhile_not (fun word : M ↦ decide (word = 0)) (l := l) hne
  have key : ∀ t d : List M, (t ++ d)[t.length]? = d.head? := fun t d ↦ by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, ← List.head?_eq_getElem?]
  have hat := key (l.takeWhile fun word ↦ decide (word = 0))
    (l.dropWhile fun word ↦ decide (word = 0))
  rw [hsplit] at hat
  rw [List.getD_eq_getElem?_getD, hat, List.head?_eq_some_head hne]
  simpa using hhead

end LeanVM.Wire.PruneList

end

end

-- LeanVM/Wire/Prune.lean
section

/-!
# Reading back the pruned encoding

`readPhase (Prover.phaseToBytes paths ++ rest) = some (prunePhase paths, rest)` for a phase one
Merkle tree opens (`PhaseDecodable`), and `readProof proof.toBytes = some (proof.stream,
proof.openings.map prunePhase)` for a proof that survives its encoding (`WireDecodable`).

The written row width is the least that drops only zeros, so the minimality guard passes; the
siblings written at each level are those of `carriedSiblings (levelNodes positions level)`, in
order, as the reader recomputes them from the distinct positions; the positions are below
`2 ^ height ≤ 2 ^ 32`, so their 32-bit words read back; the distinct leaves padded back are the
leaves.

The pruning idea is scaraven's (https://github.com/scaraven).
-/

@[expose] public section

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Wire.PruneList

namespace Prune

/-- The two limbs of each stream element, in order. -/
def limbWords (s : List E) : List K :=
  s.flatMap fun x ↦ [x.limb 0, x.limb 1]

theorem limbWords_toBytes (s : List E) :
    (limbWords s).flatMap K.toBytes = s.flatMap E.toBytes := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [limbWords] at ih
    simp [limbWords, ih, E.toBytes]

theorem length_limbWords (s : List E) : (limbWords s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [limbWords] at ih ⊢; omega

/-- `readProof`'s regrouping of the stream's words gives the stream back. -/
theorem regroup_limbWords :
    ∀ s : List E, (List.range s.length).map (fun i ↦ E.ofLimbs ((limbWords s).getD (2 * i) 0)
      ((limbWords s).getD (2 * i + 1) 0)) = s
  | [] => rfl
  | x :: s => by
    have ih := regroup_limbWords s
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ (Eq.trans ?_ ih)
    · simpa [limbWords] using (CompPoly.Extension.Ext.ext fun i ↦ by fin_cases i <;> rfl :
        E.ofLimbs (x.limb 0) (x.limb 1) = x)
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp, limbWords, List.flatMap_cons]
      have h2 : 2 * (i + 1) = 2 * i + 2 := by ring
      simp [List.getD_eq_getElem?_getD, h2, Nat.add_assoc]

/-- The stream's form of `readProof_toBytes`, from `readWords_toBytes` (`ReadWrite`'s
`streamOfWords`, `streamWords` are not exposed). -/
theorem readStream_of_readWords (s : List E) (rest : Bytes) : ∃ ws,
      readWords (2 * s.length) (s.flatMap E.toBytes ++ rest) = some (ws, rest) ∧
        (List.range s.length).map (fun i ↦
          E.ofLimbs (ws.getD (2 * i) 0) (ws.getD (2 * i + 1) 0)) = s :=
  ⟨limbWords s, by rw [← length_limbWords, ← limbWords_toBytes]; exact readWords_toBytes _ _,
    regroup_limbWords s⟩

/-- The siblings a level writes: the filter of nodes paired with their values. -/
theorem filter_flatMap_pairs (N : List ℕ) (v : ℕ → Lanes4) (nodes : List (ℕ × Lanes4))
    (hnodes : nodes = N.map fun n ↦ (n, v n)) :
    (nodes.filter fun (node, _) ↦ node ^^^ 1 ∉ nodes.map Prod.fst).flatMap
        (fun (_, sibling) ↦ sibling.bytes.toList) =
      ((carriedSiblings N).map v).flatMap (fun d ↦ d.bytes.toList) := by
  subst hnodes
  simp [carriedSiblings, List.filter_map, List.flatMap_map, Function.comp_def]

/-- `readCarriedSiblings` reads back the carried siblings level by level, whatever their values. -/
theorem readCarriedSiblings_bytes (positions : List ℕ)
    (v : ℕ → ℕ → Lanes4) (rest : Bytes) :
    ∀ (remaining level : ℕ),
      readCarriedSiblings positions level remaining
          ((List.range' level remaining).flatMap
            (fun l ↦ ((carriedSiblings (levelNodes positions l)).map (v l)).flatMap (fun d ↦ d.bytes.toList))
            ++ rest) =
        some ((List.range' level remaining).map
          (fun l ↦ (carriedSiblings (levelNodes positions l)).map fun n ↦ (n, v l n)), rest)
  | 0, level => by simp [readCarriedSiblings]
  | remaining + 1, level => by
    have ih := readCarriedSiblings_bytes positions v rest remaining (level + 1)
    have hd := readDigests_digestBytes
      ((carriedSiblings (levelNodes positions level)).map (v level))
      ((List.range' (level + 1) remaining).flatMap
            (fun l ↦ ((carriedSiblings (levelNodes positions l)).map (v l)).flatMap (fun d ↦ d.bytes.toList))
            ++ rest)
    rw [List.length_map] at hd
    simp only [List.range'_succ, List.flatMap_cons, List.map_cons, List.append_assoc,
      readCarriedSiblings]
    rw [hd]
    simp only [Option.bind_eq_bind, Option.bind_some, ih, ← List.map_prod_left_eq_zip]

theorem guard_some {p : Prop} [Decidable p] (hp : p) : (guard p : Option Unit) = some () := by
  simp [guard, hp]

end Prune

open Prune

section Phase

namespace Prune

/-- The paths sorted by position. -/
abbrev sortedPaths (paths : List Opening) : List Opening :=
  paths.mergeSort fun a b ↦ a.leafIndex ≤ b.leafIndex

/-- The distinct paths, ascending, the first path at each position. -/
abbrev distinctPaths (paths : List Opening) : List Opening :=
  dedupByKey Opening.leafIndex (sortedPaths paths)

/-- The first path's height, as the encoder takes it. -/
def headHeight (paths : List Opening) : ℕ :=
  (paths.head?.map fun path ↦ path.path.length).getD 0

/-- The first path's leaf width, as the encoder takes it. -/
def headLeafWords (paths : List Opening) : ℕ :=
  (paths.head?.map fun path ↦ path.leaf.length).getD 0

/-- The leading zero words of a leaf. -/
abbrev leadingZeros (leaf : List K) : ℕ :=
  (leaf.takeWhile fun word ↦ decide (word = 0)).length

/-- The zero words every distinct leaf starts with, as the encoder counts them. -/
def zerosOf (paths : List Opening) : ℕ :=
  (((distinctPaths paths).map fun path ↦
    (path.leaf.takeWhile fun word ↦ decide (word = 0)).length).min?).getD 0

/-- The nodes of a level with the first distinct path's sibling at each, as the encoder pairs
them. -/
def levelPairs (paths : List Opening) (level : ℕ) : List (ℕ × Lanes4) :=
  dedupByKey Prod.fst ((distinctPaths paths).map fun path ↦
    (path.leafIndex >>> level, path.path.getD level default))

/-- The siblings the encoder writes at a level. -/
def levelBytes (paths : List Opening) (level : ℕ) : List UInt8 :=
  let nodes := levelPairs paths level
  (nodes.filter fun (node, _) ↦ node ^^^ 1 ∉ nodes.map Prod.fst).flatMap
    fun (_, sibling) ↦ sibling.bytes.toList

/-- The sibling `prunePhase` keys by a node of a level. -/
def valueAt (paths : List Opening) (level node : ℕ) : Lanes4 :=
  (((distinctPaths paths).find? fun path ↦ path.leafIndex >>> level = node).map
    fun path ↦ path.path.getD level default).getD default

theorem phaseToBytes_eq (paths : List Opening) :
    Prover.phaseToBytes paths =
      Prover.u32Bytes paths.length ++ paths.flatMap (fun path ↦ Prover.u32Bytes path.leafIndex) ++
        Prover.u32Bytes (headHeight paths) ++ Prover.u32Bytes (headLeafWords paths) ++
        Prover.u32Bytes (headLeafWords paths - zerosOf paths) ++
        (distinctPaths paths).flatMap (fun path ↦ (path.leaf.drop (zerosOf paths)).flatMap
          K.toBytes) ++
        (List.range (headHeight paths)).flatMap (levelBytes paths) := rfl

theorem prunePhase_eq (paths : List Opening) :
    prunePhase paths =
      ⟨paths.map Opening.leafIndex, headHeight paths, headLeafWords paths,
        distinctPositions (paths.map Opening.leafIndex), (distinctPaths paths).map Opening.leaf,
        (List.range (headHeight paths)).map fun level ↦
          (carriedSiblings (levelNodes (distinctPositions (paths.map Opening.leafIndex)) level)).map
            fun node ↦ (node, valueAt paths level node)⟩ := rfl

theorem distinctPaths_positions (paths : List Opening) :
    (distinctPaths paths).map Opening.leafIndex =
      distinctPositions (paths.map Opening.leafIndex) := by
  rw [distinctPaths, map_dedupByKey Opening.leafIndex id Opening.leafIndex (fun _ ↦ rfl),
    sortedPaths, List.map_mergeSort (s := fun a b ↦ decide (a ≤ b)) (fun _ _ _ _ ↦ rfl)]
  rfl

theorem mem_paths_of_mem_distinctPaths {paths : List Opening} {p : Opening}
    (hp : p ∈ distinctPaths paths) : p ∈ paths :=
  List.mem_mergeSort.1 (mem_of_mem_dedupByKey hp)

theorem distinctPaths_ne_nil {paths : List Opening} (h : paths ≠ []) :
    distinctPaths paths ≠ [] := by
  apply dedupByKey_ne_nil
  intro hs
  simp only [sortedPaths] at hs
  have := (List.mergeSort_perm paths fun a b ↦ decide (a.leafIndex ≤ b.leafIndex)).length_eq
  rw [hs] at this
  exact h (List.eq_nil_of_length_eq_zero this.symm)

variable {h : Bytes → Lanes4} {paths : List Opening} {height leafWords : ℕ}

theorem headHeight_eq (hp : PhaseDecodable h paths height leafWords) :
    headHeight paths = height := by
  cases paths with
  | nil => exact absurd rfl hp.nonempty
  | cons p ps => simp [headHeight, (hp.shape p List.mem_cons_self).1]

theorem headLeafWords_eq (hp : PhaseDecodable h paths height leafWords) :
    headLeafWords paths = leafWords := by
  cases paths with
  | nil => exact absurd rfl hp.nonempty
  | cons p ps => simp [headLeafWords, (hp.shape p List.mem_cons_self).2]

theorem zerosOf_spec (hp : PhaseDecodable h paths height leafWords) :
    (∀ p ∈ distinctPaths paths, zerosOf paths ≤ leadingZeros p.leaf) ∧
      ∃ p ∈ distinctPaths paths, leadingZeros p.leaf = zerosOf paths := by
  have hne : ((distinctPaths paths).map fun path ↦ leadingZeros path.leaf) ≠ [] := by
    simpa using distinctPaths_ne_nil hp.nonempty
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (List.isSome_min?_of_ne_nil hne)
  have hzeq : zerosOf paths = z := by simp only [zerosOf]; rw [hz]; rfl
  rw [List.min?_eq_some_iff] at hz
  obtain ⟨hmem, hle⟩ := hz
  rw [hzeq]
  refine ⟨fun p hp' ↦ hle _ (List.mem_map_of_mem hp'), ?_⟩
  obtain ⟨p, hp', hpz⟩ := List.mem_map.1 hmem
  exact ⟨p, hp', hpz⟩

theorem leaf_length_of_mem (hp : PhaseDecodable h paths height leafWords) {p : Opening}
    (hmem : p ∈ distinctPaths paths) : p.leaf.length = leafWords :=
  (hp.shape p (mem_paths_of_mem_distinctPaths hmem)).2

theorem zerosOf_le (hp : PhaseDecodable h paths height leafWords) : zerosOf paths ≤ leafWords := by
  obtain ⟨p, hmem, hpz⟩ := (zerosOf_spec hp).2
  rw [← hpz, ← leaf_length_of_mem hp hmem]
  exact (List.takeWhile_sublist _).length_le

theorem valueAt_spec (hp : PhaseDecodable h paths height leafWords) {level : ℕ}
    (hlevel : level < height) {p : Opening} (hmem : p ∈ distinctPaths paths) :
    valueAt paths level (p.leafIndex >>> level) = p.path.getD level default := by
  have hsome : ((distinctPaths paths).find? fun path ↦
      path.leafIndex >>> level = p.leafIndex >>> level).isSome :=
    List.find?_isSome.2 ⟨p, hmem, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hsome
  have hqmem := List.mem_of_find?_eq_some hq
  have hqp : q.leafIndex >>> level = p.leafIndex >>> level := by simpa using List.find?_some hq
  simp only [valueAt, hq, Option.map_some, Option.getD_some]
  exact (hp.same_node q (mem_paths_of_mem_distinctPaths hqmem) p
    (mem_paths_of_mem_distinctPaths hmem) level hlevel hqp).2

theorem levelPairs_eq (hp : PhaseDecodable h paths height leafWords) {level : ℕ}
    (hlevel : level < height) :
    levelPairs paths level =
      (levelNodes (distinctPositions (paths.map Opening.leafIndex)) level).map
        fun n ↦ (n, valueAt paths level n) := by
  have hfst : (levelPairs paths level).map Prod.fst =
      levelNodes (distinctPositions (paths.map Opening.leafIndex)) level := by
    rw [levelPairs, map_dedupByKey Prod.fst id Prod.fst (fun _ ↦ rfl), levelNodes,
      ← distinctPaths_positions, List.map_map, List.map_map]
    rfl
  rw [← hfst, List.map_map]
  conv_lhs => rw [← List.map_id (levelPairs paths level)]
  apply List.map_congr_left
  intro x hx
  obtain ⟨p, hpmem, rfl⟩ := List.mem_map.1 (mem_of_mem_dedupByKey hx)
  simp [valueAt_spec hp hlevel hpmem]

theorem levelBytes_eq (hp : PhaseDecodable h paths height leafWords) {level : ℕ}
    (hlevel : level < height) :
    levelBytes paths level =
      ((carriedSiblings (levelNodes (distinctPositions (paths.map Opening.leafIndex)) level)).map
        (valueAt paths level)).flatMap (fun d ↦ d.bytes.toList) :=
  filter_flatMap_pairs _ _ _ (levelPairs_eq hp hlevel)

end Prune

variable {h : Bytes → Lanes4} {paths : List Opening} {height leafWords : ℕ}

/-- **`readPhase` reads back a decodable phase's encoding.** -/
theorem readPhase_phaseToBytes (h : Bytes → Lanes4)
    (hp : PhaseDecodable h paths height leafWords) (rest : Bytes) :
    readPhase (Prover.phaseToBytes paths ++ rest) = some (prunePhase paths, rest) := by
  have hH := headHeight_eq hp
  have hL := headLeafWords_eq hp
  have hz := zerosOf_spec hp
  have hzL := zerosOf_le hp
  have h32 : 2 ^ height ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hp.height_le
  have hqs : ∀ n ∈ paths.map Opening.leafIndex, n < 2 ^ height := by
    intro n hn
    obtain ⟨p, hpmem, rfl⟩ := List.mem_map.1 hn
    exact hp.position_lt p hpmem
  have hcount : paths.length < 2 ^ 32 :=
    lt_of_le_of_lt hp.queries_le (by norm_num [wireMaxQueries])
  -- the rows the encoder writes
  have hrowLen : ∀ r ∈ (distinctPaths paths).map (fun p ↦ p.leaf.drop (zerosOf paths)),
      r.length = leafWords - zerosOf paths := by
    intro r hr
    obtain ⟨p, hpmem, rfl⟩ := List.mem_map.1 hr
    simp [leaf_length_of_mem hp hpmem]
  have hrowCount : ((distinctPaths paths).map (fun p ↦ p.leaf.drop (zerosOf paths))).length =
      (distinctPositions (paths.map Opening.leafIndex)).length := by
    rw [← distinctPaths_positions, List.length_map, List.length_map]
  have hleaves : ((distinctPaths paths).map (fun p ↦ p.leaf.drop (zerosOf paths))).map
      (fun row ↦ paddedLeaf row leafWords) = (distinctPaths paths).map Opening.leaf := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hpmem
    have hlen := leaf_length_of_mem hp hpmem
    simp only [Function.comp, paddedLeaf, List.length_drop, hlen, Nat.sub_sub_self hzL]
    exact replicate_append_drop _ _ (hz.1 p hpmem)
  have hminimal : ¬ (0 < leafWords - zerosOf paths ∧
      ∀ leaf ∈ (distinctPaths paths).map Opening.leaf,
        leaf.getD (leafWords - (leafWords - zerosOf paths)) 0 = 0) := by
    rintro ⟨hpos, hall⟩
    obtain ⟨p, hpmem, hpz⟩ := hz.2
    have hlen := leaf_length_of_mem hp hpmem
    simp only [leadingZeros] at hpz
    have hne := getD_ne_zero_of_takeWhile p.leaf (by omega)
    apply hne
    have := hall p.leaf (List.mem_map_of_mem hpmem)
    rwa [Nat.sub_sub_self hzL, ← hpz] at this
  have hlast : ∃ last ∈ (distinctPositions (paths.map Opening.leafIndex)).getLast?,
      last >>> height = 0 := by
    have hne : distinctPositions (paths.map Opening.leafIndex) ≠ [] := by
      rw [← distinctPaths_positions]
      simpa using distinctPaths_ne_nil hp.nonempty
    have hmemD : ∀ x ∈ distinctPositions (paths.map Opening.leafIndex), x < 2 ^ height := by
      intro x hx
      rw [← distinctPaths_positions] at hx
      obtain ⟨p, hpmem, rfl⟩ := List.mem_map.1 hx
      exact hp.position_lt p (mem_paths_of_mem_distinctPaths hpmem)
    refine ⟨_, List.getLast?_eq_some_getLast hne, ?_⟩
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (hmemD _ (List.getLast_mem hne))]
  have hsiblings : (List.range height).flatMap (levelBytes paths) =
      (List.range' 0 height).flatMap (fun l ↦ ((carriedSiblings (levelNodes
        (distinctPositions (paths.map Opening.leafIndex)) l)).map (valueAt paths l)).flatMap
          (fun d ↦ d.bytes.toList)) := by
    rw [← List.range_eq_range']
    simp only [List.flatMap]
    congr 1
    apply List.map_congr_left
    intro l hl
    exact levelBytes_eq hp (List.mem_range.1 hl)
  rw [phaseToBytes_eq, prunePhase_eq, hH, hL, hsiblings, List.range_eq_range',
    ← List.flatMap_map (f := Opening.leafIndex) (g := Prover.u32Bytes),
    show (distinctPaths paths).flatMap (fun path ↦ (path.leaf.drop (zerosOf paths)).flatMap
        K.toBytes) = ((distinctPaths paths).map (fun p ↦ p.leaf.drop (zerosOf paths))).flatMap
          (·.flatMap K.toBytes) by rw [List.flatMap_map]]
  simp only [List.append_assoc]
  rw [readPhase, readU32_u32Bytes hcount]
  have hqs32 : ∀ n ∈ paths.map Opening.leafIndex, n < 2 ^ 32 :=
    fun n hn ↦ lt_of_lt_of_le (hqs n hn) h32
  have hreadQueries : ∀ r, readU32s paths.length
      ((paths.map Opening.leafIndex).flatMap Prover.u32Bytes ++ r) =
        some (paths.map Opening.leafIndex, r) := fun r ↦ by
    have := readU32s_u32Bytes hqs32 r
    rwa [List.length_map] at this
  have hreadRows : ∀ r, readRows (leafWords - zerosOf paths)
      (distinctPositions (paths.map Opening.leafIndex)).length
      (((distinctPaths paths).map (fun p ↦ p.leaf.drop (zerosOf paths))).flatMap
        (·.flatMap K.toBytes) ++ r) =
        some ((distinctPaths paths).map (fun p ↦ p.leaf.drop (zerosOf paths)), r) := fun r ↦ by
    have := readRows_toBytes hrowLen r
    rwa [hrowCount] at this
  have hheight : height < 2 ^ 32 :=
    lt_of_le_of_lt hp.height_le (by norm_num [wireMaxHeight])
  have hleafWords : leafWords < 2 ^ 32 :=
    lt_of_le_of_lt hp.leafWords_le (by norm_num [wireMaxLeafWords])
  have hguard : height ≤ wireMaxHeight ∧ leafWords ≤ wireMaxLeafWords ∧
      leafWords - zerosOf paths ≤ leafWords ∧
      ∃ last ∈ (distinctPositions (paths.map Opening.leafIndex)).getLast?, last >>> height = 0 :=
    ⟨hp.height_le, hp.leafWords_le, Nat.sub_le _ _, hlast⟩
  simp only [Option.bind_eq_bind, Option.bind_some, guard_some hp.queries_le, hreadQueries,
    readU32_u32Bytes hheight, readU32_u32Bytes hleafWords,
    readU32_u32Bytes (lt_of_le_of_lt (Nat.sub_le leafWords (zerosOf paths)) hleafWords),
    guard_some hguard, hreadRows, hleaves, guard_some hminimal, readCarriedSiblings_bytes]

/-- `readPhases` reads back decodable phases' encodings. -/
theorem readPhases_flatMap :
    ∀ (phases : List (List Opening)),
      (∀ phase ∈ phases, ∃ height leafWords, PhaseDecodable h phase height leafWords) →
      ∀ rest : Bytes, readPhases phases.length (phases.flatMap Prover.phaseToBytes ++ rest) =
        some (phases.map prunePhase, rest)
  | [], _, rest => by simp [readPhases]
  | phase :: phases, hall, rest => by
    obtain ⟨height, leafWords, hp⟩ := hall phase List.mem_cons_self
    have ih := readPhases_flatMap phases (fun q hq ↦ hall q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readPhases,
      readPhase_phaseToBytes _ hp, Option.bind_eq_bind, Option.bind_some, ih, List.map_cons]

/-- **`readProof` reads back the encoding of a proof that survives it.** -/
theorem readProof_toBytes {proof : Proof} (hw : WireDecodable h proof) :
    readProof proof.toBytes = some (proof.stream, proof.openings.map prunePhase) := by
  obtain ⟨ws, hws, hstream⟩ := readStream_of_readWords proof.stream
    (Prover.u32Bytes proof.openings.length ++ proof.openings.flatMap Prover.phaseToBytes)
  have hphases := readPhases_flatMap proof.openings hw.phases []
  rw [List.append_nil] at hphases
  have hcount : proof.openings.length < 2 ^ 32 :=
    lt_of_le_of_lt hw.phases_le (by norm_num [wireMaxPhases])
  simp only [readProof, Proof.toBytes, List.append_assoc]
  simp only [readU32_u32Bytes hw.stream_lt, Option.bind_eq_bind, Option.bind_some, hws,
    readU32_u32Bytes hcount, guard_some hw.phases_le, hphases, hstream,
    guard_some (show ([] : Bytes).isEmpty from rfl)]

end Phase

/-- The reader/writer inverses the pruning's round trip uses (`LeanVM.Wire.ReadWrite`), as one
hypothesis; kept for the modules stated against it before `ReadWrite` landed. -/
structure ReadWriteFacts : Prop where
  readU32_u32Bytes : ∀ (n : ℕ) (rest : Bytes), n < 2 ^ 32 →
    readU32 (Prover.u32Bytes n ++ rest) = some (n, rest)
  readU32s_u32Bytes : ∀ (ns : List ℕ) (rest : Bytes), (∀ n ∈ ns, n < 2 ^ 32) →
    readU32s ns.length (ns.flatMap Prover.u32Bytes ++ rest) = some (ns, rest)
  readDigests_digestBytes : ∀ (ds : List Lanes4) (rest : Bytes),
    readDigests ds.length (ds.flatMap (fun d ↦ d.bytes.toList) ++ rest) = some (ds, rest)
  readRows_toBytes : ∀ (w : ℕ) (rows : List (List K)) (rest : Bytes), (∀ r ∈ rows, r.length = w) →
    readRows w rows.length (rows.flatMap (·.flatMap K.toBytes) ++ rest) = some (rows, rest)
  readWords_toBytes : ∀ (ws : List K) (rest : Bytes),
    readWords ws.length (ws.flatMap K.toBytes ++ rest) = some (ws, rest)

/-- `readProof_toBytes` under the hypothesis `ReadWriteFacts`, which it no longer needs. -/
theorem ReadWriteFacts.readProof_toBytes (_F : ReadWriteFacts) {h : Bytes → Lanes4}
    {proof : Proof} (hw : WireDecodable h proof) :
    readProof proof.toBytes = some (proof.stream, proof.openings.map prunePhase) :=
  LeanVM.Wire.readProof_toBytes hw

end LeanVM.Wire

end

end

-- LeanVM/Wire/ReadDet.lean
section

/-!
# The reader's determinism

`encodePhase ph` is what `Prover.phaseToBytes` writes, computed from the pruned form `ph` instead of
the paths: the queries' count and positions, the height, the leaf width and the row width (the leaf
width less the zero words common to the fronts of the leaves, `zeroPrefix`, as `phaseToBytes`
computes them), each leaf without that prefix, and the carried siblings' digests level by level, in
order. `encodePruned` is `Proof.toBytes` from the pruned form: the stream's length and elements, the
phase count and each phase.

The reader is deterministic: bytes `readPhase` accepts are `encodePhase` of the phase read, then
the rest (`eq_encodePhase_of_readPhase`), and bytes `readProof` accepts are `encodePruned` of what
it reads (`readProof_eq`). A phase `readPhase` accepts satisfies `PhaseRead`
(`readPhase_eq`): the bounds, the positions, the leaves' shape and minimal row width, and
the carried siblings' keys level by level. The basic readers' converse forms are
`LeanVM.Wire.ReadWrite`'s.

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

@[expose] public section

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-- The number of zero words common to the fronts of the leaves, as `Prover.phaseToBytes`
computes it: the least, over the leaves, of the length of the leaf's leading run of zeros; `0` for
no leaf. -/
def zeroPrefix (leaves : List (List K)) : ℕ :=
  ((leaves.map fun leaf ↦ (leaf.takeWhile fun word ↦ decide (word = 0)).length).min?).getD 0

/-- The bytes of a pruned phase: the queries' count and positions; the height, the leaf width and
the row width `leafWords - zeroPrefix leaves`; each leaf without the common zero prefix; then the
carried siblings' digests, level by level, in order. -/
def encodePhase (ph : PrunedPhase) : Bytes :=
  let zeros := zeroPrefix ph.leaves
  Prover.u32Bytes ph.queries.length ++ ph.queries.flatMap Prover.u32Bytes ++
    Prover.u32Bytes ph.height ++ Prover.u32Bytes ph.leafWords ++
    Prover.u32Bytes (ph.leafWords - zeros) ++
    ph.leaves.flatMap (fun leaf ↦ (leaf.drop zeros).flatMap K.toBytes) ++
    ph.carried.flatMap fun level ↦ level.flatMap fun carried ↦ carried.2.bytes.toList

/-- The bytes of a pruned proof, as `Proof.toBytes` writes them: the stream's length, then each
element as its two words; the number of phases, then each phase (`encodePhase`). -/
def encodePruned (x : List E × List PrunedPhase) : Bytes :=
  Prover.u32Bytes x.1.length ++ x.1.flatMap E.toBytes ++
    Prover.u32Bytes x.2.length ++ x.2.flatMap encodePhase

/-! ## What `readPhase` guarantees -/

/-- **Everything `readPhase` guarantees about the phase it reads** (`readPhase_eq`): at
most `wireMaxQueries` queries, each below `2 ^ 32`; height at most `wireMaxHeight`, leaf width at
most `wireMaxLeafWords`; the positions the queries' distinct ones ascending, at least one, all
below `2 ^ height`; one leaf per position, each of the leaf width; the row width minimal (some
`rowWords ≤ leafWords` with every leaf `rowWords` words after `leafWords - rowWords` zeros, and
`rowWords = 0` or some leaf's word at `leafWords - rowWords` nonzero; hence
`zeroPrefix leaves = leafWords - rowWords`, `zeroPrefix_map_paddedLeaf`); and, level by level, the
carried siblings keyed by `carriedSiblings (levelNodes positions level)`, one list per level. -/
structure PhaseRead (ph : PrunedPhase) : Prop where
  queries_length_le : ph.queries.length ≤ wireMaxQueries
  queries_lt : ∀ query ∈ ph.queries, query < 2 ^ 32
  height_le : ph.height ≤ wireMaxHeight
  leafWords_le : ph.leafWords ≤ wireMaxLeafWords
  positions_eq : ph.positions = distinctPositions ph.queries
  positions_ne_nil : ph.positions ≠ []
  positions_lt : ∀ position ∈ ph.positions, position < 2 ^ ph.height
  leaves_length : ph.leaves.length = ph.positions.length
  leaf_length : ∀ leaf ∈ ph.leaves, leaf.length = ph.leafWords
  rowWidth : ∃ rowWords ≤ ph.leafWords,
    (∀ leaf ∈ ph.leaves, ∃ row, row.length = rowWords ∧ leaf = paddedLeaf row ph.leafWords) ∧
    (rowWords = 0 ∨ ∃ leaf ∈ ph.leaves, leaf.getD (ph.leafWords - rowWords) 0 ≠ 0)
  carried_keys : ph.carried.map (·.map Prod.fst) =
    (List.range ph.height).map fun level ↦ carriedSiblings (levelNodes ph.positions level)

/-! ## List facts -/

/-- `dedupByKey` keeps a sublist. -/
theorem dedupByKey_sublist {α β : Type} [DecidableEq β] (key : α → β) :
    ∀ l : List α, (dedupByKey key l).Sublist l
  | [] => by simp [dedupByKey]
  | a :: rest => by
    have ih := dedupByKey_sublist key rest
    rw [dedupByKey]
    split
    · exact (List.nil_sublist rest).cons_cons a
    · rename_i b kept heq
      rw [heq] at ih
      split
      · exact ((List.sublist_cons_self b kept).trans ih).cons_cons a
      · exact ih.cons_cons a

/-- The distinct positions are ascending. -/
theorem pairwise_le_distinctPositions (queries : List ℕ) :
    (distinctPositions queries).Pairwise (· ≤ ·) := by
  have hsorted := List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (by intro a b c; simp only [decide_eq_true_eq]; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) queries
  exact ((hsorted.sublist (dedupByKey_sublist id _)).imp (by simp))

/-- Every element of an ascending list is at most its last. -/
theorem le_of_getLast?_eq {l : List ℕ} {last : ℕ} (hsorted : l.Pairwise (· ≤ ·))
    (hlast : l.getLast? = some last) : ∀ x ∈ l, x ≤ last := by
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.1 hlast
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact (List.pairwise_append.1 hsorted).2.2 x hx last (List.mem_singleton_self _)
  · simp_all

/-- A leaf's leading zeros: those of the padding, then the row's. -/
theorem takeWhile_zero_paddedLeaf (row : List K) (leafWords : ℕ) :
    ((paddedLeaf row leafWords).takeWhile fun word ↦ decide (word = 0)).length =
      (leafWords - row.length) + (row.takeWhile fun word ↦ decide (word = 0)).length := by
  unfold paddedLeaf
  rw [List.takeWhile_append_of_pos (fun a ha ↦ by simp [(List.mem_replicate.1 ha).2])]
  simp

/-- The zero prefix of padded rows of one width, the least width (`readPhase`'s guard), is the
padding. -/
theorem zeroPrefix_map_paddedLeaf (rows : List (List K)) (leafWords rowWords : ℕ)
    (hne : rows ≠ []) (hlength : ∀ row ∈ rows, row.length = rowWords)
    (hmin : ¬ (0 < rowWords ∧
      ∀ leaf ∈ rows.map (fun row ↦ paddedLeaf row leafWords),
        leaf.getD (leafWords - rowWords) 0 = 0)) :
    zeroPrefix (rows.map fun row ↦ paddedLeaf row leafWords) = leafWords - rowWords := by
  have hmin? : ((rows.map fun row ↦ paddedLeaf row leafWords).map fun leaf ↦
      (leaf.takeWhile fun word ↦ decide (word = 0)).length).min? = some (leafWords - rowWords) := by
    rw [List.min?_eq_some_iff]
    simp only [List.map_map, List.mem_map, Function.comp_apply, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, takeWhile_zero_paddedLeaf]
    refine ⟨?_, fun row hrow ↦ by rw [hlength row hrow]; omega⟩
    by_cases hzero : rowWords = 0
    · obtain ⟨row, hrow⟩ := List.exists_mem_of_ne_nil rows hne
      have : row = [] := List.eq_nil_of_length_eq_zero (by rw [hlength row hrow, hzero])
      subst this
      exact ⟨[], hrow, by simp [hzero]⟩
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, not_and,
        not_forall] at hmin
      obtain ⟨row, hrow, hnz⟩ := hmin (by omega)
      refine ⟨row, hrow, ?_⟩
      have hrl := hlength row hrow
      unfold paddedLeaf at hnz
      rw [hrl, List.getD_append_right _ _ _ _ (by simp)] at hnz
      match row, hrl with
      | a :: tail, hrl' =>
        simp only [List.length_replicate, Nat.sub_self, List.getD_cons_zero] at hnz
        simp only [List.length_cons] at hrl'
        simp [hnz]
        omega
  unfold zeroPrefix
  rw [hmin?]
  rfl

/-- A padded row without the padding is the row. -/
theorem drop_paddedLeaf (row : List K) (leafWords : ℕ) :
    (paddedLeaf row leafWords).drop (leafWords - row.length) = row :=
  List.drop_left' (by simp)

/-- The stream's words, regrouped by two into elements as `readProof` does, are written back as
the same words. -/
theorem stream_flatMap_toBytes (count : ℕ) (words : List K) (hlength : words.length = 2 * count) :
    ((List.range count).map fun i ↦ E.ofLimbs (words.getD (2 * i) 0)
        (words.getD (2 * i + 1) 0)).flatMap E.toBytes = words.flatMap K.toBytes := by
  induction count generalizing words with
  | zero =>
    cases words with
    | nil => rfl
    | cons => simp at hlength
  | succ count ih =>
    match words, hlength with
    | c0 :: c1 :: rest, hlength =>
      have hrest : rest.length = 2 * count := by simp at hlength; omega
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.flatMap_cons]
      rw [← ih rest hrest]
      have hshift : ∀ i j, (c0 :: c1 :: rest).getD (2 * (i + 1) + j) 0 =
          rest.getD (2 * i + j) 0 := fun i j ↦ by
        rw [show 2 * (i + 1) + j = (2 * i + j) + 1 + 1 by omega]
        simp only [List.getD_cons_succ]
      have hshift0 := fun i ↦ hshift i 0
      simp only [Nat.add_zero] at hshift0
      simp only [Function.comp_def, hshift0, List.getD_cons_zero,
        List.getD_cons_succ, Nat.mul_zero, Nat.zero_add, E.toBytes, List.append_assoc]
      rfl

/-! ## The reader's determinism -/

theorem carriedSiblings_eq (positions : List ℕ) : ∀ level remaining bytes carried rest,
    readCarriedSiblings positions level remaining bytes = some (carried, rest) →
      carried.map (·.map Prod.fst) =
          (List.range' level remaining).map (fun l ↦ carriedSiblings (levelNodes positions l)) ∧
        bytes = carried.flatMap (fun lvl ↦ lvl.flatMap fun x ↦ x.2.bytes.toList) ++ rest
  | _, 0, bytes, carried, rest, h => by
    simp only [readCarriedSiblings, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | level, remaining + 1, bytes, carried, rest, h => by
    simp only [readCarriedSiblings, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨digests, input, hdigests, above, input', habove, rfl, rfl⟩ := h
    obtain ⟨hlength, rfl⟩ := readDigests_eq_some_iff.1 hdigests
    obtain ⟨hkeys, rfl⟩ := carriedSiblings_eq positions (level + 1) remaining _ _ _ habove
    refine ⟨?_, ?_⟩
    · rw [List.range'_succ, List.map_cons, List.map_cons, hkeys,
        List.map_fst_zip (by omega)]
    · have hsnd := List.map_snd_zip (l₁ := carriedSiblings (levelNodes positions level))
        (l₂ := digests) (by omega)
      have : (List.zip (carriedSiblings (levelNodes positions level)) digests).flatMap
          (fun x ↦ x.2.bytes.toList) = digests.flatMap (fun d ↦ d.bytes.toList) := by
        conv_rhs => rw [← hsnd]
        rw [List.flatMap_map]
      simp only [List.flatMap_cons, this, List.append_assoc]

theorem readPhase_eq {bytes : Bytes} {ph : PrunedPhase} {rest : Bytes}
    (h : readPhase bytes = some (ph, rest)) : bytes = encodePhase ph ++ rest ∧ PhaseRead ph := by
  simp only [readPhase, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    Option.guard_eq_some', Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨count, input₁, hcount, -, hcountLe, queries, input₂, hqueries, height, input₃, hheight,
    leafWords, input₄, hleafWords, rowWords, input₅, hrowWords, -, ⟨hheightLe, hleafWordsLe,
    hrowLe, last, hlast, hlastShift⟩, rows, input₆, hrows, -, hmin, carried, input₇, hcarried,
    rfl, rfl⟩ := h
  obtain ⟨-, rfl⟩ := readU32_eq_some_iff.1 hcount
  obtain ⟨rfl, hqueriesLt, rfl⟩ := readU32s_eq_some_iff.1 hqueries
  obtain ⟨-, rfl⟩ := readU32_eq_some_iff.1 hheight
  obtain ⟨-, rfl⟩ := readU32_eq_some_iff.1 hleafWords
  obtain ⟨-, rfl⟩ := readU32_eq_some_iff.1 hrowWords
  obtain ⟨hrowsLength, hrowLength, rfl⟩ := readRows_eq_some_iff.1 hrows
  obtain ⟨hkeys, rfl⟩ := carriedSiblings_eq _ _ _ _ _ _ hcarried
  have hlast' : (distinctPositions queries).getLast? = some last := hlast
  have hne : distinctPositions queries ≠ [] := by
    intro hnil; rw [hnil] at hlast'; cases hlast'
  have hrowsNe : rows ≠ [] := by
    intro hnil; rw [hnil] at hrowsLength; exact hne (List.eq_nil_of_length_eq_zero hrowsLength.symm)
  have hzero := zeroPrefix_map_paddedLeaf rows leafWords rowWords hrowsNe hrowLength hmin
  refine ⟨?_, ?_⟩
  · have hleaves : (rows.map fun row ↦ paddedLeaf row leafWords).flatMap
        (fun leaf ↦ (leaf.drop (leafWords - rowWords)).flatMap K.toBytes) =
          rows.flatMap (·.flatMap K.toBytes) := by
      rw [List.flatMap_map]
      refine List.flatMap_congr fun row hrow ↦ ?_
      rw [← hrowLength row hrow, drop_paddedLeaf]
    simp only [encodePhase, hzero, hleaves, Nat.sub_sub_self hrowLe, List.append_assoc]
  · have hlastLt : last < 2 ^ height := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hlastShift
      rcases hlastShift with h | h
      · exact absurd h (by positivity : 0 < 2 ^ height).ne'
      · exact h
    refine ⟨hcountLe, hqueriesLt, hheightLe, hleafWordsLe, rfl, hne,
      fun position hposition ↦ lt_of_le_of_lt (le_of_getLast?_eq
        (pairwise_le_distinctPositions queries) hlast' position hposition) hlastLt,
      by simp [hrowsLength], ?_, ?_, ?_⟩
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro row hrow
      simp [paddedLeaf, hrowLength row hrow]
      omega
    · refine ⟨rowWords, hrowLe, ?_, ?_⟩
      · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        exact fun row hrow ↦ ⟨row, hrowLength row hrow, rfl⟩
      · by_cases hzero : rowWords = 0
        · exact Or.inl hzero
        · right
          simpa [not_and, not_forall, hzero, Nat.pos_iff_ne_zero] using hmin
    · rw [hkeys, List.range_eq_range']

/-- **The phase's bytes are its encoding**: bytes `readPhase` accepts are `encodePhase` of the
phase it reads, then the rest. -/
theorem eq_encodePhase_of_readPhase {bytes : Bytes} {ph : PrunedPhase} {rest : Bytes}
    (h : readPhase bytes = some (ph, rest)) : bytes = encodePhase ph ++ rest :=
  (readPhase_eq h).1

theorem readPhases_eq : ∀ count bytes phases rest, readPhases count bytes = some (phases, rest) →
    phases.length = count ∧ (∀ ph ∈ phases, PhaseRead ph) ∧
      bytes = phases.flatMap encodePhase ++ rest
  | 0, bytes, phases, rest, h => by
    simp only [readPhases, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | count + 1, bytes, phases, rest, h => by
    simp only [readPhases, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨ph, input, hph, phases', input', hphases, rfl, rfl⟩ := h
    obtain ⟨rfl, hread⟩ := readPhase_eq hph
    obtain ⟨hlength, hall, rfl⟩ := readPhases_eq count _ _ _ hphases
    refine ⟨by simp [hlength], ?_, by simp⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    exacts [hread, hall q hq]

/-- **The bytes `readProof` accepts are the encoding of what it reads**, and every phase read is
one `readPhase` accepted (`PhaseRead`), at most `wireMaxPhases`, with fewer than `2 ^ 32` stream
elements. -/
theorem readProof_eq {bytes : Bytes} {x : List E × List PrunedPhase}
    (h : readProof bytes = some x) :
    encodePruned x = bytes ∧ x.1.length < 2 ^ 32 ∧ x.2.length ≤ wireMaxPhases ∧
      ∀ ph ∈ x.2, PhaseRead ph := by
  obtain ⟨stream, phases⟩ := x
  simp only [readProof, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    Option.guard_eq_some', Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨length, input₁, hlength, words, input₂, hwords, phaseCount, input₃, hcount, -, hcountLe,
    phases', input₄, hphases, -, hempty, rfl, rfl⟩ := h
  obtain ⟨hlengthLt, rfl⟩ := readU32_eq_some_iff.1 hlength
  obtain ⟨hwordsLength, rfl⟩ := readWords_eq_some_iff.1 hwords
  obtain ⟨-, rfl⟩ := readU32_eq_some_iff.1 hcount
  obtain ⟨rfl, hall, rfl⟩ := readPhases_eq _ _ _ _ hphases
  have hempty' : input₄ = [] := by simpa using hempty
  subst hempty'
  refine ⟨?_, by simpa using hlengthLt, hcountLe, hall⟩
  simp only [encodePruned, List.length_map, List.length_range, List.append_nil, List.append_assoc,
    stream_flatMap_toBytes length words hwordsLength]


end LeanVM.Wire

end

end

-- LeanVM/Wire/UnpruneList.lean
section

/-!
# List facts of the wire encoding

`dedupByKey` keeps a member of each key, and nothing else; on a list sorted by `≤` it gives the
distinct members ascending (`pairwise_lt_dedupByKey_id`). Two strictly ascending lists with the
same members are equal (`eq_of_pairwise_lt_of_mem_iff`), the form every equation between node
lists below takes. `levelNodes positions (k + 1)` is the level-`k` nodes that are first children
(even, or without their sibling), each shifted once (`levelNodes_succ`): the parents
`climbLevel` hashes.

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

namespace LeanVM.Wire

open LeanVM.Protocol.Compile

public section

/-! ## `dedupByKey` -/

theorem dedupByKey_cons_eq {α β : Type} [DecidableEq β] (key : α → β) (a : α) (rest : List α) :
    ∃ t, dedupByKey key (a :: rest) = a :: t := by
  rw [dedupByKey]
  split
  · exact ⟨[], rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem mem_of_mem_dedupByKey {α β : Type} [DecidableEq β] (key : α → β) :
    ∀ {l : List α} {x : α}, x ∈ dedupByKey key l → x ∈ l
  | [], x, hx => by simp [dedupByKey] at hx
  | a :: rest, x, hx => by
    rw [dedupByKey] at hx
    split at hx
    · simp_all
    · rename_i b kept heq
      have hsub : ∀ y ∈ b :: kept, y ∈ a :: rest := fun y hy ↦
        List.mem_cons_of_mem _ (mem_of_mem_dedupByKey key (heq ▸ hy))
      split at hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact hsub x (List.mem_cons_of_mem _ hx)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact hsub x hx

theorem exists_mem_dedupByKey {α β : Type} [DecidableEq β] (key : α → β) :
    ∀ {l : List α} {a : α}, a ∈ l → ∃ b ∈ dedupByKey key l, key b = key a
  | [], a, ha => by simp at ha
  | c :: rest, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · obtain ⟨t, ht⟩ := dedupByKey_cons_eq key a rest
      exact ⟨a, by rw [ht]; exact List.mem_cons_self, rfl⟩
    · obtain ⟨b, hb, hkey⟩ := exists_mem_dedupByKey key ha
      rw [dedupByKey]
      split
      · rename_i heq
        rw [heq] at hb
        simp at hb
      · rename_i b' kept heq
        rw [heq] at hb
        split
        · rename_i hc
          rcases List.mem_cons.1 hb with rfl | hb
          · exact ⟨c, List.mem_cons_self, hc.trans hkey⟩
          · exact ⟨b, List.mem_cons_of_mem _ hb, hkey⟩
        · exact ⟨b, List.mem_cons_of_mem _ hb, hkey⟩

theorem mem_dedupByKey_id {α : Type} [DecidableEq α] {l : List α} {x : α} :
    x ∈ dedupByKey id l ↔ x ∈ l := by
  refine ⟨mem_of_mem_dedupByKey id, fun hx ↦ ?_⟩
  obtain ⟨b, hb, hkey⟩ := exists_mem_dedupByKey id hx
  exact (show b = x from hkey) ▸ hb

theorem map_dedupByKey {α β : Type} [DecidableEq β] (key : α → β) :
    ∀ l : List α, (dedupByKey key l).map key = dedupByKey id (l.map key)
  | [] => rfl
  | a :: rest => by
    have ih := map_dedupByKey key rest
    rw [List.map_cons, dedupByKey, dedupByKey, ← ih]
    rcases dedupByKey key rest with _ | ⟨b, kept⟩
    · rfl
    · simp only [List.map_cons, id]
      split <;> rfl

theorem pairwise_lt_dedupByKey_id :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → (dedupByKey id l).Pairwise (· < ·)
  | [], _ => by simp [dedupByKey]
  | a :: rest, hl => by
    have ih := pairwise_lt_dedupByKey_id hl.of_cons
    have hle : ∀ x ∈ dedupByKey id rest, a ≤ x := fun x hx ↦
      List.rel_of_pairwise_cons hl (mem_of_mem_dedupByKey id hx)
    rw [dedupByKey]
    split
    · simp
    · rename_i b kept heq
      rw [heq] at ih hle
      have hb : ∀ x ∈ kept, b < x := fun x hx ↦ List.rel_of_pairwise_cons ih hx
      split
      · rename_i hab
        simp only [id] at hab
        subst hab
        exact List.Pairwise.cons hb ih.of_cons
      · rename_i hab
        simp only [id] at hab
        have hab' : a < b := lt_of_le_of_ne (hle b List.mem_cons_self) hab
        refine List.Pairwise.cons ?_ ih
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hab'
        · exact hab'.trans (hb x hx)

/-- Two strictly ascending lists with the same members are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 List.mem_cons_self) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 List.mem_cons_self) (by simp)
  | a :: t, b :: u, h₁, h₂, h => by
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with e | ha
      · exact e
      rcases List.mem_cons.1 ((h b).2 List.mem_cons_self) with e | hb
      · exact e.symm
      have := List.rel_of_pairwise_cons h₁ hb
      have := List.rel_of_pairwise_cons h₂ ha
      omega
    subst hab
    refine congrArg _ (eq_of_pairwise_lt_of_mem_iff h₁.of_cons h₂.of_cons fun x ↦ ⟨fun hx ↦ ?_,
      fun hx ↦ ?_⟩)
    · rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
      · have := List.rel_of_pairwise_cons h₁ hx
        omega
      · exact e
    · rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
      · have := List.rel_of_pairwise_cons h₂ hx
        omega
      · exact e

/-! ## `distinctPositions` and `levelNodes` -/

theorem pairwise_le_mergeSort (l : List ℕ) :
    (l.mergeSort fun a b ↦ a ≤ b).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l).imp
    fun h ↦ by simpa using h

theorem pairwise_lt_distinctPositions (queries : List ℕ) :
    (distinctPositions queries).Pairwise (· < ·) :=
  pairwise_lt_dedupByKey_id (pairwise_le_mergeSort queries)

theorem mem_distinctPositions {queries : List ℕ} {x : ℕ} :
    x ∈ distinctPositions queries ↔ x ∈ queries := by
  simp [distinctPositions, mem_dedupByKey_id]

theorem shiftRight_mono {a b : ℕ} (h : a ≤ b) (k : ℕ) : a >>> k ≤ b >>> k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right h

theorem pairwise_lt_levelNodes {positions : List ℕ} (hpos : positions.Pairwise (· ≤ ·)) (k : ℕ) :
    (levelNodes positions k).Pairwise (· < ·) :=
  pairwise_lt_dedupByKey_id (List.pairwise_map.2 (hpos.imp fun h ↦ shiftRight_mono h k))

theorem mem_levelNodes {positions : List ℕ} {k x : ℕ} :
    x ∈ levelNodes positions k ↔ ∃ p ∈ positions, p >>> k = x := by
  simp [levelNodes, mem_dedupByKey_id]

theorem levelNodes_zero {positions : List ℕ} (hpos : positions.Pairwise (· < ·)) :
    levelNodes positions 0 = positions :=
  eq_of_pairwise_lt_of_mem_iff (pairwise_lt_levelNodes (hpos.imp le_of_lt) 0) hpos
    (by simp [mem_levelNodes])

theorem xor_one_eq (n : ℕ) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  split
  · exact Nat.xor_one_of_even (Nat.even_iff.2 (by assumption))
  · exact Nat.xor_one_of_odd (Nat.odd_iff.2 (by omega))

theorem shiftRight_one_eq_iff {a b : ℕ} : a >>> 1 = b >>> 1 ↔ a = b ∨ a = b ^^^ 1 := by
  rw [Nat.shiftRight_one, Nat.shiftRight_one, xor_one_eq]
  split <;> omega

/-- **The parents of a level**: the level-`k` nodes that are first children (even, or without
their sibling at the level), each shifted once, are the level-`k + 1` nodes. -/
theorem levelNodes_succ {positions : List ℕ} (hpos : positions.Pairwise (· ≤ ·)) (k : ℕ) :
    ((levelNodes positions k).filter fun n ↦ n % 2 = 0 ∨ n ^^^ 1 ∉ levelNodes positions k).map
      (· >>> 1) = levelNodes positions (k + 1) := by
  have hns := pairwise_lt_levelNodes hpos k
  refine eq_of_pairwise_lt_of_mem_iff ?_ (pairwise_lt_levelNodes hpos (k + 1)) fun x ↦ ?_
  · refine List.pairwise_map.2 ((hns.filter _).imp_of_mem fun {a b} ha hb hab ↦ ?_)
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    rcases Nat.lt_or_ge (a >>> 1) (b >>> 1) with h | h
    · exact h
    exfalso
    have h' : a >>> 1 = b >>> 1 := le_antisymm (shiftRight_mono hab.le 1) h
    rw [Nat.shiftRight_one, Nat.shiftRight_one] at h'
    have hbx : b ^^^ 1 = a := by rw [xor_one_eq]; split <;> omega
    rcases hb.2 with hb2 | hb2
    · omega
    · exact hb2 (hbx ▸ ha.1)
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, mem_levelNodes]
    constructor
    · rintro ⟨n, ⟨⟨p, hp, rfl⟩, _⟩, rfl⟩
      exact ⟨p, hp, by rw [Nat.shiftRight_add]⟩
    · rintro ⟨p, hp, rfl⟩
      by_cases hfirst : (p >>> k) % 2 = 0 ∨ (p >>> k) ^^^ 1 ∉ levelNodes positions k
      · exact ⟨p >>> k, ⟨⟨p, hp, rfl⟩, by simpa [mem_levelNodes] using hfirst⟩,
          by rw [Nat.shiftRight_add]⟩
      · simp only [not_or, not_not] at hfirst
        obtain ⟨hodd, hmem⟩ := hfirst
        refine ⟨(p >>> k) ^^^ 1, ⟨mem_levelNodes.1 hmem, Or.inl ?_⟩, ?_⟩
        · rw [xor_one_eq]; split <;> omega
        · rw [Nat.shiftRight_add, shiftRight_one_eq_iff]
          right
          rfl

/-! ## `List.lookup` on keyed lists -/

theorem lookup_of_mem_map_fst {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α}, a ∈ l.map Prod.fst → ∃ x ∈ l, x.1 = a ∧ l.lookup a = some x.2
  | [], a, h => by simp at h
  | (k, b) :: rest, a, h => by
    by_cases hak : a = k
    · subst hak
      exact ⟨(a, b), List.mem_cons_self, rfl, by simp⟩
    · have h' : a ∈ rest.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left hak
      obtain ⟨x, hx, hx1, hlook⟩ := lookup_of_mem_map_fst h'
      refine ⟨x, List.mem_cons_of_mem _ hx, hx1, ?_⟩
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 hak]
      exact hlook

theorem lookup_eq_none_of_not_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α}
    (h : a ∉ l.map Prod.fst) : l.lookup a = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  rw [bne_iff_ne]
  exact fun e ↦ h (List.mem_map.2 ⟨p, hp, e.symm⟩)

theorem lookup_map_key {α β : Type} [BEq α] [LawfulBEq α] (f : α → β) :
    ∀ {l : List α} {a : α}, a ∈ l → (l.map fun n ↦ (n, f n)).lookup a = some (f a)
  | [], a, h => by simp at h
  | k :: rest, a, h => by
    rw [List.map_cons, List.lookup_cons]
    by_cases hak : a = k
    · subst hak
      simp
    · have h' : a ∈ rest := (List.mem_cons.1 h).resolve_left hak
      rw [beq_eq_false_iff_ne.2 hak]
      exact lookup_map_key f h'

end

end LeanVM.Wire

end

-- LeanVM/Wire/Unprune.lean
section

/-!
# Unpruning a pruned phase gives back its paths

For a phase `paths` one Merkle tree over `h` opens (`PhaseDecodable h paths height leafWords`),
`unprunePhaseWithHash h (prunePhase paths) = paths`. The climb keeps one invariant
(`NodesAt`): after `k` levels its nodes are `levelNodes positions k`, ascending, each with the
digest `climbTo h p k` of every path `p` through it. At each level the sibling it gives a node is
every path's sibling there (`SiblingsAt`): the level's node at `node ^^^ 1`, the digest of a path
through it (`PhaseDecodable.sibling_node`), or else the carried one, the first distinct path's
(`PhaseDecodable.same_node`); and its parents are the next level's nodes (`levelNodes_succ`),
each hashed as `climbTo` hashes. Each query then gets back its leaf (`same_position`) and its path.

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

@[expose] public section

/-- The distinct paths of a phase `prunePhase` keeps: the first at each position, ascending. -/
def distinctPaths (paths : List Opening) : List Opening :=
  dedupByKey Opening.leafIndex (paths.mergeSort fun a b ↦ a.leafIndex ≤ b.leafIndex)

/-- The siblings `prunePhase` carries at level `level`. -/
def carriedAt (paths : List Opening) (level : ℕ) : List (ℕ × Lanes4) :=
  (carriedSiblings (levelNodes (distinctPositions (paths.map Opening.leafIndex)) level)).map
    fun node ↦ (node, (((distinctPaths paths).find? fun path ↦ path.leafIndex >>> level = node).map
      fun path ↦ path.path.getD level default).getD default)

theorem prunePhase_eq (paths : List Opening) :
    prunePhase paths =
      ⟨paths.map Opening.leafIndex, (paths.head?.map fun path ↦ path.path.length).getD 0,
        (paths.head?.map fun path ↦ path.leaf.length).getD 0,
        distinctPositions (paths.map Opening.leafIndex), (distinctPaths paths).map Opening.leaf,
        (List.range ((paths.head?.map fun path ↦ path.path.length).getD 0)).map
          (carriedAt paths)⟩ := rfl

/-! ## The distinct paths -/

theorem mem_of_mem_distinctPaths {paths : List Opening} {p : Opening}
    (h : p ∈ distinctPaths paths) : p ∈ paths :=
  List.mem_mergeSort.1 (mem_of_mem_dedupByKey _ h)

theorem exists_mem_distinctPaths {paths : List Opening} {p : Opening} (h : p ∈ paths) :
    ∃ q ∈ distinctPaths paths, q.leafIndex = p.leafIndex :=
  exists_mem_dedupByKey _ (List.mem_mergeSort.2 h)

theorem distinctPaths_map_leafIndex (paths : List Opening) :
    (distinctPaths paths).map Opening.leafIndex =
      distinctPositions (paths.map Opening.leafIndex) := by
  rw [distinctPaths, map_dedupByKey]
  have hsorted : ((paths.mergeSort fun a b ↦ a.leafIndex ≤ b.leafIndex).map
      Opening.leafIndex).Pairwise (· ≤ ·) :=
    List.pairwise_map.2 ((List.pairwise_mergeSort
      (le := fun a b : Opening ↦ decide (a.leafIndex ≤ b.leafIndex))
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) paths).imp
      fun h ↦ by simpa using h)
  exact eq_of_pairwise_lt_of_mem_iff (pairwise_lt_dedupByKey_id hsorted)
    (pairwise_lt_distinctPositions _) fun x ↦ by
      simp [mem_dedupByKey_id, mem_distinctPositions]

/-! ## The invariant of the climb -/

/-- After `k` levels: the nodes are `levelNodes positions k`, each with the digest every path
through it climbs to. -/
def NodesAt (h : Bytes → Lanes4) (paths : List Opening) (k : ℕ) (nodes : List (ℕ × Lanes4)) :
    Prop :=
  nodes.map Prod.fst = levelNodes (distinctPositions (paths.map Opening.leafIndex)) k ∧
    ∀ x ∈ nodes, ∀ p ∈ paths, p.leafIndex >>> k = x.1 → x.2 = climbTo h p k

/-- The siblings of level `k`: every path's sibling there, at its node. -/
def SiblingsAt (paths : List Opening) (k : ℕ) (siblings : List (ℕ × Lanes4)) : Prop :=
  ∀ p ∈ paths, siblings.lookup (p.leafIndex >>> k) = some (p.path.getD k default)

theorem mem_levelNodes_of_mem {paths : List Opening} {p : Opening} (hp : p ∈ paths) (k : ℕ) :
    p.leafIndex >>> k ∈ levelNodes (distinctPositions (paths.map Opening.leafIndex)) k :=
  mem_levelNodes.2 ⟨p.leafIndex, mem_distinctPositions.2 (List.mem_map_of_mem hp), rfl⟩

theorem exists_of_mem_levelNodes {paths : List Opening} {k n : ℕ}
    (hn : n ∈ levelNodes (distinctPositions (paths.map Opening.leafIndex)) k) :
    ∃ p ∈ paths, p.leafIndex >>> k = n := by
  obtain ⟨q, hq, rfl⟩ := mem_levelNodes.1 hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (mem_distinctPositions.1 hq)
  exact ⟨p, hp, rfl⟩

variable {h : Bytes → Lanes4} {paths : List Opening} {height leafWords : ℕ}

/-- The sibling `climbLevel` gives the node `node`. -/
def siblingAt (nodes carried : List (ℕ × Lanes4)) (node : ℕ) : Lanes4 :=
  (nodes.lookup (node ^^^ 1)).getD ((carried.lookup node).getD default)

/-- The parent `climbLevel` hashes from the node `node`, its digest and its sibling. -/
def parentDigest (h : Bytes → Lanes4) (node : ℕ) (digest sibling : Lanes4) : Lanes4 :=
  if node % 2 = 0 then h ((digest.bytes ++ sibling.bytes).toList)
  else h ((sibling.bytes ++ digest.bytes).toList)

theorem climbLevelWithHash_id (nodes carried : List (ℕ × Lanes4)) :
    climbLevelWithHash (m := Id) h nodes carried =
      (nodes.map fun x ↦ (x.1, siblingAt nodes carried x.1),
        (nodes.filter fun x ↦ x.1 % 2 = 0 ∨ x.1 ^^^ 1 ∉ nodes.map Prod.fst).map fun x ↦
          (x.1 >>> 1, parentDigest h x.1 x.2 (siblingAt nodes carried x.1))) := by
  unfold climbLevelWithHash
  refine Prod.ext ?_ ((List.idRun_mapM).trans (List.map_congr_left fun x _ ↦ ?_))
  · refine List.map_congr_left fun x _ ↦ ?_
    simp [siblingAt]
  · rcases x with ⟨node, digest⟩
    simp only [parentDigest, siblingAt]
    split <;> simp [*] <;> rfl

theorem lookup_map_fst_key {β : Type} (f : ℕ → Lanes4) {l : List (ℕ × β)} {a : ℕ}
    (ha : a ∈ l.map Prod.fst) : (l.map fun x ↦ (x.1, f x.1)).lookup a = some (f a) := by
  have : (l.map fun x ↦ (x.1, f x.1)) = (l.map Prod.fst).map fun n ↦ (n, f n) := by
    rw [List.map_map]; rfl
  rw [this]
  exact lookup_map_key f ha

theorem climbLevelsWithHash_cons_id (carried : List (ℕ × Lanes4))
    (above : List (List (ℕ × Lanes4))) (nodes : List (ℕ × Lanes4)) :
    climbLevelsWithHash (m := Id) h (carried :: above) nodes =
      (climbLevelWithHash (m := Id) h nodes carried).1 ::
        climbLevelsWithHash (m := Id) h above (climbLevelWithHash (m := Id) h nodes carried).2 :=
  rfl

theorem unprunePhaseWithHash_id (phase : PrunedPhase) :
    unprunePhaseWithHash (m := Id) h phase =
      phase.queries.map fun query ↦
        ⟨query, ((phase.positions.zip phase.leaves).lookup query).getD [],
          (List.range phase.height).map fun level ↦
            (((climbLevelsWithHash (m := Id) h phase.carried
              (phase.positions.zip (phase.leaves.map fun leaf ↦ h (leaf.flatMap K.toBytes)))).getD
                level []).lookup (query >>> level)).getD default⟩ := by
  unfold unprunePhaseWithHash
  rw [show (phase.leaves.mapM (m := Id) fun leaf ↦ h (leaf.flatMap K.toBytes)) =
    phase.leaves.map fun leaf ↦ h (leaf.flatMap K.toBytes) from List.idRun_mapM]
  rfl

section Climb

variable (hp : PhaseDecodable h paths height leafWords)
include hp

/-- The sibling the climb gives a path's node at a level is the path's sibling there. -/
theorem siblingAt_eq {k : ℕ} (hk : k < height) {nodes : List (ℕ × Lanes4)}
    (hn : NodesAt h paths k nodes) {p : Opening} (hpm : p ∈ paths) :
    siblingAt nodes (carriedAt paths k) (p.leafIndex >>> k) = p.path.getD k default := by
  unfold siblingAt
  by_cases hsib : (p.leafIndex >>> k) ^^^ 1 ∈ nodes.map Prod.fst
  · obtain ⟨x, hx, hx1, hlook⟩ := lookup_of_mem_map_fst hsib
    rw [hlook, Option.getD_some]
    rw [hn.1] at hsib
    obtain ⟨p', hp', hp'k⟩ := exists_of_mem_levelNodes hsib
    rw [hn.2 x hx p' hp' (hp'k.trans hx1.symm)]
    exact (hp.sibling_node p hpm p' hp' k hk hp'k.symm).symm
  · rw [lookup_eq_none_of_not_mem hsib, Option.getD_none]
    have hmem : p.leafIndex >>> k ∈
        carriedSiblings (levelNodes (distinctPositions (paths.map Opening.leafIndex)) k) := by
      rw [carriedSiblings, List.mem_filter, decide_eq_true_eq, ← hn.1]
      exact ⟨hn.1 ▸ mem_levelNodes_of_mem hpm k, hsib⟩
    unfold carriedAt
    rw [lookup_map_key _ hmem, Option.getD_some]
    obtain ⟨q, hq, hqi⟩ := exists_mem_distinctPaths hpm
    cases hfind : (distinctPaths paths).find?
        (fun path ↦ decide (path.leafIndex >>> k = p.leafIndex >>> k)) with
    | none =>
      exfalso
      have := List.find?_eq_none.1 hfind q hq
      simp [hqi] at this
    | some r =>
      have hr := List.mem_of_find?_eq_some hfind
      have hrp := List.find?_some hfind
      simp only [decide_eq_true_eq] at hrp
      simp only [Option.map_some, Option.getD_some]
      exact (hp.same_node r (mem_of_mem_distinctPaths hr) p hpm k hk hrp).2

/-- The parent the climb hashes at a first child is the digest every path through it climbs to. -/
theorem parentDigest_eq {k : ℕ} (hk : k < height) {nodes : List (ℕ × Lanes4)}
    (hn : NodesAt h paths k nodes) {x : ℕ × Lanes4} (hx : x ∈ nodes)
    (hfirst : x.1 % 2 = 0 ∨ x.1 ^^^ 1 ∉ nodes.map Prod.fst) {p : Opening} (hpm : p ∈ paths)
    (hpx : p.leafIndex >>> (k + 1) = x.1 >>> 1) :
    parentDigest h x.1 x.2 (siblingAt nodes (carriedAt paths k) x.1) = climbTo h p (k + 1) := by
  have hxns : x.1 ∈ levelNodes (distinctPositions (paths.map Opening.leafIndex)) k :=
    hn.1 ▸ List.mem_map_of_mem hx
  obtain ⟨p', hp', hp'k⟩ := exists_of_mem_levelNodes hxns
  have hsx : siblingAt nodes (carriedAt paths k) x.1 = p'.path.getD k default := by
    rw [← hp'k]; exact siblingAt_eq hp hk hn hp'
  have hdx : x.2 = climbTo h p' k := hn.2 x hx p' hp' hp'k
  rw [Nat.shiftRight_add, shiftRight_one_eq_iff] at hpx
  show _ = if (p.leafIndex >>> k) % 2 = 0 then
      h (((climbTo h p k).bytes ++ (p.path.getD k default).bytes).toList)
    else h (((p.path.getD k default).bytes ++ (climbTo h p k).bytes).toList)
  rcases hpx with hc | hc
  · have hsame := hp.same_node p' hp' p hpm k hk (hp'k.trans hc.symm)
    rw [parentDigest, hsx, hdx, hc, hsame.1, hsame.2]
  · have hne := mem_levelNodes_of_mem hpm k
    have heven : x.1 % 2 = 0 :=
      hfirst.resolve_right (by rw [hn.1, ← hc]; exact not_not.2 hne)
    have hc' : p.leafIndex >>> k = x.1 + 1 := by rw [hc, xor_one_eq]; simp only [heven, ↓reduceIte]
    have hs : siblingAt nodes (carriedAt paths k) x.1 = climbTo h p k :=
      hsx.trans (hp.sibling_node p' hp' p hpm k hk (by rw [hp'k, hc]))
    have hback : (p.leafIndex >>> k) ^^^ 1 = p'.leafIndex >>> k := by
      have hodd : ¬ (x.1 + 1) % 2 = 0 := by omega
      rw [hp'k, hc', xor_one_eq]
      simp only [hodd, ↓reduceIte]
      omega
    have hd : x.2 = p.path.getD k default :=
      hdx.trans (hp.sibling_node p hpm p' hp' k hk hback).symm
    have hodd : ¬ (p.leafIndex >>> k) % 2 = 0 := by omega
    simp only [parentDigest, heven, hodd, hs, hd, ↓reduceIte]

/-- **One level of the climb**: from the nodes of level `k`, the siblings are every path's at
level `k`, and the parents are the nodes of level `k + 1`. -/
theorem climbLevel_spec {k : ℕ} (hk : k < height) {nodes : List (ℕ × Lanes4)}
    (hn : NodesAt h paths k nodes) :
    SiblingsAt paths k (climbLevelWithHash (m := Id) h nodes (carriedAt paths k)).1 ∧
      NodesAt h paths (k + 1) (climbLevelWithHash (m := Id) h nodes (carriedAt paths k)).2 := by
  rw [climbLevelWithHash_id]
  refine ⟨fun p hpm ↦ ?_, ?_, ?_⟩
  · rw [lookup_map_fst_key _ (hn.1 ▸ mem_levelNodes_of_mem hpm k)]
    exact congrArg some (siblingAt_eq hp hk hn hpm)
  · rw [← levelNodes_succ ((pairwise_lt_distinctPositions _).imp le_of_lt) k, ← hn.1, List.map_map,
      List.filter_map, List.map_map]
    rfl
  · intro y hy p hpm hpy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have hx' := List.mem_filter.1 hx
    exact parentDigest_eq hp hk hn hx'.1 (by simpa using hx'.2) hpm hpy

/-- **The climb**: from the nodes of level `k`, the `i`-th level's siblings are every path's at
level `k + i`. -/
theorem climbLevels_spec : ∀ (r k : ℕ) (nodes : List (ℕ × Lanes4)), k + r ≤ height →
    NodesAt h paths k nodes → ∀ i < r, SiblingsAt paths (k + i)
      ((climbLevelsWithHash (m := Id) h ((List.range' k r).map (carriedAt paths)) nodes).getD
        i [])
  | 0, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | r + 1, k, nodes, hkr, hn, i, hi => by
    have hstep := climbLevel_spec hp (by omega : k < height) hn
    rw [List.range'_succ, List.map_cons, climbLevelsWithHash_cons_id]
    cases i with
    | zero => simpa using hstep.1
    | succ i =>
      have := climbLevels_spec r (k + 1) _ (by omega) hstep.2 i (by omega)
      rw [show k + (i + 1) = k + 1 + i by omega, List.getD_cons_succ]
      simpa using this

/-- The leaves' digests are the nodes of level `0`. -/
theorem nodesAt_zero :
    NodesAt h paths 0 ((distinctPositions (paths.map Opening.leafIndex)).zip
      (((distinctPaths paths).map Opening.leaf).map fun leaf ↦ h (leaf.flatMap K.toBytes))) := by
  rw [← distinctPaths_map_leafIndex, List.map_map, List.zip_map']
  refine ⟨?_, fun x hx p hpm hpx ↦ ?_⟩
  · rw [List.map_map, levelNodes_zero (pairwise_lt_distinctPositions _)]
    exact distinctPaths_map_leafIndex paths
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    simp only [Nat.shiftRight_zero] at hpx
    obtain rfl := hp.same_position p hpm q (mem_of_mem_distinctPaths hq) hpx
    rfl

end Climb

theorem range_map_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i ↦ l.getD i d) = l := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp [List.getD_eq_getElem?_getD, h₂]

/-- **Unpruning a pruned phase gives back its paths** (rtunprune). -/
theorem unprunePhase_prunePhase (hp : PhaseDecodable h paths height leafWords) :
    unprunePhaseWithHash (m := Id) h (prunePhase paths) = paths := by
  have hheight : (paths.head?.map fun path ↦ path.path.length).getD 0 = height := by
    cases paths with
    | nil => exact absurd rfl hp.nonempty
    | cons p _ => simp [(hp.shape p List.mem_cons_self).1]
  rw [unprunePhaseWithHash_id, prunePhase_eq]
  simp only [hheight]
  have hsib : ∀ level < height, SiblingsAt paths level
      ((climbLevelsWithHash (m := Id) h ((List.range height).map (carriedAt paths))
        ((distinctPositions (paths.map Opening.leafIndex)).zip
          (((distinctPaths paths).map Opening.leaf).map fun leaf ↦
            h (leaf.flatMap K.toBytes)))).getD level []) := by
    intro level hlevel
    have := climbLevels_spec hp height 0 _ (by omega) (nodesAt_zero hp) level hlevel
    rw [List.range_eq_range']
    simpa using this
  conv_rhs => rw [← List.map_id paths]
  rw [List.map_map]
  refine List.map_congr_left fun p hpm ↦ ?_
  have hleaf : (((distinctPositions (paths.map Opening.leafIndex)).zip
      ((distinctPaths paths).map Opening.leaf)).lookup p.leafIndex).getD [] = p.leaf := by
    rw [← distinctPaths_map_leafIndex, List.zip_map']
    obtain ⟨q, hq, hqi⟩ := exists_mem_distinctPaths hpm
    obtain ⟨x, hx, hx1, hlook⟩ := lookup_of_mem_map_fst (l := (distinctPaths paths).map
      fun a ↦ (a.leafIndex, a.leaf)) (a := p.leafIndex) (by
        rw [List.map_map]; exact List.mem_map.2 ⟨q, hq, hqi⟩)
    rw [hlook, Option.getD_some]
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain rfl := hp.same_position r (mem_of_mem_distinctPaths hr) p hpm hx1
    rfl
  have hpath : (List.range height).map (fun level ↦
      (((climbLevelsWithHash (m := Id) h ((List.range height).map (carriedAt paths))
        ((distinctPositions (paths.map Opening.leafIndex)).zip
          (((distinctPaths paths).map Opening.leaf).map fun leaf ↦
            h (leaf.flatMap K.toBytes)))).getD level []).lookup (p.leafIndex >>> level)).getD
              default) = p.path := by
    conv_rhs => rw [← range_map_getD p.path default]
    rw [(hp.shape p hpm).1]
    refine List.map_congr_left fun level hlevel ↦ ?_
    rw [hsib level (List.mem_range.1 hlevel) p hpm, Option.getD_some]
  simp only [Function.comp, hleaf, hpath, id]

end

end LeanVM.Wire

end

-- LeanVM/Wire/OneEncodingRow.lean
section

/-!
# One encoding: the header and the rows of a phase

`Prover.phaseToBytes paths` is the header and the rows (`phaseHeaderAndRows paths`: the queries'
count and positions, the height, the leaf width, the row width and the rows) followed by the
siblings (`phaseSiblingBytes paths`), `phaseToBytes_eq_append`; likewise `encodePhase phase` is
`encodePhaseHeaderAndRows phase ++ encodePhaseSiblings phase` (`encodePhase_eq_append`).

For a phase `readPhase` accepted (`PhaseRead phase`) and the paths it unprunes to with any hash
`h`, `unprunePhaseWithHash h phase`, the header and rows written are the phase's
(`PhaseRead.phaseHeaderAndRows_unprunePhase`): one path per query, at the query's position, so the
count and positions are the queries'; the first path has the phase's height and leaf width; the
paths at the distinct positions, ascending, are one per position (`distinctPaths`), each with the
phase's leaf there, so the common leading zeros, the row width and the rows are the phase's. The
row width is then the one read (`zeroPrefix_map_paddedLeaf`, `LeanVM.Wire.OneEncoding`). The siblings
are `LeanVM.Wire.OneEncoding`'s; with them a phase is written as it was read
(`PhaseRead.phaseToBytes_unprunePhase`).

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

public section

/-! ## The split of `Prover.phaseToBytes` -/

/-- What `Prover.phaseToBytes paths` writes before the siblings: the queries' count and positions,
the height, the leaf width, the row width, and the rows. -/
def phaseHeaderAndRows (paths : List Opening) : Bytes :=
  let height := (paths.head?.map fun path ↦ path.path.length).getD 0
  let leafWords := (paths.head?.map fun path ↦ path.leaf.length).getD 0
  let distinct := distinctPaths paths
  let zeros := zeroPrefix (distinct.map Opening.leaf)
  Prover.u32Bytes paths.length ++ paths.flatMap (fun path ↦ Prover.u32Bytes path.leafIndex) ++
    Prover.u32Bytes height ++ Prover.u32Bytes leafWords ++ Prover.u32Bytes (leafWords - zeros) ++
    distinct.flatMap (fun path ↦ (path.leaf.drop zeros).flatMap K.toBytes)

/-- What `Prover.phaseToBytes paths` writes after the rows: level by level from the leaves, the
sibling of each node the distinct paths climb through (the first path's) whose sibling node is not
one of them, left to right. -/
def phaseSiblingBytes (paths : List Opening) : Bytes :=
  let height := (paths.head?.map fun path ↦ path.path.length).getD 0
  let distinct := distinctPaths paths
  (List.range height).flatMap fun level ↦
    let nodes := dedupByKey Prod.fst (distinct.map fun path ↦
      (path.leafIndex >>> level, path.path.getD level default))
    (nodes.filter fun (node, _) ↦ node ^^^ 1 ∉ nodes.map Prod.fst).flatMap
      fun (_, sibling) ↦ sibling.bytes.toList

/-- **The split**: a phase's encoding is its header and rows, then its siblings. -/
theorem phaseToBytes_eq_append (paths : List Opening) :
    Prover.phaseToBytes paths = phaseHeaderAndRows paths ++ phaseSiblingBytes paths := by
  unfold Prover.phaseToBytes phaseHeaderAndRows phaseSiblingBytes distinctPaths zeroPrefix
  simp only [List.append_assoc, List.map_map]
  rfl

/-! ## The split of `encodePhase` -/

/-- The header and rows of a pruned phase, as `encodePhase` writes them: the queries' count and
positions, the height, the leaf width, the row width (the leaf width less the leading zero words
every leaf has, `zeroPrefix`) and each leaf without them. -/
def encodePhaseHeaderAndRows (phase : PrunedPhase) : Bytes :=
  let zeros := zeroPrefix phase.leaves
  Prover.u32Bytes phase.queries.length ++ phase.queries.flatMap Prover.u32Bytes ++
    Prover.u32Bytes phase.height ++ Prover.u32Bytes phase.leafWords ++
    Prover.u32Bytes (phase.leafWords - zeros) ++
    phase.leaves.flatMap (fun leaf ↦ (leaf.drop zeros).flatMap K.toBytes)

/-- The siblings a pruned phase carries, as `encodePhase` writes them: their digests, level by
level, in order. -/
def encodePhaseSiblings (phase : PrunedPhase) : Bytes :=
  phase.carried.flatMap fun level ↦ level.flatMap fun carried ↦ carried.2.bytes.toList

/-- **The split** of a pruned phase's bytes: its header and rows, then its siblings. -/
theorem encodePhase_eq_append (phase : PrunedPhase) :
    encodePhase phase = encodePhaseHeaderAndRows phase ++ encodePhaseSiblings phase := by
  simp only [encodePhase, encodePhaseHeaderAndRows, encodePhaseSiblings, List.append_assoc]

/-! ## List facts -/

theorem dedupByKey_map {α β γ : Type} [DecidableEq γ] (g : α → β) (key : β → γ) :
    ∀ l : List α, dedupByKey key (l.map g) = (dedupByKey (fun a ↦ key (g a)) l).map g
  | [] => rfl
  | a :: rest => by
    rw [List.map_cons, dedupByKey, dedupByKey, dedupByKey_map g key rest]
    rcases dedupByKey (fun a ↦ key (g a)) rest with _ | ⟨b, kept⟩
    · rfl
    · by_cases hc : key (g a) = key (g b) <;> simp [hc]

/-- Looking up each key of a list without repeats, zipped with values, gives the values. -/
theorem map_lookup_zip {β : Type} (d : β) :
    ∀ (keys : List ℕ) (values : List β), keys.Nodup → values.length = keys.length →
      keys.map (fun key ↦ ((keys.zip values).lookup key).getD d) = values
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | k :: ks, v :: vs, hnd, hlen => by
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.map_cons, List.lookup_cons, beq_self_eq_true,
      Option.getD_some, List.cons.injEq, true_and]
    refine (List.map_congr_left fun key hkey ↦ ?_).trans
      (map_lookup_zip d ks vs hnd.2 (by simpa using hlen))
    have hne : key ≠ k := fun e ↦ hnd.1 (e ▸ hkey)
    simp [beq_eq_false_iff_ne.2 hne]

/-! ## The header and rows of the paths a phase unprunes to -/

/-- The header and rows of the paths `phase.queries.map g`, where `g q` opens position `q` with a
path of the phase's height, and the leaves at the phase's distinct positions are its leaves, each
of its leaf width. -/
theorem phaseHeaderAndRows_map (phase : PrunedPhase) (g : ℕ → Opening)
    (hidx : ∀ q, (g q).leafIndex = q) (hpath : ∀ q, (g q).path.length = phase.height)
    (hpos : phase.positions = distinctPositions phase.queries) (hne : phase.queries ≠ [])
    (hleaves : phase.positions.map (fun q ↦ (g q).leaf) = phase.leaves)
    (hwidth : ∀ leaf ∈ phase.leaves, leaf.length = phase.leafWords) :
    phaseHeaderAndRows (phase.queries.map g) = encodePhaseHeaderAndRows phase := by
  rcases phase with ⟨queries, height, leafWords, positions, leaves, carried⟩
  dsimp only at hpath hpos hne hleaves hwidth ⊢
  have hdist : distinctPaths (queries.map g) = positions.map g := by
    unfold distinctPaths
    rw [← List.map_mergeSort (r := fun a b ↦ decide (a ≤ b)) (fun a _ b _ ↦ by simp [hidx]),
      dedupByKey_map, show (fun a ↦ (g a).leafIndex) = id from funext hidx, hpos]
    rfl
  obtain ⟨q0, qs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hq0 : q0 ∈ positions := hpos ▸ mem_distinctPositions.2 List.mem_cons_self
  have hw0 : (g q0).leaf.length = leafWords :=
    hwidth _ (hleaves ▸ List.mem_map_of_mem (f := fun q ↦ (g q).leaf) hq0)
  have hmap : (positions.map g).map Opening.leaf = leaves := by
    rw [List.map_map]; exact hleaves
  unfold phaseHeaderAndRows encodePhaseHeaderAndRows
  simp only [hdist, hmap, List.length_map, List.head?_map, List.head?_cons, Option.map_some,
    Option.getD_some, hpath, hw0, List.flatMap_map, hidx]
  rw [← hleaves, List.flatMap_map]

/-- **The header and rows of an unpruned phase**: for a phase whose positions are its queries'
distinct ones, at least one, with a leaf of `leafWords` words at each, the paths it unprunes to
with any hash are written with its header and rows. -/
theorem phaseHeaderAndRows_unprunePhase_of (h : Bytes → Lanes4) {phase : PrunedPhase}
    (hpos : phase.positions = distinctPositions phase.queries) (hne : phase.queries ≠ [])
    (hlen : phase.leaves.length = phase.positions.length)
    (hwidth : ∀ leaf ∈ phase.leaves, leaf.length = phase.leafWords) :
    phaseHeaderAndRows (unprunePhaseWithHash (m := Id) h phase) =
      encodePhaseHeaderAndRows phase := by
  rw [unprunePhaseWithHash_id (h := h)]
  have hnd : phase.positions.Nodup := by
    rw [hpos]; exact (pairwise_lt_distinctPositions _).imp (ne_of_lt)
  exact phaseHeaderAndRows_map phase _ (fun _ ↦ rfl) (fun _ ↦ by simp) hpos hne
    (map_lookup_zip [] _ _ hnd hlen) hwidth

/-- **The header and rows of a read phase**: for a phase `readPhase` accepted (`PhaseRead`), the
paths it unprunes to with any hash `h` are written (`Prover.phaseToBytes`) with its header and rows
(`encodePhase`'s): as many queries at the same positions, its height, leaf width and row width, and
its leaves at its distinct positions. -/
theorem PhaseRead.phaseHeaderAndRows_unprunePhase {phase : PrunedPhase} (hr : PhaseRead phase)
    (h : Bytes → Lanes4) :
    phaseHeaderAndRows (unprunePhaseWithHash (m := Id) h phase) = encodePhaseHeaderAndRows phase :=
  phaseHeaderAndRows_unprunePhase_of h hr.positions_eq
    (fun hq ↦ hr.positions_ne_nil (by
      rw [hr.positions_eq, hq]; simp [distinctPositions, dedupByKey]))
    hr.leaves_length hr.leaf_length

/-- **One encoding, given the siblings**: for a phase `readPhase` accepted, if the siblings written
for the paths it unprunes to with `h` are the ones it carries (`LeanVM.Wire.OneEncoding`), the
paths are written as the phase's bytes. -/
theorem PhaseRead.phaseToBytes_unprunePhase {phase : PrunedPhase} (hr : PhaseRead phase)
    (h : Bytes → Lanes4)
    (hsib : phaseSiblingBytes (unprunePhaseWithHash (m := Id) h phase) =
      encodePhaseSiblings phase) :
    Prover.phaseToBytes (unprunePhaseWithHash (m := Id) h phase) = encodePhase phase := by
  rw [phaseToBytes_eq_append, encodePhase_eq_append, hr.phaseHeaderAndRows_unprunePhase h, hsib]

end

end LeanVM.Wire

end

-- LeanVM/Wire/OneEncodingSib.lean
section

/-!
# One encoding: the siblings of a phase

Let `ph` be a phase `readPhase` accepted: its positions the distinct queries ascending, a leaf at
each, and at each level the siblings it carries keyed by the nodes of
`carriedSiblings (levelNodes ph.positions level)`, in order. Unprune it with any hash `h`
(`unprunePhaseWithHash (m := Id) h ph`). Then the siblings `Prover.phaseToBytes` writes back
(`phaseSiblingBytes`) are the carried digests, level by level, in order
(`phaseSiblingBytes_unprunePhase`):

- the unpruned paths at their distinct positions are one path per position, and a path's sibling
  at level `level` depends on its node `position >>> level` only, so the nodes the encoder climbs
  through at each level are `levelNodes ph.positions level`, and the ones whose sibling it writes
  are exactly `carriedSiblings` of them, the nodes the reader read a sibling for (the sibling count
  follows from the positions both ways);
- at such a node the climb's sibling is the carried one, since the node's sibling node is not one
  of the level's (`climbLevel`'s `siblingOf` falls back to the carried digest), so the encoder
  writes each carried digest back, in order.

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

public section

/-! ## List facts -/

/-- On a list keyed by distinct keys, the values at its keys in order are its values in order. -/
theorem flatMap_lookup_of_nodup {β γ : Type} (f : β → List γ) (d : β) :
    ∀ {l : List (ℕ × β)}, (l.map Prod.fst).Nodup →
      (l.map Prod.fst).flatMap (fun n ↦ f ((l.lookup n).getD d)) = l.flatMap fun x ↦ f x.2
  | [], _ => rfl
  | (k, v) :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.flatMap_cons, List.lookup_cons, beq_self_eq_true,
      Option.getD_some]
    rw [← flatMap_lookup_of_nodup f d hnd.2]
    congr 1
    refine List.flatMap_congr fun n hn ↦ ?_
    have hne : n ≠ k := fun e ↦ hnd.1 (e ▸ hn)
    rw [beq_eq_false_iff_ne.2 hne]

/-! ## The climb at the carried nodes -/

section Climb

variable (h : Bytes → Lanes4) (positions : List ℕ)

/-- **The climb gives each carried node its carried sibling**: climbing from nodes keyed by
`levelNodes positions k`, with siblings carried keyed by `carriedSiblings` at each level, the
sibling given at level `k + j` to a carried node is the carried one. -/
theorem climbLevelsWithHash_carried (hpos : positions.Pairwise (· ≤ ·)) :
    ∀ (carried : List (List (ℕ × Lanes4))) (k : ℕ) (nodes : List (ℕ × Lanes4)),
      nodes.map Prod.fst = levelNodes positions k →
      (∀ j (hj : j < carried.length),
        carried[j].map Prod.fst = carriedSiblings (levelNodes positions (k + j))) →
      ∀ j < carried.length, ∀ n ∈ carriedSiblings (levelNodes positions (k + j)),
        (((climbLevelsWithHash (m := Id) h carried nodes).getD j []).lookup n).getD default =
          ((carried.getD j []).lookup n).getD default
  | [], _, _, _, _, j, hj, _, _ => absurd hj (by simp)
  | c :: above, k, nodes, hnodes, hcarried, j, hj, n, hn => by
    rw [climbLevelsWithHash]
    simp only [bind, pure]
    rw [climbLevelWithHash_id]
    rcases j with _ | j
    · -- the level itself
      simp only [Nat.add_zero, List.getD_cons_zero] at hn ⊢
      have hnn : n ∈ nodes.map Prod.fst := hnodes ▸ (List.mem_filter.1 hn).1
      have hsib : n ^^^ 1 ∉ nodes.map Prod.fst := by
        rw [hnodes]; simpa using (List.mem_filter.1 hn).2
      rw [show (nodes.map fun x ↦ (x.1, siblingAt nodes c x.1)) =
          (nodes.map Prod.fst).map fun n ↦ (n, siblingAt nodes c n) by simp,
        lookup_map_key _ hnn]
      simp [siblingAt, lookup_eq_none_of_not_mem hsib]
    · -- the levels above, from the parents
      simp only [List.getD_cons_succ]
      refine climbLevelsWithHash_carried hpos above (k + 1) _ ?_ (fun i hi ↦ ?_) j
        (by simpa using hj) n (by rwa [show k + 1 + j = k + (j + 1) by omega])
      · rw [List.map_map, ← levelNodes_succ hpos k, ← hnodes, List.filter_map, List.map_map]
        rfl
      · have := hcarried (i + 1) (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1] using this

end Climb

/-! ## The siblings written back -/

/-- **The siblings of an unpruned phase, written back, are the ones it carried**: for a phase
whose positions are its distinct queries ascending, with a leaf at each, and whose carried siblings
are keyed, level by level, by `carriedSiblings (levelNodes ph.positions level)`, the siblings
`Prover.phaseToBytes` writes of the paths it unprunes to, with any hash `h`, are its carried
digests, level by level, in order. -/
theorem phaseSiblingBytes_unprunePhase_of (h : Bytes → Lanes4) (ph : PrunedPhase)
    (hpositions : ph.positions = distinctPositions ph.queries) (hne : ph.positions ≠ [])
    (hleaves : ph.leaves.length = ph.positions.length)
    (hkeys : ph.carried.map (·.map Prod.fst) =
      (List.range ph.height).map fun level ↦ carriedSiblings (levelNodes ph.positions level)) :
    phaseSiblingBytes (unprunePhaseWithHash (m := Id) h ph) =
      ph.carried.flatMap fun level ↦ level.flatMap fun carried ↦ carried.2.bytes.toList := by
  set P := ph.positions
  set R := climbLevelsWithHash (m := Id) h ph.carried
    (P.zip (ph.leaves.map fun leaf ↦ h (leaf.flatMap K.toBytes)))
  set sib : ℕ → ℕ → Lanes4 := fun level n ↦ ((R.getD level []).lookup n).getD default
  set mk : ℕ → Opening := fun query ↦
    ⟨query, ((P.zip ph.leaves).lookup query).getD [],
      (List.range ph.height).map fun level ↦ sib level (query >>> level)⟩ with hmk
  have hpaths : unprunePhaseWithHash (m := Id) h ph = ph.queries.map mk :=
    unprunePhaseWithHash_id ph
  have hlen : ph.carried.length = ph.height := by
    simpa using congrArg List.length hkeys
  have hkey : ∀ j (hj : j < ph.carried.length),
      ph.carried[j].map Prod.fst = carriedSiblings (levelNodes P j) := fun j hj ↦ by
    have := congrArg (fun l ↦ l[j]?) hkeys
    simp only [List.getElem?_map, List.getElem?_range (hlen ▸ hj), List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq] at this
    exact this
  have hlt : P.Pairwise (· < ·) := hpositions ▸ pairwise_lt_distinctPositions _
  -- the paths at their distinct positions
  obtain ⟨q₀, qs, hqs⟩ : ∃ q₀ qs, ph.queries = q₀ :: qs := by
    rcases hq : ph.queries with _ | ⟨q₀, qs⟩
    · exact absurd (by rw [hpositions, hq]; simp [distinctPositions, dedupByKey]) hne
    · exact ⟨q₀, qs, rfl⟩
  have hheight : ((ph.queries.map mk).head?.map fun path ↦ path.path.length).getD 0 =
      ph.height := by
    simp [hqs, hmk]
  have hdistinct : distinctPaths (ph.queries.map mk) = P.map mk := by
    unfold distinctPaths
    rw [← List.map_mergeSort (r := fun a b ↦ decide (a ≤ b)) (fun a _ b _ ↦ rfl),
      dedupByKey_map, hpositions]
    rfl
  -- level by level
  unfold phaseSiblingBytes
  simp only []
  rw [hpaths, hheight, hdistinct, ← hlen, ← List.flatMap_range_getD _ [] ph.carried]
  refine List.flatMap_congr fun level hlevel ↦ ?_
  have hl : level < ph.carried.length := List.mem_range.1 hlevel
  have hlh : level < ph.height := hlen ▸ hl
  set L := levelNodes P level with hL
  have hnodes : ((P.map mk).map fun path ↦ (path.leafIndex >>> level,
      path.path.getD level default)) =
      (P.map (· >>> level)).map fun n ↦ (n, sib level n) := by
    simp only [List.map_map]
    refine List.map_congr_left fun q _ ↦ ?_
    simp [hmk, List.getD_eq_getElem?_getD, hlh]
  rw [hnodes, dedupByKey_map]
  rw [show dedupByKey (fun n ↦ ((n, sib level n) : ℕ × Lanes4).1) (P.map (· >>> level)) = L
    from rfl]
  rw [show (L.map fun n ↦ (n, sib level n)).map Prod.fst = L by simp [Function.comp_def],
    List.filter_map, List.flatMap_map]
  have hcarriedL : L.filter (fun n ↦ decide (n ^^^ 1 ∉ L)) = carriedSiblings L := rfl
  simp only [Function.comp_def]
  rw [hcarriedL]
  -- the climb's sibling at a carried node is the carried one
  have hclimb : ∀ n ∈ carriedSiblings L,
      sib level n = ((ph.carried.getD level []).lookup n).getD default := by
    have := climbLevelsWithHash_carried h P (hlt.imp le_of_lt) ph.carried 0
      (P.zip (ph.leaves.map fun leaf ↦ h (leaf.flatMap K.toBytes)))
      (by rw [List.map_fst_zip (by simp [hleaves]), levelNodes_zero hlt])
      (fun j hj ↦ by rw [Nat.zero_add]; exact hkey j hj) level hl
    simpa only [Nat.zero_add] using this
  rw [show (carriedSiblings L).flatMap (fun n ↦ (sib level n).bytes.toList) =
      (carriedSiblings L).flatMap
        (fun n ↦ (((ph.carried.getD level []).lookup n).getD default).bytes.toList) from
    List.flatMap_congr fun n hn ↦ by rw [hclimb n hn]]
  -- the carried digests in order
  rw [List.getD_eq_getElem _ _ hl, hL, ← hkey level hl]
  refine flatMap_lookup_of_nodup (fun d : Lanes4 ↦ d.bytes.toList) default ?_
  rw [hkey level hl]
  exact ((pairwise_lt_levelNodes (hlt.imp le_of_lt) level).filter _).imp ne_of_lt

/-- **The siblings of a phase `readPhase` accepted** (`PhaseRead`), unpruned with any hash `h`
and written back by `Prover.phaseToBytes`, are the siblings it carried, as `encodePhase` writes
them. -/
theorem PhaseRead.phaseSiblingBytes_unprunePhase {ph : PrunedPhase} (hr : PhaseRead ph)
    (h : Bytes → Lanes4) :
    phaseSiblingBytes (unprunePhaseWithHash (m := Id) h ph) = encodePhaseSiblings ph :=
  phaseSiblingBytes_unprunePhase_of h ph hr.positions_eq hr.positions_ne_nil hr.leaves_length
    hr.carried_keys

end

end LeanVM.Wire

end

-- LeanVM/Wire/RoundTrip.lean
section

/-!
# The round trip of the wire encoding

`Proof.fromBytes π` hashes with `keccak256With π`, written into its definitions; it is
`fromBytesWithHash (keccak256With π)` (`fromBytes_eq_withHash`), level by level of the climb.

The round trip is the composition of two steps: reading the encoding back gives the stream and each
phase pruned (`readProof proof.toBytes = some (proof.stream, proof.openings.map prunePhase)`,
`LeanVM.Wire.readProof_toBytes`), and unpruning a pruned phase with the hash of its tree gives its
paths back (`unprunePhaseWithHash h (prunePhase paths) = paths`,
`LeanVM.Wire.unprunePhase_prunePhase`). `roundTrip_of` composes them, taken as hypotheses;
`roundTrip` instantiates them.

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

public section

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-! ## The transcribed decoding is the one with a hash -/

section Deployed

variable {m : Type → Type} [Monad m] (π : State → m State)

theorem climbLevel_eq_withHash (nodes carried : List (ℕ × Lanes4)) :
    climbLevel π nodes carried =
      climbLevelWithHash (fun b ↦ keccak256ToLanesWith π ⟨b.toArray⟩) nodes carried := by
  simp only [climbLevel, climbLevelWithHash, Vector.toArray_toList]

theorem climbLevels_eq_withHash (carried : List (List (ℕ × Lanes4))) (nodes : List (ℕ × Lanes4)) :
    climbLevels π carried nodes = climbLevelsWithHash ((fun b ↦ keccak256ToLanesWith π ⟨b.toArray⟩)) carried nodes := by
  induction carried generalizing nodes with
  | nil => rfl
  | cons level above ih =>
    simp only [climbLevels, climbLevelsWithHash, climbLevel_eq_withHash, ih]

theorem unprunePhase_eq_withHash (phase : PrunedPhase) :
    unprunePhase π phase = unprunePhaseWithHash ((fun b ↦ keccak256ToLanesWith π ⟨b.toArray⟩)) phase := by
  simp only [unprunePhase, unprunePhaseWithHash, climbLevels_eq_withHash]

/-- **The transcribed decoding is the decoding with Keccak-256 over `π`.** -/
theorem fromBytes_eq_withHash (bytes : Bytes) :
    Proof.fromBytes π bytes = fromBytesWithHash ((fun b ↦ keccak256ToLanesWith π ⟨b.toArray⟩)) bytes := by
  unfold Proof.fromBytes fromBytesWithHash
  cases readProof bytes with
  | none => rfl
  | some x =>
    obtain ⟨stream, phases⟩ := x
    rw [show unprunePhase π = unprunePhaseWithHash ((fun b ↦ keccak256ToLanesWith π ⟨b.toArray⟩)) from
      funext (unprunePhase_eq_withHash π)]

end Deployed

/-! ## The round trip from its two steps -/

/-- Decoding bytes that read back as `(stream, phases)`, with any hash in any monad: each phase
unpruned in order. -/
theorem fromBytesWithHash_of_readProof {m : Type → Type} [Monad m] (H : Bytes → m Lanes4)
    {bytes : Bytes} {stream : List E} {phases : List PrunedPhase}
    (hread : readProof bytes = some (stream, phases)) :
    fromBytesWithHash H bytes = (do
      let openings ← phases.mapM (unprunePhaseWithHash H)
      pure (some ⟨stream, openings⟩)) := by
  unfold fromBytesWithHash
  rw [hread]

/-- In `Id`, unpruning each phase of a proof pruned by `prunePhase` gives its phases back, where
each phase is one a tree over `h` opens. -/
theorem mapM_unprunePhase_prunePhase (h : Bytes → Lanes4)
    (unprune_prune : ∀ paths height leafWords, PhaseDecodable h paths height leafWords →
      unprunePhaseWithHash (m := Id) h (prunePhase paths) = paths)
    (phases : List (List Opening))
    (hphases : ∀ phase ∈ phases, ∃ height leafWords, PhaseDecodable h phase height leafWords) :
    ((phases.map prunePhase).mapM (unprunePhaseWithHash (m := Id) h)).run = phases := by
  rw [List.idRun_mapM, List.map_map]
  refine (List.map_congr_left fun phase hmem ↦ ?_).trans (List.map_id phases)
  obtain ⟨height, leafWords, hp⟩ := hphases phase hmem
  exact unprune_prune phase height leafWords hp

/-- **The round trip from its two steps**: the reading of the encoding (`readProof_toBytes`) and
the unpruning of a pruned phase (`unprunePhase_prunePhase`). -/
theorem roundTrip_of
    (read_toBytes : ∀ (h : Bytes → Lanes4) (proof : Proof), WireDecodable h proof →
      readProof proof.toBytes = some (proof.stream, proof.openings.map prunePhase))
    (unprune_prune : ∀ (h : Bytes → Lanes4) paths height leafWords,
      PhaseDecodable h paths height leafWords →
        unprunePhaseWithHash (m := Id) h (prunePhase paths) = paths) :
    RoundTripStatement := by
  intro h proof hw
  rw [fromBytesWithHash_of_readProof _ (read_toBytes h proof hw)]
  have hmap := mapM_unprunePhase_prunePhase h (unprune_prune h) proof.openings hw.phases
  revert hmap
  generalize (proof.openings.map prunePhase).mapM (unprunePhaseWithHash (m := Id) h) = x
  intro hmap
  change some (⟨proof.stream, x.run⟩ : Proof) = some proof
  rw [hmap]

/-- **The round trip**: a proof that survives its encoding with the hash `h` decodes from it with
`h`: the encoding reads back as the proof's phases pruned (`readProof_toBytes`,
`LeanVM.Wire.OneEncoding`), each of which unprunes back to its paths (`unprunePhase_prunePhase`,
`LeanVM.Wire.OneEncoding`). -/
theorem roundTrip : RoundTripStatement :=
  roundTrip_of (fun _ _ hw ↦ readProof_toBytes hw) fun _ _ _ _ hp ↦ unprunePhase_prunePhase hp

end LeanVM.Wire

end

end

-- LeanVM/Wire/OneEncoding.lean
section

/-!
# One encoding

`fromBytesWithHash h bytes = some proof → proof.toBytes = bytes`, for every hash `h`. The decoding
reads the bytes (`readProof`) and unprunes each phase; the encoding writes them back:

* the bytes `readProof` accepts are `encodePruned` of what it reads, each phase one `readPhase`
  accepted (`PhaseRead`) (`readProof_eq`, `LeanVM.Wire.OneEncoding`);
* re-encoding such a phase unpruned with any hash writes its header and rows
  (`PhaseRead.phaseHeaderAndRows_unprunePhase`, `LeanVM.Wire.OneEncoding`) and its carried
  siblings (`PhaseRead.phaseSiblingBytes_unprunePhase`, `LeanVM.Wire.OneEncoding`): its bytes
  `encodePhase`.

`oneEncoding_of` composes them, the siblings' step taken as a hypothesis; `oneEncoding`
instantiates it. Nothing in the bytes written depends on the hash: the siblings written are the
ones the phase carries, never a hashed node.

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

public section

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-- **One encoding from the siblings' step**: for a phase `readPhase` accepted, the siblings
written for the paths it unprunes to are the ones it carries. -/
theorem oneEncoding_of
    (siblings : ∀ (h : Bytes → Lanes4) (phase : PrunedPhase), PhaseRead phase →
      phaseSiblingBytes (unprunePhaseWithHash (m := Id) h phase) = encodePhaseSiblings phase) :
    OneEncodingStatement := by
  intro h bytes proof hdecode
  unfold fromBytesWithHash at hdecode
  cases hread : readProof bytes with
  | none => rw [hread] at hdecode; cases hdecode
  | some x =>
    obtain ⟨stream, phases⟩ := x
    rw [hread] at hdecode
    change some (⟨stream, (phases.mapM (unprunePhaseWithHash (m := Id) h)).run⟩ : Proof) =
      some proof at hdecode
    rw [List.idRun_mapM, Option.some.injEq] at hdecode
    subst hdecode
    obtain ⟨hencode, -, -, hread⟩ := readProof_eq hread
    rw [← hencode]
    simp only [Proof.toBytes, encodePruned, List.length_map, List.flatMap_map]
    congr 1
    exact List.flatMap_congr fun phase hphase ↦
      (hread phase hphase).phaseToBytes_unprunePhase h (siblings h phase (hread phase hphase))

/-- **One encoding**: bytes that decode, with any hash, to a proof are that proof's encoding. -/
theorem oneEncoding : OneEncodingStatement :=
  oneEncoding_of fun h _ hr ↦ hr.phaseSiblingBytes_unprunePhase h

end LeanVM.Wire

end

end
