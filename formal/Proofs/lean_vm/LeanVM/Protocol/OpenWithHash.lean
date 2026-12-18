/-
  LeanVM.Protocol.OpenWithHash

  What an opening read off the proof's bytes (`openWithHash`) gives: each query's rebuilt opening
  passes the check of one opening (`openOneWithHash`) against the root. The tree's facts are proved
  at any digest width (`Merkle`), and leanVM's hash kit is defined here.
-/

module

public import LeanVM.Protocol.RunWithHash
public import LeanVM.Protocol.HashKit
public import LeanVM.Protocol.KeccakHash
import LeanVM.Facts.Lanes
import Mathlib.Tactic.NormNum
import Common.MonadMorphism
import Mathlib.Tactic.Ring

/-!
# An opening read off the bytes

`openWithHash` reads the leaves at the distinct positions, pairs each level's nodes with the
siblings it reads (`pairUp`), hashes each pair once and compares the top with the root. The facts
of a level and of the climb are proved once, of the tree of digests of any width (`Merkle.pairUp`,
`Merkle.climbLevels`, in the namespace `Merkle`); the statement's tree of four-word digests is that
tree (`pairUp_eq`, `climbLevelsWithHash_eq`, `openOneWithHash_eq`), and its facts follow, under
their own names. leanVM's hash kit (`HashKit.keccak`) is defined beside the bytes it reads. The
proofs read an opening through what it returns:

* the bytes: the front reads (`takeBytes_eq_some`, `takeScalar_eq_some`, `takeWords_eq_some`)
  leave a suffix; the back reads (`takeBytesBack_eq_some`, `takeRowBack_eq_some`,
  `takeDigestBack_eq_some`), `pairUp_prefix` and the opening's (`openWithHash_some`,
  `openWithHash_id`) a prefix;
* one level: `pairUp_paired`, the pairs of nodes in ascending positions (`Paired`);
* **the opening** in `Option`, a missing answer stopping it (`openWithHash_some`), and in `Id`
  (`openWithHash_id`): one opening per position, in order, a function of the position, its leaf
  the zeros then the row, and each passing `openOneWithHash` at its position;
* `Id`: `openWithHash_id_eq` and `climbLevelsWithHash_succ_id`, the opening and one level of its
  climb with no monad left;
* any monad: a monad morphism commutes with it (`openWithHash_natural`, with
  `climbWithHash_natural` and `openOneWithHash_natural`), and a property of computations that
  `pure` and `bind` keep, with a count that adds up, holds of it at `positions.length * (1 + height)`
  once it holds of each hash at `1` (`openWithHash_induction`): a leaf of the width, or two digests.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-! ## Reading bytes -/

theorem takeBytes_eq_some {n : ℕ} {bytes pre rest : Bytes}
    (h : takeBytes n bytes = some (pre, rest)) : pre.length = n ∧ bytes = pre ++ rest := by
  unfold takeBytes at h
  split at h
  · next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hn, (List.take_append_drop n bytes).symm⟩
  · cases h

theorem takeWord_eq_some {bytes rest : Bytes} {w : K} (h : takeWord bytes = some (w, rest)) :
    ∃ pre : Bytes, pre.length = 8 ∧ bytes = pre ++ rest := by
  unfold takeWord at h
  rcases hb : takeBytes 8 bytes with _ | ⟨pre, rest'⟩
  · simp [hb] at h
  · simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨pre, takeBytes_eq_some hb⟩

theorem takeScalar_eq_some {bytes rest : Bytes} {x : E} (h : takeScalar bytes = some (x, rest)) :
    ∃ pre : Bytes, pre.length = 24 ∧ bytes = pre ++ rest := by
  simp only [takeScalar, bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨⟨c0, b0⟩, h0, ⟨c1, b1⟩, h1, ⟨c2, b2⟩, h2, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨p0, hl0, rfl⟩ := takeWord_eq_some h0
  obtain ⟨p1, hl1, rfl⟩ := takeWord_eq_some h1
  obtain ⟨p2, hl2, rfl⟩ := takeWord_eq_some h2
  exact ⟨p0 ++ p1 ++ p2, by simp [hl0, hl1, hl2], by simp⟩

theorem takeWords_eq_some : ∀ (n : ℕ) {bytes rest : Bytes} {ws : List K},
    takeWords n bytes = some (ws, rest) →
      ws.length = n ∧ ∃ pre : Bytes, pre.length = 8 * n ∧ bytes = pre ++ rest
  | 0, bytes, rest, ws, h => by
    simp only [takeWords, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, [], rfl, rfl⟩
  | n + 1, bytes, rest, ws, h => by
    simp only [takeWords, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨⟨w, b0⟩, h0, ⟨ws', b1⟩, h1, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨p0, hl0, rfl⟩ := takeWord_eq_some h0
    obtain ⟨hlen, p1, hl1, rfl⟩ := takeWords_eq_some n h1
    exact ⟨by simp [hlen], p0 ++ p1, by simp [hl0, hl1]; omega, by simp⟩

theorem takeBytesBack_eq_some {n : ℕ} {bytes pre rest : Bytes}
    (h : takeBytesBack n bytes = some (pre, rest)) : pre.length = n ∧ bytes = rest ++ pre := by
  unfold takeBytesBack at h
  split at h
  · next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp; omega, (List.take_append_drop _ bytes).symm⟩
  · cases h

theorem takeRowBack_eq_some {n : ℕ} {bytes rest : Bytes} {ws : List K}
    (h : takeRowBack n bytes = some (ws, rest)) :
    ws.length = n ∧ ∃ pre : Bytes, pre.length = 8 * n ∧ bytes = rest ++ pre ∧
      takeWords n pre = some (ws, []) := by
  simp only [takeRowBack, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨pre, rest'⟩, hb, ⟨ws', r⟩, hw, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hl, rfl⟩ := takeBytesBack_eq_some hb
  obtain ⟨hlen, p, hp, rfl⟩ := takeWords_eq_some n hw
  obtain rfl : r = [] := by
    rw [List.length_append, hp] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [List.append_nil] at hl hw
  exact ⟨hlen, p, hp, by simp, hw⟩

theorem takeDigest_eq_some {bytes rest : Bytes} {d : Digest256}
    (h : takeDigest bytes = some (d, rest)) : ∃ pre : Bytes, pre.length = 32 ∧ bytes = pre ++ rest := by
  unfold takeDigest at h
  rcases hb : takeBytes 32 bytes with _ | ⟨pre, rest'⟩
  · simp [hb] at h
  · simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨pre, takeBytes_eq_some hb⟩


theorem takeDigestBack_eq_some {bytes rest : Bytes} {d : Digest256}
    (h : takeDigestBack bytes = some (d, rest)) :
    ∃ pre : Bytes, pre.length = 32 ∧ bytes = rest ++ pre := by
  unfold takeDigestBack at h
  rcases hb : takeBytesBack 32 bytes with _ | ⟨pre, rest'⟩
  · simp [hb] at h
  · simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨pre, takeBytesBack_eq_some hb⟩

/-- A digest read from the back leaves a prefix, `8 w` bytes shorter. -/
theorem Merkle.takeDigestBack_eq_some {w : ℕ} {bytes rest : Bytes} {d : Digest w}
    (h : Merkle.takeDigestBack bytes = some (d, rest)) :
    ∃ pre : Bytes, pre.length = 8 * w ∧ bytes = rest ++ pre := by
  unfold Merkle.takeDigestBack at h
  rcases hb : takeBytesBack (8 * w) bytes with _ | ⟨pre, rest'⟩
  · simp [hb] at h
  · simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨pre, takeBytesBack_eq_some hb⟩

/-! ## Bytes read back, and leanVM's hash kit -/

theorem takeBytes_append {pre : Bytes} (rest : Bytes) :
    takeBytes pre.length (pre ++ rest) = some (pre, rest) := by
  simp [takeBytes]

/-- A lane of words' bytes is the word. -/
theorem lane_flatMap_wordBytes : ∀ (ws : List UInt64) (rest : Bytes) (k : ℕ)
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

/-- A digest's four lanes, read back off its bytes. -/
theorem lanes_digestBytes (d : Digest256) :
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

/-- A root's 32 bytes, read off the front of the proof as it is sent. -/
theorem takeDigest_digestBytes_append (d : Digest256) (rest : Bytes) :
    takeDigest (digestBytes d ++ rest) = some (d, rest) := by
  have h := takeBytes_append (pre := digestBytes d) rest
  rw [digestBytes_length] at h
  rw [takeDigest, h, Option.map_some]
  dsimp only
  rw [lanes_digestBytes]

/-- **leanVM's hash kit**: Keccak-256, whose messages carry no suffix in the oracle; a root is its
32 bytes in the proof and its two halves in the sponge. -/
def HashKit.keccak : HashKit 4 where
  tag := []
  takeRoot := takeDigest
  rootBytes := digestBytes
  rootLength := 32
  scalars := digestHalves
  ofScalars := digestFromHalves
  ofScalars_scalars := digestOfScalars_digestScalars
  takeRoot_eq_some h := takeDigest_eq_some h
  takeRoot_rootBytes := takeDigest_digestBytes_append
  length_rootBytes := digestBytes_length
  rootLength_pos := by norm_num
  width_le := by norm_num

@[simp] theorem HashKit.keccak_tag : HashKit.keccak.tag = [] := rfl

@[simp] theorem HashKit.keccak_takeRoot : HashKit.keccak.takeRoot = takeDigest := rfl

@[simp] theorem HashKit.keccak_scalars : HashKit.keccak.scalars = digestHalves := rfl

@[simp] theorem HashKit.keccak_ofScalars : HashKit.keccak.ofScalars = digestFromHalves := rfl

@[simp] theorem HashKit.keccak_rootBytes : HashKit.keccak.rootBytes = digestBytes := rfl

/-! ## The leaves -/

/-- The distinct positions of an opening, ascending. -/
def distinctPositions (positions : List ℕ) : List ℕ := positions.eraseDups.mergeSort (· ≤ ·)

/-- The leaves an opening reads at the positions `qs`, after the leaves `acc`: each
`width - row` zeros then `row` words; and the bytes left. -/
def readLeaves (width row : ℕ) (qs : List ℕ) (acc : List (ℕ × List K)) (bytes : Bytes) :
    Option (List (ℕ × List K) × Bytes) :=
  qs.foldlM (m := Option) (init := (acc, bytes)) fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, List.replicate (width - row) 0 ++ words)], bytes)

/-- The leaves read are one per position, in order, each the zeros then a row of `row` words. -/
theorem readLeaves_eq_some {width row : ℕ} : ∀ (qs : List ℕ) {acc leaves : List (ℕ × List K)}
    {bytes rest : Bytes}, readLeaves width row qs acc bytes = some (leaves, rest) →
      ∃ new : List (ℕ × List K), leaves = acc ++ new ∧ new.map (·.1) = qs ∧
        (∀ p ∈ new, ∃ words : List K, words.length = row ∧
          p.2 = List.replicate (width - row) 0 ++ words) ∧
        ∃ pre : Bytes, pre.length = 8 * row * qs.length ∧ bytes = rest ++ pre
  | [], acc, leaves, bytes, rest, h => by
    simp only [readLeaves, List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, rfl, by simp, [], rfl, (List.append_nil _).symm⟩
  | q :: qs, acc, leaves, bytes, rest, h => by
    simp only [readLeaves, List.foldlM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff]
      at h
    obtain ⟨_, ⟨⟨words, b0⟩, hw, rfl⟩, h⟩ := h
    obtain ⟨hlen, p0, hl0, rfl, -⟩ := takeRowBack_eq_some hw
    obtain ⟨new, rfl, hmap, hshape, p1, hl1, rfl⟩ := readLeaves_eq_some qs h
    refine ⟨(q, List.replicate (width - row) 0 ++ words) :: new, by simp, by simp [hmap], ?_,
      p1 ++ p0, by simp [hl0, hl1]; ring, by simp⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨words, hlen, rfl⟩
    · exact hshape p hp

private theorem nodup_eraseDups : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, nodup_eraseDups n _ ((List.length_filter_le _ _).trans (by simpa using h))⟩
    simpa using (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2

private theorem length_eraseDups_le : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n →
    l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have hf := List.length_filter_le (fun b ↦ !b == a) l
    have := length_eraseDups_le n _ (hf.trans (by simpa using h))
    omega

/-- The distinct positions are strictly ascending. -/
theorem distinctPositions_pairwise (ps : List ℕ) : (distinctPositions ps).Pairwise (· < ·) := by
  have hle : (distinctPositions ps).Pairwise (fun a b ↦ decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hne : (distinctPositions ps).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups _ ps le_rfl)
  exact (hle.and hne).imp fun ⟨h1, h2⟩ ↦ by simp only [decide_eq_true_eq] at h1; omega

theorem mem_distinctPositions {ps : List ℕ} {q : ℕ} : q ∈ distinctPositions ps ↔ q ∈ ps := by
  rw [distinctPositions, List.mem_mergeSort, List.mem_eraseDups]

theorem length_distinctPositions_le (ps : List ℕ) : (distinctPositions ps).length ≤ ps.length := by
  rw [distinctPositions, List.length_mergeSort]
  exact length_eraseDups_le _ ps le_rfl

/-! ## One level -/

/-- In a list in ascending positions, a position finds its element. -/
theorem find?_of_pairwise {α : Type} : ∀ {l : List (ℕ × α)} {x : ℕ × α},
    (l.map (·.1)).Pairwise (· < ·) → x ∈ l → l.find? (·.1 = x.1) = some x
  | [], _, _, hx => by simp at hx
  | y :: l, x, hp, hx => by
    rw [List.map_cons, List.pairwise_cons] at hp
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hlt : y.1 < x.1 := hp.1 _ (List.mem_map_of_mem hx)
      rw [List.find?_cons_of_neg (by simpa using hlt.ne)]
      exact find?_of_pairwise hp.2 hx

/-! ## The tree at any width -/

/-- A list hashed element by element, each answered. -/
private theorem mapM_eq_some {α β : Type} (f : α → Option β) : ∀ (l : List α) {l' : List β},
    l.mapM f = some l' → List.Forall₂ (fun a b ↦ f a = some b) l l'
  | [], l', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_eq_some f l hbs)

/-- The leaves' digests: one per leaf, at its position. -/
theorem leafNodes_eq_some {w : ℕ} (H : Bytes → Option (Digest w)) {leaves : List (ℕ × List K)} {nodes : List (ℕ × Digest w)}
    (h : (leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))) = some nodes) :
    nodes.map (·.1) = leaves.map (·.1) ∧
      ∀ q leaf, (q, leaf) ∈ leaves → ∃ d, H (leaf.flatMap K.toBytes) = some d ∧ (q, d) ∈ nodes := by
  have hf := mapM_eq_some _ leaves h
  clear h
  induction hf with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    obtain ⟨q, leaf⟩ := a
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hab
    obtain ⟨d, hd, rfl⟩ := hab
    refine ⟨by simp [ih.1], fun q' leaf' hm ↦ ?_⟩
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨rfl, rfl⟩ : q' = q ∧ leaf' = leaf := by simpa using hm
      exact ⟨d, hd, by simp⟩
    · obtain ⟨d', hd', hm'⟩ := ih.2 q' leaf' hm
      exact ⟨d', hd', List.mem_cons_of_mem _ hm'⟩

section Counting

variable {m : Type → Type} [Monad m] [LawfulMonad m]
  (P : ∀ {α : Type}, m α → ℕ → Prop) (hpure : ∀ {α : Type} (a : α), P (pure a) 0)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (a b : ℕ),
    P x a → (∀ v, P (f v) b) → P (x >>= f) (a + b))
  (hmono : ∀ {α : Type} (x : m α) (a b : ℕ), a ≤ b → P x a → P x b)

/-- A list hashed with each element's position is the positions zipped with the hashes. -/
theorem mapM_tagged {α β : Type} (idx : α → ℕ) (g : α → m β) : ∀ l : List α,
    (l.mapM fun a ↦ do pure (idx a, ← g a)) = (fun ds ↦ (l.map idx).zip ds) <$> l.mapM g
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, mapM_tagged idx g l, bind_assoc, pure_bind, map_bind, map_pure,
      bind_map_left, List.map_cons, List.zip_cons_cons]

include hpure hbind hmono

/-- A property of computations that `pure` and `bind` keep, with a count that adds up, holds of a
list hashed element by element at its length, once it holds of each hash at `1`. -/
theorem mapM_induction {α β : Type} (g : α → m β) : ∀ l : List α,
    (∀ a ∈ l, P (g a) 1) → P (l.mapM g) l.length
  | [], _ => by simpa using hpure ([] : List β)
  | a :: l, hg => by
    rw [List.mapM_cons]
    refine hmono _ _ _ (by simp only [List.length_cons]; omega)
      (hbind _ _ 1 (l.length + 0) (hg a List.mem_cons_self) fun b ↦
        hbind _ _ _ _ (mapM_induction g l fun a h ↦ hg a (List.mem_cons_of_mem _ h)) fun bs ↦
          hpure _)

end Counting

namespace Merkle

variable {w : ℕ}

/-- What is left after a level's siblings is a prefix, and the level has at most a pair per node. -/
theorem pairUp_prefix : ∀ (nodes : List (ℕ × Digest w)) (bytes : Bytes)
    {pairs : List (ℕ × Digest w × Digest w)} {rest : Bytes},
    pairUp nodes bytes = some (pairs, rest) →
      pairs.length ≤ nodes.length ∧ ∃ post : Bytes, bytes = rest ++ post
  | [], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨le_rfl, [], (List.append_nil _).symm⟩
  | [(i, node)], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s, b0⟩, hs, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨pre, -, rfl⟩ := takeDigestBack_eq_some hs
    exact ⟨le_rfl, pre, rfl⟩
  | (i, node) :: (j, next) :: tl, bytes, pairs, rest, h => by
    rw [pairUp] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨ps, b0⟩, hps, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hl, pre, rfl⟩ := pairUp_prefix tl bytes hps
      exact ⟨by simp only [List.length_cons]; omega, pre, rfl⟩
    · simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, b0⟩, hs, ⟨ps, b1⟩, hps, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨p0, -, rfl⟩ := takeDigestBack_eq_some hs
      obtain ⟨hl, p1, rfl⟩ := pairUp_prefix ((j, next) :: tl) b0 hps
      exact ⟨by simp only [List.length_cons] at hl ⊢; omega, p1 ++ p0, by simp⟩
termination_by nodes => nodes.length

/-- A level's pairs over its nodes: in ascending positions, each over a node, and each node the
left or the right of the pair at its parent's position, by its own position's low bit. -/
structure Paired (nodes : List (ℕ × Digest w)) (pairs : List (ℕ × Digest w × Digest w)) :
    Prop where
  ascending : (pairs.map (·.1)).Pairwise (· < ·)
  over : ∀ p ∈ pairs, ∃ n ∈ nodes, n.1 / 2 = p.1
  holds : ∀ i d, (i, d) ∈ nodes →
    ∃ l r, (i / 2, l, r) ∈ pairs ∧ (if i % 2 = 0 then l else r) = d

/-- The parent index of `i` is `i / 2`. -/
theorem beside_fst (i : ℕ) (node s : Digest w) : (beside i node s).1 = i / 2 := by
  unfold beside; split <;> rfl

private theorem beside_holds (i : ℕ) (node s : Digest w) :
    ∃ l r, beside i node s = (i / 2, l, r) ∧ (if i % 2 = 0 then l else r) = node := by
  unfold beside
  split
  · exact ⟨node, s, rfl, rfl⟩
  · exact ⟨s, node, rfl, rfl⟩

/-- **A level of nodes in ascending positions is paired up.** -/
theorem pairUp_paired : ∀ (nodes : List (ℕ × Digest w)) (bytes : Bytes)
    {pairs : List (ℕ × Digest w × Digest w)} {rest : Bytes},
    (nodes.map (·.1)).Pairwise (· < ·) → pairUp nodes bytes = some (pairs, rest) →
      Paired nodes pairs
  | [], bytes, pairs, rest, _, h => by
    rw [pairUp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, by simp, by simp⟩
  | [(i, node)], bytes, pairs, rest, _, h => by
    rw [pairUp] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s, b0⟩, -, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨l, r, hb, hlr⟩ := beside_holds i node s
    refine ⟨by simp, ?_, ?_⟩
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨(i, node), by simp, (beside_fst i node s).symm⟩
    · intro i' d hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
      exact ⟨l, r, by simp [hb], hlr⟩
  | (i, node) :: (j, next) :: tl, bytes, pairs, rest, hasc, h => by
    rw [pairUp] at h
    have hasc' := hasc
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hasc'
    obtain ⟨⟨hij, hitl⟩, hjtl, htl⟩ := hasc'
    split at h
    · next hc =>
      obtain ⟨hi, rfl⟩ := hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨ps, b0⟩, hps, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := pairUp_paired tl bytes htl hps
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun a ha ↦ ?_, ih.ascending⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        obtain ⟨n, hn, hn2⟩ := ih.over p hp
        have := hjtl n hn
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨(i, node), by simp, rfl⟩
        · obtain ⟨n, hn, hn2⟩ := ih.over p hp
          exact ⟨n, by simp [hn], hn2⟩
      · intro i' d hm
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm
        · exact ⟨d, next, by simp, by simp only [hi, ↓reduceIte]⟩
        · exact ⟨node, d, by simp [show (i + 1) / 2 = i / 2 by omega],
            by simp only [show ¬(i + 1) % 2 = 0 by omega, ↓reduceIte]⟩
        · obtain ⟨l, r, hlr, hd⟩ := ih.holds i' d hm
          exact ⟨l, r, by simp [hlr], hd⟩
    · next hc =>
      simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, b0⟩, -, ⟨ps, b1⟩, hps, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := pairUp_paired ((j, next) :: tl) b0 (List.pairwise_cons.mp hasc).2 hps
      obtain ⟨l, r, hb, hlr⟩ := beside_holds i node s
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons, beside_fst]
        refine ⟨fun a ha ↦ ?_, ih.ascending⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        obtain ⟨n, hn, hn2⟩ := ih.over p hp
        have hin : i < n.1 := by
          rcases List.mem_cons.mp hn with rfl | hn
          · exact hij
          · exact hitl n hn
        have hjn : j ≤ n.1 := by
          rcases List.mem_cons.mp hn with rfl | hn
          · exact le_rfl
          · exact (hjtl n hn).le
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨(i, node), by simp, (beside_fst i node s).symm⟩
        · obtain ⟨n, hn, hn2⟩ := ih.over p hp
          exact ⟨n, List.mem_cons_of_mem _ hn, hn2⟩
      · intro i' d hm
        rcases List.mem_cons.mp hm with hm | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
          exact ⟨l, r, by simp [hb], hlr⟩
        · obtain ⟨l', r', hlr', hd⟩ := ih.holds i' d hm
          exact ⟨l', r', List.mem_cons_of_mem _ hlr', hd⟩
termination_by nodes => nodes.length

/-- A node's sibling among its level's pairs. -/
theorem Paired.siblingIn_eq {nodes : List (ℕ × Digest w)}
    {pairs : List (ℕ × Digest w × Digest w)} (hp : Paired nodes pairs) {i : ℕ} {l r : Digest w}
    (hm : (i / 2, l, r) ∈ pairs) : siblingIn pairs i = if i % 2 = 0 then r else l := by
  unfold siblingIn
  rw [show pairs.find? (·.1 = i / 2) = some (i / 2, l, r) from find?_of_pairwise hp.ascending hm]

/-! ## The paths -/

/-- The siblings of position `q` from the leaves up, among the levels' pairs: an opening's path. -/
def siblingsOf (levels : List (List (ℕ × Digest w × Digest w))) (q : ℕ) : List (Digest w) :=
  levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)

@[simp] theorem siblingsOf_nil (q : ℕ) :
    siblingsOf ([] : List (List (ℕ × Digest w × Digest w))) q = [] := rfl

theorem siblingsOf_cons (pairs : List (ℕ × Digest w × Digest w))
    (levels : List (List (ℕ × Digest w × Digest w))) (q : ℕ) :
    siblingsOf (pairs :: levels) q = siblingIn pairs q :: siblingsOf levels (q / 2) := by
  simp only [siblingsOf, List.zipIdx_cons', List.map_cons, pow_zero, Nat.div_one, List.map_map,
    List.cons.injEq, true_and]
  refine List.map_congr_left fun ⟨p, level⟩ _ ↦ ?_
  simp only [Function.comp_apply, Prod.map_apply, id_eq, pow_succ', Nat.div_div_eq_div_mul]

@[simp] theorem length_siblingsOf (levels : List (List (ℕ × Digest w × Digest w))) (q : ℕ) :
    (siblingsOf levels q).length = levels.length := by
  simp [siblingsOf]

section Partial

variable (H : Bytes → Option (Digest w))

/-- The nodes a level's pairs hash to: one per pair, at its position. -/
private theorem parents_eq_some {pairs : List (ℕ × Digest w × Digest w)}
    {up : List (ℕ × Digest w)}
    (h : (pairs.mapM fun (i, l, r) ↦ do pure (i, ← H (digestBytes l ++ digestBytes r))) =
      some up) :
    up.map (·.1) = pairs.map (·.1) ∧
      ∀ i l r, (i, l, r) ∈ pairs → ∃ d, H (digestBytes l ++ digestBytes r) = some d ∧ (i, d) ∈ up := by
  have hf := mapM_eq_some _ pairs h
  clear h
  induction hf with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    obtain ⟨i, l0, r0⟩ := a
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hab
    obtain ⟨d, hd, rfl⟩ := hab
    refine ⟨by simp [ih.1], fun i' l1 r1 hm ↦ ?_⟩
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨rfl, rfl, rfl⟩ : i' = i ∧ l1 = l0 ∧ r1 = r0 := by simpa using hm
      exact ⟨d, hd, by simp⟩
    · obtain ⟨d', hd', hm'⟩ := ih.2 i' l1 r1 hm
      exact ⟨d', hd', List.mem_cons_of_mem _ hm'⟩

/-- **Every node of a level in ascending positions climbs to a top node**, its path its siblings
among the levels' pairs; the levels are `height`, and what is left is a prefix. -/
theorem climbLevels_some : ∀ (height : ℕ) {nodes : List (ℕ × Digest w)} {bytes : Bytes}
    {levels : List (List (ℕ × Digest w × Digest w))} {top : List (ℕ × Digest w)} {rest : Bytes},
    (nodes.map (·.1)).Pairwise (· < ·) →
    climbLevels H height nodes bytes = some (some (levels, top, rest)) →
      levels.length = height ∧ (∃ post : Bytes, bytes = rest ++ post) ∧
        ∀ i d, (i, d) ∈ nodes → ∃ t, (i / 2 ^ height, t) ∈ top ∧
          climb H d i (siblingsOf levels i) = some t
  | 0, nodes, bytes, levels, top, rest, _, h => by
    simp only [climbLevels, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, ⟨[], (List.append_nil _).symm⟩,
      fun i d hm ↦ ⟨d, by simpa using hm, rfl⟩⟩
  | height + 1, nodes, bytes, levels, top, rest, hasc, h => by
    rw [climbLevels] at h
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · simp [hpu, pure] at h
    · simp only [hpu, bind, Option.bind_eq_some_iff] at h
      obtain ⟨up, hup, r, hr, h⟩ := h
      rcases r with _ | ⟨levels', top', rest'⟩
      · simp [pure] at h
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hp := pairUp_paired nodes bytes hasc hpu
        obtain ⟨hidx, hpar⟩ := parents_eq_some H hup
        obtain ⟨hlen, ⟨p1, rfl⟩, hclimb⟩ :=
          climbLevels_some height (hidx ▸ hp.ascending) hr
        obtain ⟨-, p0, rfl⟩ := pairUp_prefix nodes bytes hpu
        refine ⟨by simp [hlen], ⟨p1 ++ p0, by simp⟩, fun i d hm ↦ ?_⟩
        obtain ⟨l, r, hlr, hd⟩ := hp.holds i d hm
        obtain ⟨parent, hparent, hmp⟩ := hpar _ l r hlr
        obtain ⟨t, ht, hc⟩ := hclimb _ parent hmp
        refine ⟨t, by rwa [pow_succ', ← Nat.div_div_eq_div_mul], ?_⟩
        rw [siblingsOf_cons, hp.siblingIn_eq hlr, climb]
        split_ifs at hd ⊢ with hi <;> subst hd <;> simp only [hparent, bind, Option.bind_some, hc]

end Partial

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m (Digest w))

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a climb. -/
theorem climb_natural : ∀ (path : List (Digest w)) (node : Digest w) (q : ℕ),
    φ (climb H node q path) = climb (fun x ↦ φ (H x)) node q path
  | [], node, q => by simp only [climb, hpure]
  | s :: ss, node, q => by
    simp only [climb]
    split <;> simp only [hbind, climb_natural ss]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the check of one opening. -/
theorem openOne_natural (root : Digest w) (height width q : ℕ) (o : Opening w) :
    φ (openOne H root height width q o) =
      openOne (fun x ↦ φ (H x)) root height width q o := by
  unfold openOne
  split
  · simp only [hbind, hpure, climb_natural φ hpure hbind]
  · exact hpure _

theorem climbLevels_natural : ∀ (height : ℕ) (nodes : List (ℕ × Digest w))
    (bytes : Bytes), φ (climbLevels H height nodes bytes) =
      climbLevels (fun x ↦ φ (H x)) height nodes bytes
  | 0, nodes, bytes => by simp only [climbLevels, hpure]
  | height + 1, nodes, bytes => by
    simp only [climbLevels]
    split
    · exact hpure _
    · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
        climbLevels_natural height]
      refine bind_congr fun up ↦ bind_congr fun r ↦ ?_
      split <;> exact hpure _

end Natural

section Counting

variable {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m (Digest w))
  (P : ∀ {α : Type}, m α → ℕ → Prop) (hpure : ∀ {α : Type} (a : α), P (pure a) 0)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (a b : ℕ),
    P x a → (∀ v, P (f v) b) → P (x >>= f) (a + b))
  (hmono : ∀ {α : Type} (x : m α) (a b : ℕ), a ≤ b → P x a → P x b)

include hpure hbind hmono

/-- A property of computations that `pure` and `bind` keep, with a count that adds up, holds of a
climb of `height` levels from at most `N` nodes at `height * N`, once it holds of each node's hash
at `1`. -/
theorem climbLevels_induction
    (hnode : ∀ l r : Digest w, P (H (digestBytes l ++ digestBytes r)) 1) (N : ℕ) :
    ∀ (height : ℕ) (nodes : List (ℕ × Digest w)) (bytes : Bytes), nodes.length ≤ N →
      P (climbLevels H height nodes bytes) (height * N)
  | 0, nodes, bytes, _ => by simpa [climbLevels] using hpure (some (([] : List (List (ℕ × Digest w × Digest w))), nodes, bytes))
  | height + 1, nodes, bytes, hN => by
    rw [climbLevels]
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · exact hmono _ _ _ (Nat.zero_le _) (hpure _)
    · have hlen := (pairUp_prefix nodes bytes hpu).1
      simp only
      rw [show (pairs.mapM fun (x : ℕ × Digest w × Digest w) ↦ match x with
            | (i, l, r) => do pure (i, ← H (digestBytes l ++ digestBytes r))) =
          (fun ds ↦ (pairs.map (·.1)).zip ds) <$>
            pairs.mapM fun p ↦ H (digestBytes p.2.1 ++ digestBytes p.2.2) from
        mapM_tagged (·.1) _ pairs, bind_map_left]
      have hpN : pairs.length ≤ N := hlen.trans hN
      refine hmono _ _ _ (by rw [Nat.add_mul, Nat.one_mul]; omega)
        (hbind _ _ pairs.length (height * N + 0)
          (mapM_induction P hpure hbind hmono _ pairs fun p _ ↦ hnode _ _) fun ds ↦
          hbind _ _ _ _ (climbLevels_induction hnode N height _ b0
            (by simp only [List.length_zip, List.length_map]; omega)) fun r ↦ ?_)
      split <;> exact hpure _

end Counting

end Merkle

/-! ## The stock tree

The statement's tree of four-word digests is the tree at any width (`Merkle`) at `w = 4`, and its
facts are that tree's. -/

theorem takeDigestBack_eq (bytes : Bytes) :
    takeDigestBack bytes = Merkle.takeDigestBack bytes := rfl

theorem beside_eq (i : ℕ) (node sibling : Digest256) :
    beside i node sibling = Merkle.beside i node sibling := rfl

theorem siblingIn_eq (pairs : List (ℕ × Digest256 × Digest256)) (q : ℕ) :
    siblingIn pairs q = Merkle.siblingIn pairs q := by
  unfold siblingIn Merkle.siblingIn
  split <;> rename_i h <;> rw [h]

/-- The stock level of an opening is the level of the tree at any width. -/
theorem pairUp_eq : ∀ (nodes : List (ℕ × Digest256)) (bytes : Bytes),
    pairUp nodes bytes = Merkle.pairUp nodes bytes
  | [], bytes => by rw [pairUp, Merkle.pairUp]
  | [(i, node)], bytes => by rw [pairUp, Merkle.pairUp, takeDigestBack_eq]; rfl
  | (i, node) :: (j, next) :: tl, bytes => by
    rw [pairUp, Merkle.pairUp]
    simp only [pairUp_eq tl, pairUp_eq ((j, next) :: tl), takeDigestBack_eq, beside_eq]
termination_by nodes => nodes.length

/-- The stock climb of a path is the climb of the tree at any width. -/
theorem climbWithHash_eq {m : Type → Type} [Monad m] (H : Bytes → m Digest256) :
    ∀ (path : List Digest256) (node : Digest256) (q : ℕ),
      climbWithHash H node q path = Merkle.climb H node q path
  | [], _, _ => rfl
  | s :: ss, node, q => by
    simp only [climbWithHash, Merkle.climb, climbWithHash_eq H ss]
    rfl

/-- The stock climb of the levels is the climb of the tree at any width. -/
theorem climbLevelsWithHash_eq {m : Type → Type} [Monad m] (H : Bytes → m Digest256) :
    ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes),
      climbLevelsWithHash H height nodes bytes = Merkle.climbLevels H height nodes bytes
  | 0, _, _ => rfl
  | height + 1, nodes, bytes => by
    simp only [climbLevelsWithHash, Merkle.climbLevels, pairUp_eq, climbLevelsWithHash_eq H height]
    rcases Merkle.pairUp nodes bytes with _ | ⟨pairs, b⟩
    · rfl
    · dsimp only
      refine bind_congr fun up ↦ bind_congr fun r ↦ ?_
      rcases r with _ | ⟨levels, top, rest⟩ <;> rfl

/-- The stock check of one opening is the check of the tree at any width. -/
theorem openOneWithHash_eq {m : Type → Type} [Monad m] (H : Bytes → m Digest256)
    (root : Digest256) (height width q : ℕ) (o : Opening) :
    openOneWithHash H root height width q o = Merkle.openOne H root height width q o.wide := by
  simp only [openOneWithHash, Merkle.openOne, climbWithHash_eq]
  rfl

/-- What is left after a level's siblings is a prefix, and the level has at most a pair per node. -/
theorem pairUp_prefix (nodes : List (ℕ × Digest256)) (bytes : Bytes)
    {pairs : List (ℕ × Digest256 × Digest256)} {rest : Bytes}
    (h : pairUp nodes bytes = some (pairs, rest)) :
    pairs.length ≤ nodes.length ∧ ∃ post : Bytes, bytes = rest ++ post :=
  Merkle.pairUp_prefix nodes bytes (pairUp_eq nodes bytes ▸ h)

/-- A level's pairs over its nodes (`Merkle.Paired`), in the stock tree. -/
abbrev Paired (nodes : List (ℕ × Digest256)) (pairs : List (ℕ × Digest256 × Digest256)) : Prop :=
  Merkle.Paired nodes pairs

/-- The parent index of `i` is `i / 2`. -/
theorem beside_fst (i : ℕ) (node s : Digest256) : (beside i node s).1 = i / 2 :=
  Merkle.beside_fst i node s

/-- **A level of nodes in ascending positions is paired up.** -/
theorem pairUp_paired (nodes : List (ℕ × Digest256)) (bytes : Bytes)
    {pairs : List (ℕ × Digest256 × Digest256)} {rest : Bytes}
    (hasc : (nodes.map (·.1)).Pairwise (· < ·)) (h : pairUp nodes bytes = some (pairs, rest)) :
    Paired nodes pairs :=
  Merkle.pairUp_paired nodes bytes hasc (pairUp_eq nodes bytes ▸ h)

/-- A node's sibling among its level's pairs. -/
theorem Paired.siblingIn_eq {nodes : List (ℕ × Digest256)}
    {pairs : List (ℕ × Digest256 × Digest256)} (hp : Paired nodes pairs) {i : ℕ} {l r : Digest256}
    (hm : (i / 2, l, r) ∈ pairs) : siblingIn pairs i = if i % 2 = 0 then r else l := by
  rw [Compile.siblingIn_eq]
  exact Merkle.Paired.siblingIn_eq hp hm

/-- The siblings of position `q` from the leaves up, among the levels' pairs: an opening's path. -/
def siblingsOf (levels : List (List (ℕ × Digest256 × Digest256))) (q : ℕ) : List Digest256 :=
  levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)

theorem siblingsOf_eq (levels : List (List (ℕ × Digest256 × Digest256))) (q : ℕ) :
    siblingsOf levels q = Merkle.siblingsOf levels q := by
  simp only [siblingsOf, Merkle.siblingsOf, siblingIn_eq]

@[simp] theorem siblingsOf_nil (q : ℕ) : siblingsOf [] q = [] := rfl

theorem siblingsOf_cons (pairs : List (ℕ × Digest256 × Digest256))
    (levels : List (List (ℕ × Digest256 × Digest256))) (q : ℕ) :
    siblingsOf (pairs :: levels) q = siblingIn pairs q :: siblingsOf levels (q / 2) := by
  simpa only [siblingsOf_eq, siblingIn_eq] using Merkle.siblingsOf_cons pairs levels q

@[simp] theorem length_siblingsOf (levels : List (List (ℕ × Digest256 × Digest256))) (q : ℕ) :
    (siblingsOf levels q).length = levels.length := by
  rw [siblingsOf_eq]
  exact Merkle.length_siblingsOf levels q

/-! ## The opening, a missing answer stopping it -/

section Partial

variable (H : Bytes → Option Digest256)

/-- **Every node of a level in ascending positions climbs to a top node**, its path its siblings
among the levels' pairs; the levels are `height`, and what is left is a prefix. -/
theorem climbLevelsWithHash_some (height : ℕ) {nodes : List (ℕ × Digest256)} {bytes : Bytes}
    {levels : List (List (ℕ × Digest256 × Digest256))} {top : List (ℕ × Digest256)} {rest : Bytes}
    (hasc : (nodes.map (·.1)).Pairwise (· < ·))
    (h : climbLevelsWithHash H height nodes bytes = some (some (levels, top, rest))) :
    levels.length = height ∧ (∃ post : Bytes, bytes = rest ++ post) ∧
      ∀ i d, (i, d) ∈ nodes → ∃ t, (i / 2 ^ height, t) ∈ top ∧
        climbWithHash H d i (siblingsOf levels i) = some t := by
  rw [climbLevelsWithHash_eq] at h
  simpa only [climbWithHash_eq, siblingsOf_eq] using Merkle.climbLevels_some H height hasc h

/-- **`openWithHash`, its pieces named**: the leaves, their digests, the climb, the root's check and
each position's opening. -/
theorem openWithHash_eq {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (root : Digest256)
    (height width row : ℕ) (ps : List ℕ) (bytes : Bytes) :
    openWithHash H root height width row ps bytes =
      (match readLeaves width row (distinctPositions ps) [] bytes with
      | none => pure none
      | some (leaves, bytes) => do
        let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))
        match ← climbLevelsWithHash H height nodes bytes with
        | none => pure none
        | some (levels, top, bytes) =>
          if top.all (·.2 = root) then
            pure (some (ps.map (fun q ↦
              ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩), bytes))
          else pure none) :=
  rfl

/-- **A successful `openWithHash`, its pieces named**: the leaves read, their digests, the climb
to the top nodes, each of them the root, and one opening per position. -/
theorem openWithHash_eq_some {root : Digest256} {height width row : ℕ} {ps : List ℕ}
    {bytes : Bytes} {ops : List Opening} {rest : Bytes}
    (h : openWithHash H root height width row ps bytes = some (some (ops, rest))) :
    ∃ leaves b0 nodes levels top,
      readLeaves width row (distinctPositions ps) [] bytes = some (leaves, b0) ∧
      (leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))) = some nodes ∧
      climbLevelsWithHash H height nodes b0 = some (some (levels, top, rest)) ∧
      top.all (·.2 = root) = true ∧
      ops = ps.map fun q ↦
        ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩ := by
  rw [openWithHash_eq] at h
  rcases hl : readLeaves width row (distinctPositions ps) [] bytes with _ | ⟨leaves, b0⟩
  · simp [hl, pure] at h
  · simp only [hl, bind, Option.bind_eq_some_iff] at h
    obtain ⟨nodes, hnodes, r, hr, h⟩ := h
    rcases r with _ | ⟨levels, top, rest'⟩
    · simp [pure] at h
    · dsimp only at h
      split_ifs at h with htop
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨leaves, b0, nodes, levels, top, rfl, hnodes, hr, htop, rfl⟩
      · simp [pure] at h

/-- **An opening read off the bytes, every hash answered.** One opening per position, in order, a
function of the position; each leaf `width - row` zeros then `row` words; each opening passes
`openOneWithHash` at its position against the root, at the leaves' width; and what is left is a
prefix of the bytes. -/
theorem openWithHash_some {root : Digest256} {height width row : ℕ} {ps : List ℕ} {bytes : Bytes}
    {ops : List Opening} {rest : Bytes}
    (h : openWithHash H root height width row ps bytes = some (some (ops, rest))) :
    (∃ (leafAt : ℕ → List K) (pathAt : ℕ → List Digest256),
        ops = ps.map fun q ↦ ⟨q, leafAt q, pathAt q⟩) ∧
      (∃ post : Bytes, bytes = rest ++ post) ∧
      ∀ o ∈ ops, (∃ words : List K, words.length = row ∧
          o.leaf = List.replicate (width - row) 0 ++ words) ∧
        openOneWithHash H root height (width - row + row) o.leafIndex o = some true := by
  obtain ⟨leaves, b0, nodes, levels, top, hl, hnodes, hr, htop, rfl⟩ := openWithHash_eq_some H h
  obtain ⟨new, hnew, hpos, hshape, p0, -, rfl⟩ := readLeaves_eq_some _ hl
  rw [List.nil_append] at hnew
  subst hnew
  obtain ⟨hidx, hleaf⟩ := leafNodes_eq_some H hnodes
  have hasc : (leaves.map (·.1)).Pairwise (· < ·) := hpos ▸ distinctPositions_pairwise ps
  obtain ⟨hlen, ⟨p1, rfl⟩, hclimb⟩ := climbLevelsWithHash_some H height (hidx ▸ hasc) hr
  refine ⟨⟨_, _, rfl⟩, ⟨p1 ++ p0, by simp⟩, fun o ho ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho
  obtain ⟨⟨q', leaf⟩, hmem, rfl⟩ : ∃ p ∈ leaves, p.1 = q :=
    List.mem_map.mp (hpos ▸ mem_distinctPositions.mpr hq)
  obtain ⟨words, hwords, (hleafEq : leaf = _)⟩ := hshape _ hmem
  obtain ⟨d, hd, hdn⟩ := hleaf _ _ hmem
  obtain ⟨t, ht, hc⟩ := hclimb _ d hdn
  have htr : t = root := by simpa using List.all_eq_true.mp htop _ ht
  simp only [show leaves.find? (·.1 = q') = some (q', leaf) from find?_of_pairwise hasc hmem,
    Option.map_some, Option.getD_some]
  refine ⟨⟨words, hwords, hleafEq⟩, ?_⟩
  have hw : leaf.length = width - row + row := by simp [hleafEq, hwords]
  simp only [openOneWithHash, hw, length_siblingsOf, hlen, and_self, ↓reduceIte, bind, hd,
    Option.bind_some, hc, htr, pure, decide_true]

end Partial

/-! ## Any monad -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m Digest256)

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with a climb. -/
theorem climbWithHash_natural (path : List Digest256) (node : Digest256) (q : ℕ) :
    φ (climbWithHash H node q path) = climbWithHash (fun x ↦ φ (H x)) node q path := by
  simpa only [climbWithHash_eq] using Merkle.climb_natural φ hpure hbind H path node q

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the check of one opening. -/
theorem openOneWithHash_natural (root : Digest256) (height width q : ℕ) (o : Opening) :
    φ (openOneWithHash H root height width q o) =
      openOneWithHash (fun x ↦ φ (H x)) root height width q o := by
  simpa only [openOneWithHash_eq] using
    Merkle.openOne_natural φ hpure hbind H root height width q o.wide

theorem climbLevelsWithHash_natural (height : ℕ) (nodes : List (ℕ × Digest256))
    (bytes : Bytes) : φ (climbLevelsWithHash H height nodes bytes) =
      climbLevelsWithHash (fun x ↦ φ (H x)) height nodes bytes := by
  simpa only [climbLevelsWithHash_eq] using
    Merkle.climbLevels_natural φ hpure hbind H height nodes bytes

/-- **A monad morphism commutes with an opening.** -/
theorem openWithHash_natural (root : Digest256) (height width row : ℕ) (ps : List ℕ)
    (bytes : Bytes) : φ (openWithHash H root height width row ps bytes) =
      openWithHash (fun x ↦ φ (H x)) root height width row ps bytes := by
  simp only [openWithHash_eq]
  split
  · exact hpure _
  · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
      climbLevelsWithHash_natural φ hpure hbind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · split <;> exact hpure _

end Natural

/-- **An opening read off the bytes in `Id`**: `openWithHash_some`, with every hash answered. -/
theorem openWithHash_id (H : Bytes → Id Digest256) {root : Digest256} {height width row : ℕ}
    {ps : List ℕ} {bytes : Bytes} {ops : List Opening} {rest : Bytes}
    (h : openWithHash (m := Id) H root height width row ps bytes = some (ops, rest)) :
    (∃ (leafAt : ℕ → List K) (pathAt : ℕ → List Digest256),
        ops = ps.map fun q ↦ ⟨q, leafAt q, pathAt q⟩) ∧
      (∃ post : Bytes, bytes = rest ++ post) ∧
      ∀ o ∈ ops, (∃ words : List K, words.length = row ∧
          o.leaf = List.replicate (width - row) 0 ++ words) ∧
        openOneWithHash (m := Id) H root height (width - row + row) o.leafIndex o = true := by
  have hn := openWithHash_natural (m := Id) (n := Option) (fun x ↦ some x) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) H root height width row ps bytes
  rw [h] at hn
  obtain ⟨hf, hs, ho⟩ := openWithHash_some _ hn.symm
  refine ⟨hf, hs, fun o hm ↦ ⟨(ho o hm).1, ?_⟩⟩
  have h1 := openOneWithHash_natural (m := Id) (n := Option) (fun x ↦ some x) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) H root height (width - row + row) o.leafIndex o
  exact Option.some.inj (h1.trans (ho o hm).2)

/-! ## In `Id` -/

section InId

variable (H : Bytes → Id Digest256)

private theorem mapM_id {α β : Type} (f : α → Id β) : ∀ l : List α, l.mapM f = l.map f
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, mapM_id f l]; rfl

/-- **The check of one opening in `Id`**: its leaf's width, its path's length, and its path's climb
from its leaf's digest to the root. -/
theorem openOneWithHash_id_iff {root : Digest256} {height width q : ℕ} {o : Opening} :
    openOneWithHash (m := Id) H root height width q o = true ↔
      o.leaf.length = width ∧ o.path.length = height ∧
        climbWithHash (m := Id) H (H (o.leaf.flatMap K.toBytes)) q o.path = root := by
  unfold openOneWithHash
  split
  · next hs =>
    simp only [hs, true_and]
    show decide ((climbWithHash (m := Id) H (H (o.leaf.flatMap K.toBytes)) q o.path).toList =
      root.toList) = true ↔ _
    rw [decide_eq_true_eq, Vector.toList_inj]
  · next hs =>
    show false = true ↔ _
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd ⟨h.1, h.2.1⟩ hs⟩

/-- One level of the climb in `Id`: the level's pairs, their hashes, then the levels above. -/
theorem climbLevelsWithHash_succ_id (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes) :
    climbLevelsWithHash (m := Id) H (height + 1) nodes bytes =
      match pairUp nodes bytes with
      | none => none
      | some (pairs, bytes) =>
        match climbLevelsWithHash (m := Id) H height
          (pairs.map fun p ↦ (p.1, H (digestBytes p.2.1 ++ digestBytes p.2.2))) bytes with
        | none => none
        | some (levels, top, bytes) => some (pairs :: levels, top, bytes) := by
  rw [climbLevelsWithHash]
  rcases pairUp nodes bytes with _ | ⟨pairs, b⟩
  · rfl
  · dsimp only
    rw [mapM_id]
    rfl

/-- **`openWithHash` in `Id`**: the leaves, their digests, the climb, the root's check and each
position's opening. -/
theorem openWithHash_id_eq (root : Digest256) (height width row : ℕ) (ps : List ℕ)
    (bytes : Bytes) :
    openWithHash (m := Id) H root height width row ps bytes =
      match readLeaves width row (distinctPositions ps) [] bytes with
      | none => none
      | some (leaves, bytes) =>
        match climbLevelsWithHash (m := Id) H height
          (leaves.map fun p ↦ (p.1, H (p.2.flatMap K.toBytes))) bytes with
        | none => none
        | some (levels, top, bytes) =>
          if top.all (·.2 = root) then
            some (ps.map (fun q ↦
              ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩), bytes)
          else none := by
  rw [openWithHash_eq]
  rcases readLeaves width row (distinctPositions ps) [] bytes with _ | ⟨leaves, b⟩
  · rfl
  · dsimp only
    rw [mapM_id]
    rfl

end InId

/-! ## Counting the hashes -/

section Induction

variable {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest256)
  (P : ∀ {α : Type}, m α → ℕ → Prop) (hpure : ∀ {α : Type} (a : α), P (pure a) 0)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (a b : ℕ),
    P x a → (∀ v, P (f v) b) → P (x >>= f) (a + b))
  (hmono : ∀ {α : Type} (x : m α) (a b : ℕ), a ≤ b → P x a → P x b)

include hpure hbind hmono

private theorem climbLevelsWithHash_induction
    (hnode : ∀ l r : Digest256, P (H (digestBytes l ++ digestBytes r)) 1) (N : ℕ) (height : ℕ)
    (nodes : List (ℕ × Digest256)) (bytes : Bytes) (hN : nodes.length ≤ N) :
    P (climbLevelsWithHash H height nodes bytes) (height * N) := by
  rw [climbLevelsWithHash_eq]
  exact Merkle.climbLevels_induction H P hpure hbind hmono hnode N height nodes bytes hN

/-- **A property of computations that `pure` and `bind` keep holds of an opening**, its count the
hashes': at most one per position for the leaves, each of the leaves' width, and one per position
and level for the nodes, each of two digests. -/
theorem openWithHash_induction (root : Digest256) (height width row : ℕ) (ps : List ℕ)
    (bytes : Bytes)
    (hleaf : ∀ leaf : List K, leaf.length = width - row + row → P (H (leaf.flatMap K.toBytes)) 1)
    (hnode : ∀ l r : Digest256, P (H (digestBytes l ++ digestBytes r)) 1) :
    P (openWithHash H root height width row ps bytes) (ps.length * (1 + height)) := by
  rw [openWithHash_eq]
  rcases hl : readLeaves width row (distinctPositions ps) [] bytes with _ | ⟨leaves, b0⟩
  · exact hmono _ _ _ (Nat.zero_le _) (hpure _)
  · obtain ⟨new, hnew, hpos, hshape, -⟩ := readLeaves_eq_some _ hl
    rw [List.nil_append] at hnew
    subst hnew
    have hlen : leaves.length ≤ ps.length := by
      rw [← List.length_map (f := (·.1)), hpos]
      exact length_distinctPositions_le ps
    simp only
    rw [show (leaves.mapM fun (x : ℕ × List K) ↦ match x with
          | (q, leaf) => do pure (q, ← H (leaf.flatMap K.toBytes))) =
        (fun ds ↦ (leaves.map (·.1)).zip ds) <$>
          leaves.mapM fun p ↦ H (p.2.flatMap K.toBytes) from
      mapM_tagged (·.1) _ leaves, bind_map_left]
    refine hmono _ _ _ (by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ps.length height]; omega)
      (hbind _ _ leaves.length (height * ps.length + 0)
        (mapM_induction P hpure hbind hmono _ leaves fun p hp ↦ hleaf _ (by
          obtain ⟨words, hw, he⟩ := hshape p hp
          simp [he, hw])) fun ds ↦
        hbind _ _ _ _ (climbLevelsWithHash_induction H P hpure hbind hmono hnode ps.length height
          _ b0 (by simp only [List.length_zip, List.length_map]; omega)) fun r ↦ ?_)
    split
    · exact hpure _
    · split <;> exact hpure _

end Induction

end LeanVM.Protocol.Compile

end