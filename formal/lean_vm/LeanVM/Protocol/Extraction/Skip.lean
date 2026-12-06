/-
  LeanVM.Protocol.Extraction.Skip

  A pruned opening read without a hash: its rows and the bytes after it, from the positions alone.
-/

module

public import LeanVM.Protocol.OpenWithHash

/-!
# An opening skipped

A replay that checks nothing still has to pass over a pruned opening's bytes, read from the back of
the proof, and how many there are depends on the positions: the rows at the distinct ones, then at
each level one sibling per node whose sibling is not the next node. None of it needs a hash.

* `positionsOf`: the query positions a run of challenges gives, as `sampleQueriesAux` draws them
  (`length_positionsOf_le`, `positionsOf_lt`);
* `levelWalk`, `siblingCount`, `openingLength`: the siblings and the bytes of an opening, from its
  positions (`siblingCount_le`, `openingLength_le`);
* **`skipOpening`**: the rows, in the queries' order, and the bytes left before the opening;
  wherever `openWithHash` returns, these are its leaves and its rest (`skipOpening_of_openWithHash`);
  what is left is a prefix (`skipOpening_prefix`);
* `skipOpeningBytes`: the bytes left alone, one `dropBytesBack` (`skipOpeningBytes_eq`).
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

/-! ## The positions -/

/-- The query positions the challenges `cs` give, oldest first: each challenge up to `128 / depth`
positions of `depth` bits, `remaining` in all, as `sampleQueriesAux depth fuel remaining` draws
them. Challenges past the last one used are ignored. -/
def positionsOf (depth : ℕ) : ℕ → ℕ → List E → List ℕ
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, remaining, c :: cs =>
    if remaining = 0 then []
    else
      let n := min (128 / depth) remaining
      ((List.range n).map fun j ↦ (eToNat c >>> (j * depth)) % 2 ^ depth) ++
        positionsOf depth fuel (remaining - n) cs

/-- The positions are at most `remaining`. -/
theorem length_positionsOf_le (depth : ℕ) : ∀ (fuel remaining : ℕ) (cs : List E),
    (positionsOf depth fuel remaining cs).length ≤ remaining
  | 0, _, _ => by simp [positionsOf]
  | _ + 1, _, [] => by simp [positionsOf]
  | fuel + 1, remaining, c :: cs => by
    simp only [positionsOf]
    split
    · simp
    · have := length_positionsOf_le depth fuel (remaining - min (128 / depth) remaining) cs
      simp only [List.length_append, List.length_map, List.length_range]
      omega

/-- A position has `depth` bits. -/
theorem positionsOf_lt (depth : ℕ) : ∀ (fuel remaining : ℕ) (cs : List E),
    ∀ q ∈ positionsOf depth fuel remaining cs, q < 2 ^ depth
  | 0, _, _ => by simp [positionsOf]
  | _ + 1, _, [] => by simp [positionsOf]
  | fuel + 1, remaining, c :: cs => by
    intro q hq
    simp only [positionsOf] at hq
    split at hq
    · simp at hq
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
        exact Nat.mod_lt _ (Nat.two_pow_pos depth)
      · exact positionsOf_lt depth fuel _ cs q hq

/-! ## The siblings -/

/-- One level of an opening on its nodes' positions, ascending: the siblings read and the parents'
positions (`pairUp`, without the digests). `paired` says the first node is its predecessor's
sibling, which gives no parent. -/
def levelWalk : Bool → List ℕ → ℕ × List ℕ
  | _, [] => (0, [])
  | true, _ :: rest => levelWalk false rest
  | false, i :: rest =>
    let paired := decide (i % 2 = 0 ∧ rest.head? = some (i + 1))
    let r := levelWalk paired rest
    (if paired then r.1 else r.1 + 1, i / 2 :: r.2)

/-- The siblings an opening of `height` levels reads, from the nodes at `positions`. -/
def siblingCount : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | height + 1, positions =>
    let r := levelWalk false positions
    r.1 + siblingCount height r.2

/-- The bytes of an opening at `positions`: `row` words at each distinct position, then the
siblings. -/
def openingLength (height row : ℕ) (positions : List ℕ) : ℕ :=
  let distinct := distinctPositions positions
  8 * row * distinct.length + 32 * siblingCount height distinct

theorem levelWalk_paired {i j : ℕ} (rest : List ℕ) (h : i % 2 = 0 ∧ j = i + 1) :
    levelWalk false (i :: j :: rest) =
      ((levelWalk false rest).1, i / 2 :: (levelWalk false rest).2) := by
  have hd : decide (i % 2 = 0 ∧ (j :: rest).head? = some (i + 1)) = true := by simpa using h
  simp only [levelWalk, hd, ↓reduceIte]

theorem levelWalk_unpaired {i j : ℕ} (rest : List ℕ) (h : ¬(i % 2 = 0 ∧ j = i + 1)) :
    levelWalk false (i :: j :: rest) =
      ((levelWalk false (j :: rest)).1 + 1, i / 2 :: (levelWalk false (j :: rest)).2) := by
  have hd : decide (i % 2 = 0 ∧ (j :: rest).head? = some (i + 1)) = false := by simpa using h
  simp only [levelWalk, hd, Bool.false_eq_true, ↓reduceIte]

theorem levelWalk_le : ∀ (paired : Bool) (is : List ℕ),
    (levelWalk paired is).1 ≤ is.length ∧ (levelWalk paired is).2.length ≤ is.length
  | _, [] => by cases ‹Bool› <;> simp [levelWalk]
  | true, i :: rest => by
    have := levelWalk_le false rest
    simp only [levelWalk, List.length_cons]
    omega
  | false, i :: rest => by
    have := levelWalk_le (decide (i % 2 = 0 ∧ rest.head? = some (i + 1))) rest
    simp only [levelWalk, List.length_cons]
    split <;> omega

/-- An opening reads at most a sibling per node and level. -/
theorem siblingCount_le : ∀ (height : ℕ) (is : List ℕ), siblingCount height is ≤ height * is.length
  | 0, _ => by simp [siblingCount]
  | height + 1, is => by
    have h1 := levelWalk_le false is
    have h2 := siblingCount_le height (levelWalk false is).2
    have h3 : height * (levelWalk false is).2.length ≤ height * is.length :=
      Nat.mul_le_mul_left _ h1.2
    simp only [siblingCount, Nat.add_mul, Nat.one_mul]
    omega

/-- **An opening's bytes**: at most a row and a path a position. -/
theorem openingLength_le (height row : ℕ) (positions : List ℕ) :
    openingLength height row positions ≤ positions.length * (8 * row + 32 * height) := by
  have hd := length_distinctPositions_le positions
  have hs := siblingCount_le height (distinctPositions positions)
  have h1 : 8 * row * (distinctPositions positions).length ≤ 8 * row * positions.length :=
    Nat.mul_le_mul_left _ hd
  have h2 : height * (distinctPositions positions).length ≤ height * positions.length :=
    Nat.mul_le_mul_left _ hd
  simp only [openingLength, Nat.mul_add]
  rw [Nat.mul_comm positions.length (8 * row), Nat.mul_comm positions.length (32 * height),
    Nat.mul_assoc 32 height]
  omega

/-! ## The opening -/

/-- The bytes before the last `n`, if there are `n`. -/
def dropBytesBack (n : ℕ) (bytes : Bytes) : Option Bytes :=
  if n ≤ bytes.length then some (bytes.take (bytes.length - n)) else none

/-- **A pruned opening, unchecked**: the rows at `positions`, in their order, each `width - row`
zeros then the `row` words read at its position from the back, and the bytes before the opening's
siblings. No hash and no root: where `openWithHash` returns, these are its leaves and its rest. -/
def skipOpening (height width row : ℕ) (positions : List ℕ) (bytes : Bytes) :
    Option (List (List K) × Bytes) :=
  match readLeaves width row (distinctPositions positions) [] bytes with
  | none => none
  | some (leaves, bytes) =>
    (dropBytesBack (32 * siblingCount height (distinctPositions positions)) bytes).map fun rest ↦
      (positions.map fun q ↦ ((leaves.find? (·.1 = q)).map (·.2)).getD [], rest)

/-- The bytes before an opening at `positions`, if it is whole. -/
def skipOpeningBytes (height row : ℕ) (positions : List ℕ) (bytes : Bytes) : Option Bytes :=
  dropBytesBack (openingLength height row positions) bytes

/-! ### Bytes taken -/

theorem takeBytes_eq (n : ℕ) (bytes : Bytes) :
    takeBytes n bytes = if n ≤ bytes.length then some (bytes.take n, bytes.drop n) else none := by
  unfold takeBytes
  by_cases h : n ≤ bytes.length
  · simp only [List.length_take, Nat.min_eq_left h, h, ↓reduceIte]
  · have hne : min n bytes.length ≠ n := by omega
    simp only [List.length_take, hne, h, ↓reduceIte]

theorem dropBytesBack_append (rest pre : Bytes) :
    dropBytesBack pre.length (rest ++ pre) = some rest := by
  simp [dropBytesBack]

theorem dropBytesBack_eq_some {n : ℕ} {bytes rest : Bytes} (h : dropBytesBack n bytes = some rest) :
    ∃ pre : Bytes, pre.length = n ∧ bytes = rest ++ pre := by
  unfold dropBytesBack at h
  split_ifs at h with hn
  cases h
  exact ⟨bytes.drop (bytes.length - n), by simp; omega, (List.take_append_drop _ bytes).symm⟩

/-- Dropping from the back in two steps. -/
theorem dropBytesBack_add (a b : ℕ) (bytes : Bytes) :
    dropBytesBack (a + b) bytes = (dropBytesBack a bytes).bind (dropBytesBack b) := by
  unfold dropBytesBack
  by_cases ha : a ≤ bytes.length
  · by_cases hb : b ≤ bytes.length - a
    · have hab : a + b ≤ bytes.length := by omega
      simp only [ha, hab, ↓reduceIte, Option.bind_some, List.length_take,
        Nat.min_eq_left (Nat.sub_le _ _), hb, List.take_take, Nat.sub_sub]
      congr 2
      omega
    · have hab : ¬a + b ≤ bytes.length := by omega
      simp only [ha, hab, ↓reduceIte, Option.bind_some, List.length_take,
        Nat.min_eq_left (Nat.sub_le _ _), hb]
  · have hab : ¬a + b ≤ bytes.length := by omega
    simp only [ha, hab, ↓reduceIte, Option.bind_none]

theorem takeWords_of_le : ∀ (n : ℕ) (bytes : Bytes), 8 * n ≤ bytes.length →
    ∃ ws, takeWords n bytes = some (ws, bytes.drop (8 * n))
  | 0, bytes, _ => ⟨[], rfl⟩
  | n + 1, bytes, h => by
    have h8 : 8 ≤ bytes.length := by omega
    obtain ⟨ws, hws⟩ := takeWords_of_le n (bytes.drop 8) (by simp only [List.length_drop]; omega)
    refine ⟨K.ofLane (littleEndianLane (bytes.take 8) 0) :: ws, ?_⟩
    simp only [takeWords, takeWord, takeBytes_eq, h8, ↓reduceIte, Option.map_some, bind,
      Option.bind_some, hws, pure, List.drop_drop]
    rw [show 8 * (n + 1) = 8 + 8 * n by ring]

/-- A row is read from the back where the bytes hold it. -/
theorem takeRowBack_of_le (n : ℕ) (bytes : Bytes) (h : 8 * n ≤ bytes.length) :
    ∃ ws, takeRowBack n bytes = some (ws, bytes.take (bytes.length - 8 * n)) := by
  have hb : takeBytesBack (8 * n) bytes =
      some (bytes.drop (bytes.length - 8 * n), bytes.take (bytes.length - 8 * n)) := by
    simp [takeBytesBack, h]
  obtain ⟨ws, hws⟩ := takeWords_of_le n (bytes.drop (bytes.length - 8 * n))
    (by simp only [List.length_drop]; omega)
  refine ⟨ws, ?_⟩
  simp only [takeRowBack, hb, bind, Option.bind_some, hws, pure]

theorem readLeaves_cons (width row q : ℕ) (qs : List ℕ) (acc : List (ℕ × List K)) (bytes : Bytes) :
    readLeaves width row (q :: qs) acc bytes =
      (takeRowBack row bytes).bind fun r ↦
        readLeaves width row qs (acc ++ [(q, List.replicate (width - row) 0 ++ r.1)]) r.2 := by
  unfold readLeaves
  rw [List.foldlM_cons]
  dsimp only
  cases takeRowBack row bytes <;> rfl

/-- The leaves are read where the bytes hold a row a position. -/
theorem readLeaves_of_le {width row : ℕ} : ∀ (qs : List ℕ) (acc : List (ℕ × List K))
    (bytes : Bytes), 8 * row * qs.length ≤ bytes.length →
      ∃ leaves, readLeaves width row qs acc bytes =
        some (leaves, bytes.take (bytes.length - 8 * row * qs.length))
  | [], acc, bytes, _ => ⟨acc, by simp [readLeaves]⟩
  | q :: qs, acc, bytes, h => by
    rw [List.length_cons, Nat.mul_add, Nat.mul_one] at h
    obtain ⟨ws, hws⟩ := takeRowBack_of_le row bytes (by omega)
    obtain ⟨leaves, hl⟩ := readLeaves_of_le (width := width) (row := row) qs
      (acc ++ [(q, List.replicate (width - row) 0 ++ ws)])
      (bytes.take (bytes.length - 8 * row)) (by simp only [List.length_take]; omega)
    refine ⟨leaves, ?_⟩
    rw [readLeaves_cons, hws, Option.bind_some, hl, List.take_take, List.length_take,
      List.length_cons]
    congr 3
    rw [Nat.min_eq_left (Nat.sub_le _ _), Nat.mul_add, Nat.mul_one]
    omega

theorem skipOpeningBytes_eq (height width row : ℕ) (positions : List ℕ) (bytes : Bytes) :
    skipOpeningBytes height row positions bytes =
      (skipOpening height width row positions bytes).map (·.2) := by
  unfold skipOpeningBytes skipOpening openingLength
  dsimp only
  generalize distinctPositions positions = ds
  generalize siblingCount height ds = n
  rw [dropBytesBack_add]
  by_cases hl : 8 * row * ds.length ≤ bytes.length
  · obtain ⟨leaves, hleaves⟩ := readLeaves_of_le (width := width) ds [] bytes hl
    simp only [hleaves, dropBytesBack, hl, ↓reduceIte, Option.bind_some]
    split <;> rfl
  · rcases hr : readLeaves width row ds [] bytes with _ | ⟨leaves, rest⟩
    · simp only [dropBytesBack, hl, ↓reduceIte, Option.bind_none, Option.map_none]
    · obtain ⟨-, -, -, -, pre, hpre, rfl⟩ := readLeaves_eq_some ds hr
      exact absurd (by simp only [List.length_append]; omega) hl

/-- **What an opening leaves is a prefix of the bytes.** -/
theorem skipOpening_prefix {height width row : ℕ} {ps : List ℕ} {bytes : Bytes}
    {o : List (List K) × Bytes} (h : skipOpening height width row ps bytes = some o) :
    ∃ e, bytes = o.2 ++ e := by
  unfold skipOpening at h
  split at h
  · cases h
  · rename_i leaves b0 hl
    obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, -, -, -, p0, -, rfl⟩ := readLeaves_eq_some _ hl
    obtain ⟨p1, -, rfl⟩ := dropBytesBack_eq_some hrest
    exact ⟨p1 ++ p0, by simp⟩

theorem skipOpeningBytes_prefix {height row : ℕ} {ps : List ℕ} {bytes rest : Bytes}
    (h : skipOpeningBytes height row ps bytes = some rest) : ∃ e, bytes = rest ++ e := by
  obtain ⟨pre, -, rfl⟩ := dropBytesBack_eq_some h
  exact ⟨pre, rfl⟩

/-! ### Against the checked opening -/

private theorem beside_fst' (i : ℕ) (node s : Digest256) : (beside i node s).1 = i / 2 := by
  unfold beside; split <;> rfl

/-- **A level's pairs, on positions**: the parents and the siblings read are `levelWalk`'s. -/
theorem pairUp_levelWalk : ∀ (nodes : List (ℕ × Digest256)) (bytes : Bytes)
    {pairs : List (ℕ × Digest256 × Digest256)} {rest : Bytes},
    pairUp nodes bytes = some (pairs, rest) →
      pairs.map (·.1) = (levelWalk false (nodes.map (·.1))).2 ∧
        ∃ pre : Bytes, pre.length = 32 * (levelWalk false (nodes.map (·.1))).1 ∧
          bytes = rest ++ pre
  | [], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, [], rfl, (List.append_nil _).symm⟩
  | [(i, node)], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s, b0⟩, hs, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨pre, hl, rfl⟩ := takeDigestBack_eq_some hs
    exact ⟨by simp [levelWalk, beside_fst'], pre, by simp [levelWalk, hl], rfl⟩
  | (i, node) :: (j, next) :: tl, bytes, pairs, rest, h => by
    rw [pairUp] at h
    split at h
    · next hc =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨ps, b0⟩, hps, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hpar, pre, hl, rfl⟩ := pairUp_levelWalk tl bytes hps
      simp only [List.map_cons, levelWalk_paired _ hc]
      exact ⟨by rw [hpar], pre, hl, rfl⟩
    · next hc =>
      simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, b0⟩, hs, ⟨ps, b1⟩, hps, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨p0, hl0, rfl⟩ := takeDigestBack_eq_some hs
      obtain ⟨hpar, p1, hl1, rfl⟩ := pairUp_levelWalk ((j, next) :: tl) b0 hps
      simp only [List.map_cons, levelWalk_unpaired _ hc, beside_fst'] at hpar hl1 ⊢
      refine ⟨by rw [hpar], p1 ++ p0, ?_, by simp⟩
      rw [List.length_append, hl0, hl1]
      ring
termination_by nodes => nodes.length

section Partial

variable (H : Bytes → Option Digest256)

/-- A list hashed element by element keeps its positions. -/
private theorem map_fst_of_mapM {α β : Type} (f : α → Option (ℕ × β)) (idx : α → ℕ)
    (hf : ∀ a b, f a = some b → b.1 = idx a) : ∀ (l : List α) {l' : List (ℕ × β)},
    l.mapM f = some l' → l'.map (·.1) = l.map idx
  | [], l', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | a :: l, l', h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp [hf a b hb, map_fst_of_mapM f idx hf l hbs]

/-- **The climb reads `siblingCount` siblings.** -/
theorem climbLevelsWithHash_length : ∀ (height : ℕ) {nodes : List (ℕ × Digest256)} {bytes : Bytes}
    {levels : List (List (ℕ × Digest256 × Digest256))} {top : List (ℕ × Digest256)} {rest : Bytes},
    climbLevelsWithHash H height nodes bytes = some (some (levels, top, rest)) →
      ∃ pre : Bytes, pre.length = 32 * siblingCount height (nodes.map (·.1)) ∧ bytes = rest ++ pre
  | 0, nodes, bytes, levels, top, rest, h => by
    simp only [climbLevelsWithHash, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], rfl, (List.append_nil _).symm⟩
  | height + 1, nodes, bytes, levels, top, rest, h => by
    rw [climbLevelsWithHash] at h
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · simp [hpu, pure] at h
    · simp only [hpu, bind, Option.bind_eq_some_iff] at h
      obtain ⟨up, hup, r, hr, h⟩ := h
      rcases r with _ | ⟨levels', top', rest'⟩
      · simp [pure] at h
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hpar, p0, hl0, rfl⟩ := pairUp_levelWalk nodes bytes hpu
        have hidx : up.map (·.1) = pairs.map (·.1) := map_fst_of_mapM _ (·.1) (by
          rintro ⟨i, l, r⟩ b hb
          simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
          obtain ⟨d, -, rfl⟩ := hb
          rfl) pairs hup
        obtain ⟨p1, hl1, rfl⟩ := climbLevelsWithHash_length height hr
        refine ⟨p1 ++ p0, ?_, by simp⟩
        rw [siblingCount, List.length_append, hl0, hl1, hidx, hpar]
        ring

/-- **Where an opening is read and checked, skipping it gives its leaves and its rest.** -/
theorem skipOpening_of_openWithHash {root : Digest256} {height width row : ℕ} {ps : List ℕ}
    {bytes : Bytes} {ops : List Opening} {rest : Bytes}
    (h : openWithHash H root height width row ps bytes = some (some (ops, rest))) :
    skipOpening height width row ps bytes = some (ops.map (·.leaf), rest) := by
  rw [openWithHash_eq] at h
  rcases hl : readLeaves width row (distinctPositions ps) [] bytes with _ | ⟨leaves, b0⟩
  · simp [hl, pure] at h
  · simp only [hl, bind, Option.bind_eq_some_iff] at h
    obtain ⟨nodes, hnodes, r, hr, h⟩ := h
    rcases r with _ | ⟨levels, top, rest'⟩
    · simp [pure] at h
    · dsimp only at h
      split_ifs at h with htop
      swap
      · simp [pure] at h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hidx : nodes.map (·.1) = leaves.map (·.1) := map_fst_of_mapM _ (·.1) (by
        rintro ⟨q, leaf⟩ b hb
        simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
        obtain ⟨d, -, rfl⟩ := hb
        rfl) leaves hnodes
      obtain ⟨new, hnew, hpos, -, -⟩ := readLeaves_eq_some _ hl
      rw [List.nil_append] at hnew
      subst hnew
      obtain ⟨pre, hpre, rfl⟩ := climbLevelsWithHash_length H height hr
      rw [hidx, hpos] at hpre
      simp only [skipOpening, hl, ← hpre, dropBytesBack_append, Option.map_some, List.map_map,
        Function.comp_def]

end Partial

end LeanVM.Protocol.Compile

end
