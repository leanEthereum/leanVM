/-
  Rv64mc.Heap.Classes

  The block classes of `Rv64mc.Heap.Budget` (`slotDMax`, `blockAt`), proved from the Model's
  `is_valid_encoding_of_a_leanisa_program` (`Model.validEncodingRust`): in a valid bytecode of `n` instructions
  (`16 n` words, slot `s` at `[s n, (s + 1) n)`), slots 0 to 2 are zero, slot 3 holds one of the six one-hot opcodes,
  and slots 12 to 15 hold `0` or `1`. So a window `[lo, lo + L)` of the words has at most `blockM` nonzero words and
  at most `blockD` distinct nonzero ones, the two counts `blockAt` charges, and `blockBound`, monotone in both, is at
  most `blockAt` at the window's true counts.

  `blockMembersT` charges `d` as the number of `group_by_word`'s groups; the eight `counting_sort` passes sort the pairs
  by word (`Radix.sortPasses_sorted_word`), so the groups are exactly the distinct nonzero words
  (`groupByWord_length`). With the blocks of `chunks(16384)` as `newBound`'s windows, `Bytecode::new`'s blocks on the
  model (the outer `blocks` vector, then `block_members` over each block) stay within `outerBound k + newBound k`.

  ## Main definitions

  * `blockM`, `blockD`: `blockAt`'s two counts
  * `blocksT`, `newT`: `block_members` over each block in turn, and `Bytecode::new`'s blocks with the outer vector

  ## Main results

  * `alignSize_mono`, `blockBound_mono`: monotonicity of the bound in `m` and `d`
  * `slot_facts`: what `instructionOkRust` says of slots 0 to 3 and 12 to 15
  * `window_m_le`, `window_d_le`: a valid window's nonzero and distinct nonzero counts against `blockM`, `blockD`
  * `groupByWord_length`: `group_by_word`'s groups number the block's distinct nonzero words
  * `blockBound_le_blockAt`: the window's `blockBound`, at its true counts, is at most `blockAt`
  * `blocksT_spec`: the blocks in turn, by `blockMembersT_spec` and `blockMembersT_zero`
  * `sum_blockD_le`, `newT_spec`: the blocks' charges sum within `newBound`, and `Bytecode::new`'s blocks peak within
    `outerBound k + newBound k` given `roomBound`'s room
-/

import Rv64mc.Heap.BlockMembers

namespace Rv64mc.Heap.Classes

open Rv64mc.Heap.Llff Rv64mc.Heap.Budget Rv64mc.Heap.BlockMembers Rv64mc.Model

/-! ## Monotonicity of the bound -/

theorem alignSize_mono {x y : Nat} (h : x ≤ y) : alignSize x ≤ alignSize y := by
  unfold alignSize alignUp minSize; omega

/-- **`blockBound` is monotone in `m` and `d`** (within `np2`'s range). -/
theorem blockBound_mono {m m' d d' L : Nat} (hm : m ≤ m') (hd : d ≤ d') (hm' : m' ≤ 2 ^ 31) (hd' : d' ≤ 2 ^ 31) :
    blockBound m d L ≤ blockBound m' d' L := by
  unfold blockBound
  by_cases h0 : m = 0
  · simp [h0]
  · rw [ite_eq_right h0, ite_eq_right (by omega)]
    have h1 := cap_mono hm hm'
    have h2 := cap_mono hd hd'
    have h3 := alignSize_mono (Nat.mul_le_mul_left 8 hd)
    have h4 : max (3 * (16 * m) + 2072) 32832 ≤ max (3 * (16 * m') + 2072) 32832 := max_le_max (by omega) le_rfl
    have h5 : min (16 * m) (8 * m + 24 * d) ≤ min (16 * m') (8 * m' + 24 * d') := min_le_min (by omega) (by omega)
    clear hm' hd'
    generalize cap m = a at *
    generalize cap m' = a' at *
    generalize cap d = b at *
    generalize cap d' = b' at *
    generalize alignSize (8 * d) = c at *
    generalize alignSize (8 * d') = c' at *
    generalize max (3 * (16 * m) + 2072) 32832 = e at *
    generalize max (3 * (16 * m') + 2072) 32832 = e' at *
    generalize min (16 * m) (8 * m + 24 * d) = f at *
    generalize min (16 * m') (8 * m' + 24 * d') = f' at *
    omega

/-! ## `blockAt`'s counts -/

/-- The slots that meet the window `[lo, lo + L)`. -/
def slotsAt (n lo L : Nat) : List Nat := (List.range 16).filter fun s => s * n < lo + L ∧ lo < (s + 1) * n

/-- `blockAt`'s `m`: the words of the window's slots that may be nonzero (slot 3 and up). -/
def blockM (n lo L : Nat) : Nat := ((slotsAt n lo L).filter (3 ≤ ·)).foldl (fun a s => a + overlap n s lo L) 0

/-- `blockAt`'s `d`: the slots' distinct-value caps. -/
def blockD (n lo L : Nat) : Nat := (slotsAt n lo L).foldl (fun a s => a + slotDMax s (overlap n s lo L)) 0

theorem blockAt_eq (n lo L : Nat) :
    blockAt n lo L = blockBound (blockM n lo L) (min (blockM n lo L) (blockD n lo L)) L :=
  rfl

theorem foldl_add (f : Nat → Nat) : ∀ (l : List Nat) (a : Nat), l.foldl (fun a s => a + f s) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_add f l, List.map_cons, List.sum_cons]; omega

theorem sum_map_filter (f : Nat → Nat) (P : Nat → Bool) :
    ∀ l : List Nat, ((l.filter P).map f).sum = (l.map fun x => if P x then f x else 0).sum
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons]
    have := sum_map_filter f P l
    split_ifs with h <;> simp [h, this]

theorem sum_range_list (f : Nat → Nat) : ∀ N, ((List.range N).map f).sum = ∑ s ∈ Finset.range N, f s
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, sum_range_list f N]; simp

theorem overlap_zero {n s lo L : Nat} (h : ¬ (s * n < lo + L ∧ lo < (s + 1) * n)) : overlap n s lo L = 0 := by
  unfold overlap
  generalize s * n = a at *
  generalize (s + 1) * n = b at *
  omega

theorem slotDMax_zero (s : Nat) : slotDMax s 0 = 0 := by
  unfold slotDMax; split_ifs <;> simp

theorem blockM_eq (n lo L : Nat) :
    blockM n lo L = ∑ s ∈ Finset.range 16, if 3 ≤ s then overlap n s lo L else 0 := by
  rw [blockM, foldl_add, Nat.zero_add, slotsAt, sum_map_filter, sum_map_filter, ← sum_range_list]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  by_cases h : s * n < lo + L ∧ lo < (s + 1) * n
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, overlap_zero h, ite_self]

theorem blockD_eq (n lo L : Nat) : blockD n lo L = ∑ s ∈ Finset.range 16, slotDMax s (overlap n s lo L) := by
  rw [blockD, foldl_add, Nat.zero_add, slotsAt, sum_map_filter, ← sum_range_list]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  by_cases h : s * n < lo + L ∧ lo < (s + 1) * n
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, overlap_zero h, slotDMax_zero]

/-! ## The slots of a valid instruction -/

theorem le_one_cases {x : BitVec 64} (h : x ≤ 1) : x = 0 ∨ x = 1 := by
  rw [BitVec.le_def] at h
  rcases (by simp at h; omega : x.toNat = 0 ∨ x.toNat = 1) with h | h
  · exact .inl (BitVec.eq_of_toNat_eq (by simpa using h))
  · exact .inr (BitVec.eq_of_toNat_eq (by simpa using h))

/-- **What `instructionOkRust` says of the slots the classes use**: 0 to 2 zero, 3 one-hot below `1 << 6`, 12 to 15
zero or one. -/
theorem slot_facts {words : List (BitVec 64)} {n pc : Nat} (h : instructionOkRust words n pc = true) :
    (∀ s < 3, slotRust words n pc s = 0) ∧ (∃ op < 6, slotRust words n pc 3 = 1#64 <<< op) ∧
      ∀ s, 12 ≤ s → s < 16 → slotRust words n pc s = 0 ∨ slotRust words n pc s = 1 := by
  unfold instructionOkRust at h
  generalize slotRust words n pc = w at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨h0, h⟩ := h
  refine ⟨h0, ?_⟩
  cases hf : (List.range 6).find? (fun op ↦ w 3 == 1#64 <<< op) with
  | none => rw [hf] at h; cases h
  | some op =>
    have h3 : w 3 = 1#64 <<< op := by simpa using List.find?_some hf
    have hop : op < 6 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    refine ⟨⟨op, hop, h3⟩, fun s hs1 hs2 => ?_⟩
    rw [hf] at h
    interval_cases op <;> simp [List.range'_succ] at h <;> interval_cases s
    all_goals
      first
      | (left; simp_all; done)
      | (obtain ⟨⟨h12, h13⟩, h14⟩ := h
         first
         | exact le_one_cases h12
         | exact le_one_cases h13
         | (rcases h14 with (⟨h14, h15⟩ | ⟨h14, h15⟩) | ⟨h14, h15⟩ <;> simp [h14, h15]))

/-! ## A window of a valid bytecode -/

theorem div_eq_iff' {x n s : Nat} (hn : 0 < n) : x / n = s ↔ s * n ≤ x ∧ x < (s + 1) * n := by
  rw [← Nat.le_div_iff_mul_le hn, ← Nat.div_lt_iff_lt_mul hn]; omega

/-- A valid bytecode has `16 n` words, `n > 0`, and every instruction passes `instructionOkRust`. -/
theorem valid_shape {words : List (BitVec 64)} (hv : validEncodingRust words = true) :
    words.length = 16 * (words.length / 16) ∧ 0 < words.length / 16 ∧
      ∀ pc < words.length / 16, instructionOkRust words (words.length / 16) pc = true := by
  unfold validEncodingRust at hv
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hv
  obtain ⟨⟨⟨⟨hn0, -⟩, hlen⟩, -⟩, hall⟩ := hv
  have e : words.length >>> 4 = words.length / 16 := by rw [Nat.shiftRight_eq_div_pow]
  rw [e] at hn0 hlen hall
  rw [Nat.shiftLeft_eq] at hlen
  exact ⟨by omega, by omega, hall⟩

theorem getD_slot (words : List (BitVec 64)) {n : Nat} (i : Nat) :
    words.getD i 0 = slotRust words n (i % n) (i / n) := by
  unfold slotRust; rw [Nat.div_add_mod' i n]

/-- The window's positions in slot `s`. -/
def slotPos (n lo L s : Nat) : Finset Nat := (Finset.range L).filter fun j => (lo + j) / n = s

theorem card_slotPos {n lo L s : Nat} (hn : 0 < n) : (slotPos n lo L s).card = overlap n s lo L := by
  have : slotPos n lo L s = Finset.Ico (s * n - lo) (min L ((s + 1) * n - lo)) := by
    ext j
    simp only [slotPos, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, div_eq_iff' hn]
    generalize s * n = a; generalize (s + 1) * n = b; omega
  rw [this, Nat.card_Ico, overlap]
  generalize s * n = a; generalize (s + 1) * n = b; omega

/-- The window's nonzero positions. -/
def nzPos (words : List (BitVec 64)) (lo L : Nat) : Finset Nat :=
  (Finset.range L).filter fun j => words.getD (lo + j) 0 ≠ 0

section Window

variable {words : List (BitVec 64)} (hv : validEncodingRust words = true) {lo L : Nat}
  (hL : lo + L ≤ words.length)
include hv hL

theorem slot_lt {j : Nat} (hj : j < L) : (lo + j) / (words.length / 16) < 16 := by
  obtain ⟨hlen, hn, -⟩ := valid_shape hv
  rw [Nat.div_lt_iff_lt_mul hn]; omega

theorem word_facts {j : Nat} (hj : j < L) :
    ((lo + j) / (words.length / 16) < 3 → words.getD (lo + j) 0 = 0) ∧
      ((lo + j) / (words.length / 16) = 3 → ∃ op < 6, words.getD (lo + j) 0 = 1#64 <<< op) ∧
      (12 ≤ (lo + j) / (words.length / 16) → words.getD (lo + j) 0 = 0 ∨ words.getD (lo + j) 0 = 1) := by
  obtain ⟨-, hn, hall⟩ := valid_shape hv
  have hs := slot_lt hv hL hj
  obtain ⟨h0, h3, h12⟩ := slot_facts (hall _ (Nat.mod_lt (lo + j) hn))
  rw [getD_slot words (n := words.length / 16)]
  exact ⟨fun h => h0 _ h, fun h => by rw [h]; exact h3, fun h => h12 _ h hs⟩

/-- **A valid window has at most `blockM` nonzero words.** -/
theorem window_m_le : (nzPos words lo L).card ≤ blockM (words.length / 16) lo L := by
  have hn := (valid_shape hv).2.1
  rw [blockM_eq, ← Finset.sum_filter]
  have hsub : nzPos words lo L ⊆
      ((Finset.range 16).filter (3 ≤ ·)).biUnion (slotPos (words.length / 16) lo L) := by
    intro j hj
    simp only [nzPos, Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, slotPos]
    refine ⟨_, ⟨slot_lt hv hL hj.1, ?_⟩, hj.1, rfl⟩
    by_contra h
    exact hj.2 ((word_facts hv hL hj.1).1 (by omega))
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le (le_of_eq ?_))
  exact Finset.sum_congr rfl fun s _ => card_slotPos hn

/-- **A valid window has at most `blockD` distinct nonzero words.** -/
theorem window_d_le :
    ((nzPos words lo L).image fun j => words.getD (lo + j) 0).card ≤ blockD (words.length / 16) lo L := by
  have hn := (valid_shape hv).2.1
  rw [blockD_eq]
  set n := words.length / 16
  set w := fun j => words.getD (lo + j) 0
  have hsub : (nzPos words lo L).image w ⊆ (Finset.range 16).biUnion fun s =>
      ((slotPos n lo L s).filter fun j => w j ≠ 0).image w := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    simp only [nzPos, Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter, slotPos]
    exact ⟨_, slot_lt hv hL hj.1, j, ⟨⟨hj.1, rfl⟩, hj.2⟩, rfl⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun s hs => ?_))
  rw [Finset.mem_range] at hs
  have hov : (((slotPos n lo L s).filter fun j => w j ≠ 0).image w).card ≤ overlap n s lo L := by
    rw [← card_slotPos hn]; exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hmem : ∀ x ∈ ((slotPos n lo L s).filter fun j => w j ≠ 0).image w, ∃ j < L, (lo + j) / n = s ∧
      w j = x ∧ x ≠ 0 := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, slotPos, Finset.mem_range] at hx
    obtain ⟨j, ⟨⟨hj, hjs⟩, hw⟩, rfl⟩ := hx
    exact ⟨j, hj, hjs, rfl, hw⟩
  unfold slotDMax
  split_ifs with h1 h2 h3
  · refine le_of_eq (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun x hx => ?_))
    obtain ⟨j, hj, hjs, rfl, hx0⟩ := hmem x hx
    exact hx0 ((word_facts hv hL hj).1 (by rw [hjs]; exact h1))
  · refine le_min (le_trans (Finset.card_le_card (t := (Finset.range 6).image fun op => 1#64 <<< op) ?_)
      (Finset.card_image_le.trans (by simp))) hov
    intro x hx
    obtain ⟨j, hj, hjs, rfl, -⟩ := hmem x hx
    obtain ⟨op, hop, he⟩ := (word_facts hv hL hj).2.1 (by rw [hjs, h2])
    exact Finset.mem_image.2 ⟨op, Finset.mem_range.2 hop, he.symm⟩
  · exact hov
  · refine le_min (le_trans (Finset.card_le_card (t := {1#64}) ?_) (by simp)) hov
    intro x hx
    obtain ⟨j, hj, hjs, rfl, hx0⟩ := hmem x hx
    have hjs' : (lo + j) / (words.length / 16) = s := hjs
    rcases (word_facts hv hL hj).2.2 (by omega) with h | h
    · exact absurd h hx0
    · rw [Finset.mem_singleton]; exact h

omit hL in
/-- `blockM` is at most the window's length. -/
theorem blockM_le : blockM (words.length / 16) lo L ≤ L := by
  have hn := (valid_shape hv).2.1
  rw [blockM_eq]
  calc (∑ s ∈ Finset.range 16, if 3 ≤ s then overlap (words.length / 16) s lo L else 0)
      ≤ ∑ s ∈ Finset.range 16, (slotPos (words.length / 16) lo L s).card :=
        Finset.sum_le_sum fun s _ => by rw [card_slotPos hn]; split_ifs <;> omega
    _ = ((Finset.range 16).biUnion (slotPos (words.length / 16) lo L)).card := by
        rw [Finset.card_biUnion]
        intro s _ t _ hst
        refine Finset.disjoint_left.2 fun j hjs hjt => hst ?_
        simp only [slotPos, Finset.mem_filter] at hjs hjt
        rw [← hjs.2, ← hjt.2]
    _ ≤ (Finset.range L).card := Finset.card_le_card fun j hj => by
        obtain ⟨s, -, hj⟩ := Finset.mem_biUnion.1 hj
        exact (Finset.mem_filter.1 hj).1
    _ = L := Finset.card_range L

end Window

/-! ## The window as a list -/

theorem window_eq {words : List (BitVec 64)} {lo L : Nat} (hL : lo + L ≤ words.length) :
    (words.drop lo).take L = (List.range L).map fun j => words.getD (lo + j) 0 := by
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  have hj : j < L := by simpa using h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]; rfl

theorem countP_range_map (f : Nat → BitVec 64) : ∀ L : Nat,
    ((List.range L).map f).countP (· != 0) = ((Finset.range L).filter fun j => f j ≠ 0).card
  | 0 => rfl
  | L + 1 => by
    rw [List.range_succ, List.map_append, List.countP_append, countP_range_map f L, Finset.range_add_one,
      Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; simp; exact h
    · simp; exact not_not.1 h

theorem toFinset_range_map (f : Nat → BitVec 64) (L : Nat) :
    (((List.range L).map f).filter (· != 0)).toFinset = ((Finset.range L).filter fun j => f j ≠ 0).image f := by
  ext x
  simp only [List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h⟩; exact ⟨j, ⟨hj, h⟩, rfl⟩
  · rintro ⟨j, ⟨hj, h⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, h⟩

/-! ## The classes -/

/-- The grouping loop over pairs sorted by word: the groups' words are strictly increasing. -/
theorem groupStep_words (acc : List (BitVec 64 × List (BitVec 16))) (p : BitVec 64 × BitVec 16)
    (h1 : (acc.map Prod.fst).Pairwise fun a b => a.toNat < b.toNat) (h2 : ∀ w ∈ acc.map Prod.fst, w.toNat ≤ p.1.toNat) :
    ((groupStep acc p).map Prod.fst).Pairwise (fun a b => a.toNat < b.toNat) ∧
      ∀ w ∈ (groupStep acc p).map Prod.fst, w ∈ acc.map Prod.fst ∨ w = p.1 := by
  unfold groupStep
  cases h : acc.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.1 h]; simp
  | some lp =>
    obtain ⟨last, pos⟩ := lp
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
    dsimp only
    split_ifs with he
    · rw [List.dropLast_concat]
      simp only [List.map_append, List.map_cons, List.map_nil] at h1 ⊢
      exact ⟨h1, fun w hw => .inl hw⟩
    · simp only [List.map_append, List.map_cons, List.map_nil] at h1 h2 ⊢
      refine ⟨?_, fun w hw => ?_⟩
      · rw [List.pairwise_append]
        refine ⟨h1, by simp, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        have hle := h2 a ha
        have hne : a.toNat ≠ p.1.toNat := by
          intro e
          have hap : a = p.1 := BitVec.eq_of_toNat_eq e
          rcases List.mem_append.1 ha with ha | ha
          · have h3 := (List.pairwise_append.1 h1).2.2 a ha last (by simp)
            have h4 := h2 last (by simp)
            subst hap; omega
          · rw [List.mem_singleton] at ha; exact he (ha.symm.trans hap)
        omega
      · rcases List.mem_append.1 hw with hw | hw
        · exact .inl hw
        · exact .inr (List.mem_singleton.1 hw)

theorem groupFold_words : ∀ (ps : List (BitVec 64 × BitVec 16)) (acc : List (BitVec 64 × List (BitVec 16))),
    ps.Pairwise (fun a b => a.1.toNat ≤ b.1.toNat) → (acc.map Prod.fst).Pairwise (fun a b => a.toNat < b.toNat) →
    (∀ w ∈ acc.map Prod.fst, ∀ p ∈ ps, w.toNat ≤ p.1.toNat) →
    ((ps.foldl groupStep acc).map Prod.fst).Pairwise (fun a b => a.toNat < b.toNat)
  | [], _, _, h, _ => h
  | p :: ps, acc, hs, h1, h2 => by
    rw [List.foldl_cons]
    have hps := List.pairwise_cons.1 hs
    obtain ⟨g1, g2⟩ := groupStep_words acc p h1 fun w hw => h2 w hw p (by simp)
    refine groupFold_words ps _ hps.2 g1 fun w hw p' hp' => ?_
    rcases g2 w hw with hw | rfl
    · exact h2 w hw p' (by simp [hp'])
    · exact hps.1 p' hp'

theorem wordPairs_fst (block : List (BitVec 64)) : (wordPairs block).map Prod.fst = block.filter (· != 0) := by
  unfold wordPairs
  rw [List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 block]
  rw [List.filter_map]
  rfl

/-- **`group_by_word`'s groups are the block's distinct nonzero words**: the eight passes sort the pairs by word
(`Radix.sortPasses_sorted_word`), so the grouping loop opens one group per distinct word. -/
theorem groupByWord_length (block : List (BitVec 64)) :
    (groupByWordRust block).length = (block.filter (· != 0)).toFinset.card := by
  have hw : ((groupByWordRust block).map Prod.fst).Pairwise (fun a b => a.toNat < b.toNat) :=
    groupFold_words _ [] (Radix.sortPasses_sorted_word (wordPairs block)) (by simp) (by simp)
  have hnd : ((groupByWordRust block).map Prod.fst).Nodup := hw.imp fun h e => by rw [e] at h; omega
  rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  have hperm := ((pairsOf_groupByWord block).map Prod.fst).mem_iff (a := x)
  rw [wordPairs_fst] at hperm
  simp only [List.mem_toFinset]
  rw [← hperm]
  simp only [pairsOf, List.map_flatMap, List.mem_flatMap, List.map_map, List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _
      (foldl_groupStep_ne_nil _ [] (by simp) g (by simpa [groupByWordRust] using hg))
    exact ⟨g, hg, q, hq, rfl⟩
  · rintro ⟨g, hg, q, -, rfl⟩
    exact ⟨g, hg, rfl⟩

/-- **The classes bound `block_members`' charge**: for a window `[lo, lo + L)` of a valid bytecode (a block of
`chunks(16384)` is one, `L ≤ 16384`), `blockBound` at the window's nonzero count `m` and group count `d` is at most
`blockAt`'s. -/
theorem blockBound_le_blockAt {words : List (BitVec 64)} (hv : validEncodingRust words = true) {lo L : Nat}
    (hL : lo + L ≤ words.length) (hL31 : L ≤ 2 ^ 31) :
    blockBound (((words.drop lo).take L).countP (· != 0)) (groupByWordRust ((words.drop lo).take L)).length L ≤
      blockAt (words.length / 16) lo L := by
  have hm := window_m_le hv hL
  have hd := window_d_le hv hL
  have hML := blockM_le (lo := lo) (L := L) hv
  have hdm : (groupByWordRust ((words.drop lo).take L)).length ≤ ((words.drop lo).take L).countP (· != 0) := by
    have := length_le_sum (counts_pos ((words.drop lo).take L))
    rwa [counts_length, counts_sum] at this
  have hG := le_of_eq (groupByWord_length ((words.drop lo).take L))
  rw [window_eq hL] at hG hdm ⊢
  rw [countP_range_map] at hdm ⊢
  rw [toFinset_range_map] at hG
  rw [blockAt_eq]
  exact blockBound_mono hm (le_min (le_trans hdm hm) (le_trans hG hd)) (by omega)
    (le_trans (min_le_left _ _) (by omega))

/-! ## `Bytecode::new`'s loop over the blocks -/

/-- `block_members` over each block in turn, from hole list `l`: the final list and the highest top reached. -/
def blocksT : List (List (BitVec 64)) → HoleList → Option (HoleList × Nat)
  | [], l => some (l, l.hi)
  | b :: bs, l => do
    let (l₁, _, pk) ← blockMembersT b l
    let (l', m) ← blocksT bs l₁
    pure (l', max pk m)

/-- A block's charge: `blockBound` at its nonzero count, group count and length. -/
def blockD' (b : List (BitVec 64)) : Nat := blockBound (b.countP (· != 0)) (groupByWordRust b).length b.length

theorem zeroPeak_mono {L L' : Nat} (h : L ≤ L') : zeroPeak L ≤ zeroPeak L' := by
  unfold zeroPeak; omega

/-- **The blocks in turn**: from any canonical state whose top and bottom are at most `τ`, blocks of at most `Lm`
words each succeed given `τ + Σ D + zeroPeak Lm + 16 Lm + 2144 + minSize` bytes of heap (`D` each block's
`blockBound`); the top stays at most `τ + Σ D + zeroPeak Lm`, ends at most `τ + Σ D`, every block in use at entry
survives, and every block left in use ends at most `τ + Σ D`. -/
theorem blocksT_spec {Lm : Nat} (hLm : Lm ≤ 2 ^ 31) : ∀ (bs : List (List (BitVec 64))) (l : HoleList)
    (live : List Hole) (τ : Nat), (∀ b ∈ bs, b.length ≤ Lm) → Canon l live → l.hi ≤ τ → l.bottom ≤ τ →
    τ + (bs.map blockD').sum + zeroPeak Lm + 16 * Lm + 2144 + minSize ≤ l.top →
    ∃ l' pk live', blocksT bs l = some (l', pk) ∧ pk ≤ τ + (bs.map blockD').sum + zeroPeak Lm ∧
      l'.hi ≤ τ + (bs.map blockD').sum ∧ Canon l' live' ∧ (∀ b ∈ live, b ∈ live') ∧
      (∀ b ∈ live', b ∉ live → b.stop ≤ τ + (bs.map blockD').sum) ∧ l'.bottom ≤ τ + (bs.map blockD').sum ∧
      l'.top = l.top
  | [], l, live, τ, _, hc, hhi, hbot, _ =>
    ⟨l, l.hi, live, rfl, by simp only [List.map_nil, List.sum_nil]; omega, by simpa using hhi, hc,
      fun _ h => h, fun _ h h' => absurd h h', by simpa using hbot, rfl⟩
  | b :: bs, l, live, τ, hlen, hc, hhi, hbot, hroom => by
    simp only [List.map_cons, List.sum_cons] at hroom ⊢
    have hb := hlen b (by simp)
    have hbs : ∀ b ∈ bs, b.length ≤ Lm := fun b' h => hlen b' (by simp [h])
    have hz := zeroPeak_mono hb
    have hmL : b.countP (· != 0) ≤ b.length := List.countP_le_length
    by_cases hm0 : b.countP (· != 0) = 0
    · have hD : blockD' b = 0 := by unfold blockD' blockBound; rw [hm0]; rfl
      rw [hD, Nat.zero_add] at hroom ⊢
      obtain ⟨l₁, env₁, pk₁, hr, hpk, hhi₁, hc₁, -, hb₁, ht₁⟩ :=
        blockMembersT_zero hm0 hc hhi hbot (by omega)
      obtain ⟨l', pk, live', hr', hpk', hhi', hc', hkeep, hnew, hbot', ht'⟩ :=
        blocksT_spec hLm bs l₁ live τ hbs hc₁ hhi₁ (by rw [hb₁]; exact hbot) (by rw [ht₁]; omega)
      refine ⟨l', max pk₁ pk, live', ?_, max_le (by omega) (by omega), hhi', hc', hkeep, hnew, hbot',
        by rw [ht', ht₁]⟩
      simp only [blocksT, hr, hr', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · have hD : blockD' b + 16 * b.countP (· != 0) ≤ blockD' b + 16 * Lm := by omega
      obtain ⟨l₁, env₁, pk₁, live₁, hr, hpk, hhi₁, hc₁, hkeep₁, hnew₁, hbot₁, ht₁⟩ :=
        blockMembersT_spec (block := b) (by omega) (le_trans hb hLm) hc hhi hbot (by
          have hDe : blockD' b = blockBound (b.countP (· != 0)) (groupByWordRust b).length b.length := rfl
          omega)
      obtain ⟨l', pk, live', hr', hpk', hhi', hc', hkeep, hnew, hbot', ht'⟩ :=
        blocksT_spec hLm bs l₁ live₁ (τ + blockD' b) hbs hc₁ hhi₁ hbot₁ (by rw [ht₁]; omega)
      refine ⟨l', max pk₁ pk, live', ?_, max_le (by unfold blockD'; omega) (by omega), by omega, hc',
        fun c h => hkeep c (hkeep₁ c h), fun c h h' => ?_, by omega, by rw [ht', ht₁]⟩
      · simp only [blocksT, hr, hr', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      · by_cases h₁ : c ∈ live₁
        · have := hnew₁ c h₁ h'; unfold blockD' at this ⊢; omega
        · have := hnew c h h₁; omega

/-! ## `Bytecode::new` over every block -/

theorem chunksW_eq' {α : Type} (S : ℕ) (hS : 0 < S) :
    ∀ (A : ℕ) (l : List α), l.length = A * S → chunksW S l = (List.range A).map fun b ↦ (l.drop (b * S)).take S
  | 0, l, h => by
    rw [chunksW, dite_eq_left (Or.inl (List.length_eq_zero_iff.mp (by simpa using h)))]
    rfl
  | A + 1, l, h => by
    have hne : l ≠ [] := by
      rintro rfl
      simp only [List.length_nil] at h
      have : 0 < (A + 1) * S := Nat.mul_pos (by omega) hS
      omega
    rw [chunksW, dite_eq_right fun h' ↦ h'.elim hne (by omega), chunksW_eq' S hS A (l.drop S) (by
      rw [List.length_drop, h, Nat.succ_mul]; omega), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, zero_mul, List.drop_zero]
    congr 1
    refine List.map_congr_left fun b _ ↦ ?_
    simp only [Function.comp_apply, List.drop_drop]
    congr 2
    rw [Nat.succ_mul]
    omega

/-- The blocks of a valid bytecode of `16 * 2^k` words as `newBound`'s windows. -/
theorem chunks_eq {words : List (BitVec 64)} {k : Nat} (hlen : words.length = 16 * 2 ^ k) :
    chunksW 16384 words = (List.range (nBlocks k)).map fun b ↦ (words.drop (b * blockLen k)).take (blockLen k) := by
  by_cases hk : 16 * 2 ^ k ≤ 16384
  · have hb : blockLen k = 16 * 2 ^ k := by unfold blockLen; omega
    have hn : nBlocks k = 1 := by unfold nBlocks; rw [hb]; exact Nat.div_self (by positivity)
    rw [hn, hb, chunksW_single _ _ (fun e ↦ by simp [e] at hlen) (by omega)]
    simp [← hlen]
  · have hb : blockLen k = 16384 := by unfold blockLen; omega
    have h1024 : 1024 ∣ 2 ^ k := by
      have : 10 ≤ k := by
        by_contra h
        have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact ⟨2 ^ (k - 10), by rw [show (1024 : Nat) = 2 ^ 10 by rfl, ← pow_add]; congr 1; omega⟩
    have hn : nBlocks k * 16384 = words.length := by
      unfold nBlocks; rw [hb, hlen]; obtain ⟨c, hc⟩ := h1024; rw [hc]
      rw [show 16 * (1024 * c) = c * 16384 by ring, Nat.mul_div_cancel _ (by norm_num)]
    rw [hb]
    exact chunksW_eq' 16384 (by norm_num) _ _ hn.symm

/-- **The blocks' charges are `newBound`'s**: for a valid bytecode of `16 * 2^k` words, the sum of the blocks'
`blockBound`s is at most `newBound k` less the zero block's peak. -/
theorem sum_blockD_le {words : List (BitVec 64)} (hv : validEncodingRust words = true) {k : Nat}
    (hlen : words.length = 16 * 2 ^ k) :
    ((chunksW 16384 words).map blockD').sum + zeroPeak (blockLen k) ≤ newBound k := by
  have hn16 : words.length / 16 = 2 ^ k := by omega
  have hBL : blockLen k ≤ 16384 := min_le_left _ _
  have hcov : nBlocks k * blockLen k ≤ words.length := by
    rw [hlen]; exact Nat.div_mul_le_self _ _
  unfold newBound
  rw [foldl_add, Nat.zero_add, chunks_eq hlen, List.map_map]
  refine Nat.add_le_add_right (List.sum_le_sum fun b hb => ?_) _
  rw [List.mem_range] at hb
  have hlo : b * blockLen k + blockLen k ≤ words.length := by
    have : (b + 1) * blockLen k ≤ nBlocks k * blockLen k := Nat.mul_le_mul_right _ hb
    rw [Nat.succ_mul] at this; omega
  have hL : ((words.drop (b * blockLen k)).take (blockLen k)).length = blockLen k := by
    simp only [List.length_take, List.length_drop]; omega
  have := blockBound_le_blockAt hv hlo (le_trans hBL (by norm_num))
  rw [hn16] at this
  simp only [Function.comp_apply, blockD', hL]
  exact this

/-- `Bytecode::new`'s blocks on the model: the outer `blocks` vector (`chunks` is `TrustedLen`, so one exact
allocation of 24 bytes a block, live to the end), then `block_members` over each block in turn. -/
def newT (words : List (BitVec 64)) (l : HoleList) : Option (HoleList × Nat) := do
  let (_, _, l₁) ← l.allocate (24 * (chunksW 16384 words).length) 8
  let (l', pk) ← blocksT (chunksW 16384 words) l₁
  pure (l', max l₁.hi pk)

/-- **`Bytecode::new`'s blocks stay within `newBound`**: for a valid bytecode of `16 * 2^k` words, from any canonical
state whose top and bottom are at most `τ`, with `roomBound`'s room above `τ + outerBound k + newBound k`, the trace
succeeds and its top stays at most `τ + outerBound k + newBound k`. -/
theorem newT_spec {words : List (BitVec 64)} (hv : validEncodingRust words = true) {k : Nat}
    (hlen : words.length = 16 * 2 ^ k) {l : HoleList} {live : List Hole} {τ : Nat} (hc : Canon l live)
    (hhi : l.hi ≤ τ) (hbot : l.bottom ≤ τ)
    (hroom : τ + outerBound k + newBound k + 16 * blockLen k + 2144 + minSize ≤ l.top) :
    ∃ l' pk, newT words l = some (l', pk) ∧ pk ≤ τ + outerBound k + newBound k := by
  have hsum := sum_blockD_le hv hlen
  have hnb : (chunksW 16384 words).length = nBlocks k := by rw [chunks_eq hlen, List.length_map, List.length_range]
  have hBL : blockLen k ≤ 16384 := min_le_left _ _
  have hO : alignSize (24 * (chunksW 16384 words).length) = outerBound k := by rw [hnb]; rfl
  have hO16 := (alignSize_spec (24 * (chunksW 16384 words).length)).1
  rw [hO] at hO16
  obtain ⟨⟨p, t, l₁⟩, ha⟩ := hc.alloc_ok (size := 24 * (chunksW 16384 words).length) (dvd_refl 8)
    (by rw [hO]; simp only [minSize] at *; omega)
  obtain ⟨ht, hb₁, ht₁, -⟩ := hc.alloc_spec (dvd_refl 8) ha
  have hc₁ := allocate_canon l l₁ live _ 8 p t hc (pow_of_dvd_eight (dvd_refl 8)) ha
  have h₁ := hc.alloc_hi (dvd_refl 8) ha
  rw [ht, hO] at h₁ hc₁
  have hlenB : ∀ b ∈ chunksW 16384 words, b.length ≤ blockLen k := by
    intro b hb
    rw [chunks_eq hlen, List.mem_map] at hb
    obtain ⟨i, -, rfl⟩ := hb
    simp only [List.length_take]; exact min_le_left _ _
  obtain ⟨l', pk, -, hr, hpk, -⟩ := blocksT_spec (le_trans hBL (by norm_num)) (chunksW 16384 words) l₁ _
    (τ + outerBound k) hlenB hc₁ (by omega) (by rw [hb₁]; omega) (by rw [ht₁]; omega)
  refine ⟨l', max l₁.hi pk, ?_, max_le (by omega) (by omega)⟩
  simp only [newT, ha, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ## Axioms -/

/-- info: 'Rv64mc.Heap.Classes.blockBound_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blockBound_mono

/-- info: 'Rv64mc.Heap.Classes.window_m_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms window_m_le

/-- info: 'Rv64mc.Heap.Classes.window_d_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms window_d_le

/-- info: 'Rv64mc.Heap.Classes.groupByWord_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms groupByWord_length

/-- info: 'Rv64mc.Heap.Classes.blocksT_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blocksT_spec

/-- info: 'Rv64mc.Heap.Classes.newT_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms newT_spec

/-- info: 'Rv64mc.Heap.Classes.blockBound_le_blockAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blockBound_le_blockAt

end Rv64mc.Heap.Classes
