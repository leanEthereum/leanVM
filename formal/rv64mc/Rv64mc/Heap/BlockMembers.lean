/-
  Rv64mc.Heap.BlockMembers

  `block_members`' allocation trace (`crates/verifier/src/bytecode.rs`) on `linked_list_allocator`'s model, and the
  composition theorem: its top stays within `blockBound m d L` (`Rv64mc.Heap.Budget`) above the entry top.

  **The trace** (`membersOps cs L`, `campaign/faithful/heap-framework.md` 3.1, items 1 to 7 in order), for a block of
  `L` words whose groups have the position counts `cs` (in `group_by_word`'s order), `m = cs.sum`, `d = cs.length`:

  1. the `Filter` collect of the `(u64, u16)` pairs (key `kPairs`): `SpecFromIterNested` takes the first item, then
     `with_capacity(max 4 (lower + 1))` with `Filter`'s `lower = 0`, then `extend_desugared` reserves one at a time,
     so capacities 4, 8, ... of 16 bytes, each growth `GlobalAlloc`'s default `realloc` (`pushOps`);
  2. the eight `counting_sort` passes (`Op.sort`, `sortLoop`: `starts` of 2056 bytes, the `to_vec` copy of `16m`);
  3. the grouping loop (`groupOps`): per new value, `vec![position]` (a `Box<[u16; 1]>`: 2 bytes at alignment 2), then
     `members.push` (32-byte elements, `RawVec::grow_one`: capacities 4, 8, ...); per repeated value,
     `at.push(position)` (`grow_one` on 2-byte elements: from capacity 1 to `max 4 2 = 4`, then doubling; `RawVec`'s
     minimum non-zero capacity is 4 for elements of 2 to 1024 bytes);
  4. the drop of `pairs` (the loop's `IntoIter`);
  5. `order`, `(0..d).collect()` (`TrustedLen`, exact: `8d`); the second `counting_sort`'s `starts` (`8 (L + 2)`) and
     `sorted` (`to_vec`, `8d`), then `starts` dropped; the result, `Map<IntoIter<usize>, _>` collected (`TrustedLen`;
     in-place collection does not apply, the 32-byte items being larger than the 8-byte source's), `32d` exact;
     `std::mem::take` moves each position vector into the result and leaves an empty `Vec` (no allocation);
  6. the drops: `sorted` (the result's source `IntoIter`), then at the end of the scope the first `order` (shadowed,
     not dropped, by the second) and `members` (whose taken vectors own nothing).

  A zero-sized request is not made (`allocV`): an empty `Vec` owns no allocation. Keys: `kPairs`, `kStarts`,
  `kMembers`, `kOrder`, `kSorted`, `kResult`, and `kPos i` for the `i`-th group's position vector.

  **Departures from the Rust.** The model works on `HoleList` (`LHeap.used` is not tracked) and frees a block with its
  aligned size, which is `LHeap.dealloc`'s `alignSize` of the layout's size. The counts `cs` are the Model's
  `groupByWordRust` (`counts`); that its groups are the block's distinct nonzero words is not used here
  (`Classes.groupByWord_length` proves it from the radix sort, `BlockMembers.Radix`).

  ## Main definitions

  * `newCap`, `pushOps`, `groupOps`, `allocV`, `membersOps`: the trace
  * `counts`, `blockMembersT`: the trace of a block's words

  ## Main results

  * `posOps_cost`: a position vector of `c` positions allocates at most `min (16c) (8c + 24)` bytes in all
  * `membersGrow_cost`: `members` (and any vector of 32-byte elements) at most `64 cap(d) - 128`
  * `membersOps_cost`: the trace's charge is at most `blockBound m d L`
  * `membersOps_spec`: the composition theorem for `m ≥ 1`
  * `membersOps_zero`: for `m = 0`, peak `zeroPeak L`, drift `0`, the blocks in use unchanged
  * `blockMembersT_spec`, `blockMembersT_zero`: the same for a block's words
-/

import Rv64mc.Heap.BlockMembers.Run
import Rv64mc.Heap.BlockMembers.Radix
import Rv64mc.Heap.Budget
import Rv64mc.Model.Bytecode

namespace Rv64mc.Heap.BlockMembers

open Rv64mc.Heap.Llff Rv64mc.Heap.Budget

/-! ## `np2` and `cap` -/

/-- A `Vec`'s capacity after growth from empty: `4 * 2^j`. -/
def IsCap (c : Nat) : Prop := ∃ j, c = 4 * 2 ^ j

theorem pow_double {i j : Nat} (h : 2 ^ i < 2 ^ j) : 2 * 2 ^ i ≤ 2 ^ j := by
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h
  rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) this

theorem go_pow (x : Nat) : ∀ f c, (∃ j, c = 2 ^ j) → ∃ j, np2.go x f c = 2 ^ j
  | 0, _, h => h
  | f + 1, c, ⟨j, hj⟩ => by
    unfold np2.go
    split_ifs
    · exact go_pow x f (2 * c) ⟨j + 1, by rw [hj, pow_succ']⟩
    · exact ⟨j, hj⟩

theorem go_ge (x : Nat) : ∀ f c, x ≤ c * 2 ^ f → x ≤ np2.go x f c
  | 0, c, h => by simpa [np2.go] using h
  | f + 1, c, h => by
    unfold np2.go
    split_ifs with hc
    · exact go_ge x f (2 * c) (by rw [pow_succ] at h; linarith)
    · omega

theorem go_le (x : Nat) : ∀ f c p, (∃ i, c = 2 ^ i) → (∃ j, p = 2 ^ j) → c ≤ p → x ≤ p → np2.go x f c ≤ p
  | 0, _, _, _, _, h, _ => h
  | f + 1, c, p, ⟨i, hi⟩, ⟨j, hj⟩, hcp, hxp => by
    unfold np2.go
    split_ifs with hc
    · exact go_le x f (2 * c) p ⟨i + 1, by rw [hi, pow_succ']⟩ ⟨j, hj⟩
        (by subst hi hj; exact pow_double (by omega)) hxp
    · exact hcp

theorem np2_spec {x : Nat} (hx : x ≤ 2 ^ 31) : (∃ j, np2 x = 2 ^ j) ∧ x ≤ np2 x :=
  ⟨go_pow x 31 1 ⟨0, rfl⟩, go_ge x 31 1 (by simpa using hx)⟩

theorem np2_mono {x y : Nat} (hxy : x ≤ y) (hy : y ≤ 2 ^ 31) : np2 x ≤ np2 y := by
  obtain ⟨⟨j, hj⟩, hy'⟩ := np2_spec hy
  exact go_le x 31 1 (np2 y) ⟨0, rfl⟩ ⟨j, hj⟩ (by rw [hj]; exact Nat.one_le_two_pow) (le_trans hxy hy')

theorem cap_spec {x : Nat} (hx : x ≤ 2 ^ 31) : IsCap (cap x) ∧ x ≤ cap x := by
  obtain ⟨⟨j, hj⟩, hx'⟩ := np2_spec hx
  refine ⟨?_, le_trans hx' (le_max_right _ _)⟩
  unfold cap; rw [hj]
  by_cases h : 2 ≤ j
  · refine ⟨j - 2, ?_⟩
    have : 2 ^ j = 4 * 2 ^ (j - 2) := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← pow_add, Nat.add_sub_cancel' h]
    rw [this]; exact max_eq_right (by have := Nat.one_le_two_pow (n := j - 2); omega)
  · refine ⟨0, ?_⟩
    have : 2 ^ j ≤ 2 := by
      calc 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 := rfl
    simp only [pow_zero, mul_one]; exact max_eq_left (by omega)

theorem cap_mono {x y : Nat} (hxy : x ≤ y) (hy : y ≤ 2 ^ 31) : cap x ≤ cap y :=
  max_le_max (le_refl 4) (np2_mono hxy hy)

/-! ## Vector growth -/

/-- `RawVec::grow_amortized` by one from capacity `c`: `max (min_non_zero_cap) (max (2c) (c + 1))`, with the minimum
non-zero capacity 4 of every element size the trace grows (2, 16 and 32 bytes). -/
def newCap (c : Nat) : Nat := max 4 (2 * c)

theorem alignSize_of {x : Nat} (h16 : 16 ≤ x) (h8 : 8 ∣ x) : alignSize x = x := by
  unfold alignSize alignUp minSize; omega

theorem isCap_four {c : Nat} (h : IsCap c) : 4 ≤ c := by
  obtain ⟨j, rfl⟩ := h; have := Nat.one_le_two_pow (n := j); omega

/-- One growth below the final capacity `P`. -/
theorem grow_step {c P : Nat} (hP : IsCap P) (hc : c = 0 ∨ IsCap c) (hlt : c < P) :
    newCap c ≤ P ∧ IsCap (newCap c) ∧ newCap c = (if c = 0 then 4 else 2 * c) := by
  obtain ⟨J, rfl⟩ := hP
  rcases hc with rfl | ⟨i, rfl⟩
  · refine ⟨?_, ⟨0, rfl⟩, rfl⟩
    have := Nat.one_le_two_pow (n := J); unfold newCap; omega
  · have h1 := pow_double (i := i) (j := J) (by omega)
    have h2 := Nat.one_le_two_pow (n := i)
    have hn : newCap (4 * 2 ^ i) = 4 * 2 ^ (i + 1) := by unfold newCap; rw [pow_succ]; omega
    refine ⟨by rw [hn, pow_succ]; omega, ⟨i + 1, hn⟩, by rw [hn, pow_succ]; simp; omega⟩

theorem newCap_le {c P : Nat} (hP : IsCap P) (hc : c = 0 ∨ IsCap c) (hcP : c ≤ P) : newCap c ≤ 2 * P := by
  have := isCap_four hP
  rcases hc with rfl | hc
  · unfold newCap; omega
  · have := isCap_four hc; unfold newCap; omega

/-- Pushing `n` elements of `esz` bytes onto a `Vec` of length `len` and capacity `c` (key `k`). -/
def pushOps (k esz align : Nat) : Nat → Nat → Nat → List Op
  | _, _, 0 => []
  | len, c, n + 1 =>
    if len = c then .grow k (esz * newCap c) align :: pushOps k esz align (len + 1) (newCap c) n
    else pushOps k esz align (len + 1) c n

/-- The operations that are neither a sort nor ill-aligned. -/
def Op.Plain : Op → Prop
  | .alloc _ _ a => a ∣ 8
  | .grow _ _ a => a ∣ 8
  | .free _ => True
  | .sort _ _ => False

theorem Op.Plain.ok {o : Op} (h : o.Plain) : o.Ok := by
  cases o <;> simp_all [Op.Plain, Op.Ok]

theorem Op.Plain.not_sort {o : Op} (h : o.Plain) (k S : Nat) : o ≠ .sort k S := by
  rintro rfl; exact h

theorem pushOps_plain {k esz align : Nat} (hal : align ∣ 8) :
    ∀ n len c, ∀ o ∈ pushOps k esz align len c n, o.Plain
  | 0, _, _, o, ho => by simp [pushOps] at ho
  | n + 1, len, c, o, ho => by
    unfold pushOps at ho
    split_ifs at ho
    · rcases List.mem_cons.1 ho with rfl | ho
      · exact hal
      · exact pushOps_plain hal n _ _ o ho
    · exact pushOps_plain hal n _ _ o ho

/-- **A vector's growth from empty** to the final capacity `P` (`IsCap`): `esz (2P - 4)` bytes in all, here as
`cost + esz newCap c ≤ 2 esz P` from any length `len ≤ c` on the way. -/
theorem pushOps_cost {k esz align P : Nat} (h8 : 8 ∣ esz) (h0 : 0 < esz) (hP : IsCap P) :
    ∀ n len c, (c = 0 ∨ IsCap c) → len ≤ c → len + n ≤ P → c ≤ P →
      cost (pushOps k esz align len c n) + esz * newCap c ≤ esz * (2 * P)
  | 0, len, c, hc, _, _, hcP => by
    simp only [pushOps, cost_nil, Nat.zero_add]
    exact Nat.mul_le_mul_left _ (newCap_le hP hc hcP)
  | n + 1, len, c, hc, hlc, hn, hcP => by
    unfold pushOps
    split_ifs with he
    · subst he
      obtain ⟨h1, h2, -⟩ := grow_step hP hc (by omega)
      have h4 := isCap_four h2
      have hlt : len + 1 ≤ newCap len := by unfold newCap; omega
      have hn2 : newCap (newCap len) = 2 * newCap len := by unfold newCap at h4 ⊢; omega
      have ih := pushOps_cost (k := k) (align := align) h8 h0 hP n (len + 1) (newCap len) (.inr h2) hlt (by omega) h1
      have hal : alignSize (esz * newCap len) = esz * newCap len :=
        alignSize_of (by have := Nat.le_of_dvd h0 h8; nlinarith) (Nat.dvd_trans h8 (Nat.dvd_mul_right _ _))
      rw [cost_cons]; simp only [Op.cost, hal]
      have e : esz * (2 * newCap len) = 2 * (esz * newCap len) := by ring
      rw [hn2, e] at ih
      omega
    · exact pushOps_cost h8 h0 hP n (len + 1) c hc (by omega) (by omega) hcP

/-- The charge of a position vector's state: `16` at capacity 1, `4c + 16` from capacity 4. -/
def tcap (c : Nat) : Nat := if c = 1 then 16 else 4 * c + 16

theorem posPush_cost {k : Nat} : ∀ n len c, (c = 1 ∨ (4 ≤ c ∧ 2 ∣ c)) → 1 ≤ len → len ≤ c →
    tcap c ≤ 16 * len → tcap c ≤ 8 * len + 24 →
    tcap c + cost (pushOps k 2 2 len c n) ≤ 16 * (len + n) ∧ tcap c + cost (pushOps k 2 2 len c n) ≤ 8 * (len + n) + 24
  | 0, len, c, _, _, _, h1, h2 => by simp only [pushOps, cost_nil]; omega
  | n + 1, len, c, hc, h1, hlc, h16, h24 => by
    unfold pushOps
    split_ifs with he
    · subst he
      rw [cost_cons]; simp only [Op.cost]
      rcases hc with rfl | ⟨h4, h2⟩
      · have hn : newCap 1 = 4 := rfl
        have ha : alignSize (2 * 4) = 16 := by decide
        have t1 : tcap 1 = 16 := rfl
        have t4 : tcap 4 = 32 := rfl
        have e : (1 + 1 : Nat) = 2 := rfl
        have := posPush_cost (k := k) n 2 4 (.inr ⟨le_refl _, by norm_num⟩) (by omega) (by omega) (by decide)
          (by decide)
        rw [hn, ha, t1, e]; rw [t4] at this; omega
      · have hn : newCap len = 2 * len := by unfold newCap; omega
        have ha : alignSize (2 * (2 * len)) = 4 * len := by
          rw [show 2 * (2 * len) = 4 * len by ring]; exact alignSize_of (by omega) (by omega)
        have ht : tcap len = 4 * len + 16 := by unfold tcap; rw [ite_eq_right (by omega)]
        have ht' : tcap (2 * len) = 8 * len + 16 := by unfold tcap; rw [ite_eq_right (by omega)]; ring
        have := posPush_cost (k := k) n (len + 1) (2 * len) (.inr ⟨by omega, by omega⟩) (by omega) (by omega)
          (by omega) (by omega)
        rw [hn, ha, ht]; rw [ht'] at this; omega
    · have := posPush_cost (k := k) n (len + 1) c hc (by omega) (by omega) (by omega) (by omega)
      omega

/-- A group's position vector: `vec![position]`, then its other positions pushed. -/
def posOps (k c : Nat) : List Op := .alloc k 2 2 :: pushOps k 2 2 1 1 (c - 1)

/-- `min (16c) (8c + 24)`. -/
def posB (c : Nat) : Nat := min (16 * c) (8 * c + 24)

/-- **A position vector of `c` positions allocates at most `min (16c) (8c + 24)` bytes in all.** -/
theorem posOps_cost (k : Nat) {c : Nat} (hc : 1 ≤ c) : cost (posOps k c) ≤ posB c := by
  have := posPush_cost (k := k) (c - 1) 1 1 (.inl rfl) le_rfl le_rfl (by decide) (by decide)
  have ha : alignSize 2 = 16 := by decide
  rw [posOps, cost_cons]; simp only [Op.cost, ha, tcap, ite_eq_left] at this ⊢
  unfold posB; omega

/-- The key of the pairs' buffer. -/
def kPairs : Nat := 0
/-- The key of a `counting_sort`'s `starts`. -/
def kStarts : Nat := 1
/-- The key of `members`. -/
def kMembers : Nat := 2
/-- The key of the first `order`. -/
def kOrder : Nat := 3
/-- The key of the second `counting_sort`'s `sorted` (the second `order`). -/
def kSorted : Nat := 4
/-- The key of the result. -/
def kResult : Nat := 5
/-- The key of the `i`-th group's position vector. -/
def kPos (i : Nat) : Nat := 6 + i

/-- `group_by_word`'s grouping loop from group `i`, `members` at capacity `cm`: per group, `vec![position]`, the
push onto `members`, then the group's other positions. -/
def groupOps : Nat → Nat → List Nat → List Op
  | _, _, [] => []
  | i, cm, c :: cs =>
    .alloc (kPos i) 2 2 :: ((if i = cm then [.grow kMembers (32 * newCap cm) 8] else []) ++
      (pushOps (kPos i) 2 2 1 1 (c - 1) ++ groupOps (i + 1) (if i = cm then newCap cm else cm) cs))

theorem groupOps_plain : ∀ (cs : List Nat) i cm, ∀ o ∈ groupOps i cm cs, o.Plain
  | [], _, _, o, ho => by simp [groupOps] at ho
  | c :: cs, i, cm, o, ho => by
    simp only [groupOps, List.mem_cons, List.mem_append] at ho
    rcases ho with rfl | (ho | ho | ho)
    · show (2 : Nat) ∣ 8; norm_num
    · split_ifs at ho
      · simp only [List.mem_singleton] at ho; subst ho; show (8 : Nat) ∣ 8; exact dvd_refl 8
      · simp at ho
    · exact pushOps_plain (by norm_num) _ _ _ o ho
    · exact groupOps_plain cs _ _ o ho

theorem posB_sum : ∀ cs : List Nat, (cs.map posB).sum ≤ 16 * cs.sum ∧ (cs.map posB).sum ≤ 8 * cs.sum + 24 * cs.length
  | [] => by simp
  | c :: cs => by
    have := posB_sum cs
    simp only [List.map_cons, List.sum_cons, List.length_cons, posB] at this ⊢; omega

/-- **The grouping loop's charge**: `members`' growth (`64 P - 128` to capacity `P`) and the position vectors. -/
theorem groupOps_cost {P : Nat} (hP : IsCap P) : ∀ (cs : List Nat) i cm, (cm = 0 ∨ IsCap cm) → i ≤ cm →
    i + cs.length ≤ P → cm ≤ P → (∀ c ∈ cs, 1 ≤ c) →
    cost (groupOps i cm cs) + 32 * newCap cm ≤ 64 * P + (cs.map posB).sum
  | [], i, cm, hc, _, _, hcP, _ => by
    simp only [groupOps, cost_nil, List.map_nil, List.sum_nil]
    have := newCap_le hP hc hcP; omega
  | c :: cs, i, cm, hc, hic, hn, hcP, hpos => by
    have hp := posOps_cost (kPos i) (hpos c (by simp))
    have hpd : cost (posOps (kPos i) c) = 16 + cost (pushOps (kPos i) 2 2 1 1 (c - 1)) := by
      rw [posOps, cost_cons]; rfl
    simp only [List.length_cons] at hn
    simp only [groupOps, cost_cons, cost_append, List.map_cons, List.sum_cons]
    have ha : Op.cost (.alloc (kPos i) 2 2) = 16 := by show alignSize 2 = 16; decide
    rw [ha]
    split_ifs with he
    · subst he
      obtain ⟨h1, h2, -⟩ := grow_step hP hc (by omega)
      have h4 := isCap_four h2
      have hg : cost [Op.grow kMembers (32 * newCap i) 8] = 32 * newCap i := by
        simp only [cost_cons, cost_nil, Op.cost, Nat.add_zero]; rw [alignSize_of (by omega) (by omega)]
      have ih := groupOps_cost hP cs (i + 1) (newCap i) (.inr h2) (by unfold newCap; omega) (by omega) h1
        fun c hc => hpos c (by simp [hc])
      have hn2 : newCap (newCap i) = 2 * newCap i := by unfold newCap; omega
      rw [hn2] at ih
      rw [hg]; omega
    · have ih := groupOps_cost hP cs (i + 1) cm hc (by omega) (by omega) hcP fun c hc => hpos c (by simp [hc])
      simp only [cost_nil]; omega

/-- A `Vec` of `n` bytes allocated exactly; none when `n = 0` (an empty `Vec` owns no allocation). -/
def allocV (k n align : Nat) : List Op := if n = 0 then [] else [.alloc k n align]

theorem allocV_cost (k n align : Nat) : cost (allocV k n align) ≤ alignSize n := by
  unfold allocV; split_ifs <;> simp [cost, Op.cost]

theorem allocV_plain {k n align : Nat} (hal : align ∣ 8) : ∀ o ∈ allocV k n align, o.Plain := by
  unfold allocV; split_ifs <;> simp [Op.Plain, hal]

/-- **`block_members`' allocation trace** for a block of `L` words whose groups have the position counts `cs`. -/
def membersOps (cs : List Nat) (L : Nat) : List Op :=
  pushOps kPairs 16 8 0 0 cs.sum ++ .sort kPairs (16 * cs.sum) :: groupOps 0 0 cs ++
    .free kPairs :: allocV kOrder (8 * cs.length) 8 ++ .alloc kStarts (8 * (L + 2)) 8 ::
    allocV kSorted (8 * cs.length) 8 ++ .free kStarts :: allocV kResult (32 * cs.length) 8 ++
    [.free kSorted, .free kOrder, .free kMembers]

theorem length_le_sum : ∀ {cs : List Nat}, (∀ c ∈ cs, 1 ≤ c) → cs.length ≤ cs.sum
  | [], _ => by simp
  | c :: cs, h => by
    have := length_le_sum (cs := cs) fun c hc => h c (by simp [hc])
    have := h c (by simp)
    simp only [List.length_cons, List.sum_cons]; omega

/-- **The trace's charge is at most `blockBound m d L`.** -/
theorem membersOps_cost {cs : List Nat} (L : Nat) (hcs : ∀ c ∈ cs, 1 ≤ c) (hm0 : 1 ≤ cs.sum)
    (hm : cs.sum ≤ 2 ^ 31) : cost (membersOps cs L) ≤ blockBound cs.sum cs.length L := by
  have hdm := length_le_sum hcs
  obtain ⟨hPm, hmP⟩ := cap_spec hm
  obtain ⟨hPd, hdP⟩ := cap_spec (le_trans hdm hm)
  have hpairs := pushOps_cost (k := kPairs) (esz := 16) (align := 8) (by norm_num) (by norm_num) hPm cs.sum 0 0
    (.inl rfl)
    le_rfl (by omega) (by omega)
  have hgroup := groupOps_cost hPd cs 0 0 (.inl rfl) le_rfl (by omega) (by omega) hcs
  have hpos := posB_sum cs
  have h1 := allocV_cost kOrder (8 * cs.length) 8
  have h2 := allocV_cost kSorted (8 * cs.length) 8
  have h3 := allocV_cost kResult (32 * cs.length) 8
  have hd1 : 1 ≤ cs.length := by
    rcases cs with _ | ⟨c, cs⟩
    · simp at hm0
    · simp
  have h3' : alignSize (32 * cs.length) = 32 * cs.length := alignSize_of (by omega) (by omega)
  have hL : alignSize (8 * (L + 2)) = 8 * (L + 2) := alignSize_of (by omega) (by omega)
  have hn0 : newCap 0 = 4 := rfl
  have hc4m := isCap_four hPm
  have hc4d := isCap_four hPd
  have hsplit : cost (membersOps cs L) = cost (pushOps kPairs 16 8 0 0 cs.sum) + sortCost (16 * cs.sum) +
      cost (groupOps 0 0 cs) + cost (allocV kOrder (8 * cs.length) 8) + 8 * (L + 2) +
      cost (allocV kSorted (8 * cs.length) 8) + cost (allocV kResult (32 * cs.length) 8) := by
    simp only [membersOps, cost_append, cost_cons, cost_nil, Op.cost, hL]; ring
  unfold blockBound
  rw [ite_eq_right (by omega), hsplit, show sortCost (16 * cs.sum) = max (3 * (16 * cs.sum) + 2072) 32832 from rfl]
  rw [hn0] at hpairs hgroup
  rw [h3'] at h3
  have hmin : (cs.map posB).sum ≤ min (16 * cs.sum) (8 * cs.sum + 24 * cs.length) := le_min hpos.1 hpos.2
  clear hsplit hm hmP hdP hPm hPd hcs h3' hL
  generalize cost (pushOps kPairs 16 8 0 0 cs.sum) = A at *
  generalize cost (groupOps 0 0 cs) = G at *
  generalize cost (allocV kOrder (8 * cs.length) 8) = O at *
  generalize cost (allocV kSorted (8 * cs.length) 8) = O' at *
  generalize cost (allocV kResult (32 * cs.length) 8) = R at *
  generalize (cs.map posB).sum = Q at *
  generalize max (3 * (16 * cs.sum) + 2072) 32832 = W at *
  generalize min (16 * cs.sum) (8 * cs.sum + 24 * cs.length) = Mn at *
  generalize alignSize (8 * cs.length) = Ad at *
  generalize cap cs.sum = Cm at *
  generalize cap cs.length = Cd at *
  generalize cs.sum = m at *
  generalize cs.length = d at *
  omega

theorem membersOps_ok {cs : List Nat} (L : Nat) (hm0 : 1 ≤ cs.sum) :
    (∀ o ∈ membersOps cs L, o.Ok) ∧ ∀ k S, Op.sort k S ∈ membersOps cs L → S = 16 * cs.sum := by
  have hS : alignSize (16 * cs.sum) = 16 * cs.sum := alignSize_of (by omega) (by omega)
  have hpl : ∀ o ∈ membersOps cs L, o = .sort kPairs (16 * cs.sum) ∨ o.Plain := by
    intro o ho
    simp only [membersOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at ho
    rcases ho with ho | rfl | ho | rfl | ho | rfl | ho | rfl | ho | rfl | rfl | rfl
    · exact .inr (pushOps_plain (by norm_num) _ _ _ o ho)
    · exact .inl rfl
    · exact .inr (groupOps_plain _ _ _ o ho)
    · exact .inr trivial
    · exact .inr (allocV_plain (by norm_num) o ho)
    · exact .inr (dvd_refl 8)
    · exact .inr (allocV_plain (by norm_num) o ho)
    · exact .inr trivial
    · exact .inr (allocV_plain (by norm_num) o ho)
    all_goals exact .inr trivial
  refine ⟨fun o ho => ?_, fun k S h => ?_⟩
  · rcases hpl o ho with rfl | h
    · exact hS
    · exact h.ok
  · rcases hpl _ h with h | h
    · cases h; rfl
    · exact absurd rfl (h.not_sort k S)

/-! ## The composition theorem -/

/-- **`block_members`, `m ≥ 1`.** From any canonical state whose top and bottom are at most `τ`, with
`τ + blockBound m d L + 16m + 2144 + minSize` bytes of heap: the trace succeeds, its top stays at most
`τ + blockBound m d L` throughout and on return, every block in use at entry survives, every block it leaves in use
ends at most `τ + blockBound m d L`, and the canonical form holds on return. -/
theorem membersOps_spec {cs : List Nat} {L : Nat} (hcs : ∀ c ∈ cs, 1 ≤ c) (hm0 : 1 ≤ cs.sum)
    (hm : cs.sum ≤ 2 ^ 31) {l : HoleList} {live : List Hole} {τ : Nat} (hc : Canon l live) (hhi : l.hi ≤ τ)
    (hbot : l.bottom ≤ τ) (hroom : τ + blockBound cs.sum cs.length L + 16 * cs.sum + 2144 + minSize ≤ l.top) :
    ∃ l' env' pk live', run (membersOps cs L) l (fun _ => none) = some (l', env', pk) ∧
      pk ≤ τ + blockBound cs.sum cs.length L ∧ l'.hi ≤ τ + blockBound cs.sum cs.length L ∧ Canon l' live' ∧
      (∀ b ∈ live, b ∈ live') ∧ (∀ b ∈ live', b ∉ live → b.stop ≤ τ + blockBound cs.sum cs.length L) ∧
      l'.bottom ≤ τ + blockBound cs.sum cs.length L ∧ l'.top = l.top := by
  have hcost := membersOps_cost L hcs hm0 hm
  obtain ⟨hok, hsort⟩ := membersOps_ok (cs := cs) L hm0
  obtain ⟨l', live', env', pk, hr, hpk, hi'⟩ := run_spec live l.top (16 * cs.sum + 2144) (membersOps cs L) l live
    (fun _ => none) τ (Inv.init hc hhi hbot) hok (fun k S h => by rw [hsort k S h]; omega)
    (by
      have h := Nat.add_le_add_right (Nat.add_le_add_left hcost τ) (16 * cs.sum + 2144 + minSize)
      simp only [← Nat.add_assoc] at h ⊢
      exact le_trans h hroom)
  have hi'' := Inv.mono hi' (Nat.add_le_add_left hcost τ)
  refine ⟨l', env', pk, live', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hr
  · exact le_trans hpk (Nat.add_le_add_left hcost τ)
  · exact hi''.hi
  · exact hi''.canon
  · exact hi''.keep
  · exact hi''.new
  · exact hi''.bot
  · exact hi''.top

/-! ## A block with no nonzero word -/

theorem run_free_none {k : Nat} {ops : List Op} {l : HoleList} {env : Nat → Option Hole} (hk : env k = none) :
    run (.free k :: ops) l env = run ops l env := by
  have he : Function.update env k none = env := by rw [← hk]; exact Function.update_eq_self k env
  simp only [run, freeK, hk, he, Option.bind_eq_bind, Option.bind_some]

theorem run_alloc_free {k s a p t : Nat} {ops : List Op} {l l₁ l₂ : HoleList} {env : Nat → Option Hole}
    (hk : env k = none) (ha : l.allocate s a = some (p, t, l₁)) (hd : l₁.deallocate p t = some l₂) :
    run (.alloc k s a :: .free k :: ops) l env = (run ops l₂ env).map fun r => (r.1, r.2.1, max l₁.hi r.2.2) := by
  have he : Function.update env k none = env := by rw [← hk]; exact Function.update_eq_self k env
  simp only [run, ha, freeK, Function.update_self, hd, Function.update_idem, he, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]
  cases run ops l₂ env <;> rfl

theorem run_sort_none {k S : Nat} {ops : List Op} {l l₁ : HoleList} {pk : Nat} {env : Nat → Option Hole}
    (hk : env k = none) (hidle : idleLoop 2056 8 8 l = some (l₁, pk)) :
    run (.sort k S :: ops) l env = (run ops l₁ env).map fun r => (r.1, r.2.1, max pk r.2.2) := by
  simp only [run, hk, hidle, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  cases run ops l₁ env <;> rfl

/-- **`block_members`, `m = 0`.** From any canonical state whose top and bottom are at most `τ`, with
`τ + zeroPeak L + minSize` bytes of heap: the trace succeeds, its top stays at most `τ + zeroPeak L` (the eight
`starts` and the second, each freed before the next), and on return the top is at most `τ` (drift `0`), the blocks in
use are exactly the entry's, and no key names a block (every vector is empty: no allocation). -/
theorem membersOps_zero (L : Nat) {l : HoleList} {live : List Hole} {τ : Nat} (hc : Canon l live) (hhi : l.hi ≤ τ)
    (hbot : l.bottom ≤ τ) (hroom : τ + zeroPeak L + minSize ≤ l.top) :
    ∃ l' env' pk, run (membersOps [] L) l (fun _ => none) = some (l', env', pk) ∧ pk ≤ τ + zeroPeak L ∧
      l'.hi ≤ τ ∧ Canon l' live ∧ (∀ k, env' k = none) ∧ l'.bottom = l.bottom ∧ l'.top = l.top := by
  have h2056 : alignSize 2056 = 2056 := by decide
  have hz : 2056 ≤ zeroPeak L ∧ 8 * (L + 2) ≤ zeroPeak L := ⟨le_max_left _ _, le_max_right _ _⟩
  obtain ⟨l₁, pk, hidle, hpk, hc₁, hhi₁, hb₁, ht₁⟩ :=
    idle_spec (stS := 2056) (dvd_refl 8) 8 l live τ hc hhi hbot (by rw [h2056]; omega)
  have hL : alignSize (8 * (L + 2)) = 8 * (L + 2) := alignSize_of (by omega) (by omega)
  obtain ⟨p, t, l₂, l₃, ha, hd, h₂, hc₃, h₃, hb₃, ht₃⟩ := transient (size := 8 * (L + 2)) hc₁ hhi₁
    (by rw [hb₁]; exact hbot) (by rw [hL, ht₁]; omega) (dvd_refl 8)
  have hops : membersOps [] L = [.sort kPairs 0, .free kPairs, .alloc kStarts (8 * (L + 2)) 8, .free kStarts,
      .free kSorted, .free kOrder, .free kMembers] := rfl
  refine ⟨l₃, fun _ => none, max pk (max l₂.hi l₃.hi), ?_, ?_, h₃, hc₃, fun _ => rfl, by rw [hb₃, hb₁],
    by rw [ht₃, ht₁]⟩
  · rw [hops, run_sort_none rfl hidle, run_free_none rfl, run_alloc_free rfl ha hd, run_free_none rfl,
      run_free_none rfl, run_free_none rfl]
    rfl
  · rw [hL] at h₂; rw [h2056] at hpk; omega

/-! ## The trace of a block's words -/

/-- The position counts of a block's groups, in `group_by_word`'s order (the Model's `groupByWordRust`). -/
def counts (block : List (BitVec 64)) : List Nat := (Model.groupByWordRust block).map fun g => g.2.length

/-- **`block_members(block)`'s allocation trace** from hole list `l`. -/
def blockMembersT (block : List (BitVec 64)) (l : HoleList) : Option (HoleList × (Nat → Option Hole) × Nat) :=
  run (membersOps (counts block) block.length) l fun _ => none

theorem groupStep_ne_nil (ms : List (BitVec 64 × List (BitVec 16))) (p : BitVec 64 × BitVec 16)
    (h : ∀ g ∈ ms, g.2 ≠ []) : ∀ g ∈ Model.groupStep ms p, g.2 ≠ [] := by
  unfold Model.groupStep
  split
  · split_ifs
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact h g (List.dropLast_subset _ hg)
      · simp only [List.mem_singleton] at hg; subst hg; simp
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact h g hg
      · simp only [List.mem_singleton] at hg; subst hg; simp
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h g hg
    · simp only [List.mem_singleton] at hg; subst hg; simp

theorem foldl_groupStep_ne_nil : ∀ (ps : List (BitVec 64 × BitVec 16)) (acc : List (BitVec 64 × List (BitVec 16))),
    (∀ g ∈ acc, g.2 ≠ []) → ∀ g ∈ ps.foldl Model.groupStep acc, g.2 ≠ []
  | [], _, h => h
  | p :: ps, acc, h => foldl_groupStep_ne_nil ps _ (groupStep_ne_nil acc p h)

theorem counts_pos (block : List (BitVec 64)) : ∀ c ∈ counts block, 1 ≤ c := by
  intro c hc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
  have := foldl_groupStep_ne_nil _ [] (by simp) g (by simpa [Model.groupByWordRust] using hg)
  exact List.length_pos_iff.2 this

theorem countP_zipIdx (p : BitVec 64 → Bool) : ∀ (block : List (BitVec 64)) (k : Nat),
    ((block.zipIdx k).filter fun wp => p wp.1).length = block.countP p
  | [], _ => rfl
  | w :: ws, k => by
    rw [List.zipIdx_cons, List.filter_cons, List.countP_cons]
    have := countP_zipIdx p ws (k + 1)
    split_ifs with h <;> simp_all

/-- The sum of the counts is the number of nonzero words. -/
theorem counts_sum (block : List (BitVec 64)) : (counts block).sum = block.countP (· != 0) := by
  have h := (Model.pairsOf_groupByWord block).length_eq
  rw [Model.pairsOf, List.length_flatMap, Model.wordPairs, List.length_map, countP_zipIdx (· != 0) block 0] at h
  rw [← h, counts]
  simp

theorem counts_length (block : List (BitVec 64)) : (counts block).length = (Model.groupByWordRust block).length :=
  List.length_map _

/-- **`block_members(block)`, a block with a nonzero word**: `membersOps_spec` at the block's `m` (its nonzero
words), `d` (its groups) and `L` (its length). -/
theorem blockMembersT_spec {block : List (BitVec 64)} (hm0 : 1 ≤ block.countP (· != 0))
    (hlen : block.length ≤ 2 ^ 31) {l : HoleList} {live : List Hole} {τ : Nat} (hc : Canon l live)
    (hhi : l.hi ≤ τ) (hbot : l.bottom ≤ τ)
    (hroom : τ + blockBound (block.countP (· != 0)) (Model.groupByWordRust block).length block.length +
      16 * block.countP (· != 0) + 2144 + minSize ≤ l.top) :
    ∃ l' env' pk live', blockMembersT block l = some (l', env', pk) ∧
      pk ≤ τ + blockBound (block.countP (· != 0)) (Model.groupByWordRust block).length block.length ∧
      l'.hi ≤ τ + blockBound (block.countP (· != 0)) (Model.groupByWordRust block).length block.length ∧
      Canon l' live' ∧ (∀ b ∈ live, b ∈ live') ∧
      (∀ b ∈ live', b ∉ live →
        b.stop ≤ τ + blockBound (block.countP (· != 0)) (Model.groupByWordRust block).length block.length) ∧
      l'.bottom ≤ τ + blockBound (block.countP (· != 0)) (Model.groupByWordRust block).length block.length ∧
      l'.top = l.top := by
  have hs := counts_sum block
  have hd := counts_length block
  rw [← hs, ← hd] at hroom ⊢
  exact membersOps_spec (counts_pos block) (by omega)
    (le_trans (by rw [hs]; exact List.countP_le_length) hlen) hc hhi hbot hroom

/-- **`block_members(block)`, a block with no nonzero word**: `membersOps_zero`. -/
theorem blockMembersT_zero {block : List (BitVec 64)} (hm0 : block.countP (· != 0) = 0) {l : HoleList}
    {live : List Hole} {τ : Nat} (hc : Canon l live) (hhi : l.hi ≤ τ) (hbot : l.bottom ≤ τ)
    (hroom : τ + zeroPeak block.length + minSize ≤ l.top) :
    ∃ l' env' pk, blockMembersT block l = some (l', env', pk) ∧ pk ≤ τ + zeroPeak block.length ∧
      l'.hi ≤ τ ∧ Canon l' live ∧ (∀ k, env' k = none) ∧ l'.bottom = l.bottom ∧ l'.top = l.top := by
  have hnil : counts block = [] := by
    have h1 := length_le_sum (counts_pos block)
    rw [counts_sum, hm0] at h1
    exact List.eq_nil_of_length_eq_zero (by omega)
  unfold blockMembersT; rw [hnil]
  exact membersOps_zero _ hc hhi hbot hroom

/-! ## Axioms -/

/-- info: 'Rv64mc.Heap.BlockMembers.posOps_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms posOps_cost

/-- info: 'Rv64mc.Heap.BlockMembers.membersOps_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms membersOps_cost

/-- info: 'Rv64mc.Heap.BlockMembers.membersOps_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms membersOps_spec

/-- info: 'Rv64mc.Heap.BlockMembers.membersOps_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms membersOps_zero

/-- info: 'Rv64mc.Heap.BlockMembers.blockMembersT_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blockMembersT_spec

/-- info: 'Rv64mc.Heap.BlockMembers.blockMembersT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blockMembersT_zero

end Rv64mc.Heap.BlockMembers
