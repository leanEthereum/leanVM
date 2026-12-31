module

public import NativeVm.Equiv.LayoutBuild

/-!
# Phase 1's arithmetic: the layout as the code computes it

The code computes `buildLayout`'s placements column by column, without sorting: a block's offset
in the stack is the total size of the blocks `stackOffsets` puts before it. This module proves the
model's `placementsOf` equal to that (`placementsOf_getD`, `placementsOf_snd`):

* `stackOffsets` lays the blocks along a strict order (largest first, ties by index), so a block's
  offset is the sum of `2^size` over the blocks before it in that order (`stackOffsets_getD`), and
  the total the sum over all (`stackOffsets_snd`);
* the stacked blocks are the global columns `isBlockF` says (`blockCols_toList`, the tabulated
  `keccakSlot` and virtual column membership read as `slotF`, `virtualF`), and the order on them compares the key
  `κ · 256 + (255 - c)`, larger first (`keyF`), so the offset of column `c` is `sumF κ (keyF κ c)`,
  the sum of `2^κ` over the block columns of larger key, and the total `sumF κ 0`;
* each column's log-size is `kapF` of the announced sizes (`columnKappas_getD`).

`tailP` is `readAnnouncedSizes` after its scalars are read, as one `Option` (`readAnnouncedSizes_run`).
-/

@[expose] public section

namespace NativeVm.Math.Layout

open LeanVM NativeVm.Model NativeVm.Equiv LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## The columns -/

/-- A stacked global column: not a `q_keccak` slot or a `KECCAK` virtual column. -/
def isBlockF (c : Nat) : Bool := decide (c < 71 ∨ (85 ≤ c ∧ c < 89) ∨ 177 ≤ c)

/-- A global column's `q_keccak` slot. -/
def slotF (c : Nat) : Option Nat :=
  if 71 ≤ c ∧ c < 85 then some (c - 21) else if 89 ≤ c ∧ c < 114 then some (c - 89) else none

/-- A `KECCAK` virtual column. -/
def virtualF (c : Nat) : Bool := decide (114 ≤ c ∧ c < 177)

theorem keccakSlot_eq : ∀ c < 208, keccakSlot c = slotF c := by decide +kernel

theorem keccakVirtual_eq : ∀ c < 208, decide (c ∈ keccakVirtualColumns) = virtualF c := by
  decide +kernel

theorem isBlockF_eq : ∀ c < 208, isBlockF c = ((slotF c).isNone && !virtualF c) := by
  decide +kernel

/-! ## Sums -/

/-- The sort key: larger first. -/
def keyF (κ : Nat → Nat) (c : Nat) : Nat := κ c * 256 + (255 - c)

/-- One column of `sumF`. -/
def sumStep (κ : Nat → Nat) (kr acc c : Nat) : Nat :=
  if isBlockF c && decide (kr < keyF κ c) then acc + 2 ^ κ c else acc

/-- The sizes `2^κ` of the block columns whose key exceeds `kr`. -/
def sumF (κ : Nat → Nat) (kr : Nat) : Nat := (List.range 208).foldl (sumStep κ kr) 0

theorem foldl_sum_filter {α : Type} (p : α → Bool) (w : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc x ↦ if p x then acc + w x else acc) a = a + ((l.filter p).map w).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.filter_cons]
    split <;> simp; omega

theorem sumF_eq (κ : Nat → Nat) (kr : Nat) :
    sumF κ kr = ((((List.range 208).filter isBlockF).filter (fun c ↦ decide (kr < keyF κ c))).map
      (fun c ↦ 2 ^ κ c)).sum := by
  rw [sumF, List.filter_filter]
  have := foldl_sum_filter (fun c ↦ decide (kr < keyF κ c) && isBlockF c) (fun c ↦ 2 ^ κ c)
    (List.range 208) 0
  rw [Nat.zero_add] at this
  rw [← this]
  congr 1
  funext acc c
  simp only [sumStep, Bool.and_comm]

/-! ## `stackOffsets` as sums -/

theorem getD_set! (A : Array Nat) (x v i : Nat) :
    (A.set! x v).getD i 0 = if i = x ∧ x < A.size then v else A.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds]
  by_cases h1 : i = x
  · subst h1
    by_cases h2 : i < A.size <;> simp [h2]
  · simp [h1, Ne.symm h1]

/-- The layout step of `stackOffsets`. -/
def placeStep (size : Nat → Nat) (acc : Array Nat × Nat) (i : Nat) : Array Nat × Nat :=
  (acc.1.set! i acc.2, acc.2 + 2 ^ size i)

/-- **Blocks laid along a strict order**: each at the sum of the sizes before it. -/
theorem foldl_place (size : Nat → Nat) (lt : Nat → Nat → Bool) (hirr : ∀ a, lt a a = false)
    (hasym : ∀ a b, lt a b = true → lt b a = false) :
    ∀ (L : List Nat) (A : Array Nat) (s : Nat), L.Pairwise (fun a b ↦ lt a b = true) →
      (∀ x ∈ L, x < A.size) →
      (L.foldl (placeStep size) (A, s)).2 = s + (L.map (2 ^ size ·)).sum ∧
      (L.foldl (placeStep size) (A, s)).1.size = A.size ∧
      ∀ i, (L.foldl (placeStep size) (A, s)).1.getD i 0 =
        if i ∈ L then s + ((L.filter (lt · i)).map (2 ^ size ·)).sum else A.getD i 0
  | [], A, s, _, _ => by simp
  | x :: L, A, s, hp, hlt => by
    rw [List.pairwise_cons] at hp
    have hx : x < A.size := hlt x (by simp)
    obtain ⟨h1, h2, h3⟩ := foldl_place size lt hirr hasym L (A.set! x s) (s + 2 ^ size x) hp.2
      (fun y hy ↦ by simpa using hlt y (by simp [hy]))
    simp only [List.foldl_cons]
    refine ⟨by rw [placeStep, h1]; simp; omega, by rw [placeStep, h2]; simp, fun i ↦ ?_⟩
    rw [placeStep, h3]
    by_cases hi : i ∈ L
    · have hxi := hp.1 i hi
      simp [hi, hxi]
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), getD_set!]
      by_cases hix : i = x
      · subst hix
        have : (L.filter (lt · i)) = [] :=
          List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hasym _ _ (hp.1 y hy)]
        simp [hx, this, hirr]
      · simp [hix, hi]

/-- The order of `stackOffsets`: before, by size largest first, ties by index. -/
def ltS (size : Nat → Nat) (i j : Nat) : Bool :=
  decide (size j < size i) || (decide (size i = size j) && decide (i < j))

theorem ltS_total (size : Nat → Nat) {a b : Nat} (h : a ≠ b) (h' : ltS size b a = false) :
    ltS size a b = true := by
  simp only [ltS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at h' ⊢
  omega

/-- The order `stackOffsets` lays the blocks along, and what it is. -/
theorem stackOffsets_order (sizes : Array Nat) :
    let size := fun i ↦ sizes.getD i 0
    let order := insertionSort (fun i j ↦
      decide (size j < size i) || (decide (size i = size j) && decide (i < j))) (Array.range sizes.size)
    order.toList.Perm (List.range sizes.size) ∧
      order.toList.Pairwise (fun a b ↦ ltS size a b = true) := by
  intro size order
  have hperm : order.toList.Perm (List.range sizes.size) := by
    have := insertionSort_perm (fun i j ↦
      decide (size j < size i) || (decide (size i = size j) && decide (i < j))) (Array.range sizes.size)
    rwa [Array.toList_range] at this
  refine ⟨hperm, ?_⟩
  have hs := pairwise_insertionSort (lt := fun i j ↦
      decide (size j < size i) || (decide (size i = size j) && decide (i < j)))
    (fun a b h ↦ by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega)
    (fun a b c h1 h2 ↦ by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1 h2 ⊢
      omega) (Array.range sizes.size)
  have hnd : order.toList.Nodup := hperm.nodup_iff.mpr List.nodup_range
  exact (hs.and hnd).imp fun ⟨h1, h2⟩ ↦ ltS_total size h2 h1

theorem stackOffsets_spec (sizes : Array Nat) :
    (Model.stackOffsets sizes).2 = log2Ceil ((List.range sizes.size).map (2 ^ sizes.getD · 0)).sum ∧
      (Model.stackOffsets sizes).1.size = sizes.size ∧
      ∀ i < sizes.size, (Model.stackOffsets sizes).1.getD i 0 =
        (((List.range sizes.size).filter (ltS (sizes.getD · 0) · i)).map
          (2 ^ sizes.getD · 0)).sum := by
  obtain ⟨hperm, hpw⟩ := stackOffsets_order sizes
  unfold Model.stackOffsets
  simp only []
  rw [← Array.foldl_toList]
  have hf := foldl_place (sizes.getD · 0) (ltS (sizes.getD · 0))
    (fun a ↦ by simp [ltS]) (fun a b h ↦ by
      simp only [ltS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [ltS, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega)
    _ (Array.replicate sizes.size 0) 0 hpw
    (fun x hx ↦ by simpa using List.mem_range.mp (hperm.mem_iff.mp hx))
  obtain ⟨h1, h2, h3⟩ := hf
  unfold placeStep at h1 h2 h3
  refine ⟨by rw [h1, Nat.zero_add, (hperm.map _).sum_eq], by rw [h2, Array.size_replicate],
    fun i hi ↦ ?_⟩
  rw [h3, ite_eq_left_iff.mpr fun h ↦ absurd (hperm.mem_iff.mpr (List.mem_range.mpr hi)) h,
    Nat.zero_add, ((hperm.filter _).map _).sum_eq]

/-! ## `placementsOf` column by column -/

theorem columnCount_eq : columnCount = 208 := by decide +kernel

/-- The block columns, in order. -/
def blockList : List Nat := (List.range 208).filter isBlockF

theorem blockList_length : blockList.length = 106 := by decide +kernel

theorem blockList_pairwise : blockList.Pairwise (· < ·) := List.pairwise_lt_range.filter _

theorem lt_of_mem_blockList {c : Nat} (h : c ∈ blockList) : c < 208 :=
  List.mem_range.mp (List.mem_filter.mp h).1

/-- The model's block columns are `blockList`. -/
theorem blockCols_toList (n : Nat) (hn : n = 208) :
    ((Array.range n).filter fun c ↦ ((keccakSlotTable[c]?).getD none).isNone &&
      !isVirtualColumn c).toList = blockList := by
  subst hn
  rw [Array.toList_filter, Array.toList_range, blockList]
  refine List.filter_congr fun c hc ↦ ?_
  have hc' : c < 208 := List.mem_range.mp hc
  have hcc : c < columnCount := by rw [columnCount_eq]; exact hc'
  rw [keccakSlotTable_get hcc, isVirtualColumn_eq hcc, keccakSlot_eq c hc',
    keccakVirtual_eq c hc', isBlockF_eq c hc']

theorem list_eq_map_range (l : List Nat) : l = (List.range l.length).map (l.getD · 0) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp [List.getD_eq_getElem?_getD, h1]

/-- The sums over the blocks before block `p`, by position, are the sums over the block columns of
larger key. -/
theorem sum_before (κ : Nat → Nat) (sizes : Array Nat) (hsz : sizes.size = blockList.length)
    (hs : ∀ q < blockList.length, sizes.getD q 0 = κ (blockList.getD q 0)) {p : Nat}
    (hp : p < blockList.length) :
    (((List.range sizes.size).filter (ltS (sizes.getD · 0) · p)).map (2 ^ sizes.getD · 0)).sum =
      sumF κ (keyF κ (blockList.getD p 0)) := by
  have hpw := List.pairwise_iff_getElem.mp blockList_pairwise
  have hbd : ∀ q < blockList.length, blockList.getD q 0 < 208 := fun q hq ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
    exact lt_of_mem_blockList (List.getElem_mem hq)
  have hmono : ∀ q < blockList.length, (q < p ↔ blockList.getD q 0 < blockList.getD p 0) := by
    intro q hq
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
      List.getElem?_eq_getElem hp, Option.getD_some]
    constructor
    · exact hpw q p hq hp
    · intro h
      rcases Nat.lt_trichotomy q p with h' | rfl | h'
      · exact h'
      · omega
      · have := hpw p q hp hq h'; omega
  rw [sumF_eq, ← blockList]
  generalize hkr : keyF κ (blockList.getD p 0) = kr
  rw [list_eq_map_range blockList, List.filter_map, List.map_map, hsz]
  subst hkr
  have hq := fun q (h : q ∈ List.range blockList.length) ↦ List.mem_range.mp h
  rw [List.filter_congr (fun q h ↦ ?_)]
  · refine congrArg List.sum (List.map_congr_left fun q h ↦ ?_)
    simp only [Function.comp_apply]
    rw [hs q (hq q (List.mem_filter.mp h).1)]
  · have h1 := hq q h
    have h2 := hmono q h1
    have h3 := hbd q h1
    have h4 := hbd p hp
    have h5 := h2.1
    have h6 := h2.2
    simp only [Function.comp_apply, ltS, hs q h1, hs p hp, keyF]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h ↦ decide_eq_true (by omega), fun h ↦ by have := of_decide_eq_true h; omega⟩

theorem sum_all (κ : Nat → Nat) (sizes : Array Nat) (hsz : sizes.size = blockList.length)
    (hs : ∀ q < blockList.length, sizes.getD q 0 = κ (blockList.getD q 0)) :
    ((List.range sizes.size).map (2 ^ sizes.getD · 0)).sum = sumF κ 0 := by
  rw [sumF_eq, ← blockList, List.filter_eq_self.mpr fun c hc ↦ by
    have := lt_of_mem_blockList hc; simp [keyF]; omega]
  conv_rhs => rw [list_eq_map_range blockList]
  rw [List.map_map, hsz]
  exact congrArg List.sum (List.map_congr_left fun q h ↦ by
    simp only [Function.comp_apply]; rw [hs q (List.mem_range.mp h)])

/-- A column's placement, as the code lays it: a `q_keccak` slot inside `q_keccak`'s block, a
virtual column nowhere, a block column at the sizes of the blocks of larger key. -/
def plF (κ : Nat → Nat) (c : Nat) : Option Placement :=
  match slotF c with
  | some s => some ⟨κ c, sumF κ (keyF κ qkeccak) + s * 2 ^ κ c⟩
  | none => if virtualF c then none else some ⟨κ c, sumF κ (keyF κ c)⟩

theorem plF_slot {κ : Nat → Nat} {c s : Nat} (h : slotF c = some s) :
    plF κ c = some ⟨κ c, sumF κ (keyF κ qkeccak) + s * 2 ^ κ c⟩ := by
  unfold plF; rw [h]

theorem plF_block {κ : Nat → Nat} {c : Nat} (h : slotF c = none) (ho : virtualF c = false) :
    plF κ c = some ⟨κ c, sumF κ (keyF κ c)⟩ := by
  unfold plF; rw [h]; simp [ho]

theorem plF_virtual {κ : Nat → Nat} {c : Nat} (h : slotF c = none) (ho : virtualF c = true) :
    plF κ c = none := by
  unfold plF; rw [h]; simp [ho]

theorem mem_blockList {c : Nat} (hc : c < 208) (h : (slotF c).isNone = true) (h' : virtualF c = false) :
    c ∈ blockList :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hc, by rw [isBlockF_eq c hc, h, h']; rfl⟩

/-- **`placementsOf`, column by column.** -/
theorem placementsOf_spec (kappas : Array Nat) (hk : kappas.size = 208) :
    (Model.placementsOf kappas).2.1 = max Whir.minLogStack (log2Ceil (sumF (kappas.getD · 0) 0)) ∧
      (Model.placementsOf kappas).1.size = 208 ∧
      ∀ c < 208, (Model.placementsOf kappas).1.getD c none = plF (kappas.getD · 0) c := by
  have hb := blockCols_toList kappas.size hk
  unfold Model.placementsOf
  simp only []
  generalize Array.filter (fun c ↦ (keccakSlotTable[c]?.getD none).isNone &&
        !isVirtualColumn c) (Array.range kappas.size) = bw at hb ⊢
  have hbsz : bw.size = blockList.length := by rw [← Array.length_toList, hb]
  have hsizes : ∀ q < blockList.length,
      (bw.map fun x ↦ kappas.getD x 0).getD q 0 = kappas.getD (blockList.getD q 0) 0 := by
    intro q hq
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, ← Array.getElem?_toList, hb,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
    rfl
  have hmsz : (bw.map fun x ↦ kappas.getD x 0).size = blockList.length := by simp [hbsz]
  obtain ⟨h2, h1sz, h1⟩ := stackOffsets_spec (bw.map fun x ↦ kappas.getD x 0)
  generalize Model.stackOffsets (bw.map fun x ↦ kappas.getD x 0) = sw at h2 h1sz h1 ⊢
  obtain ⟨ow, tw⟩ := sw
  simp only at h2 h1sz h1 ⊢
  have hnd : bw.toList.Nodup := by rw [hb]; exact List.nodup_range.filter _
  have hlt : ∀ c ∈ bw.toList, c < kappas.size := by
    rw [hb, hk]; exact fun c hc ↦ lt_of_mem_blockList hc
  have hoff : ∀ c ∈ blockList, (Array.foldl (fun acc (x : ℕ × ℕ) ↦ acc.set! x.1 x.2)
      (Array.replicate kappas.size 0) (bw.zip ow)).getD c 0 =
      sumF (kappas.getD · 0) (keyF (kappas.getD · 0) c) := by
    intro c hc
    rw [offsets_getD kappas.size bw ow ow.toList rfl hnd hlt (by rw [Array.length_toList, h1sz,
      hmsz, hbsz]), hb]
    have hp : blockList.idxOf c < blockList.length := List.idxOf_lt_length_of_mem hc
    have hpc : blockList.getD (blockList.idxOf c) 0 = c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some,
        List.getElem_idxOf]
    have hl : ow.toList.getD (blockList.idxOf c) 0 = ow.getD (blockList.idxOf c) 0 := by
      simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
    rw [hl, h1 _ (by rw [hmsz]; exact hp), sum_before (fun x ↦ kappas.getD x 0) _ hmsz hsizes hp, hpc]
  refine ⟨by rw [h2, sum_all (fun x ↦ kappas.getD x 0) _ hmsz hsizes], by simp [hk], fun c hc ↦ ?_⟩
  have hck : c < kappas.size := by omega
  have hcc : c < columnCount := by rw [columnCount_eq]; exact hc
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_zipIdx,
    Array.getElem?_eq_getElem hck]
  simp only [Option.map_some, Option.getD_some, Nat.zero_add]
  rw [keccakSlotTable_get hcc, isVirtualColumn_eq hcc, keccakSlot_eq c hc, keccakVirtual_eq c hc]
  have hκ : kappas[c]'hck = kappas.getD c 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hck]
    rfl
  unfold plF
  rcases hs : slotF c with _ | sl
  · by_cases ho : virtualF c = true
    · simp [ho]
    · rw [Bool.not_eq_true] at ho
      simp only [ho, Bool.false_eq_true, ↓reduceIte]
      rw [hoff c (mem_blockList hc (by simp [hs]) ho), hκ]
  · simp only []
    rw [hoff qkeccak (by decide), hκ]

/-! ## The columns' log-sizes -/

/-- A global column's log-size, from the memory's and the bytecode's log-sizes and the heights. -/
def kapF (lm lb : Nat) (hs : Array Nat) (c : Nat) : Nat :=
  if c < bytecodeFinalCounters then lm else if c = bytecodeFinalCounters then lb
  else if c = qkeccak then hs.getD opKeccak 0 + qkeccakSlotBits
  else if c < 21 then hs.getD 0 0 else if c < 36 then hs.getD 1 0 else if c < 44 then hs.getD 2 0
  else if c < 57 then hs.getD 3 0 else if c < 71 then hs.getD 4 0 else hs.getD 5 0

theorem tablesW_shape : tablesW.map (fun t ↦ (t.opcode, t.width)) =
    #[(0, 15), (1, 15), (2, 8), (3, 13), (4, 14), (5, 137)] := by decide +kernel

theorem columnKappas_eq (lm lb : Nat) (hs : Array Nat) :
    (Model.columnKappas lm lb hs).toList = [lm, lm, lm, lm, lb, hs.getD 5 0 + 6] ++
      (List.replicate 15 (hs.getD 0 0) ++ List.replicate 15 (hs.getD 1 0) ++
        List.replicate 8 (hs.getD 2 0) ++ List.replicate 13 (hs.getD 3 0) ++
        List.replicate 14 (hs.getD 4 0) ++ List.replicate 137 (hs.getD 5 0)) := by
  have h : tablesW.flatMap (fun t ↦ Array.replicate t.width (hs.getD t.opcode 0)) =
      (tablesW.map (fun t ↦ (t.opcode, t.width))).flatMap
        (fun p ↦ Array.replicate p.2 (hs.getD p.1 0)) := by
    rw [Array.flatMap_map]
  rw [Model.columnKappas, h, tablesW_shape]
  have hq : qkeccakSlotBits = 6 := by decide
  simp [Array.flatMap, hq]
  exact ⟨rfl, rfl⟩

theorem columnKappas_getD (lm lb : Nat) (hs : Array Nat) {c : Nat} (hc : c < 208) :
    (Model.columnKappas lm lb hs).getD c 0 = kapF lm lb hs c := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, columnKappas_eq]
  simp only [kapF, bytecodeFinalCounters, qkeccak, opKeccak,
    show qkeccakSlotBits = 6 from rfl]
  split_ifs <;>
    simp (disch := (try simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]); omega) only [List.getElem?_append_left, List.getElem?_append_right,
      List.getElem?_replicate_of_lt, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Option.getD_some]
  all_goals first
    | (interval_cases c <;> rfl)
    | (subst_vars; rfl)

theorem columnKappas_size' (lm lb : Nat) (hs : Array Nat) : (Model.columnKappas lm lb hs).size = 208 := by
  rw [columnKappas_size, columnCount_eq]

/-! ## `buildLayout` and the rest of phase 1 -/

/-- `buildLayout`'s layout, its checks passed. -/
def layoutF (logMemory logBytecode : Nat) (tableRows : Array Nat) : LayoutW :=
  let heights := Array.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows
    tableLogFloors.toArray
  let (push, pull, count) := busBlocks heights tableRows
  let (placements, stackLog, stackLanes) :=
    Model.placementsOf (Model.columnKappas logMemory logBytecode heights)
  ⟨logMemory, logBytecode, push, pull, count, placements, stackLog, stackLanes, heights⟩

theorem buildLayout_eq (n : Nat) (lm : Nat) (rows : Array Nat) :
    Model.buildLayout n lm rows =
      if (0 < n ∧ n &&& (n - 1) = 0) ∧ busBits ≤ bitLength n - 1 ∧
          1 ≤ lm ∧ lm ≤ 30 ∧ rows.all (· ≤ 2 ^ 30) ∧ bitLength n - 1 - busBits ≤ 30 ∧
          rows.size = nTables then
        some (layoutF lm (bitLength n - 1 - busBits) rows)
      else none := by
  unfold Model.buildLayout log2Strict
  by_cases h : 0 < n ∧ n &&& (n - 1) = 0
  · simp only [h, and_self, ↓reduceIte, true_and]
    rfl
  · simp only [h, ↓reduceIte, false_and]

/-- `readAnnouncedSizes` after its scalars: the checks, the layout, the rate exponent. -/
def tailP (n : Nat) (announced : Array EW) : Option (LayoutW × Nat) :=
  if announced.all (fun x ↦ x.c1 == 0 && x.c2 == 0) then
    let logMemory := (announced.getD 0 0).c0.toNat
    let tableRows := (announced.extract 1 (1 + nTables)).map (·.c0.toNat)
    let logInverseRate := (announced.back?.getD 0).c0.toNat
    if minLogInvRate ≤ logInverseRate && logInverseRate ≤ maxLogInvRate then
      match Model.buildLayout n logMemory tableRows with
      | none => none
      | some layout =>
        if Whir.minLogStack ≤ layout.stackLog && layout.stackLog ≤ Whir.maxLogStack then
          some (layout, logInverseRate)
        else none
    else none
  else none

theorem readAnnouncedSizes_run (n : Nat) (t : TState) :
    (Model.readAnnouncedSizes n).run t = ((readScalars (2 + nTables)).run t).bind
      fun p ↦ (tailP n p.1).map (·, p.2) := by
  unfold Model.readAnnouncedSizes
  rw [StateT.run_bind]
  rcases (readScalars (2 + nTables)).run t with _ | ⟨a, t1⟩
  · rfl
  · show (_ : Option _) = (tailP n a).map (·, t1)
    unfold tailP
    have hr : ∀ (b : Bool) (s : TState), (Model.require b).run s = if b then some ((), s) else none :=
      fun b s ↦ by cases b <;> rfl
    simp only [Option.bind_eq_bind, Option.bind_some, StateT.run_bind, hr]
    cases h1 : a.all fun x ↦ x.c1 == 0 && x.c2 == 0
    · rfl
    cases h2 : (decide (minLogInvRate ≤ (a.back?.getD 0).c0.toNat) &&
      decide ((a.back?.getD 0).c0.toNat ≤ maxLogInvRate))
    · rfl
    cases hb : Model.buildLayout n (a.getD 0 0).c0.toNat
        (Array.map (fun x ↦ x.c0.toNat) (a.extract 1 (1 + nTables))) with
    | none => rfl
    | some layout =>
      simp only [↓reduceIte, Option.bind_some, Model.liftOpt, StateT.run_pure, Option.pure_def]
      by_cases h3 : (decide (Whir.minLogStack ≤ layout.stackLog) &&
        decide (layout.stackLog ≤ Whir.maxLogStack)) = true <;> simp only [h3] <;> rfl

/-! ## Columns' sizes by any function agreeing on the global columns -/

theorem sumF_congr {κ κ' : Nat → Nat} (h : ∀ c < 208, κ c = κ' c) (kr : Nat) :
    sumF κ kr = sumF κ' kr := by
  unfold sumF
  refine List.foldl_ext _ _ _ fun acc c hc ↦ ?_
  have := h c (List.mem_range.mp hc)
  rw [sumStep, sumStep, keyF, keyF, this]

theorem plF_congr {κ κ' : Nat → Nat} (h : ∀ c < 208, κ c = κ' c) {c : Nat} (hc : c < 208) :
    plF κ c = plF κ' c := by
  unfold plF
  simp only [keyF, h c hc, h qkeccak (by decide), sumF_congr h]

/-! ## Powers of two and bit lengths -/

/-- **The power-of-two test** `n & (n - 1) = 0`, as the comparison `n - 1 < n ^ (n - 1)`. -/
theorem pow2_iff : ∀ n, 0 < n → (n &&& (n - 1) = 0 ↔ n - 1 < n ^^^ (n - 1))
  | n, hn => by
    have hX : n ^^^ (n - 1) = 2 * (n / 2 ^^^ (n - 1) / 2) + 1 := by
      have h1 : (n ^^^ (n - 1)) % 2 = 1 := by
        rw [Nat.xor_mod_two_eq_one]; omega
      have h2 := Nat.xor_div_two (a := n) (b := n - 1)
      omega
    have hA : n &&& (n - 1) = 2 * (n / 2 &&& (n - 1) / 2) := by
      have h1 : (n &&& (n - 1)) % 2 = 0 := by
        have := (Nat.and_mod_two_eq_one (a := n) (b := n - 1)).not
        omega
      have h2 := Nat.and_div_two (a := n) (b := n - 1)
      omega
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 0 < m := by omega
      have ih := pow2_iff m hm
      rw [hA, hX, show 2 * m / 2 = m by omega, show (2 * m - 1) / 2 = m - 1 by omega]
      omega
    · rw [hA, hX, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 - 1) / 2 = m by omega,
        Nat.and_self, Nat.xor_self]
      omega
  termination_by n => n
  decreasing_by omega

theorem bitLength_le {n k : Nat} (h : n < 2 ^ k) : bitLength n ≤ k := by
  unfold bitLength
  split
  · omega
  · have := (Nat.log2_lt (by omega)).mpr h
    omega

theorem log2Ceil_le {r : Nat} (h : r ≤ 2 ^ 30) : log2Ceil r ≤ 30 :=
  bitLength_le (by omega)

/-! ## The heights -/

/-- A table's least log-height. -/
def floorF (i : Nat) : Nat := if i = 5 then 9 else 0

/-- The tables' log-heights, from their row counts. -/
def heightsF (rows : Array Nat) : Array Nat :=
  Array.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows tableLogFloors.toArray

theorem heightsF_size {rows : Array Nat} (h : rows.size = 6) : (heightsF rows).size = 6 := by
  simp [heightsF, h, tableLogFloors]

theorem heightsF_getD {rows : Array Nat} (h : rows.size = 6) {i : Nat} (hi : i < 6) :
    (heightsF rows).getD i 0 = max (log2Ceil (rows.getD i 0)) (floorF i) := by
  have hf : tableLogFloors.toArray.getD i 0 = floorF i := by
    simp only [tableLogFloors, keccakMinStepsLog, floorF]
    interval_cases i <;> rfl
  rw [← hf]
  simp [heightsF, Array.getD_eq_getD_getElem?, h, hi, tableLogFloors]

/-! ## `tailP` as one condition -/

/-- The announced memory log-size. -/
def lmA (a : Array EW) : Nat := (a.getD 0 0).c0.toNat

/-- The announced row counts. -/
def rowsA (a : Array EW) : Array Nat := (a.extract 1 (1 + nTables)).map (·.c0.toNat)

/-- The announced rate exponent. -/
def rateA (a : Array EW) : Nat := (a.back?.getD 0).c0.toNat

theorem rateA_eq {a : Array EW} (ha : a.size = 8) : rateA a = (a.getD 7 0).c0.toNat := by
  simp [rateA, Array.back?, ha, Array.getD_eq_getD_getElem?]

theorem rowsA_size {a : Array EW} (ha : a.size = 8) : (rowsA a).size = 6 := by
  simp [rowsA, ha, nTables_eq_six]

theorem rowsA_getD {a : Array EW} (ha : a.size = 8) {i : Nat} (hi : i < 6) :
    (rowsA a).getD i 0 = (a.getD (1 + i) 0).c0.toNat := by
  simp [rowsA, Array.getD_eq_getD_getElem?, ha, nTables_eq_six, hi,
    Array.getElem?_eq_getElem (show 1 + i < a.size by omega)]

/-- The layout phase 1 builds, from the bytecode and the scalars. -/
def layoutA (n : Nat) (a : Array EW) : LayoutW :=
  layoutF (lmA a) (bitLength n - 5) (rowsA a)

/-- Every check of phase 1. -/
def TailOk (n : Nat) (a : Array EW) : Prop :=
  (a.all (fun x ↦ x.c1 == 0 && x.c2 == 0)) = true ∧ (1 ≤ rateA a ∧ rateA a ≤ 4) ∧
    (0 < n ∧ n &&& (n - 1) = 0) ∧ (5 ≤ bitLength n ∧ bitLength n ≤ 35) ∧
    (1 ≤ lmA a ∧ lmA a ≤ 30) ∧ (∀ i < 6, (rowsA a).getD i 0 ≤ 2 ^ 30) ∧
    (layoutA n a).stackLog ≤ 32

theorem layoutF_stackLog_ge (lm lb : Nat) (rows : Array Nat) :
    16 ≤ (layoutF lm lb rows).stackLog := by
  have := (placementsOf_spec _ (columnKappas_size' lm lb (heightsF rows))).1
  simp only [layoutF]
  rw [show Array.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows
    tableLogFloors.toArray = heightsF rows from rfl, this]
  exact Nat.le_max_left _ _

theorem ite_true_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_false_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

open Classical in
theorem tailP_eq (n : Nat) (a : Array EW) (ha : a.size = 8) :
    tailP n a = if TailOk n a then some (layoutA n a, rateA a) else none := by
  have e1 : (a.getD 0 0).c0.toNat = lmA a := rfl
  have e2 : (a.extract 1 (1 + nTables)).map (·.c0.toNat) = rowsA a := rfl
  have e3 : (a.back?.getD 0).c0.toNat = rateA a := rfl
  have hrs := rowsA_size ha
  have hall : ((rowsA a).all (· ≤ 2 ^ 30)) = true ↔ ∀ i < 6, (rowsA a).getD i 0 ≤ 2 ^ 30 := by
    rw [Array.all_eq_true]
    constructor
    · intro h i hi
      have := h i (by omega)
      simpa [Array.getD_eq_getD_getElem?, hrs, hi] using this
    · intro h i hi
      have := h i (by omega)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at this
      simpa using this
  have hb : bitLength n - 1 - busBits = bitLength n - 5 := by
    simp only [busBits]; omega
  have hsl := layoutF_stackLog_ge (lmA a) (bitLength n - 5) (rowsA a)
  unfold tailP
  simp only [e1, e2, e3, minLogInvRate, maxLogInvRate]
  rw [buildLayout_eq, hb]
  by_cases h1 : (a.all fun x ↦ x.c1 == 0 && x.c2 == 0) = true
  swap
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, show ¬ TailOk n a from fun h ↦ h1 h.1]
  by_cases h2 : 1 ≤ rateA a ∧ rateA a ≤ 4
  swap
  · simp only [h1, ↓reduceIte, show ¬ TailOk n a from fun h ↦ h2 h.2.1]
    have : (decide (1 ≤ rateA a) && decide (rateA a ≤ 4)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ↓reduceIte]
  have h2' : (decide (1 ≤ rateA a) && decide (rateA a ≤ 4)) = true := by simp [h2]
  simp only [h1, h2', ↓reduceIte]
  by_cases hc : (0 < n ∧ n &&& (n - 1) = 0) ∧ busBits ≤ bitLength n - 1 ∧
      1 ≤ lmA a ∧ lmA a ≤ 30 ∧ ((rowsA a).all (· ≤ 2 ^ 30)) = true ∧
      bitLength n - 5 ≤ 30 ∧ (rowsA a).size = nTables
  · rw [ite_true_of hc]
    obtain ⟨c3, c4, c5, c6, c7, c8, -⟩ := hc
    simp only [busBits] at c4
    by_cases h7 : (layoutF (lmA a) (bitLength n - 5) (rowsA a)).stackLog ≤ 32
    · have hok : TailOk n a := ⟨h1, h2, c3, ⟨by omega, by omega⟩, ⟨c5, c6⟩, hall.mp c7, h7⟩
      have : (decide (Whir.minLogStack ≤ (layoutF (lmA a) (bitLength n - 5)
          (rowsA a)).stackLog) && decide ((layoutF (lmA a) (bitLength n - 5)
          (rowsA a)).stackLog ≤ Whir.maxLogStack)) = true := by
        rw [show Whir.minLogStack = 16 from rfl, show Whir.maxLogStack = 32 from rfl]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      simp only [this, hok, ↓reduceIte, layoutA]
    · have hok : ¬ TailOk n a := fun h ↦ h7 h.2.2.2.2.2.2
      have : (decide (Whir.minLogStack ≤ (layoutF (lmA a) (bitLength n - 5)
          (rowsA a)).stackLog) && decide ((layoutF (lmA a) (bitLength n - 5)
          (rowsA a)).stackLog ≤ Whir.maxLogStack)) = false := by
        rw [show Whir.minLogStack = 16 from rfl, show Whir.maxLogStack = 32 from rfl]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [this, hok, Bool.false_eq_true, ↓reduceIte]
  · rw [ite_false_of hc]
    have hok : ¬ TailOk n a := fun ⟨_, _, c3, c4, c5, c6, _⟩ ↦
      hc ⟨c3, by simp only [busBits]; omega, c5.1, c5.2, hall.mpr c6, by omega, by
        rw [hrs, nTables_eq_six]⟩
    simp only [hok, ↓reduceIte]

/-- **The layout's fields** as the code computes them. -/
theorem layoutF_facts (lm lb : Nat) (rows : Array Nat) :
    (layoutF lm lb rows).logMemory = lm ∧ (layoutF lm lb rows).logBytecode = lb ∧
      (layoutF lm lb rows).tableLogHeights = heightsF rows ∧
      busBlocks (heightsF rows) rows = ((layoutF lm lb rows).push,
        (layoutF lm lb rows).pull, (layoutF lm lb rows).count) ∧
      (layoutF lm lb rows).placements.size = 208 ∧
      (∀ c < 208, (layoutF lm lb rows).placements.getD c none =
        plF (kapF lm lb (heightsF rows)) c) ∧
      (layoutF lm lb rows).stackLog =
        max Whir.minLogStack (log2Ceil (sumF (kapF lm lb (heightsF rows)) 0)) := by
  have hk := columnKappas_size' lm lb (heightsF rows)
  obtain ⟨h1, h2, h3⟩ := placementsOf_spec _ hk
  have hκ : ∀ c < 208, (Model.columnKappas lm lb (heightsF rows)).getD c 0 =
      kapF lm lb (heightsF rows) c := fun c hc ↦ columnKappas_getD _ _ _ hc
  simp only [layoutF]
  rw [show Array.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows
    tableLogFloors.toArray = heightsF rows from rfl]
  refine ⟨trivial, trivial, rfl, rfl, h2, fun c hc ↦ ?_, ?_⟩
  · rw [h3 c hc]; exact plF_congr hκ hc
  · rw [h1, sumF_congr hκ]

theorem kapF_le {lm lb : Nat} {hs : Array Nat} (hlm : lm ≤ 30) (hlb : lb ≤ 30)
    (hhs : ∀ i < 6, hs.getD i 0 ≤ 30) (c : Nat) : kapF lm lb hs c ≤ 36 := by
  have := hhs 0 (by omega); have := hhs 1 (by omega); have := hhs 2 (by omega)
  have := hhs 3 (by omega); have := hhs 4 (by omega); have := hhs 5 (by omega)
  simp only [kapF, opKeccak, show qkeccakSlotBits = 6 from rfl]
  split_ifs <;> omega

/-! ## The stack's committed lanes -/

theorem le_two_pow_log2Ceil (P : Nat) : P ≤ 2 ^ log2Ceil P := by
  unfold log2Ceil bitLength
  split
  · rename_i h; omega
  · have := Nat.lt_log2_self (n := P - 1)
    omega

/-- **The stack's commitment encodes at most `2^initialFold` lanes**: the placed words fit in the
stack. -/
theorem placementsOf_lanes_le (kappas : Array Nat) :
    (Model.placementsOf kappas).2.2 ≤ 2 ^ Whir.initialFold := by
  unfold Model.placementsOf
  simp only []
  generalize Array.filter (fun c ↦ (keccakSlotTable[c]?.getD none).isNone &&
        !isVirtualColumn c) (Array.range kappas.size) = bw
  generalize hs : bw.map (kappas.getD · 0) = sizes
  obtain ⟨h2, -, -⟩ := stackOffsets_spec sizes
  generalize Model.stackOffsets sizes = sw at h2 ⊢
  obtain ⟨ow, tw⟩ := sw
  simp only at h2 ⊢
  have hP : sizes.foldl (fun placed kappa ↦ placed + 2 ^ kappa) 0 =
      ((List.range sizes.size).map (2 ^ sizes.getD · 0)).sum := by
    rw [← Array.foldl_toList, foldl_pow_sum, Nat.zero_add]
    conv_lhs => rw [list_eq_map_range sizes.toList]
    simp [List.map_map, Function.comp_def, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
  rw [hP]
  generalize ((List.range sizes.size).map (2 ^ sizes.getD · 0)).sum = P at h2 ⊢
  have hle := le_two_pow_log2Ceil P
  rw [← h2] at hle
  have hmin : Whir.minLogStack = 16 := rfl
  have hfold : Whir.initialFold = 6 := rfl
  rw [hfold, Nat.shiftRight_eq_div_pow]
  generalize hL : max Whir.minLogStack tw = L
  have hL16 : 16 ≤ L := by rw [← hL, hmin]; exact Nat.le_max_left _ _
  have htw : tw ≤ L := by rw [← hL]; exact Nat.le_max_right _ _
  have hPL : P ≤ 2 ^ 6 * 2 ^ (L - 6) := by
    rw [← pow_add, show 6 + (L - 6) = L by omega]
    exact le_trans hle (Nat.pow_le_pow_right (by norm_num) htw)
  have hM : 0 < 2 ^ (L - 6) := Nat.two_pow_pos _
  generalize 2 ^ (L - 6) = M at hPL hM ⊢
  rw [Nat.div_le_iff_le_mul_add_pred hM]
  omega

end NativeVm.Math.Layout
