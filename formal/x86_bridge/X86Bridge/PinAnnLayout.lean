module

public import Statement.Verifier.Layout

/-!
# The announced sizes' stack window (P5)

`build_layout`'s stacked size, as the sum of its committed columns' sizes: for six table heights, the stack's log-size
is `max minLogStack (log2Ceil total)`, where `total` is `3 * 2^κ + 2^lb + 2^(h5 + 6) + 13 * 2^h0 + ... + 28 * 2^h5`
(`committedSizeOf`'s terms).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Protocol.Verifier LeanVM.Parameters

/-- The committed columns (`placementsOf`'s `blockCols`) of the 158 global columns. -/
def blockCols : List ℕ := (List.range 158).filter fun c => (keccakSlot c).isNone ∧ c ∉ keccakOutputColumns

theorem blockCols_eq : blockCols = List.range 66 ++ [80] ++ (List.range 27).map (131 + ·) := by decide +kernel

theorem map_range_getD (l : List ℕ) (g : ℕ → ℕ) :
    (List.range l.length).map (fun c => g (l.getD c 0)) = l.map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getD_eq_getElem?_getD, h1]

/-- **The committed columns' sizes sum** to `committedSizeOf`'s terms. -/
theorem blocks_sum (lm lb h0 h1 h2 h3 h4 h5 : ℕ) :
    (blockCols.map fun c => 2 ^ ((columnKappas lm lb [h0, h1, h2, h3, h4, h5]).getD c 0)).sum =
      3 * 2 ^ lm + 2 ^ lb + 2 ^ (h5 + qkeccakSlotBits) + 13 * 2 ^ h0 + 13 * 2 ^ h1 + 7 * 2 ^ h2 + 14 * 2 ^ h3 +
        14 * 2 ^ h4 + 28 * 2 ^ h5 := by
  have hK : columnKappas lm lb [h0, h1, h2, h3, h4, h5] = ([lm, lm, lm, lb, h5 + qkeccakSlotBits] ++
      (List.replicate 13 h0 ++ List.replicate 13 h1 ++ List.replicate 7 h2 ++ List.replicate 14 h3 ++
        List.replicate 14 h4)) ++ List.replicate 92 h5 := by
    simp only [List.append_assoc]; rfl
  have hl : ([lm, lm, lm, lb, h5 + qkeccakSlotBits] ++
      (List.replicate 13 h0 ++ List.replicate 13 h1 ++ List.replicate 7 h2 ++ List.replicate 14 h3 ++
        List.replicate 14 h4)).length = 66 := by simp
  rw [blockCols_eq, hK, List.map_append, List.map_append, List.sum_append, List.sum_append]
  have e1 : ∀ c ∈ List.range 66, (([lm, lm, lm, lb, h5 + qkeccakSlotBits] ++
      (List.replicate 13 h0 ++ List.replicate 13 h1 ++ List.replicate 7 h2 ++ List.replicate 14 h3 ++
        List.replicate 14 h4)) ++ List.replicate 92 h5).getD c 0 = ([lm, lm, lm, lb, h5 + qkeccakSlotBits] ++
      (List.replicate 13 h0 ++ List.replicate 13 h1 ++ List.replicate 7 h2 ++ List.replicate 14 h3 ++
        List.replicate 14 h4)).getD c 0 := by
    intro c hc
    have := List.mem_range.mp hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  rw [List.map_congr_left (fun c hc => by rw [e1 c hc]), ← hl, map_range_getD _ (fun k => 2 ^ k)]
  have e2 : ∀ c, 66 ≤ c → c < 158 → (([lm, lm, lm, lb, h5 + qkeccakSlotBits] ++
      (List.replicate 13 h0 ++ List.replicate 13 h1 ++ List.replicate 7 h2 ++ List.replicate 14 h3 ++
        List.replicate 14 h4)) ++ List.replicate 92 h5).getD c 0 = h5 := by
    intro c h1 h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_replicate, hl]
    simp only [show c - 66 < 92 by omega, ↓reduceIte]
    rfl
  have e3 : ((List.range 27).map (131 + ·)).map (fun c => 2 ^ ((([lm, lm, lm, lb, h5 + qkeccakSlotBits] ++
      (List.replicate 13 h0 ++ List.replicate 13 h1 ++ List.replicate 7 h2 ++ List.replicate 14 h3 ++
        List.replicate 14 h4)) ++ List.replicate 92 h5).getD c 0)) = List.replicate 27 (2 ^ h5) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, List.length_range, List.length_replicate]
    · intro i hi _
      rw [List.length_map, List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_replicate,
        e2 (131 + i) (by omega) (by omega)]
  rw [e3, List.map_singleton, List.sum_singleton, List.sum_replicate, e2 80 (by omega) (by omega)]
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, smul_eq_mul,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qkeccakSlotBits]
  ring

theorem foldl_total (size : ℕ → ℕ) (order : List ℕ) (init : List ℕ × ℕ) :
    (order.foldl (fun (acc : List ℕ × ℕ) i => (acc.1.set i acc.2, acc.2 + 2 ^ size i)) init).2 =
      init.2 + (order.map fun i => 2 ^ size i).sum := by
  induction order generalizing init with
  | nil => simp
  | cons i t ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    ring

/-- **`stack_offsets`' total** is the log of the blocks' sizes' sum. -/
theorem stackOffsets_total (sizes : List ℕ) : (stackOffsets sizes).2 = log2Ceil ((sizes.map (2 ^ ·)).sum) := by
  unfold stackOffsets
  dsimp only
  rw [foldl_total, ((List.mergeSort_perm _ _).map _).sum_eq, zero_add]
  rw [map_range_getD sizes (2 ^ ·)]

/-- **The stack's log-size** of the committed columns' sum. -/
theorem placementsOf_stack (kappas : List ℕ) (hk : kappas.length = 158) :
    (placementsOf kappas).2 =
      max Whir.minLogStack (log2Ceil ((blockCols.map fun c => 2 ^ (kappas.getD c 0)).sum)) := by
  unfold placementsOf
  dsimp only
  rw [stackOffsets_total, List.map_map]
  unfold blockCols
  rw [hk]
  rfl

/-- **`build_layout`'s result**: the memory size within the window, and the stack's log-size, in the table heights
`max (log2Ceil r_j) floor_j`. -/
theorem buildLayout_stack {bytecode : List K} {lm lb : ℕ} {rows : List ℕ} {L : Layout}
    (hlen : log2Strict bytecode.length = some (lb + 4)) (h : buildLayout bytecode lm rows = some L) :
    ∃ r0 r1 r2 r3 r4 r5 : ℕ, rows = [r0, r1, r2, r3, r4, r5] ∧ L.logMemory = lm ∧ 1 ≤ lm ∧ lm ≤ 30 ∧
      (∀ r ∈ rows, r ≤ 2 ^ 30) ∧
      L.stackLog = max Whir.minLogStack (log2Ceil (3 * 2 ^ lm + 2 ^ lb +
        2 ^ (max (log2Ceil r5) 9 + qkeccakSlotBits) + 13 * 2 ^ log2Ceil r0 + 13 * 2 ^ log2Ceil r1 +
        7 * 2 ^ log2Ceil r2 + 14 * 2 ^ log2Ceil r3 + 14 * 2 ^ log2Ceil r4 + 28 * 2 ^ max (log2Ceil r5) 9)) := by
  unfold buildLayout at h
  rw [hlen] at h
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨-, h1, h2, h3, -, h6⟩ := hc
    obtain rfl := Option.some.inj h
    match rows, h6 with
    | [r0, r1, r2, r3, r4, r5], _ =>
      refine ⟨r0, r1, r2, r3, r4, r5, rfl, rfl, h1, h2, by simpa using h3, ?_⟩
      show (placementsOf _).2 = _
      rw [placementsOf_stack _ (by simp [columnKappas, tables]; rfl)]
      have hk : columnKappas lm (lb + 4 - busBits) (List.zipWith (fun rows floor => max (log2Ceil rows) floor)
          [r0, r1, r2, r3, r4, r5] tableLogFloors) = columnKappas lm lb [max (log2Ceil r0) 0, max (log2Ceil r1) 0,
          max (log2Ceil r2) 0, max (log2Ceil r3) 0, max (log2Ceil r4) 0, max (log2Ceil r5) 9] := by
        simp only [busBits, Nat.add_sub_cancel]
        rfl
      rw [hk, blocks_sum]
      simp only [Nat.max_zero]
  · simp at h

end X86Bridge.Pin

end
