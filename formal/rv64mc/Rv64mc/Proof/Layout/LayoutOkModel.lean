/-
  Rv64mc.Proof.Layout.LayoutOkModel

  `LayoutOk` holds of every layout `Model.buildLayoutRust` returns (`buildLayoutRust_ok`), and the three bus
  stackings `verify_bus_balance` builds from such a layout are deep enough and below `64` (`BusLayoutOk`,
  `LayoutBounds.busLayoutOk`). Both rest on `stackOffsetsRust_log`: every stacked size is at most the stack's log
  size while the blocks' total fits a `u64`, which `Model.stackOffsetsRust_eq` reduces to the specification's
  fold, whose total is the sum of the blocks.

  The column kappas are read through `srcOf`, the kappas' sources (`Src`) for any list of tables, so that the facts
  about `tablesRust`'s columns (the Keccak slot columns have the Keccak table's height, column `4` is stacked) are
  kernel evaluations of a constant list.

  ## Main definitions

  * `Src`, `srcOf`, `BusSideOk`, `BusLayoutOk`

  ## Main results

  * `stackOffsetsRust_log`, `stackOffsetsRust_lt`, `columnKappasRust_src`, `buildLayoutRust_ok`,
    `busSideOk`, `LayoutBounds.busLayoutOk`
-/

import Rv64mc.Proof.Layout.LayoutOkB

namespace Rv64mc.Proof.Layout.LayoutOkModel

open Rv64mc.Model LeanVM.Protocol.Verifier Rv64mc.Proof.Layout.LayoutOkB

/-! ## `log2Ceil` and `stack_offsets`' log size -/

theorem le_log2Ceil {k N : ℕ} (h : 2 ^ k ≤ N) : k ≤ log2Ceil N := by
  rcases k with _ | k
  · exact Nat.zero_le _
  · have hk : 2 ^ k ≤ N - 1 := by rw [pow_succ] at h; have := Nat.one_le_two_pow (n := k); omega
    have hN : N - 1 ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
    unfold log2Ceil bitLength
    simp only [hN, ↓reduceIte]
    exact Nat.succ_le_succ ((Nat.le_log2 hN).mpr hk)

theorem log2Ceil_le {v k : ℕ} (h : v ≤ 2 ^ k) : log2Ceil v ≤ k := by
  unfold log2Ceil bitLength
  split
  · exact Nat.zero_le _
  · rename_i hv
    have := (Nat.log2_lt hv).mpr (by omega : v - 1 < 2 ^ k)
    omega

private theorem foldl_place_snd (w : ℕ → ℕ) :
    ∀ (l : List ℕ) (acc : List ℕ × ℕ),
      (l.foldl (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + w i)) acc).2 = acc.2 + (l.map w).sum
  | [], acc => by simp
  | i :: l, acc => by rw [List.foldl_cons, foldl_place_snd w l]; simp only [List.map_cons, List.sum_cons]; omega

private theorem sum_map_range_getD (sizes : List ℕ) :
    ((List.range sizes.length).map fun i ↦ 2 ^ sizes.getD i 0).sum = (sizes.map (2 ^ ·)).sum := by
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem h1]

/-- The specification's log size is that of the blocks' total. -/
theorem stackOffsets_snd (sizes : List ℕ) : (stackOffsets sizes).2 = log2Ceil (sizes.map (2 ^ ·)).sum := by
  simp only [stackOffsets, foldl_place_snd, zero_add]
  rw [((List.mergeSort_perm _ _).map _).sum_eq, sum_map_range_getD]

/-- **Every stacked size is at most `stack_offsets`' log size**, while the blocks' total fits a `u64`. -/
theorem stackOffsetsRust_log (sizes : List ℕ) (h : (sizes.map (2 ^ ·)).sum < 2 ^ 64) :
    ∀ s ∈ sizes, s ≤ (stackOffsetsRust sizes).2 := by
  intro s hs
  rw [(stackOffsetsRust_eq sizes h).2, stackOffsets_snd]
  exact le_log2Ceil (List.le_sum_of_mem (List.mem_map_of_mem hs))

/-- The blocks' total, at most `2^M` each. -/
theorem sum_pow_le {sizes : List ℕ} {M : ℕ} (h : ∀ s ∈ sizes, s ≤ M) :
    (sizes.map (2 ^ ·)).sum ≤ sizes.length * 2 ^ M := by
  have := List.sum_le_length_nsmul (sizes.map (2 ^ ·)) (2 ^ M) (by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_le_pow_right (by norm_num) (h s hs))
  simpa using this

/-- **`stack_offsets`' log size is below `64`** while the blocks' total is at most `2^63`. -/
theorem stackOffsetsRust_lt (sizes : List ℕ) (h : (sizes.map (2 ^ ·)).sum ≤ 2 ^ 63) :
    (stackOffsetsRust sizes).2 < 64 := by
  rw [(stackOffsetsRust_eq sizes (by omega)).2, stackOffsets_snd]
  have := log2Ceil_le h
  omega

/-! ## The bus stackings -/

/-- **A bus stacking is deep enough**: its depth at least every framework size and every block's `log_rows`, and
    below `64` (`verify_bus_balance`'s `require`, and what its points' slices need). -/
structure BusSideOk (fw : List ℕ) (bs : List BusBlock) : Prop where
  framework : ∀ s ∈ fw, s ≤ (busLayoutRust fw bs).depth
  blocks : ∀ b ∈ bs, b.logRows ≤ (busLayoutRust fw bs).depth
  depth : (busLayoutRust fw bs).depth < 64

theorem busSideOk {fw : List ℕ} {bs : List BusBlock} (hfw : ∀ s ∈ fw, s ≤ 30)
    (hbs : ∀ b ∈ bs, b.logRows ≤ 30) (hlen : fw.length + bs.length ≤ 2 ^ 32) : BusSideOk fw bs := by
  have hs : ∀ s ∈ fw ++ bs.map (·.logRows), s ≤ 30 := by
    intro s h
    rcases List.mem_append.mp h with h | h
    · exact hfw s h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      exact hbs b hb
  have hsum := sum_pow_le hs
  simp only [List.length_append, List.length_map] at hsum
  have h63 : ((fw ++ bs.map (·.logRows)).map (2 ^ ·)).sum ≤ 2 ^ 63 :=
    le_trans hsum (le_trans (Nat.mul_le_mul_right _ hlen) (by norm_num))
  have hlog := stackOffsetsRust_log (fw ++ bs.map (·.logRows)) (by omega)
  refine ⟨fun s h ↦ hlog s (List.mem_append_left _ h), fun b h ↦ hlog _ (List.mem_append_right _ ?_),
    stackOffsetsRust_lt _ h63⟩
  exact List.mem_map_of_mem h

/-- **The three bus stackings of a layout are deep enough** (`verify_bus_balance`'s `push`, `pull`, `count`). -/
structure BusLayoutOk (l : LayoutRust) : Prop where
  push : BusSideOk [0, l.logMemory, l.logBytecode] l.push
  pull : BusSideOk [0, l.logMemory, l.logBytecode] l.pull
  count : BusSideOk [] l.count

theorem LayoutBounds.busLayoutOk {l : LayoutRust} (h : LayoutBounds l) : BusLayoutOk l := by
  have hb := h.blocks
  have hfw : ∀ s ∈ [0, l.logMemory, l.logBytecode], s ≤ 30 := by
    have := h.logMemory; have := h.logBytecode; simp; omega
  obtain ⟨h1, h2, h3⟩ := h.counts
  refine ⟨busSideOk hfw (fun b hb' ↦ (hb b (by simp [hb'])).1) (by simp; omega),
    busSideOk hfw (fun b hb' ↦ (hb b (by simp [hb'])).1) (by simp; omega),
    busSideOk (by simp) (fun b hb' ↦ (hb b (by simp [hb'])).1) (by simp; omega)⟩

/-! ## The column kappas' sources -/

/-- Where a column's kappa comes from: `log_memory`, `log_bytecode`, column `4`'s Keccak slot width, or a table's
    height. -/
inductive Src
  | mem
  | bc
  | k4
  | ht (opcode : ℕ)
  deriving DecidableEq

/-- A source's kappa. -/
def Src.eval (lm lb : ℕ) (hs : List ℕ) : Src → ℕ
  | .mem => lm
  | .bc => lb
  | .k4 => (keccakShapeOf hs).logSteps + (keccakShapeOf hs).slotBits
  | .ht o => hs.getD o 0

/-- `column_kappas`' sources for the tables `ts`. -/
def srcOf (ts : List TableRust) : List Src :=
  ts.foldl (fun ks t ↦ ks ++ List.replicate t.width (.ht t.opcode)) [.mem, .mem, .mem, .bc, .k4]

theorem columnKappasRust_src (ts : List TableRust) (lm lb : ℕ) (hs : List ℕ) :
    columnKappasRust ts lm lb hs = (srcOf ts).map (Src.eval lm lb hs) := by
  suffices ∀ ks : List Src, ts.foldl (fun kappas t ↦ kappas ++ List.replicate t.width (hs.getD t.opcode 0))
      (ks.map (Src.eval lm lb hs)) =
        (ts.foldl (fun ks t ↦ ks ++ List.replicate t.width (Src.ht t.opcode)) ks).map (Src.eval lm lb hs) from
    this [.mem, .mem, .mem, .bc, .k4]
  induction ts with
  | nil => intro ks; rfl
  | cons t ts ih =>
    intro ks
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    simp [List.map_replicate, Src.eval]

theorem srcOf_length : (srcOf tablesRust).length = 158 := by decide +kernel

theorem srcOf_four : (srcOf tablesRust)[4]? = some .k4 := by decide +kernel

/-- Column `4` has a block of its own. -/
theorem four_mem_stackedBlocks : 4 ∈ stackedBlocksRust 158 := by decide +kernel

/-- Every Keccak slot column has the Keccak table's height. -/
theorem srcOf_slot : ∀ c < 158, (qkeccakSlotRust c).isSome → (srcOf tablesRust)[c]? = some (.ht 5) := by
  decide +kernel

/-- Every kappa is at most `36`: the sizes are at most `30` and column `4` adds the Keccak table's `6` slot bits. -/
theorem getD_le {hs : List ℕ} {M : ℕ} (hh : ∀ x ∈ hs, x ≤ M) (o : ℕ) : hs.getD o 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : hs[o]? with
  | none => simp
  | some x => exact hh x (List.mem_of_getElem? hx)

theorem src_eval_le {lm lb : ℕ} {hs : List ℕ} (hlm : lm ≤ 30) (hlb : lb ≤ 30) (hh : ∀ x ∈ hs, x ≤ 30) :
    ∀ s : Src, s.eval lm lb hs ≤ 36 := by
  have hget := getD_le hh
  have hk : (keccakShapeOf hs).slotBits = 6 := by
    rw [show keccakShapeOf hs = ⟨hs.getD opKeccakRust 0, 12⟩ from rfl, slotBits_twelve, qkeccakSlotBits_eq]
  intro s
  cases s with
  | mem => exact le_trans hlm (by norm_num)
  | bc => exact le_trans hlb (by norm_num)
  | k4 =>
    have := hget opKeccakRust
    show hs.getD opKeccakRust 0 + (keccakShapeOf hs).slotBits ≤ 36
    omega
  | ht o => exact le_trans (hget o) (by norm_num)

/-! ## `build_layout` -/

private theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r →
      r.length = l.length ∧ ∀ (i : ℕ) (x : β), r[i]? = some x → ∃ a, l[i]? = some a ∧ f a = some x
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r', hr', rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_some hr'
    refine ⟨by simp [h1], fun i x hx ↦ ?_⟩
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      exact ⟨a, rfl, hx ▸ hb⟩
    · simpa using h2 i x (by simpa using hx)

private theorem foldl_set_some :
    ∀ (L : List (ℕ × BitVec 64)) (o : List (Option (BitVec 64))) (c : ℕ),
      (L.foldl (fun offsets (p : ℕ × BitVec 64) ↦ offsets.set p.1 (some p.2)) o).getD c none ≠ none →
        o.getD c none ≠ none ∨ c ∈ L.map Prod.fst
  | [], o, c, h => .inl h
  | p :: L, o, c, h => by
    rcases foldl_set_some L _ c h with h | h
    · by_cases hc : p.1 = c
      · exact .inr (by simp [hc])
      · left
        rwa [List.getD_eq_getElem?_getD, List.getElem?_set_ne hc, ← List.getD_eq_getElem?_getD] at h
    · exact .inr (List.mem_cons_of_mem _ h)

private theorem placementRust_some {offs : List (Option (BitVec 64))} {kc : ℕ × ℕ} {q : PlacementRust}
    (h : placementRust offs kc = some (some q)) :
    q.variableCount = kc.1 ∧ ((qkeccakSlotRust kc.2).isSome ∨ offs.getD kc.2 none ≠ none) := by
  unfold placementRust at h
  split at h
  · rename_i slot hslot
    simp only [Option.map_eq_some_iff, Option.some.injEq] at h
    obtain ⟨o, -, rfl⟩ := h
    exact ⟨rfl, .inl (by simp [hslot])⟩
  · split_ifs at h
    · simp at h
    cases ho : offs.getD kc.2 none with
    | none => rw [ho] at h; simp at h
    | some o =>
      rw [ho] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨h ▸ rfl, .inr (by simp)⟩

private theorem foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) (Z : List β)
    (hz : ∀ acc, ∀ x ∈ Z, P acc → P (f acc x)) : ∀ acc, P acc → P (Z.foldl f acc) := by
  induction Z with
  | nil => intro acc h; exact h
  | cons x Z ih =>
    intro acc h
    exact ih (fun acc y hy ↦ hz acc y (List.mem_cons_of_mem _ hy)) _ (hz acc x (List.mem_cons_self ..) h)

/-- Every bus block is owned by a table, its coordinates a flush of that table's or one column. -/
theorem mem_busBlocksRust {ts : List TableRust} {hs : List ℕ} {rows : List (BitVec 64)} {b : BusBlock}
    (hb : b ∈ (busBlocksRust ts hs rows).1 ++ (busBlocksRust ts hs rows).2.1 ++ (busBlocksRust ts hs rows).2.2) :
    ∃ t ∈ ts, b.owner = t.opcode ∧
      (b.coordinates ∈ t.flushes.push ++ t.flushes.pull ∨ b.coordinates.length = 1) := by
  unfold busBlocksRust at hb
  refine foldl_inv (fun acc : List BusBlock × List BusBlock × List BusBlock ↦ ∀ b ∈ acc.1 ++ acc.2.1 ++ acc.2.2,
      ∃ t ∈ ts, b.owner = t.opcode ∧
        (b.coordinates ∈ t.flushes.push ++ t.flushes.pull ∨ b.coordinates.length = 1))
    _ _ ?_ ([], [], []) (by simp) b hb
  rintro acc ⟨⟨t, h⟩, r⟩ hx hP b hb
  have ht : t ∈ ts := (List.of_mem_zip (List.of_mem_zip hx).1).1
  simp only [List.mem_append, List.mem_map] at hb
  rcases hb with ((hb | ⟨c, hc, rfl⟩) | hb | ⟨c, hc, rfl⟩) | hb | ⟨c, hc, rfl⟩
  · exact hP b (by simp [hb])
  · exact ⟨t, ht, rfl, .inl (by simp [hc])⟩
  · exact hP b (by simp [hb])
  · exact ⟨t, ht, rfl, .inl (by simp [hc])⟩
  · exact hP b (by simp [hb])
  · exact ⟨t, ht, rfl, .inr rfl⟩

private theorem heights_five (rows : List (BitVec 64)) (h : rows.length = 6) :
    9 ≤ ((rows.zip tableLogFloorsRust).map fun (rows, floor) ↦ max (log2CeilRust rows) floor).getD 5 0 := by
  rcases rows with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rows⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  simp [tableLogFloorsRust]

private theorem stackRust_fst (kappas : List ℕ) :
    (stackRust kappas).1 = ((stackedBlocksRust kappas.length).zip
      (stackOffsetsRust ((stackedBlocksRust kappas.length).map (kappas.getD · 0))).1).foldl
        (fun offsets (p : ℕ × BitVec 64) ↦ offsets.set p.1 (some p.2)) (List.replicate kappas.length none) :=
  rfl

/-- `LayoutOk` of `build_layout`'s value, its sizes abstracted. -/
private theorem layoutOk_of {lmN lb : ℕ} {heights : List ℕ} {rows : List (BitVec 64)}
    {ps : List (Option PlacementRust)}
    (hlm : lmN ≤ 30) (hlb : lb ≤ 30) (hH : ∀ x ∈ heights, x ≤ 30) (h5 : 9 ≤ heights.getD 5 0)
    (hps : (columnKappasRust tablesRust lmN lb heights).zipIdx.mapM
      (placementRust (stackRust (columnKappasRust tablesRust lmN lb heights)).1) = some ps)
    (hB : LayoutBounds ⟨lmN, lb, tablesRust, (busBlocksRust tablesRust heights rows).1,
      (busBlocksRust tablesRust heights rows).2.1, (busBlocksRust tablesRust heights rows).2.2, ps,
      (stackRust (columnKappasRust tablesRust lmN lb heights)).2, heights, keccakShapeOf heights⟩) :
    LayoutOk ⟨lmN, lb, tablesRust, (busBlocksRust tablesRust heights rows).1,
      (busBlocksRust tablesRust heights rows).2.1, (busBlocksRust tablesRust heights rows).2.2, ps,
      (stackRust (columnKappasRust tablesRust lmN lb heights)).2, heights, keccakShapeOf heights⟩ := by
  have hks := columnKappasRust_src tablesRust lmN lb heights
  generalize hk : columnKappasRust tablesRust lmN lb heights = kappas at hps hB hks ⊢
  have hlen : kappas.length = 158 := by rw [hks, List.length_map, srcOf_length]
  have hle : ∀ k ∈ kappas, k ≤ 36 := by
    intro k hk'
    rw [hks] at hk'
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hk'
    exact src_eval_le hlm hlb hH s
  have hblen : (stackedBlocksRust kappas.length).length ≤ 158 := by
    have := List.length_filter_le (fun c ↦ (qkeccakSlotRust c).isNone && !isOutputLaneRust c)
      (List.range kappas.length)
    simp only [List.length_range] at this
    exact hlen ▸ this
  set sizes := (stackedBlocksRust kappas.length).map (kappas.getD · 0) with hsizes
  have hsum : (sizes.map (2 ^ ·)).sum ≤ 2 ^ 63 := by
    have := sum_pow_le (sizes := sizes) (M := 36) (by
      intro s hs
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs
      exact getD_le hle c)
    rw [hsizes, List.length_map] at this
    calc _ ≤ _ := this
      _ ≤ 158 * 2 ^ 36 := Nat.mul_le_mul_right _ hblen
      _ ≤ 2 ^ 63 := by norm_num
  have hlog := stackOffsetsRust_log sizes (by omega)
  obtain ⟨hpl, hpt⟩ := mapM_some hps
  have hat : ∀ (c : ℕ) (q : PlacementRust), ps[c]? = some (some q) →
      kappas[c]? = some q.variableCount ∧
        ((qkeccakSlotRust c).isSome ∨ (stackRust kappas).1.getD c none ≠ none) := by
    intro c q hq
    obtain ⟨a, ha, hpa⟩ := hpt c _ hq
    rw [List.getElem?_zipIdx] at ha
    cases hkc : kappas[c]? with
    | none => rw [hkc] at ha; cases ha
    | some k =>
      rw [hkc] at ha
      simp only [Option.map_some, Option.some.injEq, zero_add] at ha
      subst ha
      obtain ⟨h1, h2⟩ := placementRust_some hpa
      exact ⟨by rw [h1], h2⟩
  refine ⟨hB, by show ps.length = (columnKappasRust ..).length; rw [hk, hpl, List.length_zipIdx],
    fun c q hq ↦ by show (columnKappasRust ..)[c]? = _; rw [hk]; exact (hat c q hq).1, fun c q hq ↦ ?_,
    ⟨le_max_left _ _, max_lt (by norm_num) (stackOffsetsRust_lt sizes hsum)⟩, ⟨rfl, h5, getD_le hH 5⟩, rfl,
    fun b hb ↦ ?_⟩
  · obtain ⟨hkq, hslot | hoff⟩ := hat c q hq
    · have hc : c < 158 := hlen ▸ (List.getElem?_eq_some_iff.mp hkq).1
      have hsrc := srcOf_slot c hc hslot
      have hkq' := hkq
      rw [hks, List.getElem?_map, hsrc, Option.map_some, Option.some.injEq] at hkq'
      have h4 : kappas.getD 4 0 ∈ sizes :=
        List.mem_map_of_mem (by rw [hlen]; exact four_mem_stackedBlocks)
      have h4v : kappas.getD 4 0 = heights.getD 5 0 + (keccakShapeOf heights).slotBits := by
        rw [List.getD_eq_getElem?_getD, hks, List.getElem?_map, srcOf_four]
        rfl
      have := hlog _ h4
      show q.variableCount ≤ max 16 (stackOffsetsRust sizes).2
      have : q.variableCount = heights.getD 5 0 := by rw [← hkq']; rfl
      omega
    · rw [stackRust_fst] at hoff
      rcases foldl_set_some _ _ c hoff with h | h
      · exact absurd (by simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl) h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        have hm : kappas.getD p.1 0 ∈ sizes := List.mem_map_of_mem (List.of_mem_zip hp).1
        rw [List.getD_eq_getElem?_getD, hkq, Option.getD_some] at hm
        exact le_trans (hlog _ hm) (le_max_right _ _)
  · obtain ⟨t, ht, ho, hc⟩ := mem_busBlocksRust hb
    refine ⟨ho ▸ tablesRust_opcode t ht, ?_⟩
    rcases hc with hc | hc
    · exact tablesRust_coords t ht _ hc
    · omega

/-- **`build_layout`'s value satisfies `LayoutOk`**, for every bytecode length, `log_memory` and six tables' row
    counts it accepts. -/
theorem buildLayoutRust_ok {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    (h : buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) : LayoutOk l := by
  have hB := buildLayoutRust_bounds h hrows
  unfold buildLayoutRust at h
  cases hs : log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, hps, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    have hrows' : ∀ r ∈ rows.map BitVec.toNat, r ≤ 2 ^ 30 := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      have := List.all_eq_true.mp h3 x hx
      simp only [decide_eq_true_eq, BitVec.le_def] at this
      simpa using this
    have hH := tableLogHeights_le _ hrows'
    rw [← tableLogHeightsRust_eq] at hH
    exact layoutOk_of (by rw [BitVec.le_def] at h2; simpa using h2) (by omega) hH (heights_five rows hrows) hps hB

/-- The bus stackings of `build_layout`'s value are deep enough. -/
theorem buildLayoutRust_busOk {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    (h : buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) : BusLayoutOk l :=
  LayoutBounds.busLayoutOk (buildLayoutRust_ok h hrows).bounds

end Rv64mc.Proof.Layout.LayoutOkModel

/-- info: 'Rv64mc.Proof.Layout.LayoutOkModel.stackOffsetsRust_log' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkModel.stackOffsetsRust_log

/-- info: 'Rv64mc.Proof.Layout.LayoutOkModel.stackOffsetsRust_lt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkModel.stackOffsetsRust_lt

/-- info: 'Rv64mc.Proof.Layout.LayoutOkModel.LayoutBounds.busLayoutOk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkModel.LayoutBounds.busLayoutOk

/-- info: 'Rv64mc.Proof.Layout.LayoutOkModel.buildLayoutRust_ok' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkModel.buildLayoutRust_ok

/-- info: 'Rv64mc.Proof.Layout.LayoutOkModel.buildLayoutRust_busOk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkModel.buildLayoutRust_busOk
