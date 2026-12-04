/-
  Rv64mcFaithful.ProofF.Walk.Obligations.LayoutColumns

  **What a layout `build_layout` made gives `walk`'s callees, and what `walk`'s steps return.** Neutral: it imports
  no completeness module (`Rv64mc/Model/Complete`) and no `BoolVerdict` obligation module, so `walk`'s safety,
  `BoolVerdict` and budget obligations may all import it.

  * `buildLayoutRust_open`: `build_layout`'s checks and the layout it returns, opened once for every proof below.
  * `LayoutOk`, `layoutOk`: every column's size (`column_kappas`), each placement of its column's size, every size at
    most `stack_log`, the bus's columns and `QKECCAK`'s sizes, each table's columns at its height.
  * `le_pushDepth`, `busDepth_le`: the push side's depth (`bus_layout`'s over the framework's three rows and the push
    blocks) bounds both logs, every block's `log_rows` and every table height, and is positive. Every table pushes,
    so every pull and count block's height is a push block's.
  * `returns_bus`, `returns_tablePhase`, `returns_public`, `returns_keccakPhase`, `returns_ringSwitch`,
    `returns_readOod`, `returns_announced`: the shapes `walk`'s steps return, each column claim of its column's size.

  ## Main definitions

  * `LayoutOk`

  ## Main results

  * `buildLayoutRust_open`, `buildLayoutRust_heights_le`, `layoutOk`, `le_pushDepth`, `busDepth_le`
  * `returns_sumcheck`, `returns_bus`, `returns_tablePhase`, `returns_public`, `returns_keccakPhase`,
    `returns_ringSwitch`, `returns_readOod`, `returns_announced`
-/

import Rv64mc.Model.Walk

namespace Rv64mc.ProofF.Layout

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## `build_layout`'s result -/

/-- **`build_layout`'s checks and the layout it returns**: `log_memory` in `1..30`, every row count at most `2^30`, a
log length in `4..34`; the heights from the rows and the floors, the columns' sizes (`column_kappas`), their
placements on the stack, the blocks, `stack_log` and `keccak_shape`. -/
theorem buildLayoutRust_open {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) :
    ∃ (logLength : Nat) (ps : List (Option Model.PlacementRust)),
      let H := (rows.zip Model.tableLogFloorsRust).map fun (rows, floor) => max (Model.log2CeilRust rows) floor
      let K := Model.columnKappasRust Model.tablesRust lm.toNat (logLength - 4) H
      let B := Model.busBlocksRust Model.tablesRust H rows
      (1#64 ≤ lm ∧ lm ≤ 30#64 ∧ (rows.all fun rows => rows ≤ 1#64 <<< 30) ∧ 4 ≤ logLength ∧ logLength ≤ 34) ∧
        K.zipIdx.mapM (Model.placementRust (Model.stackRust K).1) = some ps ∧
        l = ⟨lm.toNat, logLength - 4, Model.tablesRust, B.1, B.2.1, B.2.2, ps, (Model.stackRust K).2, H,
          Model.keccakShapeOf H⟩ := by
  unfold Model.buildLayoutRust at h
  cases hs : Model.log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
  rw [hs] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  split_ifs at h with hc
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨ps, hps, rfl⟩ := h
  exact ⟨logLength, ps, hc, hps, rfl⟩

/-- **Every table height of a built layout is at most `30`**: a row count at most `2^30`, a floor at most `9`. -/
theorem buildLayoutRust_heights_le {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) : ∀ x ∈ l.tableLogHeights, x ≤ 30 := by
  obtain ⟨logLength, ps, ⟨-, -, h3, -, -⟩, -, rfl⟩ := buildLayoutRust_open h
  have hrows' : ∀ r ∈ rows.map BitVec.toNat, r ≤ 2 ^ 30 := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have := List.all_eq_true.mp h3 x hx
    simp only [decide_eq_true_eq, BitVec.le_def] at this
    simpa using this
  have hH := Model.tableLogHeights_le _ hrows'
  rw [← Model.tableLogHeightsRust_eq] at hH
  exact hH

/-! ## The stack -/

private theorem two_pow_le_log2Ceil {k N : Nat} (h : 2 ^ k ≤ N) : k ≤ log2Ceil N := by
  by_contra hlt
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
  have hm := Nat.one_le_two_pow (n := m)
  unfold log2Ceil bitLength at hlt
  split at hlt
  · omega
  · rename_i h0
    have h2 := (Nat.log2_lt h0).mp (show (N - 1).log2 < m by omega)
    omega

private theorem stackFold_snd (size : Nat → Nat) : ∀ (Q o : List Nat) (t : Nat),
    (Q.foldl (fun (acc : List Nat × Nat) i => (acc.1.set i acc.2, acc.2 + 2 ^ size i)) (o, t)).2 =
      t + (Q.map fun i => 2 ^ size i).sum
  | [], _, _ => by simp
  | i :: Q, o, t => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, stackFold_snd size Q]
    omega

/-- **A block's size is at most the stack's log-size**, while the blocks' total fits a `u64`. -/
theorem le_stackOffsets {sizes : List Nat} (h : (sizes.map (2 ^ ·)).sum < 2 ^ 64) :
    ∀ x ∈ sizes, x ≤ (Model.stackOffsetsRust sizes).2 := by
  intro x hx
  rw [(Model.stackOffsetsRust_eq sizes h).2]
  unfold stackOffsets
  dsimp only
  rw [stackFold_snd, Nat.zero_add, ((List.mergeSort_perm _ _).map _).sum_eq]
  have hr : ((List.range sizes.length).map fun i => 2 ^ sizes.getD i 0) = sizes.map (2 ^ ·) := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getElem?_eq_getElem h1]
  rw [hr]
  exact two_pow_le_log2Ceil (List.le_sum_of_mem (List.mem_map_of_mem hx))

/-- **The push side's depth bounds both logs and every push block's height**, on a layout `build_layout` made. -/
theorem le_pushDepth {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) :
    ∀ x ∈ [0, l.logMemory, l.logBytecode] ++ l.push.map (·.logRows),
      x ≤ (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth := by
  have hb := Model.buildLayoutRust_bounds h hrows
  refine le_stackOffsets ?_
  have hle : ∀ y ∈ ([0, l.logMemory, l.logBytecode] ++ l.push.map (·.logRows)).map (2 ^ ·), y ≤ 2 ^ 30 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    refine Nat.pow_le_pow_right (by decide) ?_
    rcases List.mem_append.1 hz with hz | hz
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · omega
      · exact hb.logMemory
      · exact hb.logBytecode
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hz
      exact (hb.blocks b (List.mem_append_left _ (List.mem_append_left _ hb'))).1
  have := List.sum_le_length_nsmul _ _ hle
  simp only [List.length_map, List.length_append, List.length_cons, List.length_nil, smul_eq_mul] at this
  have h2 : (0 + 1 + 1 + 1 + l.push.length) * 2 ^ 30 ≤ 1027 * 2 ^ 30 :=
    Nat.mul_le_mul_right _ (by have := hb.counts.1; omega)
  omega

/-! ## The layout's columns -/

private theorem tables_shape :
    tables.map (fun t => (t.width, t.opcode)) = [(13, 0), (13, 1), (7, 2), (14, 3), (14, 4), (92, 5)] := by
  decide +kernel

/-- **`column_kappas`, column by column**: the three memory columns, the bytecode's, `QKECCAK`'s, then each table's
columns at its height. -/
private theorem kappas_eq (lm lb h0 h1 h2 h3 h4 h5 : Nat) :
    Model.columnKappasRust Model.tablesRust lm lb [h0, h1, h2, h3, h4, h5] = [lm, lm, lm, lb, h5 + 6] ++
      List.replicate 13 h0 ++ List.replicate 13 h1 ++ List.replicate 7 h2 ++
      List.replicate 14 h3 ++ List.replicate 14 h4 ++ List.replicate 92 h5 := by
  have e : ∀ hs : List Nat, tables.flatMap (fun t => List.replicate t.width (hs.getD t.opcode 0)) =
      (tables.map fun t => (t.width, t.opcode)).flatMap (fun p => List.replicate p.1 (hs.getD p.2 0)) :=
    fun hs => by rw [List.flatMap_map]
  rw [Model.columnKappasRust_eq]
  unfold columnKappas
  rw [e, tables_shape, show qkeccakSlotBits = 6 by decide +kernel]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.append_assoc]
  rfl

private theorem blocks_mem : [0, 3, 4, 5, 18, 31, 38, 52].all (· ∈ Model.stackedBlocksRust 158) = true := by
  decide +kernel

private theorem mapM_getElem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ (i : Nat) (b : β), r[i]? = some b →
      ∃ a, l[i]? = some a ∧ f a = some b
  | [], r, h, i, b, hb => by simp at h; subst h; simp at hb
  | a :: l, r, h, i, b, hb => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some x =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some r' =>
        simp only [ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb; exact ⟨a, rfl, ha⟩
        | succ i => simpa using mapM_getElem hl i b (by simpa using hb)

private theorem placement_kappa {offs : List (Option (BitVec 64))} {kc : Nat × Nat} {p : Model.PlacementRust}
    (h : Model.placementRust offs kc = some (some p)) : p.variableCount = kc.1 := by
  unfold Model.placementRust at h
  split at h
  · cases ho : offs.getD 4 none <;> simp only [ho, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at h
    subst h; rfl
  · split_ifs at h
    · simp at h
    · cases ho : offs.getD kc.2 none <;> simp only [ho, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at h
      subst h; rfl

private theorem kappas_table (a b c d e h0 h1 h2 h3 h4 h5 : Nat) :
    ∀ t < 6, ∀ j < Model.tableWidthsRust.getD t 0,
      ([a, b, c, d, e] ++ List.replicate 13 h0 ++ List.replicate 13 h1 ++ List.replicate 7 h2 ++
        List.replicate 14 h3 ++ List.replicate 14 h4 ++ List.replicate 92 h5).getD
        (Model.globalColumnBasesRust.getD t 0 + j) 0 = [h0, h1, h2, h3, h4, h5].getD t 0 := by
  rw [show Model.tableWidthsRust = [13, 13, 7, 14, 14, 92] by decide +kernel,
    show Model.globalColumnBasesRust = [5, 18, 31, 38, 52, 66] by decide +kernel]
  intro t ht j hj
  interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at hj ⊢ <;>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil, List.getElem?_replicate] <;>
    split_ifs <;> first | rfl | omega

theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some x =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some r' =>
        simp only [ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [mapM_length hl]

/-- What `walk` needs of a layout `build_layout` made: its columns' sizes (`kappas`), each placement of its
column's size, every size at most `stack_log`, and `verify_keccak`'s shape. `place` and `le` give
`PlacementsFitObligation`. -/
structure LayoutOk (l : Model.LayoutRust) (K : List Nat) : Prop where
  place : ∀ c p, l.placements.getD c none = some p → p.variableCount = K.getD c 0
  le : ∀ c, K.getD c 0 ≤ l.stackLog
  bus : K.getD 0 0 = l.logMemory ∧ K.getD 1 0 = l.logMemory ∧ K.getD 2 0 = l.logMemory ∧
    K.getD 3 0 = l.logBytecode
  qk : K.getD 4 0 = l.keccak.logSteps + l.keccak.slotBits
  table : ∀ t < 6, ∀ j < Model.tableWidthsRust.getD t 0,
    K.getD (Model.globalColumnBasesRust.getD t 0 + j) 0 = l.tableLogHeights.getD t 0
  heights : l.tableLogHeights.length = 6
  tables : l.tables = Model.tablesRust
  depth : l.logMemory ≤ (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth ∧
    l.logBytecode ≤ (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth

/-- **`build_layout`'s layouts are `LayoutOk`** at their column sizes. -/
theorem layoutOk {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) :
    LayoutOk l (Model.columnKappasRust Model.tablesRust l.logMemory l.logBytecode l.tableLogHeights) := by
  have hb := Model.buildLayoutRust_bounds h hrows
  have hd1 := le_pushDepth h hrows l.logMemory (by simp)
  have hd2 := le_pushDepth h hrows l.logBytecode (by simp)
  have hH := buildLayoutRust_heights_le h
  obtain ⟨logLength, ps, -, hps, rfl⟩ := buildLayoutRust_open h
  dsimp only at hH ⊢
  set H := (rows.zip Model.tableLogFloorsRust).map fun (rows, floor) => max (Model.log2CeilRust rows) floor
  have hHl : H.length = 6 := hb.heights
  obtain ⟨h0, h1, h2, h3, h4, h5, hH6⟩ : ∃ h0 h1 h2 h3 h4 h5, H = [h0, h1, h2, h3, h4, h5] := by
    match H, hHl with
    | [h0, h1, h2, h3, h4, h5], _ => exact ⟨h0, h1, h2, h3, h4, h5, rfl⟩
  have hHle : h0 ≤ 30 ∧ h1 ≤ 30 ∧ h2 ≤ 30 ∧ h3 ≤ 30 ∧ h4 ≤ 30 ∧ h5 ≤ 30 := by
    simp only [hH6, List.mem_cons, List.not_mem_nil, or_false] at hH
    exact ⟨hH _ (by simp), hH _ (by simp), hH _ (by simp), hH _ (by simp), hH _ (by simp), hH _ (by simp)⟩
  have hlm := hb.logMemory
  have hlb := hb.logBytecode
  simp only at hlm hlb
  have hKeq : Model.columnKappasRust Model.tablesRust lm.toNat (logLength - 4) H =
      [lm.toNat, lm.toNat, lm.toNat, logLength - 4, h5 + 6] ++ List.replicate 13 h0 ++
      List.replicate 13 h1 ++ List.replicate 7 h2 ++ List.replicate 14 h3 ++ List.replicate 14 h4 ++
      List.replicate 92 h5 := by rw [hH6, kappas_eq]
  rw [hKeq] at hps ⊢
  set K := [lm.toNat, lm.toNat, lm.toNat, logLength - 4, h5 + 6] ++ List.replicate 13 h0 ++
    List.replicate 13 h1 ++ List.replicate 7 h2 ++ List.replicate 14 h3 ++ List.replicate 14 h4 ++
    List.replicate 92 h5 with hK
  have hKl : K.length = 158 := by
    simp only [hK, List.length_append, List.length_cons, List.length_replicate, List.length_nil]
  have hKmem : ∀ v ∈ K, v = lm.toNat ∨ v = logLength - 4 ∨ v = h5 + 6 ∨ v = h0 ∨ v = h1 ∨ v = h2 ∨ v = h3 ∨
      v = h4 ∨ v = h5 := by
    intro v hv
    rw [hK] at hv
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, true_and] at hv
    omega
  -- the blocks' total fits a `u64`, and every listed column is a block
  set blocks := Model.stackedBlocksRust K.length
  have hsum : ((blocks.map (K.getD · 0)).map (2 ^ ·)).sum < 2 ^ 64 := by
    have hle : ∀ x ∈ (blocks.map (K.getD · 0)).map (2 ^ ·), x ≤ 2 ^ 36 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
      refine Nat.pow_le_pow_right (by decide) ?_
      rw [List.getD_eq_getElem?_getD]
      cases hc : K[c]? with
      | none => simp
      | some v =>
        have hv := hKmem v (List.mem_of_getElem? hc)
        simp only [Option.getD_some]
        omega
    have hbl : blocks.length ≤ 158 := by
      simp only [blocks, Model.stackedBlocksRust, hKl]
      exact (List.length_filter_le _ _).trans (by simp)
    have := List.sum_le_length_nsmul _ _ hle
    simp only [List.length_map, smul_eq_mul] at this
    have h36 : blocks.length * 2 ^ 36 ≤ 158 * 2 ^ 36 := Nat.mul_le_mul_right _ hbl
    omega
  have hblk : ∀ c ∈ [0, 3, 4, 5, 18, 31, 38, 52], K.getD c 0 ≤ (Model.stackRust K).2 := by
    intro c hc
    have hcb : c ∈ blocks := by
      simp only [blocks, hKl]; exact of_decide_eq_true (List.all_eq_true.1 blocks_mem c hc)
    exact (le_stackOffsets hsum _ (List.mem_map_of_mem hcb)).trans (le_max_right 16 _)
  have hk : ∀ c, K.getD c 0 ≤ (Model.stackRust K).2 := by
    have e0 : lm.toNat ≤ (Model.stackRust K).2 := hblk 0 (by simp)
    have e3 : logLength - 4 ≤ (Model.stackRust K).2 := hblk 3 (by simp)
    have e4 : h5 + 6 ≤ (Model.stackRust K).2 := hblk 4 (by simp)
    have e5 : h0 ≤ (Model.stackRust K).2 := hblk 5 (by simp)
    have e18 : h1 ≤ (Model.stackRust K).2 := hblk 18 (by simp)
    have e31 : h2 ≤ (Model.stackRust K).2 := hblk 31 (by simp)
    have e38 : h3 ≤ (Model.stackRust K).2 := hblk 38 (by simp)
    have e52 : h4 ≤ (Model.stackRust K).2 := hblk 52 (by simp)
    intro c
    rw [List.getD_eq_getElem?_getD]
    cases hc : K[c]? with
    | none => simp
    | some v =>
      have hv := hKmem v (List.mem_of_getElem? hc)
      simp only [Option.getD_some]
      omega
  refine ⟨fun c p hp => ?_, hk, ?_, ?_, ?_, hHl, rfl, hd1, hd2⟩
  · -- a placement has its column's size
    rw [List.getD_eq_getElem?_getD] at hp
    cases hc : ps[c]? with
    | none => rw [hc] at hp; cases hp
    | some o =>
      rw [hc] at hp
      simp only [Option.getD_some] at hp
      subst hp
      obtain ⟨kc, hkc, hpl⟩ := mapM_getElem hps c _ hc
      rw [placement_kappa hpl]
      rw [List.getElem?_zipIdx] at hkc
      cases hK' : K[c]? with
      | none => rw [hK'] at hkc; cases hkc
      | some v =>
        rw [hK'] at hkc
        simp only [Option.map_some, Option.some.injEq] at hkc
        subst hkc
        simp [List.getD_eq_getElem?_getD, hK']
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · show h5 + 6 = _
    rw [hH6, Model.keccakShapeOf, Model.keccakDepthRust, Model.slotBits_twelve, show qkeccakSlotBits = 6 by
      decide +kernel]
    rfl
  · intro t ht j hj
    simp only [Model.tableWidthsRust] at hj
    rw [show Model.globalColumnBasesRust = [5, 18, 31, 38, 52, 66] by decide +kernel]
    rw [hH6]
    exact kappas_table _ _ _ _ _ _ _ _ _ _ _ t ht j hj

/-! ## The push side's depth -/

private theorem tables_push : Model.tablesRust.all (fun t => !t.flushes.push.isEmpty) = true := by decide +kernel

/-- **The blocks' heights**: one per push flush, pull flush and count column, at its table's height. -/
private theorem blocks_logRows : ∀ (L : List ((Model.TableRust × Nat) × BitVec 64)) (a b c : List BusBlock),
    let r := L.foldl (fun acc ((table, height), rows) =>
      let block := fun (coordinates : List Form) =>
        ({ logRows := height, rows := rows.toNat, coordinates, owner := table.opcode } : BusBlock)
      (acc.1 ++ table.flushes.push.map block, acc.2.1 ++ table.flushes.pull.map block,
        acc.2.2 ++ table.countColumns.map fun l => block [Model.colRust l 0])) (a, b, c)
    r.1.map (·.logRows) = a.map (·.logRows) ++ L.flatMap (fun e => e.1.1.flushes.push.map fun _ => e.1.2) ∧
      r.2.1.map (·.logRows) = b.map (·.logRows) ++ L.flatMap (fun e => e.1.1.flushes.pull.map fun _ => e.1.2) ∧
      r.2.2.map (·.logRows) = c.map (·.logRows) ++ L.flatMap (fun e => e.1.1.countColumns.map fun _ => e.1.2)
  | [], a, b, c => by simp
  | ((t, h), rw) :: L, a, b, c => by
    obtain ⟨e1, e2, e3⟩ := blocks_logRows L
      (a ++ t.flushes.push.map fun co => { logRows := h, rows := rw.toNat, coordinates := co, owner := t.opcode })
      (b ++ t.flushes.pull.map fun co => { logRows := h, rows := rw.toNat, coordinates := co, owner := t.opcode })
      (c ++ t.countColumns.map fun l =>
        { logRows := h, rows := rw.toNat, coordinates := [Model.colRust l 0], owner := t.opcode })
    simp only [List.foldl_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; simp [Function.comp_def]
    · rw [e2]; simp [Function.comp_def]
    · rw [e3]; simp [Function.comp_def]

/-- **The push side's depth bounds both logs, every block and every table height, and is positive**: every table
pushes, so each pull and count block's height, and each table's, is a push block's. -/
theorem busDepth_le {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) :
    let d := (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth
    l.logMemory ≤ d ∧ l.logBytecode ≤ d ∧ (∀ b ∈ l.push ++ l.pull ++ l.count, b.logRows ≤ d) ∧ 0 < d ∧
      ∀ x ∈ l.tableLogHeights, x ≤ d := by
  intro d
  have hb := Model.buildLayoutRust_bounds h hrows
  have hd := le_pushDepth h hrows
  obtain ⟨L, hLt, hLh, e1, e2, e3⟩ : ∃ L : List ((Model.TableRust × Nat) × BitVec 64),
      (∀ e ∈ L, e.1.1 ∈ Model.tablesRust) ∧ (∀ x ∈ l.tableLogHeights, ∃ e ∈ L, e.1.2 = x) ∧
      l.push.map (·.logRows) = L.flatMap (fun e => e.1.1.flushes.push.map fun _ => e.1.2) ∧
      l.pull.map (·.logRows) = L.flatMap (fun e => e.1.1.flushes.pull.map fun _ => e.1.2) ∧
      l.count.map (·.logRows) = L.flatMap (fun e => e.1.1.countColumns.map fun _ => e.1.2) := by
    have hHl := hb.heights
    obtain ⟨logLength, ps, -, -, rfl⟩ := buildLayoutRust_open h
    obtain ⟨e1, e2, e3⟩ := blocks_logRows ((Model.tablesRust.zip
      ((rows.zip Model.tableLogFloorsRust).map fun (rows, floor) => max (Model.log2CeilRust rows) floor)).zip rows)
      [] [] []
    simp only [List.map_nil, List.nil_append] at e1 e2 e3
    refine ⟨_, fun e he => (List.of_mem_zip (List.of_mem_zip he).1).1, fun x hx => ?_, e1, e2, e3⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only at hHl hi
    have hT : Model.tablesRust.length = 6 := rfl
    refine ⟨_, List.getElem_mem (n := i) (by simp [hT, hHl, hrows]; omega), ?_⟩
    simp [List.getElem_zip]
  have hpush : ∀ e ∈ L, e.1.2 ≤ d := by
    intro e he
    have hne := List.all_eq_true.1 tables_push e.1.1 (hLt e he)
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (by simpa using hne)
    refine hd _ (List.mem_append_right _ ?_)
    rw [e1]
    exact List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨f, hf, rfl⟩⟩
  refine ⟨hd _ (by simp), hd _ (by simp), fun b hbm => ?_,
    Nat.lt_of_lt_of_le hb.logMemory1 (hd _ (by simp)), fun x hx => ?_⟩
  · rcases List.mem_append.1 hbm with hbm | hbm
    · rcases List.mem_append.1 hbm with hbm | hbm
      · exact hd _ (List.mem_append_right _ (List.mem_map_of_mem hbm))
      · have := List.mem_map_of_mem (f := (·.logRows)) hbm
        rw [e2] at this
        obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 this
        obtain ⟨_, -, hx⟩ := List.mem_map.1 hx
        exact hx ▸ hpush e he
    · have := List.mem_map_of_mem (f := (·.logRows)) hbm
      rw [e3] at this
      obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 this
      obtain ⟨_, -, hx⟩ := List.mem_map.1 hx
      exact hx ▸ hpush e he
  · obtain ⟨e, he, rfl⟩ := hLh x hx
    exact hpush e he

/-! ## What `walk`'s steps return -/

theorem returns_ofOption {α : Type} (o : Option α) :
    Model.Returns (Model.TM.ofOption o) fun a => o = some a := by
  intro t a t' h
  cases o with
  | none => simp [Model.TM.ofOption, Model.TM.fail, StateT.run] at h
  | some b =>
    simp only [Model.TM.ofOption, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem returns_mapM_idx {α β : Type} (f : α → Model.TM β) (R : α → β → Prop)
    (hf : ∀ a, Model.Returns (f a) (R a)) : ∀ l : List α,
      Model.Returns (l.mapM f) fun r => r.length = l.length ∧ ∀ i (hr : i < r.length) (hl : i < l.length), R l[i] r[i]
  | [] => Model.Returns.pure ⟨rfl, fun i hr => by simp at hr⟩
  | a :: l => by
    rw [List.mapM_cons]
    refine Model.Returns.bind (hf a) fun b hb => Model.Returns.bind (returns_mapM_idx f R hf l) fun r hr => ?_
    refine Model.Returns.pure ⟨by simp [hr.1], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact hb
    | succ i => exact hr.2 i (by simpa using h1) (by simpa using h2)

/-- `sumcheck`'s point has a coordinate per round. -/
theorem sumcheck_length {count : Nat} :
    ∀ (eqs : List (Option E)) (acc : List E × E),
      Model.Returns (eqs.foldlM (Model.TM.sumcheckRound count) acc) fun r => r.1.length = acc.1.length + eqs.length
  | [], acc => Model.Returns.pure (by simp)
  | e :: es, acc => by
    rw [List.foldlM_cons]
    refine Model.Returns.bind (R := fun r : List E × E => r.1.length = acc.1.length + 1) ?_ fun a ha => ?_
    · exact Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.pure (by simp)
    · intro t r t' h
      have := sumcheck_length es a t r t' h
      simp only [List.length_cons] at this ⊢
      omega

/-- `sumcheck`'s point has a coordinate per round. -/
theorem returns_sumcheck (claim : E) (count : Nat) (eqs : List (Option E)) :
    Model.Returns (Model.TM.sumcheck claim count eqs) fun r => r.1.length = eqs.length := by
  intro t r t' h
  have := sumcheck_length eqs ([], claim) t r t' h
  simpa using this

private theorem returns_gkrStep (layer : Nat) (values point : List E) :
    Model.Returns (Model.gkrStepRust layer values point)
      fun r => r.2.length = point.length + if layer % 2 = 1 then 1 else 2 := by
  unfold Model.gkrStepRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bind (returns_sumcheck _ _ _) fun xc hxc => ?_
  obtain ⟨x, c⟩ := xc
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bind (Model.Returns.samples _) fun y hy => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.pure ?_
  simp only [List.length_map] at hxc
  simp only [List.length_append, hy, hxc]
  omega

private theorem returns_gkrLoop : ∀ (layer : Nat) (values point : List E),
    Model.Returns (Model.gkrLoopRust layer values point) fun r => r.2.length = point.length + layer
  | layer, values, point => by
    rw [Model.gkrLoopRust]
    split
    · rename_i hl
      refine Model.Returns.bind (returns_gkrStep layer values point) fun vp hvp => ?_
      obtain ⟨v, p⟩ := vp
      intro t r t' h
      have := returns_gkrLoop (layer - if layer % 2 = 1 then 1 else 2) v p t r t' h
      simp only at hvp
      split at hvp <;> split at this <;> omega
    · exact Model.Returns.pure (by simp; omega)
termination_by layer => layer
decreasing_by split <;> omega

private theorem returns_verifyGkr (depth : Nat) :
    Model.Returns (Model.verifyGkrRust depth) fun r => r.2.1.length = depth := by
  unfold Model.verifyGkrRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bind (returns_gkrLoop _ _ _) fun vp hvp => ?_
  obtain ⟨v, p⟩ := vp
  exact Model.Returns.pure (by simpa using hvp)

/-- **The bus's point and claims**: the GKR point as long as the push side's depth, four claims, each of its column's
size (the memory columns at `point.take log_memory`, the bytecode's at `point.take log_bytecode`). -/
theorem returns_bus {l : Model.LayoutRust} {K : List Nat} (hl : LayoutOk l K) (bc : Model.BytecodeRust) :
    Model.Returns (Model.verifyBusBalanceRust l bc) fun bus =>
      bus.point.length = (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth ∧
        bus.claims.length = 4 ∧ ∀ c ∈ bus.claims, c.point.length = K.getD c.column 0 := by
  unfold Model.verifyBusBalanceRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bind (returns_verifyGkr _) fun g hg => ?_
  obtain ⟨countRoot, point, treeValues⟩ := g
  simp only at hg
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun ⟨_, _⟩ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun ⟨_, _⟩ => Model.Returns.bindAll fun ⟨_, _⟩ => ?_
  refine Model.Returns.bindAll fun ⟨_, _⟩ => Model.Returns.pure ⟨hg, rfl, ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hl.bus
  obtain ⟨d1, d2⟩ := hl.depth
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false]
  rintro c (rfl | rfl | rfl | rfl) <;> simp only [List.length_take, hg] <;> omega

private theorem le_foldl_max : ∀ (l : List Nat) (a x : Nat), (x ∈ l ∨ x ≤ a) → x ≤ l.foldl max a
  | [], a, x, h => by simpa using h
  | y :: l, a, x, h => by
    rw [List.foldl_cons]
    refine le_foldl_max l _ x ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (h.trans (le_max_left _ _))

private theorem tables_widths : Model.tablesRust.map (·.width) = Model.tableWidthsRust := by decide +kernel

theorem getD_mem {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- **The tables' evaluations**: table `t`'s `width` values on its own columns, its point the sumcheck's at its
height, so each claim of its column's size. -/
theorem returns_tablePhase {l : Model.LayoutRust} {K : List Nat} (hl : LayoutOk l K)
    (bus : Model.BusResultRust) :
    Model.Returns (Model.tablePhaseRust l bus) fun evs =>
      evs.map (·.2.length) = Model.tableWidthsRust ∧ (∀ e ∈ evs, ∃ h ∈ l.tableLogHeights, e.1.length ≤ h) ∧
        ∀ c ∈ Model.tableClaimsRust evs, c.point.length = K.getD c.column 0 := by
  unfold Model.tablePhaseRust Model.tableSumcheckRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bind (returns_sumcheck _ _ _) fun cc hcc => ?_
  obtain ⟨ch, cl⟩ := cc
  simp only [List.length_replicate] at hcc
  refine Model.Returns.bind (returns_mapM_idx _
    (fun (th : Model.TableRust × Nat) (row : List E × List E) =>
      row.1 = ch.reverse.take th.2 ∧ row.2.length = th.1.width) (fun th => ?_) _) fun rows hrows => ?_
  · obtain ⟨table, height⟩ := th
    exact Model.Returns.bind (Model.Returns.nextScalars _) fun ev hev => Model.Returns.pure ⟨rfl, hev⟩
  refine Model.Returns.bindAll fun _ => Model.Returns.pure ?_
  rw [hl.tables] at hrows
  have hH := hl.heights
  have hT : Model.tablesRust.length = 6 := rfl
  have hB : Model.globalColumnBasesRust.length = 6 := by decide +kernel
  have hzl : (Model.tablesRust.zip l.tableLogHeights).length = 6 := by simp [hT, hH]
  have hrl : rows.length = 6 := hrows.1.trans hzl
  refine ⟨?_, fun e he => ?_, ?_⟩
  · rw [← tables_widths]
    refine List.ext_getElem (by simp [hrl, hT]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1
    rw [List.getElem_map, (hrows.2 i h1 (by omega)).2, List.getElem_map, List.getElem_zip]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    refine ⟨_, List.getElem_mem (n := i) (by omega), ?_⟩
    rw [(hrows.2 i hi (by omega)).1, List.getElem_zip, List.length_take]
    exact Nat.min_le_left _ _
  intro c hc
  unfold Model.tableClaimsRust at hc
  obtain ⟨x, hx, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hi6 : i < 6 := by simp only [List.length_zip] at hi; omega
  have hir : i < rows.length := by simp only [List.length_zip] at hi; omega
  have hiz : i < (Model.tablesRust.zip l.tableLogHeights).length := by simp [hT, hH, hi6]
  obtain ⟨hp, hw⟩ := hrows.2 i hir hiz
  simp only [List.getElem_zip] at hp hw hc
  obtain ⟨⟨value, j⟩, hj, rfl⟩ := List.mem_map.1 hc
  have hjl := List.snd_lt_of_mem_zipIdx hj
  simp only [Nat.add_zero] at hjl
  have hwi : Model.tablesRust[i].width = Model.tableWidthsRust.getD i 0 := by
    have hiT : i < Model.tablesRust.length := hT ▸ hi6
    rw [← tables_widths, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiT]; rfl
  simp only
  rw [hp, List.length_take, ← List.getD_eq_getElem _ 0 (by omega),
    show Model.globalColumnBasesRust[i] = Model.globalColumnBasesRust.getD i 0 from
      (List.getD_eq_getElem _ _ _).symm,
    hl.table i hi6 j (by omega), List.length_reverse, hcc]
  exact min_eq_left (le_foldl_max _ _ _ (Or.inl (getD_mem (by omega))))

/-- **The public input's claims**: columns 0 and 1 at `MEMORY_0`'s variables. -/
theorem returns_public {l : Model.LayoutRust} {K : List Nat} (hl : LayoutOk l K) (pi : List (BitVec 8)) :
    Model.Returns (Model.publicInputRust l pi) fun pcs =>
      pcs.length = 2 ∧ ∀ c ∈ pcs, c.point.length = K.getD c.column 0 := by
  unfold Model.publicInputRust
  refine Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bind (returns_ofOption _) fun m0 hm0 => ?_
  refine Model.Returns.bind (returns_ofOption _) fun pp hpp => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.pure ⟨rfl, ?_⟩
  have hv := hl.place 0 m0 hm0
  have hlen : pp.length = m0.variableCount := by
    split_ifs at hpp
    · cases hpp; simp
  obtain ⟨h0, h1, -, -⟩ := hl.bus
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl)
  · simp only [hlen, hv]
  · simp only [hlen, hv]; omega

private theorem returns_layer (shape : Model.KeccakShape) (step : Nat) (c : KeccakClaim) :
    Model.Returns (Model.verifyLayerRust shape step c) fun r => r.point.length = c.point.length := by
  unfold Model.verifyLayerRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bind (returns_sumcheck _ _ _) fun pv hpv => ?_
  obtain ⟨pt, v⟩ := pv
  refine Model.Returns.bindAll fun ⟨_, _⟩ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  exact Model.Returns.pure (by simpa using hpv)

private theorem returns_layers (shape : Model.KeccakShape) :
    ∀ (steps : List Nat) (c : KeccakClaim),
      Model.Returns (steps.foldlM (fun claim step => Model.verifyLayerRust shape step claim) c)
        fun r => r.point.length = c.point.length
  | [], c => Model.Returns.pure rfl
  | s :: ss, c => by
    rw [List.foldlM_cons]
    refine Model.Returns.bind (returns_layer shape s c) fun a ha => ?_
    intro t r t' h
    rw [returns_layers shape ss a t r t' h, ha]

private theorem returns_open (shape : Model.KeccakShape) (claim : KeccakClaim) (first count : Nat) (value : E) :
    Model.Returns (Model.openRust shape claim first count value) fun r => r.1.length = shape.slotBits := by
  unfold Model.openRust
  refine Model.Returns.bind (returns_sumcheck _ _ _) fun sv hsv => ?_
  obtain ⟨slot, v⟩ := sv
  exact Model.Returns.pure (by simpa using hsv)

/-- **`verify_keccak`'s points**: the outputs' and the inputs' both have `log_steps + slot_bits` coordinates. -/
private theorem returns_verifyKeccak (shape : Model.KeccakShape) (inst output : List E) :
    Model.Returns (Model.verifyKeccakRust shape inst output) fun o =>
      (∀ pw ∈ o.outputs, pw.1.length = shape.logSteps + shape.slotBits) ∧
        o.inputs.1.length = shape.logSteps + shape.slotBits := by
  unfold Model.verifyKeccakRust
  refine Model.Returns.bind (Model.Returns.require _) fun _ hreq => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bind (Model.Returns.samples _) fun seg hseg => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  dsimp only
  split <;> refine Model.Returns.bindAll fun _ => ?_
  all_goals refine Model.Returns.bind (returns_layer shape 0 _) fun c1 hc1 => ?_
  all_goals refine Model.Returns.bind (returns_layers shape _ _) fun c2 hc2 => ?_
  all_goals try
    (refine Model.Returns.bind (returns_open _ _ _ _ _) fun ⟨slot, row, v⟩ hsrv => ?_
     refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_)
  all_goals simp only [pure_bind]
  all_goals refine Model.Returns.bind (returns_sumcheck _ _ _) fun ⟨low, v⟩ hlv => ?_
  all_goals refine Model.Returns.bind (returns_open _ _ _ _ _) fun ⟨slot', row', v'⟩ hsrv' => ?_
  all_goals refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.pure ⟨?_, ?_⟩
  all_goals simp only [Option.mem_def, Option.some.injEq, reduceCtorEq, false_implies, implies_true,
    forall_eq']
  all_goals simp only [List.length_append, List.length_take, List.length_replicate, List.length_drop,
    Model.KeccakShape.packBits] at *
  all_goals omega

theorem returns_keccakPhase (l : Model.LayoutRust) (evs : List (List E × List E)) :
    Model.Returns (Model.keccakPhaseRust l evs) fun ko =>
      (∀ pw ∈ ko.1.outputs, pw.1.length = l.keccak.logSteps + l.keccak.slotBits) ∧
        ko.1.inputs.1.length = l.keccak.logSteps + l.keccak.slotBits := by
  unfold Model.keccakPhaseRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bind (returns_verifyKeccak _ _ _) fun o ho => ?_
  exact Model.Returns.bindAll fun _ => Model.Returns.pure ho

private theorem ringCoefficients_length (f g : List E) :
    (Model.ringCoefficientsRust f g).length = f.length * g.length := by
  have key : ∀ (f : List E) (acc : List E × List E), (f.foldl (fun (acc : List E × List E) fP =>
      (acc.1 ++ acc.2.map (fP * ·), acc.2.map (Model.frobenius8Rust · 1))) acc).1.length =
        acc.1.length + f.length * acc.2.length := by
    intro f
    induction f with
    | nil => intro acc; simp
    | cons a f ih => intro acc; rw [List.foldl_cons, ih]; simp only [List.length_append, List.length_map,
        List.length_cons]; ring
  simp [Model.ringCoefficientsRust, key]

/-- **The ring switch's weight**: the point it is given, `8 * 8` coefficients. -/
theorem returns_ringSwitch (point s : List E) :
    Model.Returns (Model.ringSwitchRust point s) fun r => r.2.point = point ∧ r.2.coefficients.length = 64 := by
  unfold Model.ringSwitchRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bind (Model.Returns.samples _) fun ch hch => ?_
  refine Model.Returns.pure ⟨rfl, ?_⟩
  simp [ringCoefficients_length, hch]

/-- **`read_ood`'s point** has `vars` coordinates. -/
theorem returns_readOod (vars : Nat) :
    Model.Returns (Model.readOodRust vars 15) fun r => r.1.length = vars := by
  unfold Model.readOodRust
  exact Model.Returns.bindAll fun _ => Model.Returns.bind (Model.Returns.samples _) fun _ hz =>
    Model.Returns.bindAll fun _ => Model.Returns.pure hz

theorem selectorPoint_length (s : BitVec 64) (n : Nat) : (Model.selectorPointRust s n).length = n := by
  simp [Model.selectorPointRust]

/-- **What `announced` leaves**: a layout built from six rows, `stack_log` in `16..30`, the rate in `1..4`. -/
theorem returns_announced (bc : Model.BytecodeRust) :
    Model.Returns (Model.announcedRust bc) fun a =>
      (∃ lm, Model.buildLayoutRust bc.len lm a.2.1 = some a.1) ∧ a.2.1.length = 6 ∧
        16 ≤ a.1.stackLog ∧ a.1.stackLog ≤ 30 ∧ 1 ≤ a.2.2.toNat ∧ a.2.2.toNat ≤ 4 := by
  unfold Model.announcedRust
  refine Model.Returns.bind (Model.Returns.nextScalars _) fun ann h8 => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bind (Model.Returns.require _) fun _ hrate => ?_
  refine Model.Returns.bind (returns_ofOption _) fun l hl => ?_
  refine Model.Returns.bind (Model.Returns.require _) fun _ hst => Model.Returns.pure ?_
  rw [BitVec.le_def, BitVec.le_def] at hrate
  exact ⟨⟨_, hl⟩, by simp [h8], hst.1, hst.2, by simpa using hrate.1, hrate.2⟩

theorem powersM_length (base : Model.Limbs) (n : Nat) : (Model.powersM base n).length = n := by
  have key : ∀ (l : List Nat) (st : List Model.Limbs × Model.Limbs),
      (l.foldl (fun (st : List Model.Limbs × Model.Limbs) _ => (st.1 ++ [st.2], Model.eMul st.2 base)) st).1.length =
        st.1.length + l.length := by
    intro l
    induction l with
    | nil => intro st; simp
    | cons a l ih => intro st; rw [List.foldl_cons, ih]; simp; omega
  simp [Model.powersM, key]

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Layout.buildLayoutRust_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms buildLayoutRust_open

/--
info: 'Rv64mc.ProofF.Layout.buildLayoutRust_heights_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms buildLayoutRust_heights_le

/-- info: 'Rv64mc.ProofF.Layout.layoutOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms layoutOk

/-- info: 'Rv64mc.ProofF.Layout.le_pushDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms le_pushDepth

/-- info: 'Rv64mc.ProofF.Layout.busDepth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms busDepth_le

/-- info: 'Rv64mc.ProofF.Layout.returns_sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms returns_sumcheck

/-- info: 'Rv64mc.ProofF.Layout.returns_bus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms returns_bus

/-- info: 'Rv64mc.ProofF.Layout.returns_tablePhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms returns_tablePhase

/-- info: 'Rv64mc.ProofF.Layout.returns_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms returns_public

/-- info: 'Rv64mc.ProofF.Layout.returns_keccakPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms returns_keccakPhase

/-- info: 'Rv64mc.ProofF.Layout.returns_ringSwitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms returns_ringSwitch

/-- info: 'Rv64mc.ProofF.Layout.returns_readOod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms returns_readOod

/-- info: 'Rv64mc.ProofF.Layout.returns_announced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms returns_announced

end Rv64mc.ProofF.Layout
