/-
  LeanVM.Facts.LayoutBound

  Every program-dependent cost of a run folds into the stack's size: the step cap, the memory and
  the bytecode are below it, wherever the verifier admits the layout.
-/

module

public import LeanVM.Protocol.Extraction.Fast.RunVec
public import LeanVM.Protocol.Extraction.AS.Lite
import LeanVM.Facts.Layout
import LeanVM.ToMathlib.List

/-!
# The layout bound

Every block the step cap counts sits in the stack (`stackLog_columnKappas`, `Facts/Layout.lean`):
the memory's three columns, the bytecode's counters, `q_keccak` (`2^6` times `KECCAK`'s height)
and each other table's columns. So wherever the verifier admits a layout (`buildLayoutLite`),
`stepCapLite ≤ 2^stackLog` (`stepCapLite_le_stack`), and the memory's and bytecode's log-sizes
are below `stackLog` (`logMemory_lt_stackLog`, `logBytecode_lt_stackLog`). And such a layout's
fields are small (`buildLayoutLite_facts`, `LayoutFacts`). The sizes' check admits only such
layouts, within the stack's bounds (`built_of_decSizesL`).
-/

namespace LeanVM.Extraction.Fast

open LeanVM.Parameters LeanVM.Protocol.Verifier

public section

variable {bytecode : List K} {logMemory : ℕ} {tableRows : List ℕ}

/-- The stack holds the step cap's blocks and two more memory columns. -/
private theorem stack_covers {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    stepCapLite L + 2 * 2 ^ L.logMemory ≤ 2 ^ L.stackLog := by
  unfold buildLayoutLite layoutOfLength at h
  split at h
  · cases h
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    obtain ⟨-, -, -, -, -, hrows⟩ := hc
    generalize hH : List.zipWith _ tableRows tableLogFloors = H
    have hl : H.length = 6 := by rw [← hH, List.length_zipWith, hrows]; decide +kernel
    obtain ⟨h0, h1, h2, h3, h4, h5, rfl⟩ :
        ∃ h0 h1 h2 h3 h4 h5, H = [h0, h1, h2, h3, h4, h5] :=
      match H, hl with
      | [h0, h1, h2, h3, h4, h5], _ => ⟨h0, h1, h2, h3, h4, h5, rfl⟩
    simp only [stepCapLite, stackLog_columnKappas, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos (le_max_right _ _))
    refine le_trans ?_ (le_two_pow_log2Ceil _)
    have := Nat.pow_le_pow_right two_pos (Nat.le_add_right h5 6)
    omega

/-- **The step cap is at most the stack**, wherever the verifier admits the layout. -/
theorem stepCapLite_le_stack {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    stepCapLite L ≤ 2 ^ L.stackLog := by
  have := stack_covers h
  omega

private theorem pow_lt_stack {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    2 ^ L.logMemory < 2 ^ L.stackLog ∧ 2 ^ L.logBytecode < 2 ^ L.stackLog := by
  have h1 := stack_covers h
  have : 1 ≤ 2 ^ L.logMemory := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ L.logBytecode := Nat.one_le_two_pow
  unfold stepCapLite at h1
  omega

/-- **The memory is below the stack.** -/
theorem logMemory_lt_stackLog {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    L.logMemory < L.stackLog :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).1 (pow_lt_stack h).1

/-- **The bytecode is below the stack.** -/
theorem logBytecode_lt_stackLog {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    L.logBytecode < L.stackLog :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).1 (pow_lt_stack h).2

/-! ## The layout's fields

What the run's price assumes of a layout, proved for every layout `buildLayoutLite` returns
(`buildLayoutLite_facts`): `logMemory ≤ 30`, `logBytecode ≤ 30`, at most six tables of
log-height at most `30`, every placement's offset below `2^48` (`placementsOf_index_lt`: at most
`225` columns of log-size at most `40`, a Keccak slot below `64`). -/

/-- `stackOffsets`' fold: each offset at most the running total, the total grown by at most `2^s`
per block. -/
theorem offsetsFold_le (sizes : List ℕ) (s : ℕ) (hs : ∀ i, sizes.getD i 0 ≤ s) :
    ∀ (order : List ℕ) (acc : List ℕ × ℕ), (∀ x ∈ acc.1, x ≤ acc.2) →
      (∀ x ∈ (order.foldl (fun (acc : List ℕ × ℕ) i ↦
          (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)) acc).1,
        x ≤ (order.foldl (fun (acc : List ℕ × ℕ) i ↦
          (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)) acc).2) ∧
      (order.foldl (fun (acc : List ℕ × ℕ) i ↦
          (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)) acc).2 ≤
        acc.2 + 2 ^ s * order.length := by
  intro order
  induction order with
  | nil => intro acc h; exact ⟨h, by simp⟩
  | cons i order ih =>
    intro acc h
    have hp : 2 ^ sizes.getD i 0 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (hs i)
    have hp0 : 0 < 2 ^ sizes.getD i 0 := Nat.two_pow_pos _
    obtain ⟨h1, h2⟩ := ih (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0) (fun x hx ↦ by
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · have := h x hx; dsimp only; omega
      · dsimp only; omega)
    refine ⟨h1, ?_⟩
    simp only [List.foldl_cons, List.length_cons, Nat.mul_succ] at h2 ⊢
    omega

/-- **The stack's offsets**: blocks of log-size at most `s`: every offset at most `2^s·n`. -/
theorem stackOffsets_le (sizes : List ℕ) (s : ℕ) (hs : ∀ x ∈ sizes, x ≤ s) :
    ∀ x ∈ (stackOffsets sizes).1, x ≤ 2 ^ s * sizes.length := by
  have hs' : ∀ i, sizes.getD i 0 ≤ s := fun i ↦ by
    rcases List.getD_mem_or sizes i 0 with h | h
    · exact hs _ h
    · rw [h]; omega
  unfold stackOffsets
  dsimp only
  intro x hx
  obtain ⟨h1, h2⟩ := offsetsFold_le sizes s hs' ((List.range sizes.length).mergeSort fun i j ↦
      decide (sizes.getD j 0 < sizes.getD i 0) ||
        (decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j)))
    (List.replicate sizes.length 0, 0) (fun y hy ↦ by simp [List.eq_of_mem_replicate hy])
  have := h1 x hx
  simp only [List.length_mergeSort, List.length_range, Nat.zero_add] at h2
  omega

/-- A Keccak slot is below `64`. -/
theorem keccakSlot_lt {c v : ℕ} (h : keccakSlot c = some v) : v < 64 := by
  unfold keccakSlot at h
  split at h
  · unfold keccakSlotOf at h
    split at h
    · cases h; omega
    · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hlt, -⟩ := List.idxOf?_eq_some_iff.mp hi
      have : (keccakCommitted.take qkeccakSpare).length ≤ qkeccakSpare := List.length_take_le _ _
      have : qkeccakSlots + qkeccakSpare = 64 := by decide
      omega
  · cases h

/-- **The placements' offsets**: at most `225` columns of log-size at most `40`, so at most `107`
blocks: every placement's offset below `2^48`. -/
theorem placementsOf_index_lt (kappas : List ℕ) (hn : kappas.length ≤ 225)
    (hk : ∀ x ∈ kappas, x ≤ 40) :
    ∀ o ∈ (placementsOf kappas).1, ∀ p : Placement, o = some p → p.index < 2 ^ 48 := by
  unfold placementsOf
  dsimp only
  set cols := (List.range kappas.length).filter fun c ↦
    decide ((keccakSlot c).isNone = true ∧ c ∉ keccakVirtualColumns)
  have hcl : cols.length ≤ 107 :=
    ((List.range_sublist.2 hn).filter _).length_le.trans (by decide +kernel)
  have hoff := stackOffsets_le (cols.map (kappas.getD · 0)) 40 (fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rcases List.getD_mem_or kappas i 0 with h | h
    · exact hk _ h
    · rw [h]; omega)
  generalize stackOffsets (cols.map (kappas.getD · 0)) = so at hoff
  obtain ⟨offs, tl⟩ := so
  simp only [List.length_map] at hoff
  have hT : 2 ^ 40 * cols.length ≤ 107 * 2 ^ 40 := by omega
  have hget : ∀ c, offs.getD (cols.idxOf c) 0 ≤ 107 * 2 ^ 40 := fun c ↦ by
    rcases List.getD_mem_or offs (cols.idxOf c) 0 with h | h
    · have := hoff _ h; omega
    · rw [h]; omega
  intro o ho p hp
  obtain ⟨⟨kappa, column⟩, hm, rfl⟩ := List.mem_map.1 ho
  have hkap : kappa ≤ 40 := hk _ (List.fst_mem_of_mem_zipIdx hm)
  dsimp only at hp
  generalize hks : keccakSlot column = ks at hp
  cases ks with
  | some slot =>
    obtain rfl := Option.some.inj hp.symm
    have hslot := keccakSlot_lt hks
    have h1 : slot * 2 ^ kappa ≤ 63 * 2 ^ 40 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hkap)
    have := hget qkeccak
    show offs.getD (cols.idxOf qkeccak) 0 + slot * 2 ^ kappa < 2 ^ 48
    omega
  | none =>
    dsimp only at hp
    split_ifs at hp
    obtain rfl := Option.some.inj hp.symm
    have := hget column
    show offs.getD (cols.idxOf column) 0 < 2 ^ 48
    omega

private theorem log2Ceil_le_30 {r : ℕ} (h : r ≤ 2 ^ 30) : log2Ceil r ≤ 30 := by
  unfold log2Ceil bitLength
  split
  · omega
  · have : Nat.log2 (r - 1) < 30 := (Nat.log2_lt (by omega)).2 (by omega)
    omega

/-- The tables' log-heights from their row counts: at most six, each at most `30`. -/
theorem heights_facts (rows : List ℕ) (hr : ∀ r ∈ rows, r ≤ 2 ^ 30) :
    (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows tableLogFloors).length ≤ 6 ∧
    ∀ h ∈ List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows tableLogFloors,
      h ≤ 30 := by
  have key : ∀ (rows floors : List ℕ), (∀ r ∈ rows, r ≤ 2 ^ 30) → (∀ f ∈ floors, f ≤ 30) →
      ∀ h ∈ List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows floors, h ≤ 30 := by
    intro rows
    induction rows with
    | nil => intro floors _ _ h hh; simp at hh
    | cons r rows ih =>
      intro floors hr hf h hh
      cases floors with
      | nil => simp at hh
      | cons f floors =>
        simp only [List.zipWith_cons_cons, List.mem_cons] at hh
        rcases hh with rfl | hh
        · have := log2Ceil_le_30 (hr r (by simp)); have := hf f (by simp); omega
        · exact ih floors (fun x hx ↦ hr x (by simp [hx])) (fun x hx ↦ hf x (by simp [hx])) h hh
  have hfl : tableLogFloors = [0, 0, 0, 0, 0, 9] := rfl
  refine ⟨by simp [hfl], key rows tableLogFloors hr (by rw [hfl]; intro f hf; simp at hf; omega)⟩

/-- The columns' log-sizes: `225` of them, each at most `40`. -/
theorem columnKappas_facts {lm lb : ℕ} {hs : List ℕ} (hm : lm ≤ 30) (hb : lb ≤ 30)
    (hh : ∀ h ∈ hs, h ≤ 30) :
    (columnKappas lm lb hs).length = 225 ∧ ∀ k ∈ columnKappas lm lb hs, k ≤ 40 := by
  have hg (i : ℕ) : hs.getD i 0 ≤ 30 := by
    rcases List.getD_mem_or hs i 0 with h | h
    · exact hh _ h
    · rw [h]; omega
  have hlen : (columnKappas lm lb hs).length = 5 + (tables.map Table.width).sum := by
    simp only [columnKappas, List.length_append, List.length_cons, List.length_nil,
      List.length_flatMap, List.length_replicate]
  refine ⟨by rw [hlen, Extraction.AS.tableWidthsL_eq]; rfl, fun k hk ↦ ?_⟩
  simp only [columnKappas, List.cons_append, List.mem_cons, List.nil_append, List.mem_flatMap,
    List.mem_replicate] at hk
  have : qkeccakSlotBits = 6 := rfl
  have := hg opKeccak
  rcases hk with rfl | rfl | rfl | rfl | rfl | ⟨t, -, -, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := hg t.opcode; omega

/-- What the run's price assumes of a layout. -/
structure LayoutFacts (L : LayoutLite) : Prop where
  logMemory_ge : 1 ≤ L.logMemory
  logMemory_le : L.logMemory ≤ 30
  logBytecode_le : L.logBytecode ≤ 30
  heights_length : L.tableLogHeights.length ≤ 6
  heights_le : ∀ h ∈ L.tableLogHeights, h ≤ 30
  index_lt : ∀ c, (L.placement c).index < 2 ^ 48
  /-- The `KECCAK` table's rows fill at most its height. -/
  keccakRows_le : L.keccakRows ≤ 2 ^ L.tableLogHeights.getD opKeccak 0

/-- **`buildLayoutLite`'s layouts** meet `LayoutFacts`, and the bytecode has `2^(ℓ + 4)` words. -/
theorem buildLayoutLite_facts {L : LayoutLite}
    (h : buildLayoutLite bytecode logMemory tableRows = some L) :
    LayoutFacts L ∧ log2Strict bytecode.length = some (L.logBytecode + busBits) := by
  unfold buildLayoutLite layoutOfLength at h
  split at h
  · simp at h
  · rename_i val hval
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    have hr30 : ∀ r ∈ tableRows, r ≤ 2 ^ 30 := fun r hr' ↦ by
      have := List.all_eq_true.1 c4 r hr'; simpa using this
    obtain ⟨hhl, hhm⟩ := heights_facts tableRows hr30
    obtain ⟨hkl, hkm⟩ := columnKappas_facts (lm := logMemory) (lb := val - busBits) c3
      (by simp only [busBits] at c5 ⊢; omega) hhm
    have hidx := placementsOf_index_lt (columnKappas logMemory (val - busBits)
      (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows tableLogFloors))
      (by omega) hkm
    have hrows : tableRows.getD opKeccak 0 ≤
        2 ^ (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows
          tableLogFloors).getD opKeccak 0 := by
      have hl : tableRows.length = 6 := by rw [c6]; decide +kernel
      match tableRows, hl with
      | [r0, r1, r2, r3, r4, r5], _ =>
        show r5 ≤ 2 ^ max (log2Ceil r5) 9
        exact (le_two_pow_log2Ceil r5).trans
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    refine ⟨⟨c2, c3, by simp only [busBits] at c5 ⊢; omega, hhl, hhm, fun c ↦ ?_, hrows⟩, ?_⟩
    · generalize hk : columnKappas logMemory (val - busBits)
        (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows tableLogFloors) = ks
        at hidx
      show (((placementsOf ks).1.getD c none).getD default).index < 2 ^ 48
      rcases List.getD_mem_or (placementsOf ks).1 c none with hm | hm
      · generalize hq : (placementsOf ks).1.getD c none = q at hm
        cases q with
        | none => show (0 : ℕ) < 2 ^ 48; norm_num
        | some p => exact hidx _ hm p rfl
      · rw [hm]; show (0 : ℕ) < 2 ^ 48; norm_num
    · show log2Strict bytecode.length = some (val - busBits + busBits)
      rw [Nat.sub_add_cancel c1]; exact hval

end

/-- **The sizes' check builds its layout**, within the stack's bounds. -/
public theorem built_of_decSizesL {bc : List K} {h : List LeanVM.Protocol.EndToEnd.Sound.EvP}
    {lay : LayoutLite} {ρ : ℕ} (ha : LeanVM.Extraction.AS.decSizesL bc h = some (lay, ρ)) :
    ∃ lm rows, buildLayoutLite bc lm rows = some lay ∧
      LeanVM.Parameters.Whir.minLogStack ≤ lay.stackLog ∧
      lay.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack := by
  unfold LeanVM.Extraction.AS.decSizesL at ha
  obtain ⟨ann, -, ha⟩ := Option.bind_eq_some_iff.mp ha
  unfold LeanVM.Extraction.AS.sizesOfL LeanVM.Extraction.AS.sizesOfN at ha
  dsimp only at ha
  split_ifs at ha
  obtain ⟨lay', hb, ha⟩ := Option.bind_eq_some_iff.mp ha
  split_ifs at ha with h3
  cases ha
  exact ⟨_, _, hb, h3⟩

end LeanVM.Extraction.Fast
