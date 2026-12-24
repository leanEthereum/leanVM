module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Model.Layout.LayoutOf
public import ProverAsm.Model.Witness.Columns.Placed
public import ProverAsm.Model.Witness.Columns.Equiv
public import ProverAsm.Model.Witness.Columns.Windows
import Common.Log2Ceil
import ProverAsm.Model.Orch.LayoutFacts
import ProverAsm.Heavy

/-!
# The stack's shape `BuildPre` bounds, from `layout_of`

`BuildPre` asks that the layout's shifts fit in 64 bits (`ShiftsFit`): `mu < 70` and `n_lanes · 2^(mu - 6) < 2^64`
(`split_stack`'s 64-bit `n_lanes << (mu - LOG_BATCH)`), `taus[KECCAK] < 64` (`build`'s `1 << taus[KECCAK]`) and each
placement's `variables < 64` (`split_stack`'s `1 << p.variables`). A producer takes them from `layout_of`'s `Ok` exit
(`LayoutOfFragOk`: the layout is the model's `layoutOf`, its `mu` at most `MAX_STACKED_LOG`): the committed lanes
cover the placed columns within the stack, so `n_lanes · 2^(mu - 6) ≤ 2^mu` (`committed_bounds`), and each placed
column, `q_keccak` among them, has at most `2^mu` words.

- `placedTotal_le_stackLog`: the placed columns fit in the stack `placementsOf` gives;
- `layoutOf_shape`: `layoutOf`'s shape is `placementsOf`'s stack log-size and committed lanes;
- `shape_of_layoutOf`: the stack's bounds, from `mu ≤ MAX_STACKED_LOG`;
- `kappa_le_stackLog`, `shiftsFit_of_layoutOf`: `ShiftsFit`, each placed column and `KECCAK`'s height at most the
  stack's log-size;
- `tableVars_of_layoutOf`: `TableVars`, each placed column of table `t` over `taus[t]` (`columnKappas`);
- `carveOk_of_layoutOf`: `CarveOk`, `layoutOf`'s placements `split_stack`'s blocks laid end to end in the committed length;
- `buildPre_shape_of_layoutOf`: the three, from `layout_of`'s `Ok` exit;
- `rowsFitTaus_of_layoutOf`: `RowsFitTaus`, each table's rows within its height, from rows at least the trace's.
-/

namespace ProverAsm.Layout.X64.Build

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Witness.Columns (placedTotal placementsOf_eq committed_bounds blockColsOf placementOf)
open ProverAsm.Contract.Layout NativeRustcX64

@[expose] public section

/-- **The placed columns fit in the stack** `placementsOf` gives. -/
theorem placedTotal_le_stackLog (ks : List Nat) : placedTotal ks ≤ 2 ^ (placementsOf ks).2.1 := by
  rw [placementsOf_eq]
  refine (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) ?_)
  rw [← log2Ceil_eq_clog]
  exact Nat.le_max_right _ _

/-- **`layoutOf`'s stack shape**: `placementsOf`'s log-size and committed lanes over the columns' log-sizes. -/
theorem layoutOf_shape (logBc logMem : Nat) (rows : Vector Nat 6) :
    ∃ ks, (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu = (placementsOf ks).2.1 ∧
      (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.nLanes = (placementsOf ks).2.2 := by
  unfold ProverAsm.Model.Layout.layoutOf
  simp only [ProverAsm.Model.Layout.stackedPlacementsRs_eq]
  exact ⟨_, rfl, rfl⟩

/-- **The shape's bounds** of a stack of log-size `mu ≤ MAX_STACKED_LOG` and its committed lanes. -/
theorem shape_of_placements (ks : List Nat) (hmu : (placementsOf ks).2.1 ≤ Whir.maxLogStack) :
    (placementsOf ks).2.1 < 70 ∧ (placementsOf ks).2.2 * 2 ^ ((placementsOf ks).2.1 - 6) < 2 ^ 64 := by
  have hP := placedTotal_le_stackLog ks
  have hm : Whir.maxLogStack = 30 := rfl
  rw [placementsOf_eq] at hP hmu ⊢
  simp only at hP hmu ⊢
  have h16 : Whir.minLogStack ≤ max Whir.minLogStack (log2Ceil (placedTotal ks)) := Nat.le_max_left _ _
  have hmin : Whir.minLogStack = 16 := rfl
  obtain ⟨-, h2⟩ := committed_bounds (placedTotal ks) _ (by omega) hP
  rw [Nat.shiftLeft_eq] at h2
  refine ⟨by omega, lt_of_le_of_lt h2 ?_⟩
  exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- **The stack's shape `BuildPre` bounds** of `layoutOf`'s layout at `mu ≤ MAX_STACKED_LOG`. -/
theorem shape_of_layoutOf {logBc logMem : Nat} {rows : Vector Nat 6}
    (hmu : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu ≤ Whir.maxLogStack) :
    (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu < 70 ∧
      (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.nLanes *
        2 ^ ((ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu - 6) < 2 ^ 64 := by
  obtain ⟨ks, h1, h2⟩ := layoutOf_shape logBc logMem rows
  have := shape_of_placements ks (h1 ▸ hmu)
  rw [h1, h2]
  exact this

/-- **A column with a block of its own is no larger than the stack**: its `2^κ` words are among the placed ones. -/
theorem kappa_le_stackLog {ks : List Nat} {c : Nat} (hc : c ∈ blockColsOf ks) :
    ks.getD c 0 ≤ (placementsOf ks).2.1 := by
  have h1 : 2 ^ ks.getD c 0 ≤ placedTotal ks := List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
  exact (Nat.pow_le_pow_iff_right (by omega)).mp (h1.trans (placedTotal_le_stackLog ks))

/-- `layoutOf`'s columns' log-sizes, over its tables' heights `taus`. -/
abbrev layoutKappas (logBc logMem : Nat) (rows : Vector Nat 6) : List Nat :=
  columnKappas logMem logBc (ProverAsm.Model.Layout.layoutOf logBc logMem rows).taus.toList

/-- **`layoutOf`'s placements and stack** over its columns' log-sizes (`layoutKappas`): `placementsOf`'s, a column
`q_keccak` carries unplaced. -/
theorem layoutOf_placements (logBc logMem : Nat) (rows : Vector Nat 6) :
    (ProverAsm.Model.Layout.layoutOf logBc logMem rows).placements =
        (placementsOf (layoutKappas logBc logMem rows)).1.zipIdx.map
          (fun (p, c) ↦ if (keccakSlot c).isSome then none else p) ∧
      (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu =
        (placementsOf (layoutKappas logBc logMem rows)).2.1 := by
  unfold layoutKappas ProverAsm.Model.Layout.layoutOf
  simp only [ProverAsm.Model.Layout.stackedPlacementsRs_eq, and_self]

/-- **`layoutOf`'s shifts fit in 64 bits** at `mu ≤ MAX_STACKED_LOG`: `KECCAK`'s height is at most `q_keccak`'s
log-size and each placed column's at most the stack's (`kappa_le_stackLog`), at most `30`. -/
theorem shiftsFit_of_layoutOf {logBc logMem : Nat} {rows : Vector Nat 6}
    (hmu : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu ≤ Whir.maxLogStack) :
    ShiftsFit (ProverAsm.Model.Layout.layoutOf logBc logMem rows) := by
  obtain ⟨h1, h2⟩ := shape_of_layoutOf hmu
  obtain ⟨hpl, hm⟩ := layoutOf_placements logBc logMem rows
  have hmax : Whir.maxLogStack = 30 := rfl
  set ks := layoutKappas logBc logMem rows with hks
  have hle : ∀ c ∈ blockColsOf ks, ks.getD c 0 < 64 := fun c hc => by
    have := kappa_le_stackLog hc
    omega
  refine ⟨h1, h2, ?_, fun c p h => ?_⟩
  · have h5 : 5 ∈ blockColsOf ks := List.mem_filter.mpr ⟨List.mem_range.mpr (by
      simp [hks, layoutKappas, columnKappas]), by decide⟩
    have := hle 5 h5
    have hq : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).taus.toList.getD opKeccak 0 ≤ ks.getD 5 0 :=
      Nat.le_add_right _ _
    omega
  · rw [hpl, placementsOf_eq] at h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx] at h
    rcases hk : ks[c]? with _ | kc
    · simp [hk] at h
    · simp only [hk, Option.map_some, Option.getD_some, Nat.zero_add] at h
      have hc : c < ks.length := (List.getElem?_eq_some_iff.mp hk).1
      have hkc : ks.getD c 0 = kc := by rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
      split at h
      · cases h
      · rename_i hs
        unfold placementOf at h
        rcases hsl : keccakSlot c with _ | slot
        · rw [hsl] at h
          simp only at h
          split at h
          · cases h
          · rename_i hv
            cases h
            rw [← hkc]
            exact hle c (List.mem_filter.mpr ⟨List.mem_range.mpr hc, by simp [hsl, hv]⟩)
        · rw [hsl] at hs
          exact absurd rfl hs

/-- **`layoutOf`'s placed table columns are over their tables' heights**: a placed column of table `t` has
`columnKappas`' log-size, `taus[t]`. -/
theorem tableVars_of_layoutOf (logBc logMem : Nat) (rows : Vector Nat 6) :
    TableVars (ProverAsm.Model.Layout.layoutOf logBc logMem rows) := by
  intro t ht i hi p h
  obtain ⟨hpl, -⟩ := layoutOf_placements logBc logMem rows
  set ks := layoutKappas logBc logMem rows with hks
  obtain ⟨c, hc⟩ : ∃ c, c = globalColumnBases.getD t 0 + i := ⟨_, rfl⟩
  rw [← hc] at h
  rw [hpl, placementsOf_eq] at h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx] at h
  rcases hk : ks[c]? with _ | kc
  · simp [hk] at h
  · simp only [hk, Option.map_some, Option.getD_some, Nat.zero_add] at h
    have hkc : ks.getD c 0 = kc := by
      rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
    have hv : p.variableCount = kc := by
      split at h
      · cases h
      · unfold placementOf at h
        split at h
        · cases h; rfl
        · split at h
          · cases h
          · cases h; rfl
    rw [hv, ← hkc, hks, layoutKappas, hc, ProverAsm.Model.Orch.columnKappas_getD _ _ _ ht hi]

/-- **`layoutOf`'s stack's lanes** over its columns' log-sizes (`layoutKappas`): `placementsOf`'s. -/
theorem layoutOf_lanes (logBc logMem : Nat) (rows : Vector Nat 6) :
    (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.nLanes =
      (placementsOf (layoutKappas logBc logMem rows)).2.2 := by
  unfold layoutKappas ProverAsm.Model.Layout.layoutOf
  simp only [ProverAsm.Model.Layout.stackedPlacementsRs_eq]

/-- **`layoutOf`'s placements carve the stack** (`CarveOk`): they are `split_stack`'s
blocks laid end to end (`splitStack_placed`), whose total fits in the committed length (`committed_bounds`). -/
theorem carveOk_of_layoutOf (logBc logMem : Nat) (rows : Vector Nat 6) :
    CarveOk (ProverAsm.Model.Layout.layoutOf logBc logMem rows) := by
  obtain ⟨hpl, hm⟩ := layoutOf_placements logBc logMem rows
  have hn := layoutOf_lanes logBc logMem rows
  set ks := layoutKappas logBc logMem rows with hks
  have hP := placedTotal_le_stackLog ks
  have h16 : 16 ≤ (placementsOf ks).2.1 := by
    rw [placementsOf_eq]
    exact Nat.le_max_left _ _
  have hlanes : (placementsOf ks).2.2 = committedLanes (placedTotal ks) (placementsOf ks).2.1 := by
    rw [placementsOf_eq]
  obtain ⟨hfit, -⟩ := committed_bounds (placedTotal ks) _ (by omega) hP
  rw [← hlanes] at hfit
  let L : Layout := ⟨0, 0, [], [], [], [], (placementsOf ks).1, 0, 0, []⟩
  have hst : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).placements =
      ProverAsm.Model.Witness.Columns.stackedPlacements L := hpl
  let qLen := (placementsOf ks).2.2 <<< ((placementsOf ks).2.1 - 6)
  obtain ⟨wins, hsplit, -⟩ := ProverAsm.Model.Witness.Columns.splitStack_placed ks L rfl
    ⟨Array.replicate qLen none, #[], #[]⟩ (by simpa using hfit)
  unfold ProverAsm.Model.Witness.Columns.splitStack at hsplit
  simp only [Array.size_replicate] at hsplit
  refine ⟨qLen, ?_⟩
  split at hsplit
  · rename_i w r hr
    refine ⟨(w, r), ?_, ?_⟩
    · rw [hm, hn]
      unfold ProverAsm.Model.Witness.Columns.committedLen
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show ProverAsm.Model.Witness.Columns.logBatch ≤ _ by
        show 6 ≤ _; omega))]
      rfl
    · rw [hst]
      exact hr
  · cases hsplit

/-- **`BuildPre`'s shape clauses from `layout_of`'s `Ok` exit**: the layout `layout_of` leaves (`loc.layoutRs m`). -/
theorem buildPre_shape_of_layoutOf [Kraken.Labels] {rt : ProverAsm.Runtime.Runtime} {S : Nat}
    {σ : ProverAsm.Runtime.RtState} {loc : LayoutOfLoc} {m m' : MachineData}
    (h : LayoutOfFragOk rt S σ loc m m') :
    ShiftsFit (loc.layoutRs m) ∧ TableVars (loc.layoutRs m) ∧ CarveOk (loc.layoutRs m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmu⟩ := h
  exact ⟨shiftsFit_of_layoutOf hmu, tableVars_of_layoutOf _ _ _, carveOk_of_layoutOf _ _ _⟩

/-- **`layoutOf`'s table heights**: `taus[t]` is `tableLogHeightsRs`' of the rows. -/
theorem layoutOf_taus (logBc logMem : Nat) (rows : Vector Nat 6) :
    (ProverAsm.Model.Layout.layoutOf logBc logMem rows).taus =
      Vector.ofFn fun t ↦ (ProverAsm.Model.Layout.tableLogHeightsRs rows.toList).getD t 0 := rfl

/-- **A table's height covers its rows**: `tableLogHeightsRs`' entry `t` is at least `log2Ceil rows[t]`. -/
theorem log2Ceil_le_tableLogHeight (rows : Vector Nat 6) {t : Nat} (ht : t < 6) :
    log2Ceil (rows.toList.getD t 0) ≤ (ProverAsm.Model.Layout.tableLogHeightsRs rows.toList).getD t 0 := by
  obtain ⟨⟨l⟩, hl⟩ := rows
  match l, hl with
  | [r0, r1, r2, r3, r4, r5], _ =>
    interval_cases t <;> simp [ProverAsm.Model.Layout.tableLogHeightsRs, tableLogFloors]

/-- **`BuildPre`'s `RowsFitTaus` from `layout_of`**: a layout `layoutOf` sized from rows at least each table's trace
rows has each table's rows within its height `2^{taus[t]}`, `taus[t]` at least `log2Ceil rows[t]`. -/
theorem rowsFitTaus_of_layoutOf {a : BuildArgs} {logBc logMem : Nat} {rows : Vector Nat 6}
    (hL : a.layout = ProverAsm.Model.Layout.layoutOf logBc logMem rows)
    (hr : ∀ t < 6, fillRows (ProverAsm.Model.Witness.Tables.tables.getD t .set) a.trace ≤ rows.toList.getD t 0) :
    RowsFitTaus a := by
  intro t ht
  have htau : a.layout.taus.toList.getD t 0 = (ProverAsm.Model.Layout.tableLogHeightsRs rows.toList).getD t 0 := by
    rw [hL, layoutOf_taus, List.getD_eq_getElem?_getD, Vector.toList_ofFn, List.getElem?_ofFn]
    simp [ht]
  rw [htau]
  refine (hr t ht).trans ((Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) ?_))
  rw [← log2Ceil_eq_clog]
  exact log2Ceil_le_tableLogHeight rows ht

end

#guard_axioms buildPre_shape_of_layoutOf
#guard_axioms rowsFitTaus_of_layoutOf

end ProverAsm.Layout.X64.Build
