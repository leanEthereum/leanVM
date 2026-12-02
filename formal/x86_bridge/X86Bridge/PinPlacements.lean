module

public import X86Bridge.PinChildHintsOrdColPin

/-!
# P3's placements: `layout_of`'s `placements` against `build_layout`'s

`Layout.layoutOf lb lm rows`' `placements` (`placements_of`: `(n_vars, offset)` words, `Placement::VIRTUAL` for a
column without a kappa) and `places` against `formal/`'s `L.placements`, where `build_layout` returns `L`:

* `placement_pin`: on a committed column (`blockCols`), the model's `(n_vars, offset)` are `L`'s placement's
  `variableCount` and `index`, and `places` its `variableCount`;
* `placement_virtual`: on every other column (the `KECCAK` output lanes, which `formal/` leaves out, and the columns
  with a `q_keccak` slot, which `formal/` places inside `q_keccak`'s block) the model's placement is `VIRTUAL`,
  `(u64::MAX, 0)`, and `places` is `none`.

The model locates a column's offset by its rank among the committed columns (`placeFrom_getD`, `rank_blockCols`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockOffset)
open X86.Model.LeanVmCore.Layout (layoutOf kappasOf)
open X86.Pilot.ColKappa (colKappaSources)

/-! ## The model's placements by rank -/

/-- A column's rank among the committed ones: the `some`s before it. -/
def rank {α : Type} (ks : List (Option α)) (c : Nat) : Nat := (ks.take c).countP (·.isSome)

theorem placeFrom_getD (offs : Nat → BitVec 64) : ∀ (ks : List (Option (BitVec 64))) (i c : Nat), c < ks.length →
    (X86.Pilot.LayoutOf.placeFrom offs ks i).getD c (0, 0) =
      (ks.getD c none).elim (BitVec.allOnes 64, 0) fun k => (k, offs (i + rank ks c))
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | some k :: ks, i, 0, _ => by simp [X86.Pilot.LayoutOf.placeFrom, rank]
  | some k :: ks, i, c + 1, h => by
    simp only [X86.Pilot.LayoutOf.placeFrom, List.getD_cons_succ]
    rw [placeFrom_getD offs ks (i + 1) c (by simpa using h)]
    have e : rank (some k :: ks) (c + 1) = rank ks c + 1 := by simp [rank, List.take_succ_cons]
    rw [e, show i + (rank ks c + 1) = i + 1 + rank ks c by omega]
  | none :: ks, i, 0, _ => by simp [X86.Pilot.LayoutOf.placeFrom]
  | none :: ks, i, c + 1, h => by
    simp only [X86.Pilot.LayoutOf.placeFrom, List.getD_cons_succ]
    rw [placeFrom_getD offs ks i c (by simpa using h)]
    simp [rank, List.take_succ_cons]

theorem filterMap_rank {α : Type} : ∀ (ks : List (Option α)) (c : Nat) (k : α) (d : α), ks.getD c none = some k →
    (ks.filterMap id).getD (rank ks c) d = k
  | [], _, _, _, h => by simp at h
  | some x :: ks, 0, k, d, h => by simpa [rank] using h
  | some x :: ks, c + 1, k, d, h => by
    simp only [List.getD_cons_succ] at h
    simp only [rank, List.take_succ_cons, List.countP_cons, Option.isSome_some, ite_true, List.filterMap_cons, id]
    exact filterMap_rank ks c k d h
  | none :: ks, 0, k, d, h => by simp at h
  | none :: ks, c + 1, k, d, h => by
    simp only [List.getD_cons_succ] at h
    simp only [rank, List.take_succ_cons, List.countP_cons, Option.isSome_none, Bool.false_eq_true, ite_false,
      Nat.add_zero, List.filterMap_cons, id]
    exact filterMap_rank ks c k d h

theorem rank_map {α β : Type} (f : α → β) (ks : List (Option α)) (c : Nat) :
    rank (ks.map (Option.map f)) c = rank ks c := by
  simp [rank, ← List.map_take, List.countP_map, Function.comp_def]

theorem layoutOf_placements (lb lm : Nat) (rows : List Nat) :
    (layoutOf lb lm rows).placements = X86.Pilot.LayoutOf.placements (kappasOf lb lm rows) := by
  unfold layoutOf
  rfl
theorem layoutOf_places (lb lm : Nat) (rows : List Nat) :
    (layoutOf lb lm rows).places = (kappasOf lb lm rows).map (Option.map BitVec.toNat) := by
  unfold layoutOf
  rfl
theorem kappasOf_length (lb lm : Nat) (rows : List Nat) : (kappasOf lb lm rows).length = colKappaSources.length := by
  unfold kappasOf X86.Pilot.LayoutOf.kappas
  rw [List.length_map]

/-! ## The fixed columns -/

theorem sources_length : colKappaSources.length = 158 := by decide +kernel
theorem rank_blockCols : ∀ i < 94, rank colKappaSources (blockCols.getD i 0) = i ∧
    (colKappaSources.getD (blockCols.getD i 0) none).isSome := by decide +kernel
theorem virtual_cols : ∀ c < 158, c ∉ blockCols → colKappaSources.getD c none = none := by decide +kernel

theorem getD_map_option {α β : Type} (f : α → β) (ks : List (Option α)) (c : Nat) :
    (ks.map (Option.map f)).getD c none = (ks.getD c none).map f := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ks[c]? <;> rfl

/-! ## `formal/`'s placements -/

/-- **A committed column's placement** in `placementsOf`: its kappa, at its block's offset. -/
theorem placementsOf_blockCols (K : List Nat) (hK : K.length = 158) (i : Nat) (hi : i < 94) :
    (placementsOf K).1.getD (blockCols.getD i 0) none =
      some ⟨K.getD (blockCols.getD i 0) 0, blockOffset (blockCols.map (K.getD · 0)) i⟩ := by
  have hc : blockCols.getD i 0 ∈ blockCols := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [blockCols_length]; exact hi)]
    exact List.getElem_mem _
  have hlt := blockCols_lt _ hc
  have hf := (List.mem_filter.mp (show blockCols.getD i 0 ∈ blockCols from hc)).2
  simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hf
  have hcl : blockCols.getD i 0 < K.length := by rw [hK]; simpa [codesC] using hlt
  unfold placementsOf
  have hb : (List.range K.length).filter (fun c => (keccakSlot c).isNone ∧ c ∉ keccakOutputColumns) = blockCols := by
    rw [hK]; rfl
  simp only [hb]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hcl]
  simp only [Option.map_some, Option.getD_some, Nat.zero_add, hf.1, hf.2, ite_false, blockCols_idx i hi]
  rw [List.getD_eq_getElem?_getD (l := K), List.getElem?_eq_getElem (l := K) hcl, Option.getD_some]
  rfl

/-! ## The pin -/

/-- **P3's placements, committed columns**: where `build_layout` returns `L`, the model's `(n_vars, offset)` of
committed column `c` are `L`'s placement's `variableCount` and `index`, and `places` is its `variableCount`. -/
theorem placement_pin {bytecode : List K} {lb lm : Nat} {rows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}
    (hlen : log2Strict bytecode.length = some (lb + 4)) (h : buildLayout bytecode lm rows = some L) (i : Nat)
    (hi : i < 94) :
    L.placements.getD (blockCols.getD i 0) none = some (L.placement (blockCols.getD i 0)) ∧
      (layoutOf lb lm rows).placements.getD (blockCols.getD i 0) (0, 0) =
        (BitVec.ofNat 64 (L.placement (blockCols.getD i 0)).variableCount,
          BitVec.ofNat 64 (L.placement (blockCols.getD i 0)).index) ∧
      (layoutOf lb lm rows).places.getD (blockCols.getD i 0) none =
        some (L.placement (blockCols.getD i 0)).variableCount := by
  obtain ⟨r0, r1, r2, r3, r4, r5, hrows, hr, -, hlm, hlb, hL1, hL2, hL3, -⟩ := buildLayout_some hlen h
  set τ := X86.Pilot.LayoutOf.tau fun t => rows.getD t 0 with hτdef
  have hτ : L.tableLogHeights = [τ 0, τ 1, τ 2, τ 3, τ 4, τ 5] := by
    rw [hL3, hτdef, hrows, tau_eq]
    rfl
  have hτ30 : ∀ t < 6, τ t ≤ 30 := by
    rw [hτdef, hrows, tau_eq]
    rw [hrows] at hr
    have l0 := log2Ceil_le_30 (hr r0 (by simp))
    have l1 := log2Ceil_le_30 (hr r1 (by simp))
    have l2 := log2Ceil_le_30 (hr r2 (by simp))
    have l3 := log2Ceil_le_30 (hr r3 (by simp))
    have l4 := log2Ceil_le_30 (hr r4 (by simp))
    have l5 := log2Ceil_le_30 (hr r5 (by simp))
    intro t ht
    interval_cases t <;> simp <;> omega
  have hP := buildLayout_placements h
  rw [hL1, hL2, hτ] at hP
  have hK : (columnKappas lm lb [τ 0, τ 1, τ 2, τ 3, τ 4, τ 5]).length = 158 := by
    rw [columnKappas_codes, List.length_map]; decide +kernel
  have hle := kN_le hlb hlm hτ30
  have hF := placementsOf_blockCols _ hK i hi
  rw [blockCols_kappas] at hF
  have hpl : L.placement (blockCols.getD i 0) =
      ⟨(columnKappas lm lb [τ 0, τ 1, τ 2, τ 3, τ 4, τ 5]).getD (blockCols.getD i 0) 0,
        blockOffset (kN lb lm τ) i⟩ := by
    unfold LeanVM.Protocol.Verifier.Layout.placement
    rw [hP, hF]
    rfl
  have hkc : (columnKappas lm lb [τ 0, τ 1, τ 2, τ 3, τ 4, τ 5]).getD (blockCols.getD i 0) 0 =
      (kN lb lm τ).getD i 0 := by
    have hbi : i < blockCols.length := by rw [blockCols_length]; exact hi
    rw [← blockCols_kappas, List.getD_eq_getElem?_getD (l := List.map _ blockCols), List.getElem?_map,
      List.getD_eq_getElem?_getD (l := blockCols), List.getElem?_eq_getElem hbi]
    rfl
  rw [hpl, hkc]
  obtain ⟨hrk, hsome⟩ := rank_blockCols i hi
  obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.mp hsome
  have hks : (kappasOf lb lm rows).getD (blockCols.getD i 0) none =
      some (X86.Pilot.LayoutOf.srcVal (BitVec.ofNat 64 lm) τ sa.1 +
        X86.Pilot.ColKappa.adjV (BitVec.ofNat 64 lb) sa.2) := by
    unfold kappasOf X86.Pilot.LayoutOf.kappas
    rw [getD_map_option, hsa]
    rfl
  have hi' : i < (kN lb lm τ).length := by rw [kN_length]; exact hi
  have hk : X86.Pilot.LayoutOf.srcVal (BitVec.ofNat 64 lm) τ sa.1 + X86.Pilot.ColKappa.adjV (BitVec.ofNat 64 lb) sa.2 =
      BitVec.ofNat 64 ((kN lb lm τ).getD i 0) := by
    have := filterMap_rank (kappasOf lb lm rows) (blockCols.getD i 0) _ 0 hks
    unfold kappasOf X86.Pilot.LayoutOf.kappas at this
    rw [rank_map, hrk] at this
    have hc := committed_kappas lb lm τ
    unfold X86.Pilot.LayoutOf.committed X86.Pilot.LayoutOf.kappas at hc
    rw [hc] at this
    rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rfl
  have hki : (kN lb lm τ).getD i 0 ≤ 36 := hle _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact List.getElem_mem _)
  have hcl : blockCols.getD i 0 < (kappasOf lb lm rows).length := by
    rw [kappasOf_length, sources_length]
    refine blockCols_lt _ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [blockCols_length]; exact hi)]
    exact List.getElem_mem _
  refine ⟨by rw [hP, hF, hkc], ?_, ?_⟩
  · rw [layoutOf_placements]
    unfold X86.Pilot.LayoutOf.placements
    rw [placeFrom_getD _ _ _ _ hcl, hks]
    simp only [Option.elim_some, Nat.zero_add]
    unfold kappasOf X86.Pilot.LayoutOf.kappas
    rw [rank_map, hrk]
    have hc := committed_kappas lb lm τ
    unfold X86.Pilot.LayoutOf.kappas at hc
    rw [hc, offsets_eq _ (fun x hx => by have := hle x hx; omega) i hi', hk]
  · rw [layoutOf_places, getD_map_option, hks, hk]
    simp only [Option.map_some, BitVec.toNat_ofNat, Option.some.injEq]
    exact Nat.mod_eq_of_lt (by omega)

/-- **P3's placements, other columns**: the model's placement of a column outside `blockCols` (a `KECCAK` output
lane, or a column with a `q_keccak` slot) is `Placement::VIRTUAL`, and `places` is `none`. -/
theorem placement_virtual (lb lm : Nat) (rows : List Nat) (c : Nat) (hc : c < 158) (hn : c ∉ blockCols) :
    (layoutOf lb lm rows).placements.getD c (0, 0) = (BitVec.allOnes 64, 0) ∧
      (layoutOf lb lm rows).places.getD c none = none := by
  have hks : (kappasOf lb lm rows).getD c none = none := by
    unfold kappasOf X86.Pilot.LayoutOf.kappas
    rw [getD_map_option, virtual_cols c hc hn]
    rfl
  have hcl : c < (kappasOf lb lm rows).length := by rw [kappasOf_length, sources_length]; exact hc
  refine ⟨?_, ?_⟩
  · rw [layoutOf_placements]
    unfold X86.Pilot.LayoutOf.placements
    rw [placeFrom_getD _ _ _ _ hcl, hks]
    rfl
  · rw [layoutOf_places, getD_map_option, hks]
    rfl

end X86Bridge.Pin

end
