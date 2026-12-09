/-
  LeanVM.Guest.B1.VerifySub.CompleteBP

  `verify_sub` complete within its child's bound by a node popping `Hints.childHints`, stream by stream, given its `open_stacked` callee complete by trees popping the child's Merkle hints.
-/

module

import LeanVM.Guest.B1.VerifySub.ChildPopsHon
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.certify_placement
public import LeanVM.Guest.B1.Tables.VtC.AWeight
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.VerifySub.GroupOrderCol
public import LeanVM.Guest.B1.Tables.Vt.SpecLayout
public import LeanVM.Guest.B1.Tables.Vt.Sels
public import LeanVM.Guest.B1.Tables.VtC.SSort
import LeanVM.Guest.B1.Tables.Vt.SelsAll
public import LeanVM.Guest.B1.VerifySub.GroupOrderData
public import LeanVM.Guest.B1.VerifySub.NodePops
public import LeanVM.Guest.B1.VerifySub.H.Kids
import LeanVM.Guest.B1.VerifySub.H.Runs

/-!
# `verify_sub`'s pops

`cp_honest_pops`, `vt_honest_pops`: `certify_placement`'s and `verify_tables`' honest nodes (`Tables.cpQn`, `Tables.vtQn`: the honest valuation, its own buffers held) pop their group orders and `verify_tables` its round count; `cp_kidBP`: so on the honest child, from `certify_placement_completeAtBR`. `vsPcp`, `vsPvt`, `vsPos`: the callees' entries.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Guest.Value LeanVM.Protocol.Verifier LeanVM.Guest.B1.Tables

@[expose] public section

theorem pushKeys (rows : List ℕ) : [0, 1, 2] ++ (vtPushBlocks rows).map Hints.blockKey = keysP := by
  have e : (vtPushBlocks rows).map Hints.blockKey = (vtPushBlocks []).map Hints.blockKey := by
    simp only [vtPushBlocks, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_map, Hints.blockKey]
  rw [e]
  decide +kernel

theorem pullKeys (rows : List ℕ) : [0, 1, 2] ++ (vtPullBlocks rows).map Hints.blockKey = keysP := by
  have e : (vtPullBlocks rows).map Hints.blockKey = (vtPullBlocks []).map Hints.blockKey := by
    simp only [vtPullBlocks, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_map, Hints.blockKey]
  rw [e]
  decide +kernel

theorem countKeys (rows : List ℕ) : (vtCountBlocks rows).map Hints.blockKey = keysC := by
  have e : (vtCountBlocks rows).map Hints.blockKey = (vtCountBlocks []).map Hints.blockKey := by
    simp only [vtCountBlocks, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_map, Hints.blockKey]
  rw [e]
  simp only [vtCountBlocks, vt_countColumns]
  decide +kernel

/-- A side's groups' run heads, its blocks sorted by offset. -/
theorem runHeads_blockOrder (κs : List ℕ) {m : ℕ} (st kg : ℕ → ℕ) (c : ℕ) (grp : ℕ → ℕ) (hst0 : st 0 = 0)
    (hstm : st m = κs.length) (hmono : ∀ j < m, st j < st (j + 1))
    (hκ : ∀ j < m, ∀ x, st j ≤ x → x < st (j + 1) → κs.getD x 0 = kg j)
    (hgrp : ∀ j < m, ∀ x, st j ≤ x → x < st (j + 1) → grp x = c + j) :
    Hints.runHeads ((Hints.blockOrder κs).map grp) = ((List.range m).mergeSort (stackLe kg)).map (c + ·) :=
  runHeads_sortOff κs st kg c grp (fun i => (stackOffsets κs).1.getD i 0) hst0 hstm hmono hκ hgrp fun _ _ => rfl

theorem vtSizesP_length (lm : ℕ) (τ : ℕ → ℕ) : (vtSizesP lm τ).length = 54 := by
  simp [vtSizesP, vtPushPadData_length]

theorem bgs_le {j : ℕ} (hj : j < 9) : bgs (j + 1) ≤ 54 :=
  st_le_of bgs bgs_lt (show j + 1 ≤ 9 by omega) le_rfl

theorem bgsC_le {j : ℕ} (hj : j < 6) : bgsC (j + 1) ≤ 45 :=
  st_le_of bgsC bgsC_lt (show j + 1 ≤ 6 by omega) le_rfl

theorem kapP_grp (lm : ℕ) (τ : ℕ → ℕ) : ∀ j < 9, ∀ x, bgs j ≤ x → x < bgs (j + 1) →
    (vtSizesP lm τ).getD x 0 = vtKg lm τ (vtG0 0 + j) := by
  intro j hj x h1 h2
  have hx : x < 54 := lt_of_lt_of_le h2 (bgs_le hj)
  obtain ⟨e1, e2⟩ := srcP_eq j hj x hx h1 h2
  rw [← vt_kapP lm τ hx, show vtG0 0 + j = j by simp [vtG0], vtKg, vtKap, vtKap, e1, e2]
  rfl

theorem kapC_grp (lm : ℕ) (τ : ℕ → ℕ) : ∀ j < 6, ∀ x, bgsC j ≤ x → x < bgsC (j + 1) →
    (vtSizesC τ).getD x 0 = vtKg lm τ (vtG0 2 + j) := by
  intro j hj x h1 h2
  have hx : x < 45 := lt_of_lt_of_le h2 (bgsC_le hj)
  obtain ⟨e1, e2⟩ := srcC_eq j hj x hx h1 h2
  rw [← vt_kapC lm τ hx, show vtG0 2 + j = 18 + j by simp [vtG0], vtKg, vtKap, vtKap, e1, e2]
  rfl

theorem map_range_getD_ord (l : List ℕ) (g : ℕ → E) : (List.range l.length).map (fun i => g (l.getD i 0)) = l.map g :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]

theorem vtOrd_lt {lm : ℕ} {τ : ℕ → ℕ} {s : ℕ} : ∀ j ∈ vtOrd lm τ s, j < vtGm s := fun _ hj =>
  List.mem_range.mp (vtOrd_perm.subset hj)

/-- `vtGOrdW` by sides. -/
theorem vtGOrdW_eq (lm : ℕ) (τ : ℕ → ℕ) :
    vtGOrdW lm τ = (vtOrd lm τ 0).map (gen ^ ·) ++ (vtOrd lm τ 0).map (fun j => gen ^ (9 + j)) ++
      (vtOrd lm τ 2).map (fun j => gen ^ (18 + j)) := by
  have l0 : (vtOrd lm τ 0).length = 9 := vtOrd_length
  have l2 : (vtOrd lm τ 2).length = 6 := vtOrd_length
  rw [vtGOrdW, show 24 = 9 + (9 + 6) from rfl, List.range_add, List.range_add, List.map_append,
    List.map_map, List.map_append, List.map_map, ← List.append_assoc]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · conv_rhs => rw [← map_range_getD_ord, l0]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    simp only [this, ↓reduceIte, vtPi]
  · conv_rhs => rw [← map_range_getD_ord, l0]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    simp only [Function.comp_apply, show ¬ 9 + i < 9 by omega, show 9 + i < 18 by omega, ↓reduceIte, vtPi,
      Nat.add_sub_cancel_left]
  · conv_rhs => rw [← map_range_getD_ord, l2]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    simp only [Function.comp_apply, show ¬ 9 + (9 + i) < 9 by omega, show ¬ 9 + (9 + i) < 18 by omega, ↓reduceIte,
      vtPi, show 9 + (9 + i) - 18 = i by omega]

/-- **`blockGroupOrder` is `verify_tables`' honest group order.** -/
theorem blockGroupOrder_eq {bc : List K} (hbc : bc.length = 2 ^ 23) (lm : ℕ) {rows : List ℕ}
    (hr : rows.length = 6) : Hints.blockGroupOrder (layoutOf bc lm rows) = vtGOrdW lm (vtHt rows) := by
  obtain ⟨hpu, hpl, hco⟩ := vt_layout_blocks bc lm hr
  have sP : [0, lm, 19] ++ (vtPushBlocks rows).map (·.logRows) = vtSizesP lm (vtHt rows) := vt_sizes_push lm
  have sQ : [0, lm, 19] ++ (vtPullBlocks rows).map (·.logRows) = vtSizesP lm (vtHt rows) := vt_sizes_pull lm
  have sC : (vtCountBlocks rows).map (·.logRows) = vtSizesC (vtHt rows) := vt_sizes_count
  obtain ⟨k0, k9⟩ := runHeads_keysP
  have hP := runHeads_blockOrder (vtSizesP lm (vtHt rows)) (m := 9) bgs
    (fun j => vtKg lm (vtHt rows) (vtG0 0 + j)) 0 ((Hints.runGroups 0 none keysP).getD · 0) bgs_zero
    (by rw [vtSizesP_length]; rfl) bgs_lt (kapP_grp lm _)
    fun j hj x h1 h2 => (groupsP_eq j hj x (lt_of_lt_of_le h2 (bgs_le hj)) h1 h2).1
  have hQ := runHeads_blockOrder (vtSizesP lm (vtHt rows)) (m := 9) bgs
    (fun j => vtKg lm (vtHt rows) (vtG0 0 + j)) 9 ((Hints.runGroups 9 none keysP).getD · 0) bgs_zero
    (by rw [vtSizesP_length]; rfl) bgs_lt (kapP_grp lm _)
    fun j hj x h1 h2 => (groupsP_eq j hj x (lt_of_lt_of_le h2 (bgs_le hj)) h1 h2).2
  have hC := runHeads_blockOrder (vtSizesC (vtHt rows)) (m := 6) bgsC
    (fun j => vtKg lm (vtHt rows) (vtG0 2 + j)) 18 ((Hints.runGroups 18 none keysC).getD · 0) bgsC_zero
    (by rw [vtSizesC_length]; rfl) bgsC_lt (kapC_grp lm _)
    fun j hj x h1 h2 => groupsC_eq j hj x (lt_of_lt_of_le h2 (bgsC_le hj)) h1 h2
  have o0 : (List.range 9).mergeSort (stackLe fun j => vtKg lm (vtHt rows) (vtG0 0 + j)) = vtOrd lm (vtHt rows) 0 :=
    rfl
  have o2 : (List.range 6).mergeSort (stackLe fun j => vtKg lm (vtHt rows) (vtG0 2 + j)) =
    vtOrd lm (vtHt rows) 2 := rfl
  rw [o0] at hP hQ
  rw [o2] at hC
  dsimp only [Hints.blockGroupOrder]
  rw [vt_layout_logMemory, vt_layout_logBytecode bc lm rows hbc, hpu, hpl, hco, sP, sQ, sC, pushKeys, pullKeys,
    countKeys]
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append, k0, Nat.zero_add]
  rw [k9, hP, hQ, hC, vtGOrdW_eq, List.map_map, List.map_map, List.map_map]
  have hc : ∀ (s c : ℕ), c + vtGm s ≤ 24 → (vtOrd lm (vtHt rows) s).map (Hints.count ∘ (c + ·)) =
      (vtOrd lm (vtHt rows) s).map (fun j => gen ^ (c + j)) := fun s c hcs =>
    List.map_congr_left fun j hj => by
      have := vtOrd_lt j hj
      show Hints.count (c + j) = gen ^ (c + j)
      exact count_eq_gen (by omega)
  rw [hc 0 0 (by simp [vtGm]), hc 0 9 (by simp [vtGm]), hc 2 18 (by simp [vtGm])]
  simp only [Nat.zero_add]

/-- **`colGroupOrder` is `certify_placement`'s honest group order**, on `layoutOf`. -/
theorem colGroupOrder_layoutOf {bc : List K} (hbc : bc.length = 2 ^ 23) (lm : ℕ) {rows : List ℕ}
    (hr : rows.length = 6) :
    Hints.colGroupOrder (layoutOf bc lm rows) = (cpGOrd lm (tableHeightsOf rows)).map (gen ^ ·) := by
  refine colGroupOrder_eq (vt_tableHeightsOf_length hr) ?_
  show (placementsOf (columnKappas lm (Nat.log2 bc.length - busBits) (tableHeightsOf rows))).1 = _
  rw [hbc, Nat.log2_two_pow]
  rfl

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The callees' entries -/

/-- `certify_placement`'s entry: its group order. -/
def vsPcp (lm : ℕ) (hs : List ℕ) (rd : Reader) (t : Tree) : Prop :=
  t.pops coreProgram rd = [("col_group_order", (Tables.cpGOrd lm hs).map (gen ^ ·))]

/-- `verify_tables`' entries: its group order, its round count. -/
def vsPvt (lm : ℕ) (rows : List ℕ) (n : ℕ) (rd : Reader) (t : Tree) : Prop :=
  t.pops coreProgram rd = [("block_group_order", Tables.vtGOrdW lm (Tables.vtHt rows)), ("zc_tau_max", [gen ^ n])]

/-- `open_stacked`'s entries: the child's Merkle hints, stream by stream, its stack of `lanes`
committed lanes. -/
def vsPos (bytecode : List K) (iv : Digest256) (c : Child) (lanes : ℕ) (rd : Reader) (t : Tree) :
    Prop :=
  SameStreams (t.pops coreProgram rd) (Hints.merkleHints true (2 ^ Whir.initialFold - lanes)
    (Coverage.childOpenings bytecode iv c))

theorem cpσ_136 {lm : ℕ} {hs : List ℕ} {ekb esq e10 e11 e136 e137 e293 : ℕ} {rd : Reader} :
    Tables.cpσ lm hs ekb esq e10 e11 e136 e137 e293 rd (.n (val% «certify_placement» "group_order")) = ofK (addressOfIndex e136) := by
  show Tables.cpF lm hs ekb esq e10 e11 e136 e137 e293 rd 136 = _
  unfold Tables.cpF
  rw [Tables.tb_ite_neg (by omega), Tables.tb_ite_neg (by omega), Tables.tb_ite_neg (by omega),
    Tables.tb_ite_neg (by omega), Tables.tb_ite_neg (by omega), Tables.tb_ite_neg (by omega), Tables.tb_ite_pos rfl]

/-- **`certify_placement`'s honest node pops its group order**, which its buffer holds. -/
theorem cp_honest_pops {lm : ℕ} {hs : List ℕ} {ekb esq : ℕ} {rd : Reader} {t : Tree} {args rets : List E}
    (ht : Budget.NodeHonest coreProgram fn_idx% «certify_placement» (Tables.cpQn lm hs ekb esq rd) (flatCalls Tables.cpPre)
      (fun _ ↦ Tables.cpSizes) [] t) (hv : t.Valid coreProgram rd args rets) : vsPcp lm hs rd t := by
  obtain ⟨σ, ks, rfl, ⟨b, rfl, hB⟩, -⟩ := ht
  have hm : (b + 9 + 9, (Tables.cpGOrd lm hs).map (gen ^ ·)) ∈ bufL b Tables.cpSizes (Tables.cpOwnL lm hs) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [vsPcp, cp_pops hv, cpPop_honest cpσ_136 (hB (b + 9 + 9, _) hm) (by rw [List.length_map, Tables.cpGOrd_length])]

/-- **`verify_tables`' honest node pops its group order and its round count**, which its buffer and valuation
hold. -/
theorem vt_honest_pops {H : Tables.VtHonest} {B : Tables.VtBases} {rd : Reader} {t : Tree} {σ : Val}
    {ks : List Tree} {args rets : List E} (e : t = .node fn_idx% «verify_tables» σ H.sizes ks) (hq : Tables.vtQn H B rd σ)
    (hv : t.Valid coreProgram rd args rets) :
    t.pops coreProgram rd = [("block_group_order", Tables.vtGOrdW H.lm H.τ), ("zc_tau_max", [gen ^ H.n])] := by
  subst e
  obtain ⟨o, -, hB, h36, h2544⟩ := hq
  have hm : (o + 24 + 24 + 24, Tables.vtGOrdW H.lm H.τ) ∈ bufL o H.sizes (H.ownW B) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hl : (Tables.vtGOrdW H.lm H.τ).length = 24 := by rw [Tables.vtGOrdW, List.length_map, List.length_range]
  have hr : ReadsAt rd (ofK (addressOfIndex (o + 24 + 24 + 24))) (Tables.vtGOrdW H.lm H.τ) := hB (o + 24 + 24 + 24, _) hm
  have hw := heap_words (off := 0) (len := 24) h36 hr (by omega)
  rw [vt_pops hv]
  rw [vtPops, hw, List.drop_zero, List.take_of_length_le (by omega), h2544]

theorem vt_honest_vsPvt {H : Tables.VtHonest} {B : Tables.VtBases} {rd : Reader} {t : Tree} {σ : Val}
    {ks : List Tree} {args rets : List E} {lm : ℕ} {rows : List ℕ} (hlm : H.lm = lm) (hrows : H.rows = rows)
    (e : t = .node fn_idx% «verify_tables» σ H.sizes ks) (hq : Tables.vtQn H B rd σ) (hv : t.Valid coreProgram rd args rets) :
    vsPvt lm rows H.n rd t := by
  subst hlm hrows
  rw [vsPvt, vt_honest_pops e hq hv]
  rfl

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`certify_placement` on the honest child, by a tree popping its group order.** -/
theorem cp_kidBP (hbl : bytecode.length = 2 ^ 23) {κ : ℕ} (hκ : 14 ≤ κ) (e1 e2 : ℕ) :
    CompleteAtDTBR fs cert κ fn_idx% «certify_placement» (Tables.cpLin S.logMem S.hs e1 e2)
      [ptr e1, ptr e2] (Tables.cpOut S.logMem S.hs) (vsPcp S.logMem S.hs)
      (fs fn_idx% «certify_placement» + Tables.cpSizes.sum) := by
  have hd := S.d_bounds hbl
  obtain ⟨hhs, h5⟩ := S.hs_bounds hbl
  exact (Tables.certify_placement_completeAtBR fs cert hκ (heights_length6 S.rowsN S.hrowsL)
    (S.h30.trans (by norm_num)) (S.hs_lt33 hbl) (show S.hs.getD 5 0 ≤ 27 by omega) e1 e2).monoV le_rfl
    fun _ _ _ hv ht ↦ cp_honest_pops ht hv

end ChildSegs

/-! ## `verify_sub` -/

end
end LeanVM.Guest.B1.VerifySub
