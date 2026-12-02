module

public import X86Bridge.PinChildHintsOrdCol
public import X86Bridge.PinChildHintsChild

/-!
# C11 composed: `col_pin : ColPin hV`

At a layout `build_layout` returns at the model's sizes, both sides list the 94 committed columns' groups in
`stackOrder` of their kappas `kN` (`col_model`, `col_formal`), and the groups agree (`groups_eq`, decided).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open LeanVM.Protocol.EndToEnd.Complete (stackOrder blockOffset perm_stackOrder)
open X86Bridge.BatchAD (vE)
open X86.Pilot.ColKappa (Adj colKappaSources)
open X86.Pilot.NewCall0CModel (Sm grpOrd colMs ksL tauL)
open X86.Pilot.NewCall0XModel (cnt)

/-! ## Facts about the fixed columns -/

theorem srcList_length : srcList.length = 94 := by decide

/-- **The groups**: the model's (starts counted) are `formal/`'s (`runGroups` over `colKey`). -/
theorem groups_eq : ∀ j < 94, (((flagsN colKappaSources none).take (j + 1)).filter id).length - 1 =
    (runGroups 0 none (blockCols.map colKey)).getD j 0 := by decide +kernel

theorem gN_flags (ms : List ((BitVec 64 × BitVec 64) × Bool)) (j : Nat) :
    gN ms j = (((ms.map (·.2)).take (j + 1)).filter id).length - 1 := by
  unfold gN
  rw [← List.map_take, List.filter_map, List.length_map]
  rfl

theorem mem_runHeads : ∀ {l : List Nat} {x : Nat}, x ∈ runHeads l → x ∈ l
  | [], _, h => h
  | [_], _, h => h
  | a :: b :: l, x, h => by
    rw [runHeads] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_runHeads h)
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_runHeads h)

/-! ## The model's side -/

section
variable (hV : X86.XHostV)

/-- **`col_group_order`'s model** at the model's layout: `cnt` over the runs of `kN`'s `stackOrder` mapped to the
members' groups. -/
theorem col_model (d : DataMem) (kb lm : Nat) (τ : Nat → Nat) (hle : ∀ k ∈ kN kb lm τ, k ≤ 36) :
    grpOrd d (colMs (BitVec.ofNat 64 kb) (X86.Pilot.LayoutOf.placements
        (X86.Pilot.LayoutOf.kappas (BitVec.ofNat 64 kb) (BitVec.ofNat 64 lm) τ))) =
      (runHeads ((stackOrder (kN kb lm τ)).map fun j =>
        (((flagsN colKappaSources none).take (j + 1)).filter id).length - 1)).map (cnt d) := by
  have hl64 : ∀ k ∈ kN kb lm τ, k < 64 := fun k hk => by have := hle k hk; omega
  have hsum : ((kN kb lm τ).map (2 ^ ·)).sum < 2 ^ 64 := by
    have := sum_pow_le36 _ hle
    rw [kN_length] at this
    omega
  rw [colMs_placements, committed_kappas]
  generalize hms : membersN _ 0 colKappaSources none = ms
  have hfst := membersN_fst (X86.Pilot.LayoutOf.offsets ((kN kb lm τ).map (BitVec.ofNat 64))).offs
    colKappaSources 0 none
  have hsnd := membersN_snd (X86.Pilot.LayoutOf.offsets ((kN kb lm τ).map (BitVec.ofNat 64))).offs
    colKappaSources 0 none
  rw [hms, sources_filterMap, srcList_length] at hfst
  rw [hms] at hsnd
  have hlen : ms.length = 94 := by simpa using congrArg List.length hfst
  have hkey : ∀ j < 94, keyE (elOf ms j) = blockOffset (kN kb lm τ) j := by
    intro j hj
    have hj' : j < ms.length := by omega
    have h1 : (ms.getD j ((0, 0), false)).1 = (0, (X86.Pilot.LayoutOf.offsets
        ((kN kb lm τ).map (BitVec.ofNat 64))).offs j) := by
      have := congrArg (fun l => l[j]?) hfst
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem?_range hj, Option.map_some,
        Option.some.injEq, Nat.zero_add] at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
      exact this
    show (ms.getD j ((0, 0), false)).1.1.toNat * 2 ^ 64 + (ms.getD j ((0, 0), false)).1.2.toNat = _
    rw [h1]
    show 0 * 2 ^ 64 + ((X86.Pilot.LayoutOf.offsets ((kN kb lm τ).map (BitVec.ofNat 64))).offs j).toNat = _
    rw [Nat.zero_mul, Nat.zero_add]
    exact offsets_toNat _ hl64 hsum j (by rw [kN_length]; exact hj)
  have hp : (stackOrder (kN kb lm τ)).Perm (List.range ms.length) := by
    rw [hlen, ← kN_length kb lm τ]
    exact perm_stackOrder _
  rw [grpOrd_eq hV d ms (by omega) (stackOrder (kN kb lm τ)) hp]
  · have e : (stackOrder (kN kb lm τ)).map (gN ms) = (stackOrder (kN kb lm τ)).map fun j =>
        (((flagsN colKappaSources none).take (j + 1)).filter id).length - 1 :=
      List.map_congr_left fun j _ => by rw [gN_flags, hsnd]
    rw [e]
  · refine (blockOffset_strict (kN kb lm τ)).imp_of_mem fun {i j} hi hj h => ?_
    have hi' := (perm_stackOrder _).subset hi
    have hj' := (perm_stackOrder _).subset hj
    rw [List.mem_range, kN_length] at hi' hj'
    rw [hkey i hi', hkey j hj']
    exact h

end

/-! ## `formal/`'s side -/

theorem buildLayout_placements {bytecode : List K} {lm : Nat} {rows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}
    (h : buildLayout bytecode lm rows = some L) :
    L.placements = (placementsOf (columnKappas L.logMemory L.logBytecode L.tableLogHeights)).1 := by
  unfold buildLayout at h
  split at h
  · simp at h
  · split at h
    · obtain rfl := Option.some.inj h
      rfl
    · simp at h

theorem placementsOf_length (K : List Nat) : (placementsOf K).1.length = K.length := by
  unfold placementsOf
  simp

/-- **`colGroupOrder`** at the placements of `columnKappas` over six heights: `count` over the runs of `kN`'s
`stackOrder` mapped to the groups. -/
theorem col_formal {L : LeanVM.Protocol.Verifier.Layout} {lm lb : Nat} {τ : Nat → Nat}
    (hP : L.placements = (placementsOf (columnKappas lm lb [τ 0, τ 1, τ 2, τ 3, τ 4, τ 5])).1) :
    colGroupOrder L = (runHeads ((stackOrder (kN lb lm τ)).map fun j =>
      (runGroups 0 none (blockCols.map colKey)).getD j 0)).map count := by
  have hK : (columnKappas lm lb [τ 0, τ 1, τ 2, τ 3, τ 4, τ 5]).length = 158 := by
    rw [columnKappas_codes, List.length_map]; decide +kernel
  have hcc : committedColumns L = blockCols := by
    unfold committedColumns
    rw [hP, placementsOf_length, hK]
    rfl
  have hoff : ∀ i < 94, (L.placement (blockCols.getD i 0)).index = blockOffset (kN lb lm τ) i := by
    intro i hi
    unfold LeanVM.Protocol.Verifier.Layout.placement
    rw [hP, placement_blockCols _ hK i hi, blockCols_kappas]
  have hs := mergeSort_off 94 (fun i => (L.placement (blockCols.getD i 0)).index) (stackOrder (kN lb lm τ))
    (by rw [← kN_length lb lm τ]; exact perm_stackOrder _)
    ((blockOffset_strict (kN lb lm τ)).imp_of_mem fun {i j} hi hj h => by
      have hi' := (perm_stackOrder _).subset hi
      have hj' := (perm_stackOrder _).subset hj
      rw [List.mem_range, kN_length] at hi' hj'
      rw [hoff i hi', hoff j hj']
      exact h)
  beta_reduce at hs
  unfold colGroupOrder
  simp only [hcc, blockCols_length]
  rw [hs]

/-! ## C11 -/

/-- The model's heights at sizes `build_layout` accepts: `L`'s, each at most `30`. -/
theorem tauL_heights {bytecode : List K} {kb : Nat} {sm : Sm} {L : LeanVM.Protocol.Verifier.Layout}
    (hkb : log2Strict bytecode.length = some (kb + 4)) (hL : buildLayout bytecode sm.lm sm.rows = some L) :
    L.tableLogHeights = [tauL sm 0, tauL sm 1, tauL sm 2, tauL sm 3, tauL sm 4, tauL sm 5] ∧
      ∀ t < 6, tauL sm t ≤ 30 := by
  obtain ⟨r0, r1, r2, r3, r4, r5, hrows, hr, -, -, -, -, -, hL3, -⟩ := buildLayout_some hkb hL
  have hτ : tauL sm = fun t => [log2Ceil r0, log2Ceil r1, log2Ceil r2, log2Ceil r3, log2Ceil r4,
      max (log2Ceil r5) 9].getD t (max (log2Ceil 0) 0) := by
    funext t
    simp only [tauL, hrows]
    rw [tau_eq]
  rw [hrows] at hr
  have l0 := log2Ceil_le_30 (hr r0 (by simp))
  have l1 := log2Ceil_le_30 (hr r1 (by simp))
  have l2 := log2Ceil_le_30 (hr r2 (by simp))
  have l3 := log2Ceil_le_30 (hr r3 (by simp))
  have l4 := log2Ceil_le_30 (hr r4 (by simp))
  have l5 := log2Ceil_le_30 (hr r5 (by simp))
  refine ⟨by rw [hL3, hτ]; rfl, fun t ht => ?_⟩
  rw [hτ]
  interval_cases t <;> simp <;> omega

variable (hV : X86.XHostV) in
/-- **C11: `col_group_order`'s cells are `formal/`'s `colGroupOrder`**, at every layout `build_layout` returns at the
model's sizes, over an image whose `g_pow` is `count`. -/
theorem col_pin : ColPin hV := by
  intro d kb sm bytecode L hc hkb hL
  obtain ⟨-, -, -, -, -, -, -, -, -, hlm, hlb, hL1, hL2, -, -⟩ := buildLayout_some hkb hL
  obtain ⟨hτ, hτ30⟩ := tauL_heights hkb hL
  have hP := buildLayout_placements hL
  rw [hL1, hL2, hτ] at hP
  unfold ColAgr
  show (grpOrd d (colMs (BitVec.ofNat 64 kb) (X86.Pilot.LayoutOf.placements (X86.Pilot.LayoutOf.kappas
    (BitVec.ofNat 64 kb) (BitVec.ofNat 64 sm.lm) (tauL sm))))).map vE = _
  rw [col_model hV d kb sm.lm (tauL sm) (kN_le hlb hlm hτ30), col_formal hP, List.map_map]
  have e : (stackOrder (kN kb sm.lm (tauL sm))).map (fun j =>
      (((flagsN colKappaSources none).take (j + 1)).filter id).length - 1) =
      (stackOrder (kN kb sm.lm (tauL sm))).map fun j => (runGroups 0 none (blockCols.map colKey)).getD j 0 := by
    refine List.map_congr_left fun j hj => groups_eq j ?_
    have := (perm_stackOrder _).subset hj
    rwa [List.mem_range, kN_length] at this
  rw [e]
  refine List.map_congr_left fun g hg => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (mem_runHeads hg)
  have hj' : j < 94 := by
    have := (perm_stackOrder _).subset hj
    rwa [List.mem_range, kN_length] at this
  rw [← groups_eq j hj']
  refine hc _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (List.length_filter_le _ _) ?_))
  rw [List.length_take]
  omega

end X86Bridge.Pin

end
