module

public import ProverAsm.Model.Orch.Equiv
import Mathlib.Tactic.IntervalCases
import ProverAsm.Heavy
public meta import Spec.Verifier.Layout

/-!
# The specification's layout has the facts the orchestration needs

`layoutFacts_of_witness`: the layout of an execution's witness (`witness?`) has `LayoutFacts`,
from its construction (`buildLayout`, `placementsOf`, `columnKappas`): the memory's columns at the
memory's log-size, at least `minLogMem`; a committed column of table `t` at the table's
log-height; a column on a slot of `q_keccak` at `q_keccak`'s offset plus its slot's block.
-/

namespace ProverAsm.Model.Orch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Extraction

@[expose] public section

/-- **A column's placement**: on a slot of `q_keccak`, at `q_keccak`'s offset plus its slot's
block; a virtual column nowhere; any other column at its own offset; each over its log-size. -/
theorem placementsOf_getD (kappas : List Nat) : ∃ off : Nat → Nat, ∀ c < kappas.length,
    (placementsOf kappas).1.getD c none =
      match keccakSlot c with
      | some s => some ⟨kappas.getD c 0, off qkeccak + s * 2 ^ kappas.getD c 0⟩
      | none => if c ∈ keccakVirtualColumns then none else some ⟨kappas.getD c 0, off c⟩ := by
  unfold placementsOf
  dsimp only
  generalize stackOffsets _ = so
  obtain ⟨bo, tl⟩ := so
  refine ⟨fun c ↦ bo.getD (List.idxOf c (List.filter
    (fun c ↦ decide ((keccakSlot c).isNone = true ∧ c ∉ keccakVirtualColumns))
    (List.range kappas.length))) 0, fun c hc ↦ ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some, Nat.zero_add]
  rfl

private theorem tables_widths_opcodes :
    tables.map (fun t ↦ (t.width, t.opcode)) =
      [(15, 0), (15, 1), (8, 2), (15, 3), (14, 4), (137, 5)] := by heavy_decide

private theorem columnKappas_eq (m lb : Nat) (hs : List Nat) :
    columnKappas m lb hs =
      [m, m, m, m, lb, hs.getD opKeccak 0 + qkeccakSlotBits] ++
        (List.replicate 15 (hs.getD 0 0) ++ (List.replicate 15 (hs.getD 1 0) ++
          (List.replicate 8 (hs.getD 2 0) ++ (List.replicate 15 (hs.getD 3 0) ++
          (List.replicate 14 (hs.getD 4 0) ++ List.replicate 137 (hs.getD 5 0)))))) := by
  have : tables.flatMap (fun t ↦ List.replicate t.width (hs.getD t.opcode 0)) =
      (tables.map fun t ↦ (t.width, t.opcode)).flatMap
        fun p ↦ List.replicate p.1 (hs.getD p.2 0) := by
    rw [List.flatMap_map]
  unfold columnKappas
  rw [this, tables_widths_opcodes]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem getD_append' (l₁ l₂ : List Nat) (n : Nat) :
    (l₁ ++ l₂).getD n 0 = if n < l₁.length then l₁.getD n 0 else l₂.getD (n - l₁.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

private theorem getD_replicate' (w v : Nat) {n : Nat} (h : n < w) :
    (List.replicate w v).getD n 0 = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, h, ↓reduceIte, Option.getD_some]

theorem columnKappas_length (m lb : Nat) (hs : List Nat) : (columnKappas m lb hs).length = 210 := by
  rw [columnKappas_eq]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]

/-- A column of table `t` is over the table's log-height. -/
theorem columnKappas_getD (m lb : Nat) (hs : List Nat) {t i : Nat} (ht : t < 6)
    (hi : i < tableWidths.getD t 0) :
    (columnKappas m lb hs).getD (globalColumnBases.getD t 0 + i) 0 = hs.getD t 0 := by
  rw [columnKappas_eq, globalColumnBases_eq]
  rw [tableWidths_eq] at hi
  interval_cases t <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ, getD_append', List.length_replicate,
      List.length_cons, List.length_nil] at hi ⊢ <;>
    split_ifs <;> first | (exfalso; omega) | exact getD_replicate' _ _ (by omega)

/-- What `buildLayout` gives: the memory's log-size, at least `minLogMem`, and the placements of
`columnKappas` at the layout's log-heights. -/
theorem buildLayout_spec {bytecode : List K} {logMemory : Nat} {rows : List Nat}
    {layout : LeanVM.Protocol.Verifier.Layout} (h : buildLayout bytecode logMemory rows = some layout) :
    ∃ lb, minLogMem ≤ logMemory ∧ layout.logMemory = logMemory ∧
      layout.placements = (placementsOf (columnKappas logMemory lb layout.tableLogHeights)).1 := by
  unfold buildLayout at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      dsimp only at h
      cases h
      exact ⟨_, hc.2.1, rfl, rfl⟩
    · cases h

/-- `buildLayout`'s placements and log-heights, in the layout's own sizes. -/
theorem buildLayout_spec' {bytecode : List K} {logMemory : Nat} {rows : List Nat}
    {layout : LeanVM.Protocol.Verifier.Layout} (h : buildLayout bytecode logMemory rows = some layout) :
    layout.placements = (placementsOf (columnKappas layout.logMemory layout.logBytecode
        layout.tableLogHeights)).1 ∧ layout.tableLogHeights.length = 6 := by
  unfold buildLayout at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      dsimp only at h
      cases h
      refine ⟨rfl, ?_⟩
      simp only [List.length_zipWith, hc.2.2.2.2.2]
      rfl
    · cases h

/-- **The framework's columns in `buildLayout`'s layout**: the memory's four (its limbs and final
counters) over the memory's variables, the bytecode's final counters over the bytecode's, and
`q_keccak` over the `KECCAK` table's log-height and its slots. -/
theorem buildLayout_framework {bytecode : List K} {logMemory : Nat} {rows : List Nat}
    {layout : LeanVM.Protocol.Verifier.Layout} (h : buildLayout bytecode logMemory rows = some layout) :
    (∀ c < 4, (layout.placement c).variableCount = layout.logMemory) ∧
      (layout.placement 4).variableCount = layout.logBytecode ∧
      (layout.placement qkeccak).variableCount =
        layout.tableLogHeights.getD opKeccak 0 + qkeccakSlotBits := by
  obtain ⟨hpl, -⟩ := buildLayout_spec' h
  obtain ⟨off, hoff⟩ := placementsOf_getD
    (columnKappas layout.logMemory layout.logBytecode layout.tableLogHeights)
  have hlen := columnKappas_length layout.logMemory layout.logBytecode layout.tableLogHeights
  have hbase : globalColumnBases.getD opKeccak 0 = 73 := by rw [globalColumnBases_eq]; rfl
  have hvar : ∀ c < 6, (layout.placement c).variableCount =
      (columnKappas layout.logMemory layout.logBytecode layout.tableLogHeights).getD c 0 := by
    intro c hc
    have hv : c ∉ keccakVirtualColumns := by
      rw [← isVirtualColumn_iff]
      simp only [isVirtualColumn, keccakColumn, keccakSlot_of_lt (by omega : c < _), hbase,
        show ¬ 73 ≤ c by omega, false_and, ↓reduceIte]
      decide
    simp only [LeanVM.Protocol.Verifier.Layout.placement, hpl, hoff c (by omega),
      keccakSlot_of_lt (by omega : c < globalColumnBases.getD opKeccak 0), hv, ↓reduceIte,
      Option.getD_some]
  refine ⟨fun c hc ↦ ?_, ?_, ?_⟩
  · rw [hvar c (by omega), columnKappas_eq]
    interval_cases c <;> rfl
  · rw [hvar 4 (by decide), columnKappas_eq]
    rfl
  · rw [hvar qkeccak (by decide), columnKappas_eq]
    rfl

/-- **The layout of `buildLayout` has the orchestration's facts.** -/
theorem layoutFacts_of_buildLayout {bytecode : List K} {logMemory : Nat} {rows : List Nat}
    {layout : LeanVM.Protocol.Verifier.Layout} (h : buildLayout bytecode logMemory rows = some layout) :
    LayoutFacts layout := by
  obtain ⟨lb, hmin, hm, hpl⟩ := buildLayout_spec h
  obtain ⟨off, hoff⟩ := placementsOf_getD (columnKappas logMemory lb layout.tableLogHeights)
  have hlen := columnKappas_length logMemory lb layout.tableLogHeights
  have hbase : globalColumnBases.getD opKeccak 0 = 73 := by rw [globalColumnBases_eq]; rfl
  -- a column below `KECCAK`'s base, no virtual one, at its own offset
  have hlow : ∀ c < 73, layout.placement c =
      ⟨(columnKappas logMemory lb layout.tableLogHeights).getD c 0, off c⟩ := by
    intro c hc
    have hv : c ∉ keccakVirtualColumns := by
      rw [← isVirtualColumn_iff]
      simp only [isVirtualColumn, keccakColumn, keccakSlot_of_lt (by omega : c < _), hbase,
        show ¬ 73 ≤ c by omega, false_and, ↓reduceIte]
      decide
    simp only [LeanVM.Protocol.Verifier.Layout.placement, hpl, hoff c (by omega),
      keccakSlot_of_lt (by omega : c < globalColumnBases.getD opKeccak 0), hv, ↓reduceIte,
      Option.getD_some]
  -- the variables of a column that is not virtual
  have hvar : ∀ c < 210, c ∉ keccakVirtualColumns →
      (layout.placement c).variableCount = (columnKappas logMemory lb layout.tableLogHeights).getD c 0 := by
    intro c hc hv
    simp only [LeanVM.Protocol.Verifier.Layout.placement, hpl, hoff c (by omega)]
    cases keccakSlot c <;> simp [hv]
  have hmem : ∀ c < 3, (layout.placement c).variableCount = logMemory := by
    intro c hc
    rw [hlow c (by omega), columnKappas_eq]
    interval_cases c <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 1 ≤ (layout.placement 0).variableCount
    rw [hmem 0 (by decide)]; exact hmin
  · show (layout.placement 1).variableCount = (layout.placement 0).variableCount
    rw [hmem 1 (by decide), hmem 0 (by decide)]
  · show (layout.placement 2).variableCount = (layout.placement 0).variableCount
    rw [hmem 2 (by decide), hmem 0 (by decide)]
  · intro t ht i hi hv
    have hlt : globalColumnBases.getD t 0 + i < 210 := by
      rw [globalColumnBases_eq]; rw [tableWidths_eq] at hi
      interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at hi ⊢ <;> omega
    rw [hvar _ hlt hv, columnKappas_getD _ _ _ ht hi]
  · intro c s hs
    have hc : 73 ≤ c ∧ c < 116 := by
      unfold keccakSlot at hs
      rw [hbase] at hs
      split at hs
      · unfold keccakSlotOf at hs
        have : qkeccakSpare ≤ keccakIn + 25 := by decide
        have hin : keccakIn = 18 := rfl
        split at hs
        · omega
        · split at hs
          · omega
          · cases hs
      · cases hs
    have hk : (columnKappas logMemory lb layout.tableLogHeights).getD c 0 =
        layout.tableLogHeights.getD opKeccak 0 := by
      have := columnKappas_getD logMemory lb layout.tableLogHeights (t := opKeccak) (i := c - 73)
        (by decide) (by rw [tableWidths_eq]; show c - 73 < 137; omega)
      rwa [hbase, show 73 + (c - 73) = c by omega] at this
    have hq := hlow qkeccak (by decide)
    simp only [LeanVM.Protocol.Verifier.Layout.placement, hpl, hoff c (by omega), hs,
      Option.getD_some, hk] at hq ⊢
    rw [hq]

/-- **The layout of an execution's witness has the orchestration's facts.** -/
theorem layoutFacts_of_witness {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (h : witness? prog input t = some W) : LayoutFacts W.layout := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · obtain ⟨layout, hl, rfl⟩ := Option.map_eq_some_iff.1 h
        exact layoutFacts_of_buildLayout hl
      · cases h
    · cases h
  · cases h

end

end ProverAsm.Model.Orch
