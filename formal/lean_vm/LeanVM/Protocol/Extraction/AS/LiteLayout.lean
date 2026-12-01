/-
  LeanVM.Protocol.Extraction.AS.LiteLayout

  The body's skeleton and the announced sizes' decoders on the lite layout.
-/

module

public import LeanVM.Protocol.Extraction.Fast.AfterRoot
public import LeanVM.Protocol.EndToEnd.Sound.SkelPairs
public import LeanVM.Protocol.EndToEnd.Complete.Flushes

/-!
# The skeleton and the decoders on the lite layout

The opcode tables carry their constraints as functions, which the cost machine does not hold, so
the full layout is not built: the body's skeleton depends on the layout only through its sizes,
the tables' log-heights and the push side's depth, computed from the tables' widths and push
counts as constants (`tableWidthsL`, `pushCountsL`). The announced sizes' decoder (`decSizesL`),
the body's skeleton (`skBodyL`) and the opening trace's decoder (`decBodyL`) read the lite layout
(`Fast.LayoutLite`) and are the full layout's on a built one (`decSizesL_eq`, `skBody_built`,
`decBodyP_built`); the sizes' check admits only admissible shapes
(`Direct.admissible_of_decSizesL`). They read neither the transcript nor its store, so the
decoder's compiled chain builds on them (`Ram/Extractor/CompiledDecode.lean`).
-/

namespace LeanVM.Extraction.AS

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (refNConstraints)

@[expose] public section

attribute [local instance] lexOrd

/-- The tables' widths. -/
def tableWidthsL : List ℕ := [13, 13, 7, 14, 14, 92]

/-- The tables' push counts. -/
def pushCountsL : List ℕ := [5, 5, 3, 5, 5, 28]

theorem tableWidthsL_eq : tables.map Table.width = tableWidthsL := by decide +kernel

theorem pushCountsL_eq : tables.map (fun t ↦ t.flushes.push.length) = pushCountsL := by
  decide +kernel

/-- The skeleton of the first `k` tables' reads. -/
def skTablesL (k : ℕ) : List Op := (tableWidthsL.take k).flatMap fun w ↦ List.replicate w .read

theorem skTables_take (k : ℕ) : skTables (tables.take k) = skTablesL k := by
  unfold skTables skTablesL
  rw [← tableWidthsL_eq, ← List.map_take, List.flatMap_map]

/-- The table phase's skeleton. -/
def skTablePhaseL (heights : List ℕ) : List Op :=
  skGrind (grindingBits (2 + nTrees - 1)) ++ [.sample] ++
    (skSum 4 (List.replicate (heights.foldl max 0) false) ++ skTablesL (min heights.length 6))

theorem skTablePhase_eq (heights : List ℕ) : skTablePhase heights = skTablePhaseL heights := by
  unfold skTablePhase skTablePhaseL skTableSumcheck
  rw [refNConstraints, skTables_take]
  rfl

/-- The push side's depth. -/
def pushDepthL (lm lb : ℕ) (heights : List ℕ) : ℕ :=
  (stackOffsets ([0, lm, lb] ++ (heights.zip pushCountsL).flatMap fun x ↦ List.replicate x.2 x.1)).2

theorem logRows_pushBlocks : ∀ (ts : List Table) (hs ns : List ℕ), hs.length ≤ ns.length →
    ((ts.zip (hs.zip ns)).flatMap fun x ↦ x.1.flushes.push.map fun c ↦
      (⟨x.2.1, x.2.2, c, x.1.opcode⟩ : BusBlock)).map (·.logRows) =
      (hs.zip (ts.map fun t ↦ t.flushes.push.length)).flatMap fun x ↦ List.replicate x.2 x.1
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | _ :: _, _ :: _, [], h => by simp at h
  | t :: ts, h :: hs, n :: ns, hl => by
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_append, List.map_cons]
    rw [logRows_pushBlocks ts hs ns (by simpa using hl), List.map_map]
    congr 1
    simp [Function.comp_def, List.map_const']

/-- The body's skeleton on the lite layout. -/
def skBodyL (lay : LayoutLite) (ρ : ℕ) : List Op :=
  skCommitStack lay.stackLog ρ ++ skOod lay.stackLog ++
    (skBus (pushDepthL lay.logMemory lay.logBytecode lay.tableLogHeights) ++
      skTablePhaseL lay.tableLogHeights ++ [.sample] ++ skKeccak (kLen lay.tableLogHeights)) ++
    skRing ++ ([.sample] ++ skWhir lay.stackLog ρ)

/-- The body's skeleton before the opening's trace, on the lite layout. -/
def skBodyHeadL (lay : LayoutLite) (ρ : ℕ) : List Op :=
  skCommitStack lay.stackLog ρ ++ skOod lay.stackLog ++
    (skBus (pushDepthL lay.logMemory lay.logBytecode lay.tableLogHeights) ++
      skTablePhaseL lay.tableLogHeights ++ [.sample] ++ skKeccak (kLen lay.tableLogHeights)) ++
    skRing ++ [.sample]

/-- A layout built by `buildLayout`: its push side is its blocks'. -/
theorem skFront_built {bytecode : List K} {lm : ℕ} {rows : List ℕ} {layout : Layout}
    (h : buildLayout bytecode lm rows = some layout) :
    skFront layout = skBus (pushDepthL layout.logMemory layout.logBytecode layout.tableLogHeights) ++
      skTablePhaseL layout.tableLogHeights ++ [.sample] ++ skKeccak (kLen layout.tableLogHeights) := by
  unfold buildLayout minLogMem maxLogMem at h
  split at h
  · exact absurd h (by simp)
  · split_ifs at h with hc
    · rw [Option.some.injEq] at h
      subst h
      unfold skFront
      rw [skTablePhase_eq]
      congr 3
      unfold busLayout pushDepthL busBlocks
      dsimp only
      rw [logRows_pushBlocks _ _ _ (by
        simp only [List.length_zipWith, tableLogFloors]
        omega), pushCountsL_eq]

/-- The announced sizes' checks, on the lite layout. -/
def sizesOfL (bytecode : List K) (announced : List E) : Option (LayoutLite × ℕ) :=
  if (announced.all fun value ↦ value.limb 1 = 0) then
    let logMemory := kToNat ((announced.headD 0).limb 0)
    let tableRows := ((announced.drop 1).take tables.length).map fun value ↦ kToNat (value.limb 0)
    let logInverseRate := kToNat ((announced.getLastD 0).limb 0)
    if 1 ≤ logInverseRate ∧ logInverseRate ≤ 4 then
      (buildLayoutLite bytecode logMemory tableRows).bind fun layout ↦
        if Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack then
          some (layout, logInverseRate)
        else none
    else none
  else none

theorem sizesOfL_eq (bytecode : List K) (announced : List E) :
    sizesOfL bytecode announced = (sizesOf bytecode announced).map fun a ↦ (layoutLite a.1, a.2) := by
  unfold sizesOfL sizesOf
  dsimp only
  rw [buildLayoutLite_eq]
  split_ifs
  · rcases buildLayout bytecode _ _ with _ | layout
    · rfl
    · simp only [Option.map_some, Option.bind_some]
      split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1
  · rfl
  · rfl

theorem built_of_sizesOf {bytecode : List K} {announced : List E} {a : Layout × ℕ}
    (h : sizesOf bytecode announced = some a) :
    ∃ lm rows, buildLayout bytecode lm rows = some a.1 := by
  unfold sizesOf at h
  dsimp only at h
  split_ifs at h
  obtain ⟨layout, hl, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h
  rw [Option.some.injEq] at h
  subst h
  exact ⟨_, _, hl⟩

/-- The announced sizes, on the lite layout. -/
def decSizesL (bytecode : List K) (h : List EvP) : Option (LayoutLite × ℕ) :=
  (h.mapM (fun p : EvP ↦ p.1)).bind (sizesOfL bytecode)

theorem decSizesL_eq (bytecode : List K) (h : List EvP) :
    decSizesL bytecode h = (decSizesP bytecode h).map fun a ↦ (layoutLite a.1, a.2) := by
  unfold decSizesL decSizesP
  rcases h.mapM (fun p : EvP ↦ p.1) with _ | ann
  · rfl
  · exact sizesOfL_eq bytecode ann

/-- The body's trace, on the lite layout. -/
def decBodyL (lay : LayoutLite) (ρ : ℕ) (h : List EvP) : Option WhirTrace :=
  decWhirCutP lay.stackLog ρ (h.drop (skBodyHeadL lay ρ).length)

theorem skBody_built {bytecode : List K} {lm : ℕ} {rows : List ℕ} {layout : Layout}
    (h : buildLayout bytecode lm rows = some layout) (ρ : ℕ) :
    skBody layout ρ = skBodyL (layoutLite layout) ρ := by
  unfold skBody skBodyL
  rw [skFront_built h]
  rfl

theorem decBodyP_built {bytecode : List K} {lm : ℕ} {rows : List ℕ} {layout : Layout}
    (h : buildLayout bytecode lm rows = some layout) (ρ : ℕ) (hist : List EvP) :
    decBodyP layout ρ hist = decBodyL (layoutLite layout) ρ hist := by
  unfold decBodyP decBodyL skBodyHead skBodyHeadL
  rw [skFront_built h]
  rfl

namespace Direct

/-- The sizes' check admits only admissible shapes. -/
theorem admissible_of_decSizesL {bc : List K} {h : List EvP} {a : LayoutLite × ℕ}
    (ha : decSizesL bc h = some a) : Whir.Admissible a.1.stackLog a.2 := by
  unfold decSizesL at ha
  obtain ⟨ann, -, ha⟩ := Option.bind_eq_some_iff.mp ha
  unfold sizesOfL at ha
  dsimp only at ha
  split_ifs at ha with h1 h2
  obtain ⟨lay, -, ha⟩ := Option.bind_eq_some_iff.mp ha
  split_ifs at ha with h3
  cases ha
  exact ⟨h3.1, h3.2, h2.1, h2.2⟩

end Direct

end

end LeanVM.Extraction.AS
