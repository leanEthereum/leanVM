module

public import ProverAsm.Model.Orch.UpTo
import Common.Log2Ceil

/-!
# What the verifier's bus phase and table sumcheck return

On a layout of `buildLayout`, whatever the proof:

* `busShape_of_buildLayout`: the bus phase's claims (`verifyBusBalance`) are on the framework's
  columns, at points of their variables: the GKR point (`verifyGkrGrandProducts`) has the trees'
  depth (`vreturns_gkrLayers`), at least the memory's and the bytecode's log-sizes
  (`le_busLayout_depth`); its forms are one per table (`length_foldl_fst`);
* `tableShape_of_buildLayout`: the table sumcheck (`tableSumcheck`) returns one evaluation per
  table, at the table's log-height and width (`vreturns_tableTerms`).
-/

namespace ProverAsm.Model.Orch

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Prover.Script (VReturns vreturns_bind' vreturns_readScalars)

@[expose] public section

/-! ## Samples and sumchecks -/

theorem vreturns_sampleChallenges : ∀ {n : Nat} {xs : List E},
    VReturns (VerifierProgram.sampleChallenges n) xs → xs.length = n
  | 0, _, h => by cases h; rfl
  | n + 1, _, h => by
    obtain ⟨x, -, h⟩ := Script.vreturns_bind h
    obtain ⟨ys, hys, h⟩ := Script.vreturns_bind h
    cases h
    simp [vreturns_sampleChallenges hys]

/-! ## The bus phase's point -/

theorem vreturns_gkrStep {step : Nat} {s s' : GkrState} (h : VReturns (gkrStep step s) s') :
    s'.point.length = step + s.point.length := by
  unfold gkrStep at h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨⟨x, c⟩, hx, h⟩ := vreturns_bind' h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨y, hy, h⟩ := vreturns_bind' h
  cases h
  simp only [List.length_append, vreturns_sampleChallenges hy, vreturns_sumcheck hx,
    List.length_map]

theorem vreturns_gkrLayers : ∀ {n : Nat} {s s' : GkrState}, VReturns (gkrLayers n s) s' →
    s'.point.length = n + s.point.length
  | 0, _, _, h => by cases h; simp
  | 1, _, _, h => by
    unfold gkrLayers at h
    obtain ⟨t, ht, h⟩ := vreturns_bind' h
    rw [vreturns_gkrLayers h, vreturns_gkrStep ht]
    omega
  | n + 2, _, _, h => by
    unfold gkrLayers at h
    split at h
    · obtain ⟨t, ht, h⟩ := vreturns_bind' h
      rw [vreturns_gkrLayers h, vreturns_gkrStep ht]
      omega
    · obtain ⟨t, ht, h⟩ := vreturns_bind' h
      rw [vreturns_gkrLayers h, vreturns_gkrStep ht]
      omega

theorem vreturns_verifyGkrGrandProducts {depth : Nat} {r : E × List E × List E}
    (h : VReturns (verifyGkrGrandProducts depth) r) : r.2.1.length = depth := by
  unfold verifyGkrGrandProducts at h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨t, ht, h⟩ := vreturns_bind' h
  cases h
  rw [vreturns_gkrLayers ht]
  rfl

/-! ## The trees' depth -/

private theorem le_foldl_placed (size : Nat → Nat) :
    ∀ (order : List Nat) (acc : List Nat × Nat),
      acc.2 ≤ (order.foldl (fun (acc : List Nat × Nat) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ size i))
        acc).2 ∧
      ∀ j ∈ order, 2 ^ size j ≤ (order.foldl (fun (acc : List Nat × Nat) i ↦
        (acc.1.set i acc.2, acc.2 + 2 ^ size i)) acc).2
  | [], _ => ⟨le_refl _, fun _ h ↦ by cases h⟩
  | i :: order, acc => by
    obtain ⟨h1, h2⟩ := le_foldl_placed size order (acc.1.set i acc.2, acc.2 + 2 ^ size i)
    refine ⟨le_trans (Nat.le_add_right _ _) h1, fun j hj ↦ ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact le_trans (Nat.le_add_left _ _) h1
    · exact h2 j hj

private theorem le_log2Ceil {a s : Nat} (h : 2 ^ a ≤ s) : a ≤ log2Ceil s := by
  rw [log2Ceil_eq_clog]
  calc a = Nat.clog 2 (2 ^ a) := (Nat.clog_pow 2 a (by decide)).symm
    _ ≤ Nat.clog 2 s := Nat.clog_mono_right 2 h

/-- **A stack is as deep as any of its blocks.** -/
theorem le_stackOffsets {sizes : List Nat} {j : Nat} (hj : j < sizes.length) :
    sizes.getD j 0 ≤ (stackOffsets sizes).2 := by
  unfold stackOffsets
  dsimp only
  refine le_log2Ceil ((le_foldl_placed (fun i ↦ sizes.getD i 0) _ _).2 j ?_)
  rw [List.mem_mergeSort, List.mem_range]
  exact hj

theorem le_busLayout_depth {frameworkLogRows : List Nat} {blocks : List BusBlock} {j : Nat}
    (hj : j < frameworkLogRows.length) :
    frameworkLogRows.getD j 0 ≤ (busLayout frameworkLogRows blocks).depth := by
  have := le_stackOffsets (sizes := frameworkLogRows ++ blocks.map (·.logRows)) (j := j)
    (by simp; omega)
  rw [show (frameworkLogRows ++ blocks.map (·.logRows)).getD j 0 = frameworkLogRows.getD j 0 by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]] at this
  unfold busLayout
  dsimp only
  generalize stackOffsets (frameworkLogRows ++ blocks.map (·.logRows)) = p at this ⊢
  cases p
  exact this

/-! ## The bus phase's forms -/

theorem length_foldl_fst {α β γ : Type} (f : List α × β → γ → List α × β) :
    ∀ (l : List γ) (acc : List α × β), (∀ acc x, (f acc x).1.length = acc.1.length) →
      (l.foldl f acc).1.length = acc.1.length
  | [], _, _ => rfl
  | x :: l, acc, h => by
    rw [List.foldl_cons, length_foldl_fst f l _ h, h]

/-! ## The bus phase -/

/-- **What the bus phase returns on a layout of `buildLayout`**: claims on the framework's columns
at points of their variables, and a form per table. -/
theorem busShape_of_buildLayout {bytecode : List K} {logMemory : Nat} {rows : List Nat}
    {layout : LeanVM.Protocol.Verifier.Layout} (hB : buildLayout bytecode logMemory rows = some layout)
    {a : BusResult} (h : VReturns (verifyBusBalance layout) a) :
    (∀ c ∈ a.claims, c.column < globalColumnCount ∧
      c.point.length = (layout.placement c.column).variableCount) ∧ a.forms.length = 6 := by
  obtain ⟨hmem, hbc, -⟩ := buildLayout_framework hB
  unfold verifyBusBalance at h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨⟨root, point, tv⟩, hg, h⟩ := vreturns_bind' h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨memory, hm, h⟩ := vreturns_bind' h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  obtain ⟨⟨share, bp, v⟩, -, h⟩ := vreturns_bind' h
  cases h
  have hpt : point.length = (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth :=
    vreturns_verifyGkrGrandProducts hg
  have hlm : layout.logMemory ≤ point.length := by
    rw [hpt]
    exact le_busLayout_depth (frameworkLogRows := [0, layout.logMemory, layout.logBytecode])
      (blocks := layout.push) (j := 1) (by simp)
  have hlb : layout.logBytecode ≤ point.length := by
    rw [hpt]
    exact le_busLayout_depth (frameworkLogRows := [0, layout.logMemory, layout.logBytecode])
      (blocks := layout.push) (j := 2) (by simp)
  have h3 := vreturns_readScalars hm
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · obtain ⟨m0, m1, m2, rfl⟩ : ∃ m0 m1 m2, memory = [m0, m1, m2] := by
      match memory, h3 with
      | [m0, m1, m2], _ => exact ⟨m0, m1, m2, rfl⟩
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> refine ⟨by decide, ?_⟩ <;>
      rw [List.length_take]
    · rw [hmem memory0 (by decide)]; omega
    · rw [hmem memory1 (by decide)]; omega
    · rw [hmem memory2 (by decide)]; omega
    · rw [hmem memoryFinalCounters (by decide)]; omega
    · rw [show bytecodeFinalCounters = 4 from rfl, hbc]; omega
  · refine (length_foldl_fst _ _ _ ?_).trans ((length_foldl_fst _ _ _ ?_).trans
      ((length_foldl_fst _ _ _ ?_).trans ?_))
    all_goals first
      | rfl
      | intro acc x; obtain ⟨_, _⟩ := acc; obtain ⟨_, _⟩ := x; simp

/-! ## The table sumcheck -/

/-- **The per-table loop returns a point and evaluations per table**: the point's first
`height` coordinates, and `width` evaluations. -/
theorem vreturns_tableTerms (fp point : List E) :
    ∀ {rows : List (Table × Nat × List Form × E)} {final : E} {r : E × List (List E × List E)},
      VReturns (tableTerms fp point rows final) r →
        List.Forall₂ (fun row e ↦ e.1 = point.take row.2.1 ∧ e.2.length = row.1.width) rows r.2
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, _, h => by
    unfold tableTerms at h
    obtain ⟨ev, hev, h⟩ := vreturns_bind' h
    obtain ⟨⟨f, rs⟩, hrs, h⟩ := vreturns_bind' h
    cases h
    exact .cons ⟨rfl, vreturns_readScalars hev⟩ (vreturns_tableTerms fp point hrs)

private theorem le_foldl_max : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], _ => ⟨le_refl _, fun _ h ↦ by cases h⟩
  | x :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max a x)
    refine ⟨le_trans (le_max_left _ _) h1, fun y hy ↦ ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact le_trans (le_max_right _ _) h1
    · exact h2 y hy

theorem length_tables : tables.length = 6 := rfl

theorem tableWidths_getD (t : Nat) : tableWidths.getD t 0 = (tables.getD t default).width := by
  simp only [tableWidths, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases tables[t]? <;> rfl

/-- **What the table sumcheck returns on a layout of `buildLayout`**: an evaluation per table, at
the table's log-height and width, when the bus's forms are one per table. -/
theorem tableShape_of_buildLayout {bytecode : List K} {logMemory : Nat} {rows : List Nat}
    {layout : LeanVM.Protocol.Verifier.Layout} (hB : buildLayout bytecode logMemory rows = some layout)
    {a : BusResult} (hf : a.forms.length = 6) {xi : E} {ev : List (List E × List E)}
    (h : VReturns (tableVerifier layout a xi) ev) : TableShape layout ev := by
  obtain ⟨-, hh⟩ := buildLayout_spec' hB
  unfold tableVerifier tableSumcheck at h
  dsimp only at h
  obtain ⟨⟨ch, claim⟩, hch, h⟩ := vreturns_bind' h
  dsimp only at h
  obtain ⟨⟨final, ev⟩, hev, h⟩ := vreturns_bind' h
  dsimp only at h
  obtain ⟨_, -, h⟩ := vreturns_bind' h
  cases h
  have hF := vreturns_tableTerms _ _ hev
  have hlen := vreturns_sumcheck hch
  dsimp only at hF hlen
  rw [List.length_replicate] at hlen
  generalize hrows : List.zip tables (List.zip layout.tableLogHeights (List.zip a.forms
    (tableWeights layout.tableLogHeights a.point ch.reverse))) = rs at hF
  have hw : (tableWeights layout.tableLogHeights a.point ch.reverse).length = 6 := by
    unfold tableWeights
    have : ∀ (l : List (E × Nat)) (ws : List E), ws.length = 6 →
        (l.foldl (fun weights (challenge, coord) ↦
          List.zipWith (fun weight height ↦ weight * if coord < height then
            1 + a.point.getD coord 0 + challenge else challenge) weights
              layout.tableLogHeights) ws).length = 6 := by
      intro l
      induction l with
      | nil => intro ws h; exact h
      | cons p l ih =>
        intro ws hws
        exact ih _ (by simp [hws, hh])
    exact this _ _ (by simp [hh])
  have hrl : rs.length = 6 := by
    rw [← hrows]; simp [hh, hf, hw, length_tables]
  have hel := hF.length_eq
  refine ⟨by rw [← hel, hrl], fun t ht ↦ ?_⟩
  have htr : t < rs.length := by rw [hrl]; exact ht
  have hte : t < ev.length := by rw [← hel]; exact htr
  have hR := (List.forall₂_iff_get.1 hF).2 t htr (by omega)
  simp only [List.get_eq_getElem] at hR
  have hrt : rs[t] = (tables[t]'(by rw [length_tables]; exact ht),
      layout.tableLogHeights[t]'(by rw [hh]; exact ht),
      a.forms[t]'(by rw [hf]; exact ht),
      (tableWeights layout.tableLogHeights a.point ch.reverse)[t]'(by rw [hw]; exact ht)) := by
    subst hrows
    simp only [List.getElem_zip]
  rw [hrt] at hR
  have hgd : ev.getD t ([], []) = ev[t] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hte, Option.getD_some]
  rw [hgd, hR.1, hR.2, tableWidths_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hh]; exact ht), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_tables]; exact ht),
    Option.getD_some, List.length_take, List.length_reverse, hlen]
  refine ⟨min_eq_left ((le_foldl_max _ 0).2 _ (List.getElem_mem _)), rfl⟩

end

end ProverAsm.Model.Orch
