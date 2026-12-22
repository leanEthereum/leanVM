module

public import ProverAsm.Model.OrchA.Layout
import Mathlib.Tactic.IntervalCases

/-!
# The claims' shapes, from the verifier's phases

The orchestration's facts of what the verifier's bus phase and table sumcheck return
(`Stages.busShape`, `tableShape`), on the layout of a witness: the bus phase's claims are on the
framework's columns, at points of their columns' variables (`busShape_of`); the table sumcheck's
evaluations are one entry a table, at the table's log-height and width (`tableShape_of`).

Both read only the verifier's programs: a value a program returns (`VReturns`) has the lengths its
reads and samples give it (`vreturns_bind`, `length_of_sumcheck`, `length_of_gkrLayers`, …).
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction LeanVM.Protocol.Compile ProverAsm.Model.Orch
open LeanVM.Prover.Script (VReturns)

@[expose] public section

/-! ## What a program returns -/

/-- A value of `P >>= f` is a value of `f` at a value of `P`. -/
theorem vreturns_bind {α β : Type} {P : VerifierProgram α} {f : α → VerifierProgram β} {b : β}
    (h : VReturns (P >>= f) b) : ∃ a, VReturns P a ∧ VReturns (f a) b := by
  induction P with
  | ret a => exact ⟨a, .ret a, h⟩
  | fail => cases h
  | read k ih =>
    cases h with
    | read x h => obtain ⟨a, ha, hb⟩ := ih x h; exact ⟨a, .read x ha, hb⟩
  | sample k ih =>
    cases h with
    | sample c h => obtain ⟨a, ha, hb⟩ := ih c h; exact ⟨a, .sample c ha, hb⟩
  | grind bits k ih =>
    cases h with
    | grind h => obtain ⟨a, ha, hb⟩ := ih h; exact ⟨a, .grind ha, hb⟩
  | commit h w r k ih =>
    cases h with
    | commit h => obtain ⟨a, ha, hb⟩ := ih h; exact ⟨a, .commit ha, hb⟩
  | query i ps k ih =>
    cases h with
    | query rows h => obtain ⟨a, ha, hb⟩ := ih rows h; exact ⟨a, .query rows ha, hb⟩

theorem vreturns_ret {α : Type} {a b : α} (h : VReturns (VerifierProgram.ret a) b) : b = a := by
  cases h; rfl

theorem vreturns_pure {α : Type} {a b : α} (h : VReturns (pure a : VerifierProgram α) b) : b = a :=
  vreturns_ret h

theorem length_of_readScalars {n : Nat} {xs : List E}
    (h : VReturns (VerifierProgram.readScalars n) xs) : xs.length = n := by
  induction n generalizing xs with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨x, -, h⟩ := vreturns_bind h
    obtain ⟨ys, hys, h⟩ := vreturns_bind h
    rw [vreturns_pure h, List.length_cons, ih hys]

theorem length_of_sampleChallenges {n : Nat} {xs : List E}
    (h : VReturns (VerifierProgram.sampleChallenges n) xs) : xs.length = n := by
  induction n generalizing xs with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨x, -, h⟩ := vreturns_bind h
    obtain ⟨ys, hys, h⟩ := vreturns_bind h
    rw [vreturns_pure h, List.length_cons, ih hys]

/-- A sumcheck's point has a challenge a round. -/
theorem length_of_sumcheck {claim : E} {count : Nat} {eqs : List (Option E)}
    {r : List E × E} (h : VReturns (sumcheck claim count eqs) r) : r.1.length = eqs.length := by
  induction eqs generalizing claim r with
  | nil => rw [vreturns_pure h]; rfl
  | cons e eqs ih =>
    obtain ⟨_, -, h⟩ := vreturns_bind h
    obtain ⟨c, -, h⟩ := vreturns_bind h
    obtain ⟨⟨p, v⟩, hp, h⟩ := vreturns_bind h
    rw [vreturns_pure h, List.length_cons, List.length_cons]
    exact congrArg (· + 1) (ih hp)

/-- A GKR step adds `step` coordinates to the point. -/
theorem length_of_gkrStep {step : Nat} {s s' : GkrState} (h : VReturns (gkrStep step s) s') :
    s'.point.length = s.point.length + step := by
  unfold gkrStep at h
  obtain ⟨_, -, h⟩ := vreturns_bind h
  obtain ⟨⟨x, _⟩, hx, h⟩ := vreturns_bind h
  obtain ⟨_, -, h⟩ := vreturns_bind h
  obtain ⟨_, -, h⟩ := vreturns_bind h
  obtain ⟨_, -, h⟩ := vreturns_bind h
  obtain ⟨_, -, h⟩ := vreturns_bind h
  obtain ⟨y, hy, h⟩ := vreturns_bind h
  rw [vreturns_pure h]
  simp only [List.length_append, length_of_sampleChallenges hy, length_of_sumcheck hx,
    List.length_map]
  omega

/-- The GKR's layers add `n` coordinates to the point. -/
theorem length_of_gkrLayers : ∀ {n : Nat} {s s' : GkrState}, VReturns (gkrLayers n s) s' →
    s'.point.length = s.point.length + n
  | 0, s, s', h => by rw [gkrLayers] at h; rw [vreturns_pure h]; rfl
  | 1, s, s', h => by
    rw [gkrLayers] at h
    obtain ⟨t, ht, h⟩ := vreturns_bind h
    rw [length_of_gkrLayers h, length_of_gkrStep ht]
  | n + 2, s, s', h => by
    rw [gkrLayers] at h
    split at h
    · obtain ⟨t, ht, h⟩ := vreturns_bind h
      rw [length_of_gkrLayers h, length_of_gkrStep ht]; omega
    · obtain ⟨t, ht, h⟩ := vreturns_bind h
      rw [length_of_gkrLayers h, length_of_gkrStep ht]; omega

/-! ## The bus phase -/

/-- A fold whose step modifies its first component's entries keeps that component's length. -/
theorem length_foldl_fst {α γ δ : Type} (f : List α × δ → γ → List α × δ)
    (hf : ∀ acc x, (f acc x).1.length = acc.1.length) :
    ∀ (l : List γ) (acc : List α × δ), (l.foldl f acc).1.length = acc.1.length
  | [], _ => rfl
  | x :: l, acc => by rw [List.foldl_cons, length_foldl_fst f hf l, hf]

/-- A fold whose step modifies its first component's rows each by a map that keeps their lengths
keeps every row of length `n`. -/
theorem rows_foldl {γ δ : Type} (n : Nat) (f : List (List Form) × δ → γ → List (List Form) × δ)
    (hf : ∀ acc x, (∀ j (h : j < acc.1.length), acc.1[j].length = n) →
      ∀ j (h : j < (f acc x).1.length), (f acc x).1[j].length = n) :
    ∀ (l : List γ) (acc : List (List Form) × δ), (∀ j (h : j < acc.1.length), acc.1[j].length = n) →
      ∀ j (h : j < (l.foldl f acc).1.length), (l.foldl f acc).1[j].length = n
  | [], _, h => h
  | x :: l, acc, h => by rw [List.foldl_cons]; exact rows_foldl n f hf l _ (hf acc x h)

/-- `forms.modify o (·.modify side g)` keeps every row's length. -/
theorem rows_modify {n : Nat} (forms : List (List Form)) (o side : Nat) (g : Form → Form)
    (h : ∀ j (h : j < forms.length), forms[j].length = n) :
    ∀ j (hj : j < (forms.modify o fun row ↦ row.modify side g).length),
      (forms.modify o fun row ↦ row.modify side g)[j].length = n := by
  intro j hj
  rw [List.getElem_modify]
  split
  · rw [List.length_modify]; exact h j _
  · exact h j _

/-- **What the bus phase returns**: the framework's five claims, the memory's at the GKR point's
first `logMemory` coordinates and the bytecode's final counters at its first `logBytecode`; the
point of the push side's depth; a row of forms a table. -/
theorem verifyBusBalance_returns {layout : LeanVM.Protocol.Verifier.Layout} {a : BusResult}
    (h : VReturns (verifyBusBalance layout) a) :
    a.point.length = (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth ∧
      (∀ c ∈ a.claims, (c.column < 4 ∧ c.point = a.point.take layout.logMemory) ∨
        (c.column = bytecodeFinalCounters ∧ c.point = a.point.take layout.logBytecode)) ∧
      a.forms.length = tables.length ∧
      ∀ j (h : j < a.forms.length), a.forms[j].length = 3 := by
  unfold verifyBusBalance at h
  obtain ⟨w, -, h⟩ := vreturns_bind h
  obtain ⟨beta, -, h⟩ := vreturns_bind h
  obtain ⟨⟨root, point, tree⟩, hg, h⟩ := vreturns_bind h
  obtain ⟨_, -, h⟩ := vreturns_bind h
  obtain ⟨mem, hmem, h⟩ := vreturns_bind h
  obtain ⟨_, -, h⟩ := vreturns_bind h
  obtain ⟨_, -, h⟩ := vreturns_bind h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := vreturns_bind h
  have ha := vreturns_pure h
  subst ha
  have hpoint : point.length =
      (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth := by
    unfold verifyGkrGrandProducts at hg
    obtain ⟨_, -, hg⟩ := vreturns_bind hg
    obtain ⟨_, -, hg⟩ := vreturns_bind hg
    obtain ⟨s, hs, hg⟩ := vreturns_bind hg
    cases vreturns_pure hg
    rw [length_of_gkrLayers hs, List.length_nil, Nat.zero_add]
  refine ⟨hpoint, ?_, ?_, ?_⟩
  · have hm := length_of_readScalars hmem
    match mem, hm with
    | [m0, m1, m2], _ =>
      intro c hc
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact .inl ⟨show memory0 < 4 by decide, rfl⟩
      · exact .inl ⟨show memory1 < 4 by decide, rfl⟩
      · exact .inl ⟨show memory2 < 4 by decide, rfl⟩
      · exact .inl ⟨show memoryFinalCounters < 4 by decide, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
  · rw [length_foldl_fst _ (fun _ _ ↦ List.length_modify _ _ _), length_foldl_fst _ (fun _ _ ↦ List.length_modify _ _ _),
      length_foldl_fst _ (fun _ _ ↦ List.length_modify _ _ _), List.length_map]
  · have h0 : ∀ j (h : j < (tables.map fun _ ↦ ([{}, {}, {}] : List Form)).length),
        (tables.map fun _ ↦ ([{}, {}, {}] : List Form))[j].length = 3 := by
      intro j h; simp
    exact rows_foldl 3 _ (fun acc x h ↦ rows_modify _ _ _ _ h) _ _
      (rows_foldl 3 _ (fun acc x h ↦ rows_modify _ _ _ _ h) _ _
        (rows_foldl 3 _ (fun acc x h ↦ rows_modify _ _ _ _ h) _ _ h0))

/-! ## The layout's sizes -/

/-- The bus's depth: `stackOffsets`' log-size covers each block's. -/
theorem le_stackOffsets (sizes : List Nat) {i : Nat} (hi : i < sizes.length) :
    sizes.getD i 0 ≤ (stackOffsets sizes).2 := by
  unfold stackOffsets
  dsimp only
  generalize hord : List.mergeSort (List.range sizes.length) _ = order
  have hmem : i ∈ order := by
    rw [← hord, List.mem_mergeSort]; exact List.mem_range.2 hi
  -- the stacked size is at least each block's
  let step := fun (acc : List Nat × Nat) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)
  have mono : ∀ (l : List Nat) (acc : List Nat × Nat), acc.2 ≤ (l.foldl step acc).2 := by
    intro l
    induction l with
    | nil => intro acc; exact le_rfl
    | cons j l ih =>
      intro acc
      rw [List.foldl_cons]
      exact le_trans (Nat.le_add_right _ _) (ih (step acc j))
  have key : ∀ (l : List Nat) (acc : List Nat × Nat), i ∈ l →
      2 ^ sizes.getD i 0 ≤ (l.foldl step acc).2 := by
    intro l
    induction l with
    | nil => intro acc h; cases h
    | cons j l ih =>
      intro acc h
      rw [List.foldl_cons]
      rcases List.mem_cons.1 h with rfl | h
      · exact le_trans (Nat.le_add_left _ _) (mono l (step acc i))
      · exact ih _ h
  have hle := key order (List.replicate sizes.length 0, 0) hmem
  show sizes.getD i 0 ≤ log2Ceil (order.foldl step (List.replicate sizes.length 0, 0)).2
  generalize (order.foldl step _).2 = n at hle
  unfold log2Ceil bitLength
  by_cases hk : sizes.getD i 0 = 0
  · rw [hk]; exact Nat.zero_le _
  · have hn : n - 1 ≠ 0 := by
      have := Nat.one_lt_two_pow hk; omega
    simp only [hn, ↓reduceIte]
    have h2 : 2 ^ sizes.getD i 0 = 2 * 2 ^ (sizes.getD i 0 - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have : sizes.getD i 0 - 1 ≤ (n - 1).log2 := by
      rw [Nat.le_log2 hn]
      have := Nat.one_le_two_pow (n := sizes.getD i 0 - 1)
      omega
    omega

/-- What `buildLayout` gives, with the bytecode's log-size: the memory's, the placements of
`columnKappas` at the layout's heights, and the heights, one a table. -/
theorem buildLayout_placements {bytecode : List K} {logMemory : Nat} {rows : List Nat}
    {L : LeanVM.Protocol.Verifier.Layout} (h : buildLayout bytecode logMemory rows = some L) :
    L.placements = (placementsOf (columnKappas L.logMemory L.logBytecode L.tableLogHeights)).1 ∧
      L.tableLogHeights.length = tables.length := by
  unfold buildLayout at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      cases h
      refine ⟨rfl, ?_⟩
      simp [hc.2.2.2.2.2, tables, tableLogFloors]
    · cases h

/-- A framework column's placement: over the memory's variables, the bytecode's for its final
counters. -/
theorem framework_variableCount {bytecode : List K} {logMemory : Nat} {rows : List Nat}
    {L : LeanVM.Protocol.Verifier.Layout} (h : buildLayout bytecode logMemory rows = some L)
    {c : Nat} (hc : c < 5) :
    (L.placement c).variableCount = if c < 4 then L.logMemory else L.logBytecode := by
  obtain ⟨off, hoff⟩ := placementsOf_getD (columnKappas L.logMemory L.logBytecode L.tableLogHeights)
  have hlen : c < (columnKappas L.logMemory L.logBytecode L.tableLogHeights).length := by
    rw [columnKappas_length]; omega
  have hslot : keccakSlot c = none := keccakSlot_framework (by unfold globalColumnCount; omega)
  have hv : c ∉ keccakVirtualColumns := by
    rw [← isVirtualColumn_iff]
    simp only [isVirtualColumn, keccakColumn, hslot]
    rw [show globalColumnBases.getD opKeccak 0 = 73 by rw [globalColumnBases_eq]; rfl]
    simp only [show ¬ 73 ≤ c by omega, false_and, ↓reduceIte]
    decide
  simp only [LeanVM.Protocol.Verifier.Layout.placement, (buildLayout_placements h).1,
    hoff c hlen, hslot, hv, ↓reduceIte, Option.getD_some]
  unfold columnKappas
  interval_cases c <;> rfl

/-! ## The contracts -/

/-- **The bus phase's claims' shapes** (`Stages.busShape`) on a witness's layout: each on a
framework column, at a point of the column's variables. -/
theorem busShape_of {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) :
    ∀ a, VReturns (verifyBusBalance W.layout) a → ∀ c ∈ a.claims,
      c.column < globalColumnCount ∧
        c.point.length = (W.layout.placement c.column).variableCount := by
  intro a ha c hc
  have hB := witness_buildLayout hW
  obtain ⟨hpt, hcl, -⟩ := verifyBusBalance_returns ha
  have hpush : ∀ i < 3, [0, W.layout.logMemory, W.layout.logBytecode].getD i 0 ≤ a.point.length := by
    intro i hi
    rw [hpt]
    have := le_stackOffsets ([0, W.layout.logMemory, W.layout.logBytecode] ++
      W.layout.push.map (·.logRows)) (i := i) (by simp; omega)
    have h3 : ([0, W.layout.logMemory, W.layout.logBytecode] ++
        W.layout.push.map (·.logRows)).getD i 0 = [0, W.layout.logMemory, W.layout.logBytecode].getD i 0 := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp; omega)]
    rw [h3] at this
    exact this
  rcases hcl c hc with ⟨hlt, hp⟩ | ⟨hcol, hp⟩
  · refine ⟨by unfold globalColumnCount; omega, ?_⟩
    have := hpush 1 (by decide)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at this
    rw [framework_variableCount hB (by omega), ite_eq_left_of_eq_true _ _ (eq_true hlt), hp, List.length_take,
      Nat.min_eq_left this]
  · refine ⟨by rw [hcol]; decide, ?_⟩
    have := hpush 2 (by decide)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at this
    rw [hcol, framework_variableCount hB (by decide), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), hp, List.length_take,
      Nat.min_eq_left this]

/-- `tableTerms`' evaluations: one entry a row, at the point's first coordinates of the row's
height, as many values as the row's table has columns. -/
theorem tableTerms_returns (fp point : List E) :
    ∀ (rows : List (Table × Nat × List Form × E)) (final : E) {r : E × List (List E × List E)},
      VReturns (tableTerms fp point rows final) r →
        r.2.length = rows.length ∧ ∀ i < rows.length,
          (r.2.getD i ([], [])).1 = point.take (rows.getD i default).2.1 ∧
            (r.2.getD i ([], [])).2.length = (rows.getD i default).1.width
  | [], _, r, h => by rw [tableTerms] at h; rw [vreturns_pure h]; simp
  | (table, height, forms, weight) :: rest, final, r, h => by
    rw [tableTerms] at h
    obtain ⟨evals, hev, h⟩ := vreturns_bind h
    obtain ⟨⟨f, ev⟩, hr, h⟩ := vreturns_bind h
    rw [vreturns_pure h]
    obtain ⟨hlen, hrest⟩ := tableTerms_returns fp point rest _ hr
    refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero => exact ⟨rfl, length_of_readScalars hev⟩
    | succ i =>
      simpa using hrest i (by simpa using hi)

theorem length_tableWeights (heights : List Nat) (eqPoint point : List E) :
    (tableWeights heights eqPoint point).length = heights.length := by
  unfold tableWeights
  generalize point.zipIdx = l
  suffices ∀ ws : List E, ws.length = heights.length → (l.foldl (fun weights (challenge, coord) ↦
      List.zipWith (fun weight height ↦ weight *
        if coord < height then 1 + eqPoint.getD coord 0 + challenge else challenge)
        weights heights) ws).length = heights.length from this _ (by simp)
  induction l with
  | nil => intro ws h; exact h
  | cons x l ih => intro ws h; rw [List.foldl_cons]; exact ih _ (by simp [h])

theorem getD_zip {α β : Type} [Inhabited α] [Inhabited β] :
    ∀ (l : List α) (l' : List β) {i : Nat}, i < l.length → i < l'.length →
      (l.zip l').getD i default = (l.getD i default, l'.getD i default)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: l, y :: l', 0, _, _ => rfl
  | x :: l, y :: l', i + 1, h, h' => by
    simp only [List.zip_cons_cons, List.getD_cons_succ]
    exact getD_zip l l' (by simpa using h) (by simpa using h')

theorem le_foldl_max : ∀ (hs : List Nat) (m x : Nat), x ∈ hs ∨ x ≤ m → x ≤ hs.foldl max m
  | [], m, x, h => by simpa using h
  | y :: hs, m, x, h => by
    rw [List.foldl_cons]
    apply le_foldl_max hs
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr (le_max_right _ _)
      · exact .inl h
    · exact .inr (le_trans h (le_max_left _ _))

/-- **The table sumcheck's evaluations' shape** (`Stages.tableShape`) on a witness's layout: one
entry a table, at the table's log-height and width. -/
theorem tableShape_of {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) :
    ∀ a, VReturns (verifyBusBalance W.layout) a → ∀ xi ev,
      VReturns (tableVerifier W.layout a xi) ev → TableShape W.layout ev := by
  intro a ha xi ev hev
  have hB := witness_buildLayout hW
  have hH := (buildLayout_placements hB).2
  have hF := (verifyBusBalance_returns ha).2.2.1
  unfold tableVerifier tableSumcheck at hev
  obtain ⟨⟨ch, claim⟩, hch, hev⟩ := vreturns_bind hev
  obtain ⟨⟨final, evs⟩, hterms, hev⟩ := vreturns_bind hev
  obtain ⟨_, -, hev⟩ := vreturns_bind hev
  cases vreturns_pure hev
  have hchl := length_of_sumcheck hch
  rw [List.length_replicate] at hchl
  generalize hrows : List.zip tables (List.zip W.layout.tableLogHeights (List.zip a.forms
    (tableWeights W.layout.tableLogHeights a.point ch.reverse))) = rows at hterms
  obtain ⟨hlen, hget⟩ := tableTerms_returns _ _ rows 0 hterms
  have hrl : rows.length = 6 := by
    rw [← hrows]; simp only [List.length_zip, length_tableWeights, hH, hF]; rfl
  refine ⟨hlen.trans hrl, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hget i (by omega)
  have h6 : tables.length = 6 := rfl
  have hrow : rows.getD i default = (tables.getD i default, W.layout.tableLogHeights.getD i 0,
      a.forms.getD i [], (tableWeights W.layout.tableLogHeights a.point ch.reverse).getD i 0) := by
    rw [← hrows, getD_zip _ _ (by omega) (by simp [length_tableWeights, hH, hF]; omega),
      getD_zip _ _ (by omega) (by simp [length_tableWeights, hH, hF]; omega),
      getD_zip _ _ (by omega) (by rw [length_tableWeights]; omega)]
    rfl
  rw [hrow] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1, List.length_take, List.length_reverse, hchl]
    apply Nat.min_eq_left
    -- a table's height is at most the tallest
    have hmem : W.layout.tableLogHeights.getD i 0 ∈ W.layout.tableLogHeights := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    exact le_foldl_max _ 0 _ (.inl hmem)
  · rw [h2, tableWidths, List.getD_eq_getElem?_getD (l := List.map Table.width tables),
      List.getElem?_map, List.getElem?_eq_getElem (by omega : i < tables.length),
      List.getD_eq_getElem?_getD (l := tables), List.getElem?_eq_getElem (by omega : i < tables.length)]
    rfl

end

end ProverAsm.Model.OrchA
