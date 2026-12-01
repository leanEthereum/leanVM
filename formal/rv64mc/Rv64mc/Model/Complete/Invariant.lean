module

public import Rv64mc.Model.Complete

/-!
# Completeness: what the tracks share

The facts one completeness track produces and another consumes, frozen before the tracks start
(`campaign/plan-completeness.md`, batch C1). The tracks' goals are stated in
`Model.Complete.Goals`; this file holds the predicates they are stated in and the shared lemmas.

* `ClaimSized l c`: a column claim's point has its placement's variables.
* `EvalShaped l evs`: the table sumcheck's evaluations, a point prefix and a row per table.
* `RingSized l point`: the ring point has `q_keccak`'s variables.
* `StackClaimComp`, `GluedComp`: a stacked (glued) claim related to the statement's, and returning
  at every point the opening evaluates it at.
* `CompRoots pre m P`: `Comp` from the transcripts whose ghost roots satisfy `pre` (as `SimRoots`).

Proved here: `stackOffsets_size_le` (each size is at most the stack's log), its uses
`placements_le_stackLog`, `logBytecode_le_pushDepth`, `logMemory_le_pushDepth`; what the tracks
read off a built layout (`LayoutBuilt.shape`); step 2's out-of-domain read against the statement's
`readOod` (`Comp.readOodStack`); a sumcheck's point length from any transcript (`Returns.sumcheck`);
and the `CompRoots` combinators. The out-of-domain point's length is `SimR.readOod`'s post.
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The layout's sizes -/

/-- A layout `build_layout` returned, on the verifier's `N_TABLES` row counts. -/
def LayoutBuilt (l : LayoutRust) : Prop :=
  ∃ len lm rows, rows.length = 6 ∧ buildLayoutRust len lm rows = some l

theorem AnnouncedOk.layoutBuilt {words : List K} {a : LayoutRust × List (BitVec 64) × BitVec 64}
    {b : Layout × ℕ} (h : AnnouncedOk words a b) : LayoutBuilt a.1 := by
  obtain ⟨lm, hl⟩ := h.built
  exact ⟨_, lm, _, h.rows, hl⟩

theorem LayoutBuilt.bounds {l : LayoutRust} (h : LayoutBuilt l) : LayoutBounds l := by
  obtain ⟨_, _, _, hr, hl⟩ := h
  exact buildLayoutRust_bounds hl hr

/-- A column claim the stack can evaluate: its point has its placement's variables. -/
def ClaimSized (l : LayoutRust) (c : ColumnClaim) : Prop :=
  ∀ p, l.placements.getD c.column none = some p → c.point.length = p.variableCount

/-- The ring point has `q_keccak`'s variables (`4 + (h - 4) + 6`). -/
def RingSized (l : LayoutRust) (point : List E) : Prop :=
  ∀ p, l.committed 4 = some p → point.length = p.variableCount

/-- **The table sumcheck's evaluations**: a row per table, each at the prefix of one point of
`max heights` coordinates of its table's height, with its table's width of values (a longer row
would claim the next table's columns). -/
def EvalShaped (l : LayoutRust) (evs : List (List E × List E)) : Prop :=
  evs.length = 6 ∧ ∃ pt : List E, pt.length = l.tableLogHeights.foldl max 0 ∧
    List.Forall₂ (fun (e : List E × List E) (th : TableRust × ℕ) ↦
      e.1 = pt.take th.2 ∧ e.1.length = th.2 ∧ e.2.length = th.1.width) evs
      (tablesRust.zip l.tableLogHeights)

/-! ## The stack bound -/

private theorem fold_snd (size : ℕ → ℕ) : ∀ (Q o : List ℕ) (t : ℕ),
    (Q.foldl (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ size i)) (o, t)).2 =
      t + (Q.map fun i ↦ 2 ^ size i).sum
  | [], _, _ => by simp
  | i :: Q, o, t => by
    rw [List.foldl_cons, fold_snd size Q, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem le_log2Ceil_of_pow_le {x n : ℕ} (h : 2 ^ x ≤ n) : x ≤ log2Ceil n := by
  cases x with
  | zero => exact Nat.zero_le _
  | succ x =>
    have hx := Nat.one_le_two_pow (n := x)
    rw [Nat.pow_succ] at h
    unfold log2Ceil bitLength
    rw [ite_eq_right (show ¬ n - 1 = 0 by omega)]
    have := (Nat.le_log2 (show n - 1 ≠ 0 by omega)).mpr (show 2 ^ x ≤ n - 1 by omega)
    omega

/-- **Each size is at most the stack's log size**: its block of `2^size` is part of the total. -/
theorem stackOffsets_size_le (sizes : List ℕ) : ∀ x ∈ sizes, x ≤ (stackOffsets sizes).2 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  unfold stackOffsets
  dsimp only
  apply le_log2Ceil_of_pow_le
  rw [fold_snd, Nat.zero_add]
  refine List.le_sum_of_mem (List.mem_map.mpr ⟨i, ?_, ?_⟩)
  · exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_range.mpr hi)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- `KECCAK`'s columns, the last table's, all have its height. -/
private theorem columnKappas_keccak (lm lb : ℕ) (H : List ℕ) {c : ℕ} (h1 : 66 ≤ c) (h2 : c < 158) :
    (columnKappas lm lb H).getD c 0 = H.getD opKeccak 0 := by
  have ht : tables = tables.take 5 ++ [⟨opKeccak, keccakColumns, flushesKeccak, fun _ ↦ []⟩] := rfl
  have hw : ((tables.take 5).map Table.width).sum = 61 := by decide +kernel
  have hk : keccakColumns.length = 92 := by decide +kernel
  unfold columnKappas
  rw [ht, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
  have hlen : ([lm, lm, lm, lb, H.getD opKeccak 0 + qkeccakSlotBits] ++
      (tables.take 5).flatMap fun t ↦ List.replicate t.width (H.getD t.opcode 0)).length = 66 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
      List.length_replicate]
    rw [hw]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
    List.getElem?_replicate, ite_eq_left (by simp only [Table.width, hk]; omega)]
  rfl

private theorem keccakSlot_ge66 {c s : ℕ} (h : keccakSlot c = some s) : 66 ≤ c := by
  have hb : globalColumnBases.getD opKeccak 0 = 66 := by decide +kernel
  unfold keccakSlot at h
  rw [hb] at h
  split_ifs at h with hc
  exact hc

/-- **Every placement fits the stack**, at the statement's `placementsOf` of the columns' sizes:
a block column's size is among the stacked sizes, a `q_keccak` slot column's is `KECCAK`'s height,
below `q_keccak`'s by the slot bits. -/
theorem placementsOf_le (lm lb : ℕ) (H : List ℕ) :
    ∀ op ∈ (placementsOf (columnKappas lm lb H)).1, ∀ p ∈ op,
      p.variableCount ≤ (placementsOf (columnKappas lm lb H)).2 := by
  have hq : qkeccakSlotBits = 6 := by decide +kernel
  have hlen := columnKappas_length lm lb H
  generalize hK : columnKappas lm lb H = kappas at hlen
  have hsize : ∀ c, c < kappas.length → (keccakSlot c).isNone → c ∉ keccakOutputColumns →
      kappas.getD c 0 ≤ (stackOffsets (((List.range kappas.length).filter fun c ↦
        (keccakSlot c).isNone ∧ c ∉ keccakOutputColumns).map (kappas.getD · 0))).2 := by
    intro c hc hs ho
    refine stackOffsets_size_le _ _ (List.mem_map.mpr ⟨c, ?_, rfl⟩)
    simp [List.mem_filter, hc, ho, Option.isNone_iff_eq_none.mp hs]
  intro op hop p hp
  simp only [placementsOf, List.mem_map] at hop ⊢
  obtain ⟨⟨kappa, column⟩, hkc, rfl⟩ := hop
  have hcl : column < kappas.length := by have := (List.mem_zipIdx hkc).2.1; omega
  have hkap : kappas.getD column 0 = kappa := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some]
    exact ((List.mem_zipIdx hkc).2.2.trans (by simp)).symm
  refine le_max_of_le_right ?_
  cases hs : keccakSlot column with
  | some slot =>
    rw [hs] at hp
    obtain rfl := Option.mem_some_iff.mp hp
    dsimp only
    have h4 : kappas.getD 4 0 = H.getD opKeccak 0 + 6 := by rw [← hK, ← hq]; rfl
    have hc := columnKappas_keccak lm lb H (keccakSlot_ge66 hs) (by omega)
    rw [hK, hkap] at hc
    have := hsize 4 (by omega) (by decide +kernel) (by rw [mem_keccakOutputColumns]; omega)
    omega
  | none =>
    rw [hs] at hp
    dsimp only at hp
    split_ifs at hp with ho
    · cases hp
    · obtain rfl := Option.mem_some_iff.mp hp
      dsimp only
      rw [← hkap]
      exact hsize column hcl (by rw [hs]; rfl) ho

/-- **Every placement `build_layout` returns fits the stack.** -/
theorem placements_le_stackLog {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)}
    {l : LayoutRust} (h : buildLayoutRust len lm rows = some l) :
    ∀ op ∈ l.placements, ∀ p ∈ op, p.variableCount ≤ l.stackLog := by
  unfold buildLayoutRust at h
  cases hs : log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, hps, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    have hrows' : ∀ r ∈ rows.map BitVec.toNat, r ≤ 2 ^ 30 := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      have := List.all_eq_true.mp h3 x hx
      simp only [decide_eq_true_eq, BitVec.le_def] at this
      simpa using this
    have hH := tableLogHeights_le _ hrows'
    rw [← tableLogHeightsRust_eq] at hH
    rw [columnKappasRust_eq] at hps ⊢
    have hb := columnKappas_le lm.toNat (logLength - 4) _ (by rw [BitVec.le_def] at h2; simpa using h2)
      (by omega) hH
    obtain ⟨⟨ps', hps', hpm⟩, hsl⟩ := stackRust_spec _ hb (by rw [columnKappas_length]; norm_num)
    rw [hps] at hps'
    cases hps'
    intro op hop p hp
    dsimp only at hop ⊢
    rw [hsl]
    have hmem : op.map PlacementRust.toSpec ∈ (placementsOf (columnKappas lm.toNat (logLength - 4)
        ((rows.zip tableLogFloorsRust).map fun x ↦ max (log2CeilRust x.1) x.2))).1 := by
      rw [← hpm]
      exact List.mem_map_of_mem hop
    exact placementsOf_le _ _ _ _ hmem p.toSpec (Option.mem_map_of_mem _ hp)

/-- A framework size is at most a bus side's depth, on blocks of at most `2^30` rows, at most
`1024` of them. -/
theorem framework_le_depth (f : List ℕ) (hf : ∀ x ∈ f, x ≤ 30) (hf3 : f.length ≤ 3)
    (bs : List BusBlock) (hb : ∀ b ∈ bs, b.logRows ≤ 30) (hn : bs.length ≤ 1024) :
    ∀ x ∈ f, x ≤ (busLayoutRust f bs).depth := by
  intro x hx
  have hall : ∀ k ∈ f ++ bs.map (·.logRows), k ≤ 30 := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hf k hk
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hk
      exact hb b hb'
  have hlen : (f ++ bs.map (·.logRows)).length ≤ 1027 := by simp; omega
  have hsum := sum_pow_le _ 30 hall
  have : (f ++ bs.map (·.logRows)).length * 2 ^ 30 ≤ 1027 * 2 ^ 30 := Nat.mul_le_mul_right _ hlen
  have : 1027 * 2 ^ 30 < 2 ^ 64 := by norm_num
  obtain ⟨-, h2⟩ := stackOffsetsRust_eq (f ++ bs.map (·.logRows)) (by omega)
  show x ≤ (stackOffsetsRust (f ++ bs.map (·.logRows))).2
  rw [h2]
  exact stackOffsets_size_le _ x (List.mem_append_left _ hx)

private theorem framework_le_push {l : LayoutRust} (hb : LayoutBounds l) :
    ∀ x ∈ [0, l.logMemory, l.logBytecode],
      x ≤ (busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth :=
  framework_le_depth _ (by have := hb.logMemory; have := hb.logBytecode; simp; omega) (by simp) _
    (fun b h ↦ (hb.blocks b (by simp [h])).1) hb.counts.1

/-- `log_bytecode` is at most the push side's depth: `Comp.verifyBusBalance`'s `hdepth`. -/
theorem logBytecode_le_pushDepth {l : LayoutRust} (hb : LayoutBounds l) :
    l.logBytecode ≤ (busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth :=
  framework_le_push hb _ (by simp)

/-- `log_memory` is at most the push side's depth: the bus's memory claims are sized. -/
theorem logMemory_le_pushDepth {l : LayoutRust} (hb : LayoutBounds l) :
    l.logMemory ≤ (busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth :=
  framework_le_push hb _ (by simp)

/-- A placement's variables are its column's kappa. -/
theorem placementsOf_variableCount (kappas : List ℕ) (c : ℕ) (p : Placement)
    (h : (placementsOf kappas).1.getD c none = some p) : p.variableCount = kappas.getD c 0 := by
  simp only [placementsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_zipIdx] at h ⊢
  cases hk : kappas[c]? with
  | none => simp [hk] at h
  | some kappa =>
    simp only [hk, Option.map_some, Option.getD_some, Nat.zero_add] at h ⊢
    split at h
    · cases h; rfl
    · split_ifs at h
      cases h; rfl

/-- `q_keccak` is placed. -/
theorem placementsOf_qkeccak (kappas : List ℕ) (hl : 4 < kappas.length) :
    ∃ p, (placementsOf kappas).1.getD 4 none = some p := by
  have h4 : keccakSlot 4 = none := by decide +kernel
  have ho : 4 ∉ keccakOutputColumns := by decide +kernel
  simp only [placementsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_zipIdx, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some,
    Nat.zero_add, h4, ite_eq_right ho]
  exact ⟨_, rfl⟩

/-- What the tracks read off a built layout. -/
theorem LayoutBuilt.shape {l : LayoutRust} (h : LayoutBuilt l) :
    l.tables = tablesRust ∧ l.keccak = keccakShapeOf l.tableLogHeights ∧
      9 ≤ l.tableLogHeights.getD 5 0 ∧
      (∀ c p, l.placements.getD c none = some p →
        p.variableCount = (columnKappas l.logMemory l.logBytecode l.tableLogHeights).getD c 0) ∧
      ∃ p, l.committed 4 = some p := by
  obtain ⟨len, lm, rows, hrows, h⟩ := h
  unfold buildLayoutRust at h
  cases hs : log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, hps, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    have hrows' : ∀ r ∈ rows.map BitVec.toNat, r ≤ 2 ^ 30 := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      have := List.all_eq_true.mp h3 x hx
      simp only [decide_eq_true_eq, BitVec.le_def] at this
      simpa using this
    have hH := tableLogHeights_le _ hrows'
    rw [← tableLogHeightsRust_eq] at hH
    rw [columnKappasRust_eq] at hps
    have hb := columnKappas_le lm.toNat (logLength - 4) _ (by rw [BitVec.le_def] at h2; simpa using h2)
      (by omega) hH
    obtain ⟨⟨ps', hps', hpm⟩, -⟩ := stackRust_spec _ hb (by rw [columnKappas_length]; norm_num)
    rw [hps] at hps'
    cases hps'
    refine ⟨rfl, rfl, ?_, fun c p hp ↦ ?_, ?_⟩
    · dsimp only
      match rows, hrows with
      | [r0, r1, r2, r3, r4, r5], _ => simp [tableLogFloorsRust]
    · dsimp only at hp ⊢
      have := placementsOf_variableCount _ c p.toSpec (by
        rw [← hpm, List.getD_eq_getElem?_getD, List.getElem?_map]
        rw [List.getD_eq_getElem?_getD] at hp
        cases hq : ps[c]? with
        | none => rw [hq] at hp; cases hp
        | some o => rw [hq] at hp; simp only [Option.getD_some] at hp; subst hp; rfl)
      exact this
    · obtain ⟨p, hp⟩ := placementsOf_qkeccak (columnKappas lm.toNat (logLength - 4)
        ((rows.zip tableLogFloorsRust).map fun x ↦ max (log2CeilRust x.1) x.2))
        (by rw [columnKappas_length]; norm_num)
      rw [← hpm, List.getD_eq_getElem?_getD, List.getElem?_map] at hp
      unfold LayoutRust.committed
      dsimp only
      rw [List.getD_eq_getElem?_getD]
      cases hq : ps[4]? with
      | none => rw [hq] at hp; cases hp
      | some o =>
        cases o with
        | none => rw [hq] at hp; cases hp
        | some q => exact ⟨q, rfl⟩

/-! ## Shared steps -/

/-- Step 2's read, against the statement's `readOod` (a `StackClaim`); `Comp.readOod` is the
levels' inline read. -/
theorem Comp.readOodStack (stackLog : ℕ) :
    Comp (readOodRust stackLog 15) (LeanVM.Protocol.Verifier.readOod stackLog) := by
  unfold readOodRust LeanVM.Protocol.Verifier.readOod
  exact Comp.bindEq (Comp.grindCheck _) (Sim.grindCheck _) fun _ ↦
    Comp.bindEq (Comp.samples _) (Sim.samples _) fun _ ↦
      Comp.bindEq Comp.nextScalar Sim.nextScalar fun _ ↦ Comp.pure _ _

/-- `sumcheck`'s loop pushes a coordinate per round, from any transcript. -/
theorem Returns.sumcheckLoop (count : ℕ) :
    ∀ (eqs : List (Option E)) (acc : List E × E),
      Returns (eqs.foldlM (TM.sumcheckRound count) acc)
        fun r ↦ r.1.length = acc.1.length + eqs.length
  | [], acc => by
    rw [List.foldlM_nil]
    exact Returns.pure (by simp)
  | e :: eqs, acc => by
    rw [List.foldlM_cons]
    refine Returns.bind (R := fun a ↦ a.1.length = acc.1.length + 1) ?_ fun a ha t r t' h ↦ ?_
    · unfold TM.sumcheckRound
      exact Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.pure (by simp)
    · have := Returns.sumcheckLoop count eqs a t r t' h
      simp only [List.length_cons] at this ⊢
      omega

/-- **`sumcheck`'s point has a coordinate per round**, from any transcript (the `Returns` form of
`SimR.sumcheck_len`). -/
theorem Returns.sumcheck (claim : E) (count : ℕ) (eqs : List (Option E)) :
    Returns (TM.sumcheck claim count eqs) fun r ↦ r.1.length = eqs.length := fun t r t' h ↦ by
  have := Returns.sumcheckLoop count eqs ([], claim) t r t' h
  simpa using this


/-! ## Two-sided stacked and glued claims -/

/-- **A stacked claim, both ways**: related to the statement's (`StackClaimRel`), and returning the
statement's weight at every point of the stack's `stackLog` variables, where the opening's basis
evaluates it. -/
def StackClaimComp (stackLog : ℕ) (c : StackWeightRust × E) (c' : StackClaim) : Prop :=
  StackClaimRel stackLog c c' ∧ ∀ x, x.length = stackLog → c.1.evaluate x = some (c'.1 x)

/-- **A glued claim, both ways**: related to the statement's (`GluedRel`), and returning the
statement's weight at every point of its level's message coordinates, `logN - foldStart` of them
(the terminal weight evaluates it at `point.drop foldStart`, `point` of `logN` coordinates). -/
def GluedComp (logN : ℕ) (g : GluedClaimRust) (g' : GluedClaim) : Prop :=
  GluedRel g g' ∧ ∀ x, x.length = logN - g.foldStart → g.weight.evaluate x = some (g'.weightAt x)

/-! ## `Comp` from transcripts with given roots -/

/-- `m` returns wherever `P` runs, from the transcripts whose ghost roots satisfy `pre` (a
fragment that opens a root it holds, as `SimRoots`). -/
def CompRoots {α β : Type} (pre : Roots → Prop) (m : TM α) (P : VerifierProgram β) : Prop :=
  ∀ t b σ', t.Inv → pre t.roots → runK P t.toSpec = some (b, σ') → ∃ a t', m.run t = some (a, t')

/-- A `Comp` from every transcript holds from any roots. -/
theorem Comp.toRoots {α β : Type} {pre : Roots → Prop} {m : TM α} {P : VerifierProgram β}
    (h : Comp m P) : CompRoots pre m P :=
  fun t b σ' hi _ hP ↦ h t b σ' hi hP

theorem CompRoots.weaken {α β : Type} {pre pre' : Roots → Prop} {m : TM α} {P : VerifierProgram β}
    (hp : ∀ roots, pre roots → pre' roots) (h : CompRoots pre' m P) : CompRoots pre m P :=
  fun t b σ' hi hr hP ↦ h t b σ' hi (hp _ hr) hP

/-- Sequencing, the continuation run from the roots `mid` the first step leaves. -/
theorem CompRoots.bind {α β γ δ : Type} {pre mid : Roots → Prop} {m : TM α}
    {P : VerifierProgram β} {r : α → β → Prop} {k : α → TM γ} {Q : β → VerifierProgram δ}
    (hm : CompRoots pre m P) (hs : SimRoots pre m P r)
    (hmid : ∀ t a t', t.Inv → pre t.roots → m.run t = some (a, t') → mid t'.roots)
    (hk : ∀ a b, r a b → CompRoots mid (k a) (Q b)) : CompRoots pre (m >>= k) (P >>= Q) := by
  intro t c σ' hi hr h
  rw [runK_bind] at h
  cases hP : runK P t.toSpec with
  | none => rw [hP] at h; cases h
  | some p =>
    obtain ⟨b₁, σ₁⟩ := p
    rw [hP] at h
    obtain ⟨a, t₁, hm₁⟩ := hm t b₁ σ₁ hi hr hP
    obtain ⟨hi₁, b, hb, hab⟩ := hs t a t₁ hi hr hm₁
    rw [hb] at hP
    simp only [Option.some.injEq, Prod.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    obtain ⟨c', t₂, h₂⟩ := hk a b hab t₁ c _ hi₁ (hmid t a t₁ hi hr hm₁) h
    exact ⟨c', t₂, by rw [StateT.run_bind, hm₁]; exact h₂⟩

/-- A step that reads no commitment, then the rest from the same roots. -/
theorem CompRoots.bindR {α β γ δ : Type} {pre : Roots → Prop} {m : TM α} {P : VerifierProgram β}
    {r : α → β → Prop} {k : α → TM γ} {Q : β → VerifierProgram δ} (hm : Comp m P)
    (hs : SimR m P r) (hP : NoCommit P) (hk : ∀ a b, r a b → CompRoots pre (k a) (Q b)) :
    CompRoots pre (m >>= k) (P >>= Q) :=
  CompRoots.bind hm.toRoots (SimRoots.of hs)
    (fun t a t' hi hp hmt ↦ by rw [RootsKept.ofSimR hs hP t a t' hi hmt]; exact hp) hk

theorem CompRoots.bindE {α γ δ : Type} {pre : Roots → Prop} {m : TM α} {P : VerifierProgram α}
    {k : α → TM γ} {Q : α → VerifierProgram δ} (hm : Comp m P) (hs : Sim m P) (hP : NoCommit P)
    (hk : ∀ a, CompRoots pre (k a) (Q a)) : CompRoots pre (m >>= k) (P >>= Q) :=
  CompRoots.bindR hm hs hP fun a _ h ↦ by subst h; exact hk a

theorem CompRoots.ofOption_bind {α γ δ : Type} {pre : Roots → Prop} {o : Option α} {a : α}
    {k : α → TM γ} {Q : VerifierProgram δ} (ho : o = some a) (h : CompRoots pre (k a) Q) :
    CompRoots pre (TM.ofOption o >>= k) Q := by
  subst ho
  simpa only [TM.ofOption, pure_bind] using h

/-- A step followed by a pure step the statement does not take. -/
theorem CompRoots.bind_pure {α β γ : Type} {pre : Roots → Prop} {m : TM α} {P : VerifierProgram β}
    (h : CompRoots pre m P) (c : γ) : CompRoots pre (m >>= fun _ ↦ (Pure.pure c : TM γ)) P := by
  intro t b σ' hi hr hP
  obtain ⟨a, t', hm⟩ := h t b σ' hi hr hP
  exact ⟨c, t', by rw [StateT.run_bind, hm]; rfl⟩


/-- A root's read, the continuation run from the roots with it appended (`SimRoots.commit_bind`). -/
theorem CompRoots.commit_bind {γ δ : Type} {pre : Roots → Prop} {height width : ℕ}
    {k : List (BitVec 8) → TM γ} {Q : VerifierProgram δ}
    (hc : Comp (TM.commit height width) (VerifierProgram.readCommitment height width))
    (hk : ∀ d, CompRoots (fun roots ↦ ∃ old, pre old ∧ roots = old ++ [(d, height, width)])
      (k (digestBits d)) Q) :
    CompRoots pre (TM.commit height width >>= k)
      (VerifierProgram.readCommitment height width >>= fun _ ↦ Q) := by
  intro t c σ' hi hr h
  rw [runK_bind] at h
  cases hP : runK (VerifierProgram.readCommitment height width) t.toSpec with
  | none => rw [hP] at h; cases h
  | some p =>
    obtain ⟨u, σ₁⟩ := p
    rw [hP] at h
    obtain ⟨root, t₁, hm₁⟩ := hc t u σ₁ hi hP
    obtain ⟨hi₁, b, hb, -⟩ := SimR.commit height width t root t₁ hi hm₁
    rw [hb] at hP
    simp only [Option.some.injEq, Prod.mk.injEq] at hP
    obtain ⟨-, rfl⟩ := hP
    obtain ⟨d, rfl, hroots⟩ := commit_roots hi hm₁
    obtain ⟨c', t₂, h₂⟩ := hk d t₁ c _ hi₁ ⟨t.roots, hr, hroots⟩ h
    exact ⟨c', t₂, by rw [StateT.run_bind, hm₁]; exact h₂⟩

end

/-- info: 'Rv64mc.Model.AnnouncedOk.layoutBuilt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AnnouncedOk.layoutBuilt

/-- info: 'Rv64mc.Model.LayoutBuilt.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LayoutBuilt.bounds

/-- info: 'Rv64mc.Model.le_log2Ceil_of_pow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms le_log2Ceil_of_pow_le

/-- info: 'Rv64mc.Model.stackOffsets_size_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stackOffsets_size_le

/-- info: 'Rv64mc.Model.placementsOf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms placementsOf_le

/-- info: 'Rv64mc.Model.placements_le_stackLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms placements_le_stackLog

/-- info: 'Rv64mc.Model.framework_le_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms framework_le_depth

/-- info: 'Rv64mc.Model.logBytecode_le_pushDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logBytecode_le_pushDepth

/-- info: 'Rv64mc.Model.logMemory_le_pushDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logMemory_le_pushDepth

/-- info: 'Rv64mc.Model.Comp.toRoots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Comp.toRoots

/-- info: 'Rv64mc.Model.CompRoots.weaken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CompRoots.weaken

/-- info: 'Rv64mc.Model.CompRoots.bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CompRoots.bind

/-- info: 'Rv64mc.Model.CompRoots.bindR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CompRoots.bindR

/-- info: 'Rv64mc.Model.CompRoots.bindE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CompRoots.bindE

/-- info: 'Rv64mc.Model.CompRoots.commit_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompRoots.commit_bind

/-- info: 'Rv64mc.Model.placementsOf_variableCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms placementsOf_variableCount

/-- info: 'Rv64mc.Model.placementsOf_qkeccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms placementsOf_qkeccak

/-- info: 'Rv64mc.Model.LayoutBuilt.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LayoutBuilt.shape

/-- info: 'Rv64mc.Model.Comp.readOodStack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Comp.readOodStack

/-- info: 'Rv64mc.Model.Returns.sumcheckLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Returns.sumcheckLoop

/-- info: 'Rv64mc.Model.Returns.sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Returns.sumcheck

/-- info: 'Rv64mc.Model.CompRoots.ofOption_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CompRoots.ofOption_bind

/-- info: 'Rv64mc.Model.CompRoots.bind_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CompRoots.bind_pure

end Rv64mc.Model
