module

public import LeanCircuitFormal.Protocol.Layout
public import LeanVM.Protocol.Fingerprint
public import LeanVM.Protocol.EndToEnd.Front.BusGkr
public import LeanVM.Protocol.EndToEnd.Front.TablePhase
public import LeanVM.Protocol.Compile.SpecRules.Grind

/-!
# The bus phase of the leanCircuit verifier

Specifies `Verifier.busPhase` (`Spec/Verifier.lean`) in the doom calculus, from
`∀ q ∈ S, ¬ CircuitStackGood c' publicInput layout q` (for a finite candidate set `S` of size at
most `1`) to `BusPhasePost`: either `RegionValid` fails, or some table constraint fails its
zerocheck at `bus.zeta`, or one of the three bus trees fails its table-form identity at `bus.zeta`.

Reuses `Fingerprint.card_paddedSideProduct_collision_le` (Proposition `prop:pad`) for the
fingerprint challenges `(weights, beta)` and `EndToEnd.Front.stepSpec` for
`verifyGkrGrandProducts (busDepth c')`.
-/

@[expose] public section

namespace LeanCircuitFormal.Protocol

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open CompPoly CMlPolynomialEval
open scoped ENNReal

/-! ## A minimal `M3Instance` carrying only a single `Column μ` oracle -/

/-- A trivial `M3Instance` with zero tables and stack log-height `μ`, used solely to instantiate
`BusGkr.stepSpec` over `OneOracle (Column μ)`. -/
abbrev stubInstance (μ : ℕ) : M3Instance where
  ntab := 0
  τ := Fin.elim0
  width := Fin.elim0
  Stmt := Unit
  constraints := fun j ↦ j.elim0
  flushes := fun j ↦ j.elim0
  d := 2
  constraints_degree := fun j ↦ j.elim0
  flushes_degree := fun j ↦ j.elim0
  counts := fun j ↦ j.elim0
  rows := Fin.elim0
  rows_le := fun j ↦ j.elim0
  padRow := fun j ↦ j.elim0
  boundary := []
  μ := μ
  layout :=
    { extend := fun c ↦ c.1.elim0
      read_eval := fun _ c ↦ c.1.elim0 }
  derived := fun c ↦ c.1.elim0
  nLines := 0
  publicLines := fun _ ↦ #v[]
  keccak := none

/-- Read the single stack out of `∀ i, TheOracle (stubInstance μ) i`. -/
abbrev stubStack {μ : ℕ} (o : ∀ i, TheOracle (stubInstance μ) i) : Column μ := o 0

/-- Pack a stack `q : Column μ` as `∀ i, TheOracle (stubInstance μ) i`. -/
abbrev mkStubOracle {μ : ℕ} (q : Column μ) : ∀ i, TheOracle (stubInstance μ) i := fun _ ↦ q

/-- Lift a candidate set of stacks `S : Set (Column μ)` to a constant candidate map on
`OneOracle (Column μ)`. -/
def liftCands {μ : ℕ} (S : Set (Column μ)) : Word → Set (∀ i, TheOracle (stubInstance μ) i) :=
  fun _ ↦ mkStubOracle '' S

theorem mem_liftCands_iff {μ : ℕ} {S : Set (Column μ)} {W : Word}
    {o : ∀ i, TheOracle (stubInstance μ) i} :
    o ∈ liftCands S W ↔ stubStack o ∈ S := by
  simp only [liftCands, Set.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact hq
  · intro h
    refine ⟨stubStack o, h, ?_⟩
    funext i; fin_cases i; rfl

theorem liftCands_finite {μ : ℕ} {S : Set (Column μ)} (hS : S.Finite) (W : Word) :
    (liftCands S W).Finite :=
  hS.image mkStubOracle

theorem liftCands_ncard {μ : ℕ} {S : Set (Column μ)} (W : Word) :
    (liftCands S W).ncard = S.ncard :=
  Set.ncard_image_of_injective S (fun _ _ h ↦ congrFun h 0)

/-! ## Structural facts about `Verifier.busBlocks` and `Verifier.busDepth` -/

theorem busBlocks_length (c' : Verifier.Circuit) : (Verifier.busBlocks c').length = 2 := by
  simp [Verifier.busBlocks]

theorem busBlocks_getD_0 (c' : Verifier.Circuit) :
    (Verifier.busBlocks c').getD 0 ⟨[], []⟩ =
      let blocks := c'.tables.zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = .push)).map fun flush ↦ (t, flush)
      ⟨0 :: blocks.map fun (t, _) ↦ (c'.tables.getD t default).logHeight, blocks⟩ := by
  simp [Verifier.busBlocks]

theorem busBlocks_getD_1 (c' : Verifier.Circuit) :
    (Verifier.busBlocks c').getD 1 ⟨[], []⟩ =
      let blocks := c'.tables.zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = .pull)).map fun flush ↦ (t, flush)
      ⟨blocks.map fun (t, _) ↦ (c'.tables.getD t default).logHeight, blocks⟩ := by
  simp [Verifier.busBlocks]

/-- Every table's log-height is at most `busDepth c'`, and `4 ≤ busDepth c'` for a valid circuit. -/
theorem busDepth_ge_tableLog {c' : Verifier.Circuit} (hval : c'.validate = true) :
    (∀ t (ht : t < c'.tables.length), c'.tables[t].logHeight ≤ Verifier.busDepth c') ∧
    4 ≤ Verifier.busDepth c' := by
  have hval' := hval
  simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
  have hne : ∀ t (ht : t < c'.tables.length), !c'.tables[t].flushes.isEmpty = true := fun t ht ↦
    List.all_eq_true.mp hval'.1.2 _ (List.getElem_mem ht)
  have hdepth_ge : ∀ (s : ℕ) (hs : s < 2),
      (Verifier.stackOffsets ((Verifier.busBlocks c').getD s ⟨[], []⟩).sizes).2 ≤
        Verifier.busDepth c' := by
    intro s hs
    unfold Verifier.busDepth
    have hmem : ((Verifier.busBlocks c').getD s ⟨[], []⟩) ∈ Verifier.busBlocks c' := by
      have hl : s < (Verifier.busBlocks c').length := by rw [busBlocks_length]; exact hs
      rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl
    have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
      | cons a l ih =>
        intro acc
        have h1 := ih (max acc a)
        exact ⟨le_trans (le_max_left _ _) h1.1, fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_trans (le_max_right _ _) h1.1
          · exact h1.2 x hx'⟩
    exact (hfold _ 0).2 _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  have htable_le : ∀ t (ht : t < c'.tables.length), c'.tables[t].logHeight ≤ Verifier.busDepth c' := by
    intro t ht
    have hne_t : c'.tables[t].flushes ≠ [] := by
      have := hne t ht
      simpa [List.isEmpty_iff] using this
    obtain ⟨f, rest, hf⟩ := List.exists_cons_of_ne_nil hne_t
    have hfmem : f ∈ c'.tables[t].flushes := by rw [hf]; exact List.mem_cons_self
    have htmem : (c'.tables[t], t) ∈ c'.tables.zipIdx :=
      List.mem_iff_getElem.mpr ⟨t, by simp [ht], by simp⟩
    have hside_le : ∀ (s : ℕ) (hs : s < 2),
        c'.tables[t].logHeight ∈ ((Verifier.busBlocks c').getD s ⟨[], []⟩).sizes →
        c'.tables[t].logHeight ≤ Verifier.busDepth c' := by
      intro s hs hmem
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      have hsf := (stackOffsets_facts ((Verifier.busBlocks c').getD s ⟨[], []⟩).sizes).1 i hi
      have hpow : 2 ^ c'.tables[t].logHeight ≤
          2 ^ (Verifier.stackOffsets ((Verifier.busBlocks c').getD s ⟨[], []⟩).sizes).2 := by
        rw [← heq]; have := hsf.2; omega
      exact le_trans ((Nat.pow_le_pow_iff_right (by decide)).mp hpow) (hdepth_ge s hs)
    cases hdir : f.direction with
    | push =>
      apply hside_le 0 (by decide)
      rw [busBlocks_getD_0]
      simp only [List.mem_cons, List.mem_map, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
      right
      refine ⟨(t, f), ⟨(c'.tables[t], t), htmem, f, ⟨hfmem, hdir⟩, rfl⟩, ?_⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    | pull =>
      apply hside_le 1 (by decide)
      rw [busBlocks_getD_1]
      simp only [List.mem_map, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
      refine ⟨(t, f), ⟨(c'.tables[t], t), htmem, f, ⟨hfmem, hdir⟩, rfl⟩, ?_⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  refine ⟨htable_le, ?_⟩
  rcases hk : c'.tables[c'.keccakTable]? with _ | kt
  · simp [hk] at hval'
  · have hkt_lt : c'.keccakTable < c'.tables.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hk
      cases hk
    have hkt_eq : c'.tables[c'.keccakTable] = kt := by
      rw [List.getElem?_eq_getElem hkt_lt] at hk
      exact Option.some.inj hk
    simp only [hk, beq_iff_eq] at hval'
    have hlog : 4 ≤ kt.logHeight := by
      rw [hval'.2]
      simp [Verifier.keccakComponent, keccakMinStepsLog]
    exact le_trans hlog (hkt_eq ▸ htable_le c'.keccakTable hkt_lt)

/-- Direction corresponding to `side ∈ {0, 1}`. -/
def sideDir (side : ℕ) : LeanCircuit.Ir.Direction :=
  if side = 0 then .push else .pull

/-- Structural facts about side `side < 2` of `Verifier.busBlocks c'`. -/
theorem busSide_facts {c' : Verifier.Circuit} (_hval : c'.validate = true) {side : ℕ}
    (hs : side < 2) :
    let bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
    let fw := if side = 0 then 1 else 0
    let depth := Verifier.busDepth c'
    bus.sizes.length = fw + bus.blocks.length ∧
    (Verifier.stackOffsets bus.sizes).2 ≤ depth ∧
    (side = 0 → bus.sizes.getD 0 0 = 0) ∧
    (∀ b (hb : b < bus.blocks.length),
      ∃ ht : bus.blocks[b].1 < c'.tables.length,
        bus.blocks[b].2 ∈ c'.tables[bus.blocks[b].1].flushes ∧
        bus.blocks[b].2.direction = sideDir side ∧
        bus.sizes.getD (fw + b) 0 = c'.tables[bus.blocks[b].1].logHeight) ∧
    (∀ i, i < bus.sizes.length →
      ValidPlacement ⟨bus.sizes.getD i 0, (Verifier.stackOffsets bus.sizes).1.getD i 0⟩ depth) ∧
    (∀ i j, i < bus.sizes.length → j < bus.sizes.length → i ≠ j →
      (Verifier.stackOffsets bus.sizes).1.getD i 0 + 2 ^ bus.sizes.getD i 0 ≤
        (Verifier.stackOffsets bus.sizes).1.getD j 0 ∨
      (Verifier.stackOffsets bus.sizes).1.getD j 0 + 2 ^ bus.sizes.getD j 0 ≤
        (Verifier.stackOffsets bus.sizes).1.getD i 0) := by
  intro bus fw depth
  have hdepth_le : (Verifier.stackOffsets bus.sizes).2 ≤ depth := by
    unfold depth Verifier.busDepth
    have hmem : bus ∈ Verifier.busBlocks c' := by
      have hl : side < (Verifier.busBlocks c').length := by rw [busBlocks_length]; exact hs
      show (Verifier.busBlocks c').getD side ⟨[], []⟩ ∈ Verifier.busBlocks c'
      rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl
    have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
      | cons a l ih =>
        intro acc
        have h1 := ih (max acc a)
        exact ⟨le_trans (le_max_left _ _) h1.1, fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_trans (le_max_right _ _) h1.1
          · exact h1.2 x hx'⟩
    exact (hfold _ 0).2 _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  have hsf := stackOffsets_facts bus.sizes
  have hvalid : ∀ i (hi : i < bus.sizes.length),
      ValidPlacement ⟨bus.sizes.getD i 0, (Verifier.stackOffsets bus.sizes).1.getD i 0⟩ depth := by
    intro i hi
    have hsi : bus.sizes.getD i 0 = bus.sizes[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have h1 := hsf.1 i hi
    rw [hsi]
    refine ⟨?_, h1.1, le_trans h1.2 (Nat.pow_le_pow_right (by decide) hdepth_le)⟩
    have hpow : 2 ^ bus.sizes[i] ≤ 2 ^ depth :=
      le_trans (by omega) (le_trans h1.2 (Nat.pow_le_pow_right (by decide) hdepth_le))
    exact (Nat.pow_le_pow_iff_right (by decide)).mp hpow
  have hdisj : ∀ i j (hi : i < bus.sizes.length) (hj : j < bus.sizes.length), i ≠ j →
      (Verifier.stackOffsets bus.sizes).1.getD i 0 + 2 ^ bus.sizes.getD i 0 ≤
        (Verifier.stackOffsets bus.sizes).1.getD j 0 ∨
      (Verifier.stackOffsets bus.sizes).1.getD j 0 + 2 ^ bus.sizes.getD j 0 ≤
        (Verifier.stackOffsets bus.sizes).1.getD i 0 := by
    intro i j hi hj hne
    have hsi : bus.sizes.getD i 0 = bus.sizes[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hsj : bus.sizes.getD j 0 = bus.sizes[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hsi, hsj]
    exact hsf.2 i j hi hj hne
  have hmem_blocks : ∀ (dir : LeanCircuit.Ir.Direction) (p : ℕ × Verifier.Flush),
      p ∈ (c'.tables.zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = dir)).map fun flush ↦ (t, flush)) →
      ∃ ht : p.1 < c'.tables.length, p.2 ∈ c'.tables[p.1].flushes ∧ p.2.direction = dir := by
    intro dir ⟨t, f⟩ hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨⟨tbl, t'⟩, ht', f', ⟨hf', hdir⟩, heq⟩ := hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp ht'
    simp only [List.getElem_zipIdx, zero_add] at hie
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hie
    have hi' : i < c'.tables.length := by simpa using hi
    exact ⟨hi', hf', hdir⟩
  have hside01 : side = 0 ∨ side = 1 := by omega
  rcases hside01 with rfl | rfl
  · have hbus := busBlocks_getD_0 c'
    have hbus_sz : bus.sizes = 0 :: bus.blocks.map fun (t, _) ↦ (c'.tables.getD t default).logHeight := by
      show ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).sizes =
        0 :: ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).blocks.map fun (t, _) ↦
          (c'.tables.getD t default).logHeight
      rw [hbus]
    have hbus_blk : bus.blocks = c'.tables.zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = .push)).map fun flush ↦ (t, flush) := by
      show ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).blocks = _
      rw [hbus]
    refine ⟨by rw [hbus_sz]; simp [fw]; omega, hdepth_le, by rw [hbus_sz]; simp, fun b hb ↦ ?_,
      hvalid, hdisj⟩
    have hmem_b : bus.blocks[b] ∈ c'.tables.zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = .push)).map fun flush ↦ (t, flush) := by
      rw [← hbus_blk]; exact List.getElem_mem hb
    obtain ⟨ht_lt, hfl, hdir⟩ := hmem_blocks .push bus.blocks[b] hmem_b
    refine ⟨ht_lt, hfl, hdir, ?_⟩
    rw [hbus_sz]
    simp only [fw, ↓reduceIte, List.getD_eq_getElem?_getD, show 1 + b = b + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hb, Option.map_some,
      Option.getD_some, List.getElem?_eq_getElem ht_lt]
  · have hbus := busBlocks_getD_1 c'
    have hbus_sz : bus.sizes = bus.blocks.map fun (t, _) ↦ (c'.tables.getD t default).logHeight := by
      show ((Verifier.busBlocks c').getD 1 ⟨[], []⟩).sizes =
        ((Verifier.busBlocks c').getD 1 ⟨[], []⟩).blocks.map fun (t, _) ↦
          (c'.tables.getD t default).logHeight
      rw [hbus]
    have hbus_blk : bus.blocks = c'.tables.zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = .pull)).map fun flush ↦ (t, flush) := by
      show ((Verifier.busBlocks c').getD 1 ⟨[], []⟩).blocks = _
      rw [hbus]
    refine ⟨by rw [hbus_sz]; simp [fw], hdepth_le, fun h ↦ by omega, fun b hb ↦ ?_,
      hvalid, hdisj⟩
    have hmem_b : bus.blocks[b] ∈ c'.tables.zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = .pull)).map fun flush ↦ (t, flush) := by
      rw [← hbus_blk]; exact List.getElem_mem hb
    obtain ⟨ht_lt, hfl, hdir⟩ := hmem_blocks .pull bus.blocks[b] hmem_b
    refine ⟨ht_lt, hfl, hdir, ?_⟩
    rw [hbus_sz]
    simp only [fw, show ¬ (1 : ℕ) = 0 by omega, ↓reduceIte, zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hb, Option.map_some,
      Option.getD_some, List.getElem?_eq_getElem ht_lt]

/-! ## Padding row in `K`, bus leaves, and products -/

/-- The public padding row of a `Verifier.Table` at row `z`, over `K`. -/
def vPadRowK (table : Verifier.Table) (z j : ℕ) : K :=
  match table.column? j with
  | some (.structure s) => vStructureEval s z
  | _ => word (table.padding.getD j 0)

theorem ofK_vPadRowK (table : Verifier.Table) (z j : ℕ) :
    ofK (vPadRowK table z j) = vPadRow table z j := by
  unfold vPadRowK vPadRow
  cases table.column? j with
  | none => rfl
  | some col =>
    cases col with
    | «structure» s => rfl
    | committed => rfl
    | keccakIn _ => rfl
    | keccakOut _ => rfl

/-- The leaf of a block `(table, flush)` at row `z`, over challenges `(α, β)` and row values
`row`: on active rows `z < table.rows`, `leaf`; on padding rows `z ≥ table.rows`,
`1 + leaf(actual) + leaf(pad)`. -/
def busLeafE (table : Verifier.Table) (f : Verifier.Flush) (ab : (Fin 16 → E) × E)
    (row : ℕ → K) (z : ℕ) : E :=
  let w := List.ofFn ab.1
  let act := Verifier.leaf f w ab.2 (fun j ↦ ofK (row j))
  if z < table.rows then act
  else 1 + act + Verifier.leaf f w ab.2 (vPadRow table z)

theorem list_sum_range_eq_finset_E (n : ℕ) (f : ℕ → E) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

private theorem list_sum_zipWith_eq_finset {α β : Type} (f : α → β → E) (a : List α) (b : List β)
    (da : α) (db : β) :
    (List.zipWith f a b).sum =
      ∑ i ∈ Finset.range (min a.length b.length), f (a.getD i da) (b.getD i db) := by
  rw [← list_sum_range_eq_finset_E]
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_map, List.length_range] at hi2
  have ha : i < a.length := lt_of_lt_of_le hi2 (min_le_left _ _)
  have hb : i < b.length := lt_of_lt_of_le hi2 (min_le_right _ _)
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]

/-- `dot (List.ofFn α) (coords.map (·.eval (ofK ∘ row)))` is `fingerprint α (vFlushTuple f row)`. -/
theorem dot_coords_eq_fingerprint (α : Fin 16 → E) (f : Verifier.Flush)
    (hflen : f.coords.length ≤ 2 ^ busBits) (row : ℕ → K) :
    dot (List.ofFn α) (f.coords.map (·.eval (fun j ↦ ofK (row j)))) =
      fingerprint α (vFlushTuple f row) := by
  rw [dot_eq_sum, list_sum_zipWith_eq_finset _ _ _ 0 0, fingerprint, fingerprintWeights]
  have h16 : (2 ^ busBits : ℕ) = 16 := rfl
  rw [h16] at hflen
  rw [List.length_ofFn, List.length_map, min_eq_right hflen]
  have hR : (∑ i : Fin 16, (Vector.ofFn α)[i.val] * ofK (vFlushTuple f row)[i]) =
      ∑ i ∈ Finset.range 16, if i < f.coords.length then
        (List.ofFn α).getD i 0 * (f.coords.getD i default).eval (fun j ↦ ofK (row j)) else 0 := by
    have h1 : (∑ i : Fin 16, (Vector.ofFn α)[i.val] * ofK (vFlushTuple f row)[i]) =
        ∑ i : Fin 16, ((List.ofFn α).getD i.val 0 *
          ((f.coords.getD i.val default).eval (fun j ↦ ofK (row j)) *
            if i.val < f.coords.length then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Vector.getElem_ofFn, ofK_vFlushTuple, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
      by_cases hlt : i.val < f.coords.length
      · simp [hlt]
      · simp [hlt]
    rw [h1, Fin.sum_univ_eq_sum_range (fun i ↦ (List.ofFn α).getD i 0 *
      ((f.coords.getD i default).eval (fun j ↦ ofK (row j)) * if i < f.coords.length then 1 else 0))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hR, ← Finset.sum_filter, show (Finset.range 16).filter (fun i ↦ i < f.coords.length) =
      Finset.range f.coords.length by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

/-- `dot (List.ofFn α) ((publicTupleWords c' pi).map ew)` is `fingerprint α (vPublicTuple c' pi)`. -/
theorem dot_publicTuple_eq_fingerprint (α : Fin 16 → E) (c' : Verifier.Circuit) (pi : Digest256) :
    dot (List.ofFn α) ((Verifier.publicTupleWords c' pi).map Verifier.ew) =
      fingerprint α (vPublicTuple c' pi) := by
  rw [dot_eq_sum, list_sum_zipWith_eq_finset _ _ _ 0 0, fingerprint, fingerprintWeights]
  have hlen : (Verifier.publicTupleWords c' pi).length = 5 := by simp [Verifier.publicTupleWords]
  rw [List.length_ofFn, List.length_map, hlen, min_eq_right (by omega : 5 ≤ 16)]
  have hR : (∑ i : Fin 16, (Vector.ofFn α)[i.val] * ofK (vPublicTuple c' pi)[i]) =
      ∑ i ∈ Finset.range 16, if i < 5 then
        (List.ofFn α).getD i 0 * Verifier.ew ((Verifier.publicTupleWords c' pi).getD i 0) else 0 := by
    have h1 : (∑ i : Fin 16, (Vector.ofFn α)[i.val] * ofK (vPublicTuple c' pi)[i]) =
        ∑ i : Fin 16, ((List.ofFn α).getD i.val 0 *
          (Verifier.ew ((Verifier.publicTupleWords c' pi).getD i.val 0) *
            if i.val < 5 then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Vector.getElem_ofFn, ofK_vPublicTuple, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
      by_cases h5 : i.val < 5
      · have hil : i.val < (Verifier.publicTupleWords c' pi).length := by omega
        simp [h5, List.getElem?_eq_getElem hil]
      · have hge : (Verifier.publicTupleWords c' pi).length ≤ i.val := by omega
        simp [h5, List.getElem?_eq_none hge, ew_zero]
    rw [h1, Fin.sum_univ_eq_sum_range (fun i ↦ (List.ofFn α).getD i 0 *
      (Verifier.ew ((Verifier.publicTupleWords c' pi).getD i 0) * if i < 5 then 1 else 0))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hR, ← Finset.sum_filter, show (Finset.range 16).filter (fun i ↦ i < 5) = Finset.range 5 by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hil : i < (Verifier.publicTupleWords c' pi).length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]

private theorem sub_eq_add_E (a b : E) : a - b = a + b := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

/-- Value of `Verifier.leaf` on a row whose gate (if any) is boolean (`0` or `1`). -/
theorem leaf_eq_of_bool_gate (α : Fin 16 → E) (β : E) (f : Verifier.Flush)
    (hflen : f.coords.length ≤ 2 ^ busBits) (row : ℕ → K)
    (hbool : ∀ g, f.gate = some g → row g = 0 ∨ row g = 1) :
    Verifier.leaf f (List.ofFn α) β (fun j ↦ ofK (row j)) =
      if f.gate.all (fun g ↦ row g = 1) then β - fingerprint α (vFlushTuple f row) else 1 := by
  unfold Verifier.leaf
  rw [dot_coords_eq_fingerprint α f hflen row, sub_eq_add_E]
  cases hg : f.gate with
  | none => simp
  | some g =>
    simp only [Option.all_some, decide_eq_true_eq]
    rcases hbool g hg with h0 | h1
    · simp [h0]
    · simp only [h1, ↓reduceIte, ofK_one, one_mul]
      linear_combination CharTwo.add_self_eq_zero (1 : E)

/-- On a padding row (`table.rows ≤ z < 2 ^ table.logHeight`) of a valid table whose constraints
hold on `row`, `busLeafE` is either `1` (gate = 0) or `1 - fingerprint α diff` (ungated or
structure gate = 1), never involving `β`. -/
theorem busLeafE_pad_eq {table : Verifier.Table} {isKeccak : Bool}
    (hwf : table.wellFormed isKeccak = true)
    {f : Verifier.Flush} (hf : f ∈ table.flushes)
    {z : ℕ} (hz_ge : table.rows ≤ z) (hz_lt : z < 2 ^ table.logHeight)
    (row : ℕ → K)
    (hstruct : ∀ j s, table.column? j = some (.structure s) → row j = vStructureEval s z)
    (hcons : ∀ e ∈ table.constraints, e.eval (fun j ↦ ofK (row j)) = 0)
    (α : Fin 16 → E) (β : E) :
    busLeafE table f (α, β) row z =
      if f.gate.all (fun g ↦ row g = 1) then
        1 - fingerprint α (Vector.ofFn fun i ↦
          (vFlushTuple f row)[i] - (vFlushTuple f (vPadRowK table z))[i])
      else 1 := by
  have hfok : table.flushOk f = true := by
    simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf
    exact List.all_eq_true.mp hwf.2 f hf
  simp only [Verifier.Table.flushOk, Bool.and_eq_true, decide_eq_true_eq] at hfok
  have hflen : f.coords.length ≤ 2 ^ busBits := hfok.1.1
  have hgb : ∀ g, f.gate = some g → table.gateBoolean g = true := fun g hg ↦ by
    have := hfok.2; rw [hg] at this; exact (Bool.and_eq_true _ _).mp this |>.1
  have hact_spec : ∀ g, f.gate = some g →
      (row g = 0 ∨ row g = 1) ∧
      (table.column? g = some Verifier.Column.committed → row g = 0) := fun g hg ↦ by
    have h := gateBoolean_spec hwf hz_lt (hgb g hg) hstruct hcons
    exact ⟨h.1, fun hc ↦ h.2 hc hz_ge⟩
  have hpad_gate_eq : ∀ g, f.gate = some g → vPadRowK table z g = row g := fun g hg ↦ by
    have hgb_g := hgb g hg
    unfold Verifier.Table.gateBoolean at hgb_g
    cases hcg : table.column? g with
    | none => simp [hcg] at hgb_g
    | some col =>
      cases col with
      | committed =>
        simp only [hcg, Bool.and_eq_true, beq_iff_eq] at hgb_g
        rw [(hact_spec g hg).2 hcg]
        simp only [vPadRowK, hcg]
        rw [hgb_g.1.1]
        exact word_zero
      | «structure» s =>
        rw [hstruct g s hcg]
        simp [vPadRowK, hcg]
      | keccakIn _ => simp [hcg] at hgb_g
      | keccakOut _ => simp [hcg] at hgb_g
  have hpad_bool : ∀ g, f.gate = some g → vPadRowK table z g = 0 ∨ vPadRowK table z g = 1 :=
    fun g hg ↦ hpad_gate_eq g hg ▸ (hact_spec g hg).1
  unfold busLeafE
  rw [ite_eq_right (by omega : ¬ z < table.rows),
    show vPadRow table z = fun j ↦ ofK (vPadRowK table z j) from funext fun j ↦ (ofK_vPadRowK table z j).symm,
    leaf_eq_of_bool_gate α β f hflen row (fun g hg ↦ (hact_spec g hg).1),
    leaf_eq_of_bool_gate α β f hflen (vPadRowK table z) hpad_bool]
  have hcond : f.gate.all (fun g ↦ vPadRowK table z g = 1) = f.gate.all (fun g ↦ row g = 1) := by
    cases hg : f.gate with
    | none => rfl
    | some g => simp [hpad_gate_eq g hg]
  rw [hcond]
  split_ifs with h
  · have hpad := padLeaf_eq α β (vFlushTuple f row) (vFlushTuple f (vPadRowK table z))
    rw [← hpad]
    simp only [sub_eq_add_E]
    ring
  · have h11 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
    calc (1 : E) + 1 + 1 = (1 + 1) + 1 := rfl
      _ = 1 := by rw [h11, zero_add]

/-! ## The side leaf vectors and their products & multilinear extensions -/

/-- Leaf value at position `idx` of bus tree `side ∈ {0, 1}`. -/
def sideLeaf (c' : Verifier.Circuit) (pi : Digest256) (layout : Verifier.CircuitLayout) (side : ℕ)
    (ab : (Fin 16 → E) × E) (q : Column layout.stackLog) (idx : ℕ) : E :=
  let bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
  let offs := (Verifier.stackOffsets bus.sizes).1
  let fw := if side = 0 then 1 else 0
  if side = 0 ∧ idx = offs.getD 0 0 then
    ab.2 - fingerprint ab.1 (vPublicTuple c' pi)
  else
    match bus.blocks.zipIdx.find? fun ((t, _), b) ↦
        offs.getD (fw + b) 0 ≤ idx ∧ idx < offs.getD (fw + b) 0 + 2 ^ (c'.tables.getD t default).logHeight with
    | some ((t, f), b) =>
      let z := idx - offs.getD (fw + b) 0
      busLeafE (c'.tables.getD t default) f ab (fun j ↦ tableCol c' layout q t j z) z
    | none => 1

/-- The `2 ^ (busDepth c')` leaf vector of bus tree `side ∈ {0, 1}`. -/
def sideLeafVec (c' : Verifier.Circuit) (pi : Digest256) (layout : Verifier.CircuitLayout) (side : ℕ)
    (ab : (Fin 16 → E) × E) (q : Column layout.stackLog) : CMlPolynomialEval E (Verifier.busDepth c') :=
  Vector.ofFn fun idx ↦ sideLeaf c' pi layout side ab q idx.val

/-- The three bus trees' leaf vectors for `Gkr` on `stubInstance layout.stackLog`. -/
def circuitLeaves (c' : Verifier.Circuit) (pi : Digest256) (layout : Verifier.CircuitLayout) :
    ((Fin 16 → E) × E) → (∀ i, TheOracle (stubInstance layout.stackLog) i) →
      Fin 3 → CMlPolynomialEval E (Verifier.busDepth c') :=
  fun ab o s ↦
    match s with
    | ⟨0, _⟩ => sideLeafVec c' pi layout 0 ab (stubStack o)
    | ⟨1, _⟩ => sideLeafVec c' pi layout 1 ab (stubStack o)
    | ⟨2, _⟩ => Vector.replicate (2 ^ Verifier.busDepth c') 1

open Classical in
/-- The riders carried through the bus GKR:
1. a 0-variable rider checking `RegionValid layout.keccakLogSteps (qkCol layout q)`;
2. for every table `t` and every constraint `e ∈ t.constraints`, the `t.logHeight`-variable table
   of `e` evaluated on each row of `t`. -/
noncomputable def circuitRiders (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (hval : c'.validate = true) :
    ((Fin 16 → E) × E) → (∀ i, TheOracle (stubInstance layout.stackLog) i) →
      List (Σ τ : Fin (Verifier.busDepth c' + 1), CMlPolynomialEval E τ) :=
  fun _ o ↦
    let q := stubStack o
    let keccakRider : Σ τ : Fin (Verifier.busDepth c' + 1), CMlPolynomialEval E τ :=
      ⟨⟨0, Nat.zero_lt_succ _⟩,
        Vector.ofFn fun _ ↦ if RegionValid layout.keccakLogSteps (qkCol layout q) then 0 else 1⟩
    let consRiders : List (Σ τ : Fin (Verifier.busDepth c' + 1), CMlPolynomialEval E τ) :=
      (List.finRange c'.tables.length).flatMap fun t ↦
        let tbl : Verifier.Table := c'.tables[t]
        have hlt : tbl.logHeight < Verifier.busDepth c' + 1 :=
          Nat.lt_succ_of_le ((busDepth_ge_tableLog hval).1 t.val t.isLt)
        tbl.constraints.map fun e ↦
          ⟨⟨tbl.logHeight, hlt⟩, Vector.ofFn fun z ↦
            e.eval (fun j ↦ ofK (tableCol c' layout q t.val j z.val))⟩
    keccakRider :: consRiders

/-- `RidersZero` for `circuitRiders` is `RegionValid` and all table constraints vanishing on every
row. -/
theorem circuitRiders_zero_iff {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (ab : (Fin 16 → E) × E)
    (o : ∀ i, TheOracle (stubInstance layout.stackLog) i) :
    Gkr.RidersZero (Verifier.busDepth c') (circuitRiders c' layout hval) ab o ↔
      RegionValid layout.keccakLogSteps (qkCol layout (stubStack o)) ∧
      ∀ t (ht : t < c'.tables.length), ∀ z < 2 ^ c'.tables[t].logHeight,
        ∀ e ∈ c'.tables[t].constraints,
          e.eval (fun j ↦ ofK (tableCol c' layout (stubStack o) t j z)) = 0 := by
  unfold Gkr.RidersZero circuitRiders
  simp only [List.mem_cons, forall_eq_or_imp, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨hk, hc⟩
    refine ⟨?_, fun t ht z hz e he ↦ ?_⟩
    · have h0 := hk ⟨0, by decide⟩
      simp only [Fin.getElem_fin, Vector.getElem_ofFn] at h0
      by_contra hnr
      simp [hnr] at h0
    · let r : Σ τ : Fin (Verifier.busDepth c' + 1), CMlPolynomialEval E τ :=
        ⟨⟨c'.tables[t].logHeight, Nat.lt_succ_of_le ((busDepth_ge_tableLog hval).1 t ht)⟩,
          Vector.ofFn fun z' : Fin (2 ^ c'.tables[t].logHeight) ↦
            e.eval (fun j ↦ ofK (tableCol c' layout (stubStack o) t j z'.val))⟩
      have h0 := hc r ⟨⟨t, ht⟩, List.mem_finRange _, e, he, rfl⟩ ⟨z, hz⟩
      simpa [r] using h0
  · rintro ⟨hk, hc⟩
    refine ⟨fun i ↦ by rw [ite_eq_left hk]; simp only [Fin.getElem_fin, Vector.getElem_ofFn], ?_⟩
    rintro r ⟨⟨t, ht⟩, _, e, he, rfl⟩ ⟨z, hz⟩
    simpa using hc t ht z hz e he

/-- `sideLeaf` at the public tuple slot (`side = 0`). -/
theorem sideLeaf_public {c' : Verifier.Circuit} {pi : Digest256} {layout : Verifier.CircuitLayout}
    (ab : (Fin 16 → E) × E) (q : Column layout.stackLog) :
    sideLeaf c' pi layout 0 ab q
        ((Verifier.stackOffsets ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).sizes).1.getD 0 0) =
      ab.2 - fingerprint ab.1 (vPublicTuple c' pi) := by
  simp [sideLeaf]

/-- `sideLeaf` inside block `b` at row `z`. -/
theorem sideLeaf_block {c' : Verifier.Circuit} {pi : Digest256} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) {side : ℕ} (hs : side < 2) (ab : (Fin 16 → E) × E)
    (q : Column layout.stackLog) {b : ℕ}
    (hb : b < ((Verifier.busBlocks c').getD side ⟨[], []⟩).blocks.length)
    {z : ℕ}
    (hz : z < 2 ^ (c'.tables.getD (((Verifier.busBlocks c').getD side ⟨[], []⟩).blocks[b]).1 default).logHeight) :
    let bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
    let offs := (Verifier.stackOffsets bus.sizes).1
    let fw := if side = 0 then 1 else 0
    let (t, f) := bus.blocks[b]
    sideLeaf c' pi layout side ab q (offs.getD (fw + b) 0 + z) =
      busLeafE (c'.tables.getD t default) f ab (fun j ↦ tableCol c' layout q t j z) z := by
  intro bus offs fw
  dsimp only
  change b < bus.blocks.length at hb
  change z < 2 ^ (c'.tables.getD bus.blocks[b].1 default).logHeight at hz
  obtain ⟨hsz, _, hs0, hblk, _, hdisj⟩ := busSide_facts hval hs
  change bus.sizes.length = fw + bus.blocks.length at hsz
  have hb_lt : fw + b < bus.sizes.length := by omega
  obtain ⟨ht_lt, _, _, hsz_bt⟩ := hblk b hb
  change bus.sizes.getD (fw + b) 0 = c'.tables[bus.blocks[b].1].logHeight at hsz_bt
  have hsz_b : bus.sizes.getD (fw + b) 0 = (c'.tables.getD bus.blocks[b].1 default).logHeight := by
    rw [hsz_bt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt, Option.getD_some]
  have hne_pub : ¬ (side = 0 ∧ offs.getD (fw + b) 0 + z = offs.getD 0 0) := by
    rintro ⟨rfl, heq⟩
    have hd := hdisj 0 (fw + b) (by change 0 < bus.sizes.length; simp [fw] at hsz ⊢; omega) hb_lt
      (by dsimp [fw]; omega)
    change offs.getD 0 0 + 2 ^ bus.sizes.getD 0 0 ≤ offs.getD (fw + b) 0 ∨
      offs.getD (fw + b) 0 + 2 ^ bus.sizes.getD (fw + b) 0 ≤ offs.getD 0 0 at hd
    have h0' : bus.sizes.getD 0 0 = 0 := hs0 rfl
    rw [h0', hsz_b] at hd
    have : 2 ^ 0 = 1 := rfl
    omega
  unfold sideLeaf
  change (if side = 0 ∧ offs.getD (fw + b) 0 + z = offs.getD 0 0 then _ else _) = _
  rw [ite_eq_right hne_pub]
  have hpred : ∀ b' (hb' : b' < bus.blocks.length),
      (offs.getD (fw + b') 0 ≤ offs.getD (fw + b) 0 + z ∧
       offs.getD (fw + b) 0 + z <
         offs.getD (fw + b') 0 + 2 ^ (c'.tables.getD bus.blocks[b'].1 default).logHeight) ↔
      b' = b := by
    intro b' hb'
    constructor
    · rintro ⟨hle, hlt⟩
      by_contra hne
      have hd := hdisj (fw + b) (fw + b') hb_lt (by change fw + b' < bus.sizes.length; omega) (by omega)
      change offs.getD (fw + b) 0 + 2 ^ bus.sizes.getD (fw + b) 0 ≤ offs.getD (fw + b') 0 ∨
        offs.getD (fw + b') 0 + 2 ^ bus.sizes.getD (fw + b') 0 ≤ offs.getD (fw + b) 0 at hd
      obtain ⟨ht_lt', _, _, hsz_bt'⟩ := hblk b' hb'
      change bus.sizes.getD (fw + b') 0 = c'.tables[bus.blocks[b'].1].logHeight at hsz_bt'
      have hsz_b' : bus.sizes.getD (fw + b') 0 =
          (c'.tables.getD bus.blocks[b'].1 default).logHeight := by
        rw [hsz_bt', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt', Option.getD_some]
      rw [hsz_b, hsz_b'] at hd
      omega
    · rintro rfl; omega
  have hfind : bus.blocks.zipIdx.find? (fun x ↦
      decide (offs.getD (fw + x.2) 0 ≤ offs.getD (fw + b) 0 + z ∧
        offs.getD (fw + b) 0 + z < offs.getD (fw + x.2) 0 + 2 ^ (c'.tables.getD x.1.1 default).logHeight)) =
      some (bus.blocks[b], b) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp only [decide_eq_true_eq]; exact (hpred b hb).mpr rfl,
      b, by simp [hb], by simp, fun j hj ↦ ?_⟩
    simp only [List.getElem_zipIdx, zero_add, Bool.not_eq_true', decide_eq_false_iff_not]
    intro h
    exact absurd ((hpred j (by omega)).mp h) (by omega)
  change (match bus.blocks.zipIdx.find? (fun x ↦
      decide (offs.getD (fw + x.2) 0 ≤ offs.getD (fw + b) 0 + z ∧
        offs.getD (fw + b) 0 + z < offs.getD (fw + x.2) 0 + 2 ^ (c'.tables.getD x.1.1 default).logHeight)) with
    | some ((t, f), b') =>
      busLeafE (c'.tables.getD t default) f ab
        (fun j ↦ tableCol c' layout q t j (offs.getD (fw + b) 0 + z - offs.getD (fw + b') 0))
        (offs.getD (fw + b) 0 + z - offs.getD (fw + b') 0)
    | none => 1) = _
  rw [hfind]
  simp only [Nat.add_sub_cancel_left]

/-- `sideLeaf` outside the public slot and all block intervals is `1`. -/
theorem sideLeaf_outside {c' : Verifier.Circuit} {pi : Digest256} {layout : Verifier.CircuitLayout}
    {side : ℕ} (ab : (Fin 16 → E) × E) (q : Column layout.stackLog) {idx : ℕ}
    (hpub : side = 0 →
      idx ≠ (Verifier.stackOffsets ((Verifier.busBlocks c').getD side ⟨[], []⟩).sizes).1.getD 0 0)
    (hblk : ∀ b (hb : b < ((Verifier.busBlocks c').getD side ⟨[], []⟩).blocks.length),
      let bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
      let offs := (Verifier.stackOffsets bus.sizes).1
      let fw := if side = 0 then 1 else 0
      ¬ (offs.getD (fw + b) 0 ≤ idx ∧
         idx < offs.getD (fw + b) 0 + 2 ^ (c'.tables.getD bus.blocks[b].1 default).logHeight)) :
    sideLeaf c' pi layout side ab q idx = 1 := by
  unfold sideLeaf
  have hnp : ¬ (side = 0 ∧
      idx = (Verifier.stackOffsets ((Verifier.busBlocks c').getD side ⟨[], []⟩).sizes).1.getD 0 0) :=
    fun ⟨h0, h1⟩ ↦ hpub h0 h1
  rw [ite_eq_right hnp]
  have hnone : ((Verifier.busBlocks c').getD side ⟨[], []⟩).blocks.zipIdx.find? (fun ((t, _), b) ↦
      decide ((Verifier.stackOffsets ((Verifier.busBlocks c').getD side ⟨[], []⟩).sizes).1.getD
          ((if side = 0 then 1 else 0) + b) 0 ≤ idx ∧
        idx < (Verifier.stackOffsets ((Verifier.busBlocks c').getD side ⟨[], []⟩).sizes).1.getD
          ((if side = 0 then 1 else 0) + b) 0 + 2 ^ (c'.tables.getD t default).logHeight)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_zipIdx] at hb
    simp only [List.getElem_zipIdx, zero_add, decide_eq_true_eq]
    exact hblk b hb
  rw [hnone]

/-! ## Partitioning `Finset.range (2 ^ depth)` by the disjoint bus intervals -/

private def blockSet (c' : Verifier.Circuit) (side b : ℕ) : Finset ℕ :=
  let bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
  let offs := (Verifier.stackOffsets bus.sizes).1
  let fw := if side = 0 then 1 else 0
  let t := (bus.blocks.getD b (0, default)).1
  (Finset.range (2 ^ (c'.tables.getD t default).logHeight)).image
    (fun z ↦ offs.getD (fw + b) 0 + z)

private def usedSet (c' : Verifier.Circuit) (side : ℕ) : Finset ℕ :=
  let bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
  let offs := (Verifier.stackOffsets bus.sizes).1
  (if side = 0 then {offs.getD 0 0} else ∅) ∪
    (Finset.range bus.blocks.length).biUnion (blockSet c' side)

private theorem blockSet_subset {c' : Verifier.Circuit} (hval : c'.validate = true)
    {side : ℕ} (hs : side < 2) {b : ℕ}
    (hb : b < ((Verifier.busBlocks c').getD side ⟨[], []⟩).blocks.length) :
    blockSet c' side b ⊆ Finset.range (2 ^ Verifier.busDepth c') := by
  obtain ⟨hsz, _, _, hblk, hvalid, _⟩ := busSide_facts hval hs
  set bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
  set fw := if side = 0 then 1 else 0
  have hb_lt : fw + b < bus.sizes.length := by omega
  have hv := hvalid (fw + b) hb_lt
  obtain ⟨ht_lt, _, _, hsz_bt⟩ := hblk b hb
  have hgetb : (bus.blocks.getD b (0, default)).1 = bus.blocks[b].1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  have hsz_b : bus.sizes.getD (fw + b) 0 = (c'.tables.getD bus.blocks[b].1 default).logHeight := by
    rw [hsz_bt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt, Option.getD_some]
  intro x hx
  simp only [blockSet, Finset.mem_image, Finset.mem_range] at hx ⊢
  change ∃ z < 2 ^ (c'.tables.getD (bus.blocks.getD b (0, default)).1 default).logHeight,
    (Verifier.stackOffsets bus.sizes).1.getD (fw + b) 0 + z = x at hx
  rw [hgetb] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hfit := hv.fits
  dsimp only at hfit
  change (Verifier.stackOffsets bus.sizes).1.getD (fw + b) 0 + 2 ^ bus.sizes.getD (fw + b) 0 ≤
    2 ^ Verifier.busDepth c' at hfit
  rw [hsz_b] at hfit
  omega

private theorem blockSet_disjoint {c' : Verifier.Circuit} (hval : c'.validate = true)
    {side : ℕ} (hs : side < 2) {b1 b2 : ℕ}
    (hb1 : b1 < ((Verifier.busBlocks c').getD side ⟨[], []⟩).blocks.length)
    (hb2 : b2 < ((Verifier.busBlocks c').getD side ⟨[], []⟩).blocks.length) (hne : b1 ≠ b2) :
    Disjoint (blockSet c' side b1) (blockSet c' side b2) := by
  obtain ⟨hsz, _, _, hblk, _, hdisj⟩ := busSide_facts hval hs
  set bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
  set fw := if side = 0 then 1 else 0
  obtain ⟨ht1, _, _, hsz1'⟩ := hblk b1 hb1
  obtain ⟨ht2, _, _, hsz2'⟩ := hblk b2 hb2
  have hsz1 : bus.sizes.getD (fw + b1) 0 = (c'.tables.getD bus.blocks[b1].1 default).logHeight := by
    rw [hsz1', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some]
  have hsz2 : bus.sizes.getD (fw + b2) 0 = (c'.tables.getD bus.blocks[b2].1 default).logHeight := by
    rw [hsz2', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2, Option.getD_some]
  have hd := hdisj (fw + b1) (fw + b2) (by omega) (by omega) (by omega)
  rw [hsz1, hsz2] at hd
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hg1 : (bus.blocks.getD b1 (0, default)).1 = bus.blocks[b1].1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb1, Option.getD_some]
  have hg2 : (bus.blocks.getD b2 (0, default)).1 = bus.blocks[b2].1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb2, Option.getD_some]
  change x ∈ (Finset.range (2 ^ (c'.tables.getD (bus.blocks.getD b1 (0, default)).1 default).logHeight)).image
      (fun z ↦ (Verifier.stackOffsets bus.sizes).1.getD (fw + b1) 0 + z) at hx1
  change x ∈ (Finset.range (2 ^ (c'.tables.getD (bus.blocks.getD b2 (0, default)).1 default).logHeight)).image
      (fun z ↦ (Verifier.stackOffsets bus.sizes).1.getD (fw + b2) 0 + z) at hx2
  rw [hg1] at hx1; rw [hg2] at hx2
  simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
  obtain ⟨z1, hz1, rfl⟩ := hx1
  obtain ⟨z2, hz2, heq⟩ := hx2
  omega

private theorem usedSet_subset {c' : Verifier.Circuit} (hval : c'.validate = true)
    {side : ℕ} (hs : side < 2) :
    usedSet c' side ⊆ Finset.range (2 ^ Verifier.busDepth c') := by
  obtain ⟨hsz, _, hs0, _, hvalid, _⟩ := busSide_facts hval hs
  apply Finset.union_subset
  · split_ifs with h0
    · subst h0
      simp only [↓reduceIte] at hsz
      have hv := hvalid 0 (by omega)
      have hfit := hv.fits
      dsimp only at hfit
      rw [hs0 rfl] at hfit
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      simp only [Finset.mem_range]
      have : 2 ^ 0 = 1 := rfl
      omega
    · exact Finset.empty_subset _
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_range] at hx
    obtain ⟨b, hb, hxb⟩ := hx
    exact blockSet_subset hval hs hb hxb

private theorem pub_disjoint_blocks {c' : Verifier.Circuit} (hval : c'.validate = true) :
    Disjoint ({(Verifier.stackOffsets ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).sizes).1.getD 0 0} : Finset ℕ)
      ((Finset.range ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).blocks.length).biUnion (blockSet c' 0)) := by
  obtain ⟨hsz, _, hs0, hblk, _, hdisj⟩ := busSide_facts hval (by decide : 0 < 2)
  simp only [↓reduceIte] at hsz hblk
  rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
  rintro ⟨b, hb, hmem⟩
  have hb' := Finset.mem_range.mp hb
  obtain ⟨ht_lt, _, _, hsz_bt⟩ := hblk b hb'
  have hszb : ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).sizes.getD (1 + b) 0 =
      (c'.tables.getD ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).blocks[b].1 default).logHeight := by
    rw [hsz_bt]
    rw [List.getD_eq_getElem?_getD (l := c'.tables), List.getElem?_eq_getElem ht_lt, Option.getD_some]
  have hd := hdisj 0 (1 + b) (by omega) (by omega) (by omega)
  rw [hs0 rfl, hszb] at hd
  simp only [blockSet, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hmem
  have hg : (((Verifier.busBlocks c').getD 0 ⟨[], []⟩).blocks.getD b (0, default)).1 =
      ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).blocks[b].1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some]
  rw [hg] at hmem
  obtain ⟨z, hz, heq⟩ := hmem
  have : 2 ^ 0 = 1 := rfl
  omega

/-- Product of `sideLeafVec` factors over the public slot (if `side = 0`) and each block's rows. -/
theorem prod_sideLeafVec {c' : Verifier.Circuit} {pi : Digest256} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) {side : ℕ} (hs : side < 2) (ab : (Fin 16 → E) × E)
    (q : Column layout.stackLog) :
    let bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
    (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout side ab q)[idx]) =
      (if side = 0 then ab.2 - fingerprint ab.1 (vPublicTuple c' pi) else 1) *
      ∏ b ∈ Finset.range bus.blocks.length,
        let (t, f) := bus.blocks.getD b (0, default)
        ∏ z ∈ Finset.range (2 ^ (c'.tables.getD t default).logHeight),
          busLeafE (c'.tables.getD t default) f ab (fun j ↦ tableCol c' layout q t j z) z := by
  intro bus
  simp only [sideLeafVec, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [Fin.prod_univ_eq_prod_range (fun idx ↦ sideLeaf c' pi layout side ab q idx)]
  have hsub := usedSet_subset hval hs
  rw [← Finset.prod_subset hsub]
  · unfold usedSet
    have hdisj_pub : Disjoint (if side = 0 then
        {(Verifier.stackOffsets bus.sizes).1.getD 0 0} else ∅)
        ((Finset.range bus.blocks.length).biUnion (blockSet c' side)) := by
      split_ifs with h0
      · subst h0; exact pub_disjoint_blocks hval
      · exact Finset.disjoint_empty_left _
    rw [Finset.prod_union hdisj_pub]
    congr 1
    · split_ifs with h0
      · subst h0; rw [Finset.prod_singleton]; exact sideLeaf_public ab q
      · simp
    · rw [Finset.prod_biUnion (fun b1 hb1 b2 hb2 hne ↦
        blockSet_disjoint hval hs (Finset.mem_range.mp hb1) (Finset.mem_range.mp hb2) hne)]
      refine Finset.prod_congr rfl fun b hb ↦ ?_
      have hb' := Finset.mem_range.mp hb
      have hgb : bus.blocks.getD b (0, default) = bus.blocks[b] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some]
      unfold blockSet
      change (∏ x ∈ (Finset.range (2 ^ (c'.tables.getD (bus.blocks.getD b (0, default)).1 default).logHeight)).image
          (fun z ↦ (Verifier.stackOffsets bus.sizes).1.getD ((if side = 0 then 1 else 0) + b) 0 + z),
          sideLeaf c' pi layout side ab q x) = _
      rw [hgb]
      rw [Finset.prod_image (fun a _ b' _ hab ↦ by omega)]
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      exact sideLeaf_block hval hs ab q hb' (Finset.mem_range.mp hz)
  · intro idx _ hnot
    apply sideLeaf_outside ab q
    · intro h0 heq
      subst h0
      apply hnot
      simp only [usedSet, ↓reduceIte, Finset.mem_union, Finset.mem_singleton]
      exact Or.inl heq
    · intro b hb
      dsimp only
      rintro ⟨hle, hlt⟩
      apply hnot
      simp only [usedSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      right
      refine ⟨b, hb, ?_⟩
      simp only [blockSet, Finset.mem_image, Finset.mem_range]
      have hgb : bus.blocks.getD b (0, default) = bus.blocks[b] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      change ∃ z < 2 ^ (c'.tables.getD (bus.blocks.getD b (0, default)).1 default).logHeight,
        (Verifier.stackOffsets bus.sizes).1.getD ((if side = 0 then 1 else 0) + b) 0 + z = idx
      rw [hgb]
      dsimp only [bus] at hle hlt ⊢
      exact ⟨idx - (Verifier.stackOffsets ((Verifier.busBlocks c').getD side ⟨[], []⟩).sizes).1.getD
        ((if side = 0 then 1 else 0) + b) 0, by omega, by omega⟩

/-- When constraints hold on `q`, `∏ sideLeafVec` is `sideProduct * padProduct` with total tuple
count at most `2 ^ busDepth c'`. -/
theorem prod_sideLeafVec_eq_padded {c' : Verifier.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} (hval : c'.validate = true) {side : ℕ} (hs : side < 2)
    (q : Column layout.stackLog)
    (hcons : ∀ t (ht : t < c'.tables.length), ∀ z < 2 ^ c'.tables[t].logHeight,
      ∀ e ∈ c'.tables[t].constraints, e.eval (fun j ↦ ofK (tableCol c' layout q t j z)) = 0) :
    ∃ D : Multiset (Vector K 16),
      D.card + (activeSideTuples c' pi layout q (sideDir side) : Multiset (Vector K 16)).card ≤
        2 ^ Verifier.busDepth c' ∧
      ∀ ab : (Fin 16 → E) × E,
        (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout side ab q)[idx]) =
          sideProduct ab.1 ab.2 (activeSideTuples c' pi layout q (sideDir side)) *
            padProduct ab.1 D := by
  obtain ⟨hsz, hdepth_le, hs0, hblk, _, _⟩ := busSide_facts hval hs
  set bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
  have hwf_all : ∀ t (ht : t < c'.tables.length),
      c'.tables[t].wellFormed (t == c'.keccakTable) = true := by
    simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval
    intro t ht
    have hmem : (c'.tables[t], t) ∈ c'.tables.zipIdx :=
      List.mem_iff_getElem.mpr ⟨t, by simp [ht], by simp⟩
    exact List.all_eq_true.mp hval.1.1 _ hmem
  let blockPadDiffs (b : ℕ) : List (Vector K 16) :=
    let (t, f) := bus.blocks.getD b (0, default)
    let tbl := c'.tables.getD t default
    (List.range (2 ^ tbl.logHeight - tbl.rows)).filterMap fun k ↦
      let z := tbl.rows + k
      if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
        some (Vector.ofFn fun i ↦
          (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))[i] -
          (vFlushTuple f (vPadRowK tbl z))[i])
      else none
  let blockActTuples (b : ℕ) : List (Vector K 16) :=
    let (t, f) := bus.blocks.getD b (0, default)
    let tbl := c'.tables.getD t default
    (List.range tbl.rows).filterMap fun z ↦
      if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
        some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
      else none
  let D : Multiset (Vector K 16) := ((List.range bus.blocks.length).flatMap blockPadDiffs : List _)
  have hact_eq : activeSideTuples c' pi layout q (sideDir side) =
      (if side = 0 then [vPublicTuple c' pi] else []) ++
      (List.range bus.blocks.length).flatMap blockActTuples := by
    unfold activeSideTuples
    have hpub_eq : (if sideDir side = .push then [vPublicTuple c' pi] else []) =
        (if side = 0 then [vPublicTuple c' pi] else []) := by
      by_cases h0 : side = 0 <;> simp [sideDir, h0]
    rw [hpub_eq]
    congr 1
    have hblocks_eq : bus.blocks = c'.tables.zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = sideDir side)).map fun f ↦ (t, f) := by
      have h01 : side = 0 ∨ side = 1 := by omega
      rcases h01 with rfl | rfl
      · show ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).blocks = _
        rw [busBlocks_getD_0]; rfl
      · show ((Verifier.busBlocks c').getD 1 ⟨[], []⟩).blocks = _
        rw [busBlocks_getD_1]; rfl
    have hflat_blocks : (List.range bus.blocks.length).flatMap blockActTuples =
        bus.blocks.flatMap fun (t, f) ↦
          let tbl := c'.tables.getD t default
          (List.range tbl.rows).filterMap fun z ↦
            if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
              some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
            else none := by
      have hr : bus.blocks = (List.range bus.blocks.length).map (fun b ↦ bus.blocks.getD b (0, default)) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
      conv_rhs => rw [hr]
      rw [List.flatMap_map]
    rw [hflat_blocks, hblocks_eq, List.flatMap_assoc]
    refine List.flatMap_congr fun ⟨tbl, t⟩ htmem ↦ ?_
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp htmem
    simp only [List.getElem_zipIdx, zero_add] at hie
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hie
    have hi' : i < c'.tables.length := by simpa using hi
    rw [List.flatMap_map]
    refine List.flatMap_congr fun f _ ↦ ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  have hblock_card_prod : ∀ b (hb : b < bus.blocks.length),
      let (t, f) := bus.blocks.getD b (0, default)
      let tbl := c'.tables.getD t default
      (blockPadDiffs b).length + (blockActTuples b).length ≤ 2 ^ tbl.logHeight ∧
      ∀ ab : (Fin 16 → E) × E,
        (∏ z ∈ Finset.range (2 ^ tbl.logHeight),
          busLeafE tbl f ab (fun j ↦ tableCol c' layout q t j z) z) =
        sideProduct ab.1 ab.2 (blockActTuples b : Multiset _) *
          padProduct ab.1 (blockPadDiffs b : Multiset _) := by
    intro b hb
    have hgb : bus.blocks.getD b (0, default) = bus.blocks[b] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    obtain ⟨ht_lt, hfl_mem, _, _⟩ := hblk b hb
    set t := bus.blocks[b].1
    set f := bus.blocks[b].2
    have htbl_eq : c'.tables.getD t default = c'.tables[t] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt, Option.getD_some]
    have hwf := hwf_all t ht_lt
    have hrows_le : c'.tables[t].rows ≤ 2 ^ c'.tables[t].logHeight := by
      simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      exact hwf.1.1.1.1.2
    have hfok : c'.tables[t].flushOk f = true := by
      simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf
      exact List.all_eq_true.mp hwf.2 f hfl_mem
    simp only [Verifier.Table.flushOk, Bool.and_eq_true, decide_eq_true_eq] at hfok
    have hstruct : ∀ z j s, c'.tables[t].column? j = some (.structure s) →
        tableCol c' layout q t j z = vStructureEval s z := fun z j s hc ↦ by
      unfold tableCol
      rw [htbl_eq, hc]
    have hcons_t : ∀ z < 2 ^ c'.tables[t].logHeight, ∀ e ∈ c'.tables[t].constraints,
        e.eval (fun j ↦ ofK (tableCol c' layout q t j z)) = 0 := hcons t ht_lt
    have hbool_act : ∀ z < 2 ^ c'.tables[t].logHeight, ∀ g, f.gate = some g →
        tableCol c' layout q t g z = 0 ∨ tableCol c' layout q t g z = 1 := fun z hz g hg ↦ by
      have hgb_t : c'.tables[t].gateBoolean g = true := by
        have := hfok.2; rw [hg] at this; exact (Bool.and_eq_true _ _).mp this |>.1
      exact (gateBoolean_spec hwf hz hgb_t (hstruct z) (hcons_t z hz)).1
    rw [hgb]
    dsimp only
    rw [htbl_eq]
    constructor
    · have h1 : (blockPadDiffs b).length ≤ 2 ^ c'.tables[t].logHeight - c'.tables[t].rows := by
        dsimp only [blockPadDiffs]
        rw [hgb, htbl_eq]
        exact (List.length_filterMap_le _ _).trans (by simp)
      have h2 : (blockActTuples b).length ≤ c'.tables[t].rows := by
        dsimp only [blockActTuples]
        rw [hgb, htbl_eq]
        exact (List.length_filterMap_le _ _).trans (by simp)
      omega
    · intro ab
      have hsplit : 2 ^ c'.tables[t].logHeight =
          c'.tables[t].rows + (2 ^ c'.tables[t].logHeight - c'.tables[t].rows) := by omega
      rw [hsplit, Finset.prod_range_add]
      congr 1
      · have hlist : ∀ (n : ℕ) (hn : n ≤ c'.tables[t].rows),
            (∏ z ∈ Finset.range n,
              busLeafE c'.tables[t] f ab (fun j ↦ tableCol c' layout q t j z) z) =
            sideProduct ab.1 ab.2 ((List.range n).filterMap fun z ↦
              if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
                some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
              else none : List _) := by
          intro n hn
          induction n with
          | zero => simp [sideProduct]
          | succ m ih =>
            rw [Finset.prod_range_succ, ih (by omega), List.range_succ, List.filterMap_append,
              List.filterMap_cons, List.filterMap_nil]
            have hm_lt : m < c'.tables[t].rows := by omega
            have hbm : busLeafE c'.tables[t] f ab (fun j ↦ tableCol c' layout q t j m) m =
                if f.gate.all (fun g ↦ tableCol c' layout q t g m = 1) then
                  ab.2 - fingerprint ab.1 (vFlushTuple f (fun j ↦ tableCol c' layout q t j m))
                else 1 := by
              unfold busLeafE
              rw [ite_eq_left hm_lt]
              exact leaf_eq_of_bool_gate ab.1 ab.2 f hfok.1.1 _ (hbool_act m (by omega))
            rw [hbm]
            split_ifs with hg
            · simp only [sideProduct, ← Multiset.coe_add, Multiset.map_add, Multiset.prod_add,
                Multiset.coe_singleton, Multiset.map_singleton, Multiset.prod_singleton]
            · simp only [sideProduct, List.append_nil, mul_one]
        dsimp only [blockActTuples]
        rw [hgb, htbl_eq]
        exact hlist c'.tables[t].rows le_rfl
      · have hlist : ∀ (n : ℕ) (hn : n ≤ 2 ^ c'.tables[t].logHeight - c'.tables[t].rows),
            (∏ k ∈ Finset.range n,
              busLeafE c'.tables[t] f ab
                (fun j ↦ tableCol c' layout q t j (c'.tables[t].rows + k))
                (c'.tables[t].rows + k)) =
            padProduct ab.1 ((List.range n).filterMap fun k ↦
              if f.gate.all (fun g ↦ tableCol c' layout q t g (c'.tables[t].rows + k) = 1) then
                some (Vector.ofFn fun i ↦
                  (vFlushTuple f (fun j ↦ tableCol c' layout q t j (c'.tables[t].rows + k)))[i] -
                  (vFlushTuple f (vPadRowK c'.tables[t] (c'.tables[t].rows + k)))[i])
              else none : List _) := by
          intro n hn
          induction n with
          | zero => simp [padProduct]
          | succ m ih =>
            rw [Finset.prod_range_succ, ih (by omega), List.range_succ, List.filterMap_append,
              List.filterMap_cons, List.filterMap_nil]
            have hbm := busLeafE_pad_eq hwf hfl_mem
              (by omega : c'.tables[t].rows ≤ c'.tables[t].rows + m)
              (by omega : c'.tables[t].rows + m < 2 ^ c'.tables[t].logHeight)
              (fun j ↦ tableCol c' layout q t j (c'.tables[t].rows + m))
              (hstruct (c'.tables[t].rows + m))
              (hcons_t (c'.tables[t].rows + m) (by omega)) ab.1 ab.2
            rw [hbm]
            split_ifs with hg
            · simp only [padProduct, ← Multiset.coe_add, Multiset.map_add, Multiset.prod_add,
                Multiset.coe_singleton, Multiset.map_singleton, Multiset.prod_singleton]
            · simp only [padProduct, List.append_nil, mul_one]
        dsimp only [blockPadDiffs]
        rw [hgb, htbl_eq]
        exact hlist (2 ^ c'.tables[t].logHeight - c'.tables[t].rows) le_rfl
  refine ⟨D, ?_, ?_⟩
  · rw [hact_eq]
    simp only [D, Multiset.coe_card, List.length_append, List.length_flatMap]
    have hsum_le : ((List.range bus.blocks.length).map fun b ↦ (blockPadDiffs b).length).sum +
        ((List.range bus.blocks.length).map fun b ↦ (blockActTuples b).length).sum ≤
        ((List.range bus.blocks.length).map fun b ↦
          2 ^ (c'.tables.getD (bus.blocks.getD b (0, default)).1 default).logHeight).sum := by
      have hcomb : ∀ l : List ℕ, (∀ b ∈ l, (blockPadDiffs b).length + (blockActTuples b).length ≤
          2 ^ (c'.tables.getD (bus.blocks.getD b (0, default)).1 default).logHeight) →
          (l.map fun b ↦ (blockPadDiffs b).length).sum +
          (l.map fun b ↦ (blockActTuples b).length).sum ≤
          (l.map fun b ↦
            2 ^ (c'.tables.getD (bus.blocks.getD b (0, default)).1 default).logHeight).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons b rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hl b List.mem_cons_self
          have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
          omega
      exact hcomb (List.range bus.blocks.length) fun b hb ↦
        (hblock_card_prod b (List.mem_range.mp hb)).1
    have hsizes_sum : (if side = 0 then 1 else 0) +
        ((List.range bus.blocks.length).map fun b ↦
          2 ^ (c'.tables.getD (bus.blocks.getD b (0, default)).1 default).logHeight).sum =
        (bus.sizes.map (2 ^ ·)).sum := by
      have h01 : side = 0 ∨ side = 1 := by omega
      have hmap_eq : (List.range bus.blocks.length).map (fun b ↦
            2 ^ (c'.tables.getD (bus.blocks.getD b (0, default)).1 default).logHeight) =
          bus.blocks.map (fun p ↦ 2 ^ (c'.tables.getD p.1 default).logHeight) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1 hi2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
      rw [hmap_eq]
      rcases h01 with rfl | rfl
      · show 1 + (bus.blocks.map fun p ↦ 2 ^ (c'.tables.getD p.1 default).logHeight).sum =
          (((Verifier.busBlocks c').getD 0 ⟨[], []⟩).sizes.map (2 ^ ·)).sum
        rw [show bus = (Verifier.busBlocks c').getD 0 ⟨[], []⟩ from rfl, busBlocks_getD_0]
        dsimp only
        rw [List.map_cons, List.sum_cons, List.map_map]
        rfl
      · show 0 + (bus.blocks.map fun p ↦ 2 ^ (c'.tables.getD p.1 default).logHeight).sum =
          (((Verifier.busBlocks c').getD 1 ⟨[], []⟩).sizes.map (2 ^ ·)).sum
        rw [show bus = (Verifier.busBlocks c').getD 1 ⟨[], []⟩ from rfl, busBlocks_getD_1]
        dsimp only
        rw [zero_add, List.map_map]
        rfl
    have hpow_le : (bus.sizes.map (2 ^ ·)).sum ≤ 2 ^ Verifier.busDepth c' :=
      le_trans (stackOffsets_sum_le bus.sizes) (Nat.pow_le_pow_right (by decide) hdepth_le)
    have hpub_len : (if side = 0 then [vPublicTuple c' pi] else []).length =
        if side = 0 then 1 else 0 := by split_ifs <;> rfl
    rw [hpub_len]
    omega
  · intro ab
    rw [prod_sideLeafVec hval hs ab q, hact_eq]
    have hprod_blocks : ∀ (n : ℕ) (hn : n ≤ bus.blocks.length),
        (∏ b ∈ Finset.range n,
          let (t, f) := bus.blocks.getD b (0, default)
          ∏ z ∈ Finset.range (2 ^ (c'.tables.getD t default).logHeight),
            busLeafE (c'.tables.getD t default) f ab
              (fun j ↦ tableCol c' layout q t j z) z) =
        sideProduct ab.1 ab.2 ((List.range n).flatMap blockActTuples : List _) *
          padProduct ab.1 ((List.range n).flatMap blockPadDiffs : List _) := by
      intro n hn
      induction n with
      | zero => simp [sideProduct, padProduct]
      | succ m ih =>
        have hm := (hblock_card_prod m (by omega)).2 ab
        have hm' : (let (t, f) := bus.blocks.getD m (0, default)
            ∏ z ∈ Finset.range (2 ^ (c'.tables.getD t default).logHeight),
              busLeafE (c'.tables.getD t default) f ab
                (fun j ↦ tableCol c' layout q t j z) z) =
            sideProduct ab.1 ab.2 (blockActTuples m : Multiset _) *
              padProduct ab.1 (blockPadDiffs m : Multiset _) := hm
        rw [Finset.prod_range_succ, ih (by omega), hm',
          List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        simp only [sideProduct, padProduct, ← Multiset.coe_add, Multiset.map_add, Multiset.prod_add]
        ring
    rw [hprod_blocks bus.blocks.length le_rfl]
    simp only [D]
    split_ifs with h0
    · simp only [sideProduct, List.cons_append, List.nil_append, ← Multiset.cons_coe,
        Multiset.map_cons, Multiset.prod_cons]
      ring
    · simp

/-! ## Escape probability of the fingerprint challenges `(weights, beta)` -/

open Classical in
/-- From a stack `q` that fails `CircuitStackGood`, the fraction of challenges `(α, β)` at which
the push/pull products match and `RidersZero` holds is at most `2 ^ (busDepth c') / |E|`. -/
theorem busChallenge_escape_le {c' : Verifier.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} (hval : c'.validate = true)
    (q : Column layout.stackLog) (hbad : ¬ CircuitStackGood c' pi layout q) :
    (Fintype.card ((Fin 16 → E) × E) : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun ab : (Fin 16 → E) × E ↦
        (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout 0 ab q)[idx]) =
          (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout 1 ab q)[idx]) ∧
        Gkr.RidersZero (Verifier.busDepth c') (circuitRiders c' layout hval) ab
          (mkStubOracle q)).card : ℝ≥0∞) ≤
      ((2 ^ Verifier.busDepth c' : ℕ) : ℝ≥0∞) / Fintype.card E := by
  by_cases hrc : RegionValid layout.keccakLogSteps (qkCol layout q) ∧
      ∀ t (ht : t < c'.tables.length), ∀ z < 2 ^ c'.tables[t].logHeight,
        ∀ e ∈ c'.tables[t].constraints, e.eval (fun j ↦ ofK (tableCol c' layout q t j z)) = 0
  · have hne : (activeSideTuples c' pi layout q .push : Multiset (Vector K 16)) ≠
        (activeSideTuples c' pi layout q .pull : Multiset (Vector K 16)) := fun hbal ↦
      hbad ⟨hrc.2, hrc.1, hbal⟩
    obtain ⟨D0, hD0_card, hD0_prod⟩ := prod_sideLeafVec_eq_padded hval (by decide : 0 < 2) q hrc.2
    obtain ⟨D1, hD1_card, hD1_prod⟩ := prod_sideLeafVec_eq_padded hval (by decide : 1 < 2) q hrc.2
    simp only [sideDir, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega] at hD0_card hD0_prod hD1_card hD1_prod
    have hcoll := card_paddedSideProduct_collision_le hne hD0_card hD1_card
    have hsub : (Finset.univ.filter fun ab : (Fin 16 → E) × E ↦
          (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout 0 ab q)[idx]) =
            (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout 1 ab q)[idx]) ∧
          Gkr.RidersZero (Verifier.busDepth c') (circuitRiders c' layout hval) ab (mkStubOracle q)) ⊆
        Finset.univ.filter fun ab : (Fin 16 → E) × E ↦
          sideProduct ab.1 ab.2 (activeSideTuples c' pi layout q .push) * padProduct ab.1 D0 =
          sideProduct ab.1 ab.2 (activeSideTuples c' pi layout q .pull) * padProduct ab.1 D1 := by
      intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      rw [← hD0_prod ab, ← hD1_prod ab]
      exact hab.1
    have hcard_le : ((Finset.univ.filter fun ab : (Fin 16 → E) × E ↦
          (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout 0 ab q)[idx]) =
            (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout 1 ab q)[idx]) ∧
          Gkr.RidersZero (Verifier.busDepth c') (circuitRiders c' layout hval) ab (mkStubOracle q)).card : ℕ) ≤
        2 ^ Verifier.busDepth c' * Fintype.card E ^ 16 := by
      refine le_trans (Finset.card_le_card hsub) ?_
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact hcoll
    have hcprod : (Fintype.card ((Fin 16 → E) × E) : ℝ≥0∞) =
        (Fintype.card E : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞) ^ 16 := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast; ring
    have hE16_ne0 : (Fintype.card E : ℝ≥0∞) ^ 16 ≠ 0 := by simp
    have hE16_netop : (Fintype.card E : ℝ≥0∞) ^ 16 ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    calc (Fintype.card ((Fin 16 → E) × E) : ℝ≥0∞)⁻¹ * _
        ≤ (Fintype.card ((Fin 16 → E) × E) : ℝ≥0∞)⁻¹ *
            ((2 ^ Verifier.busDepth c' * Fintype.card E ^ 16 : ℕ) : ℝ≥0∞) := by
          gcongr
      _ = ((2 ^ Verifier.busDepth c' : ℕ) : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞) ^ 16 /
            ((Fintype.card E : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞) ^ 16) := by
          rw [hcprod, ENNReal.div_eq_inv_mul]
          push_cast
          rfl
      _ = ((2 ^ Verifier.busDepth c' : ℕ) : ℝ≥0∞) / Fintype.card E := by
          rw [ENNReal.mul_div_mul_right _ _ hE16_ne0 hE16_netop]
  · have hempty : (Finset.univ.filter fun ab : (Fin 16 → E) × E ↦
        (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout 0 ab q)[idx]) =
          (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout 1 ab q)[idx]) ∧
        Gkr.RidersZero (Verifier.busDepth c') (circuitRiders c' layout hval) ab (mkStubOracle q)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ab _ ⟨_, hrz⟩
      exact hrc ((circuitRiders_zero_iff hval ab (mkStubOracle q)).mp hrz)
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact zero_le

/-! ## Connecting `Gkr.relOut` with `Verifier.sideTotal` -/

/-- `evalMle` of a vector `v : CMlPolynomialEval E n` at `vecOf n zeta` is
`∑ x ∈ Finset.range (2 ^ n), eqAt zeta x * v.toList.getD x 0`. -/
theorem evalMle_vecOf_eq_sum {n : ℕ} (v : CMlPolynomialEval E n) {zeta : List E}
    (hzeta : zeta.length = n) :
    evalMle v (vecOf n zeta) =
      ∑ x ∈ Finset.range (2 ^ n), eqAt zeta x * v.toList.getD x 0 := by
  rw [← multilinearEval_eq_evalMle, toList_vecOf _ hzeta]
  have hml : ∀ (k : ℕ) (pt : List E) (l : List E), pt.length = k → l.length = 2 ^ k →
      multilinearEval l pt = ∑ i ∈ Finset.range (2 ^ k), eqAt pt i * l.getD i 0 := by
    intro k
    induction k with
    | zero =>
      intro pt l hpt hl
      cases pt with
      | nil =>
        cases l with
        | nil => simp at hl
        | cons a rest =>
          cases rest with
          | nil => simp [multilinearEval, eqAt]
          | cons _ _ => simp at hl
      | cons _ _ => simp at hpt
    | succ k ih =>
      intro pt l hpt hl
      cases pt with
      | nil => simp at hpt
      | cons r rs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hpt
        have hfold : ∀ (m : ℕ) (xs : List E), xs.length = 2 * m →
            (foldPairs r xs).length = m ∧
            ∀ j < m, (foldPairs r xs).getD j 0 =
              xs.getD (2 * j) 0 * (1 + r) + xs.getD (2 * j + 1) 0 * r := by
          intro m
          induction m with
          | zero =>
            intro xs hxs
            cases xs with
            | nil => exact ⟨rfl, fun _ h ↦ by omega⟩
            | cons _ _ => simp at hxs
          | succ m ihm =>
            intro xs hxs
            rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
            · simp at hxs
            · simp at hxs; omega
            · simp only [List.length_cons] at hxs
              have hrest := ihm rest (by omega)
              refine ⟨by simp [foldPairs, hrest.1], fun j hj ↦ ?_⟩
              cases j with
              | zero => simp [foldPairs]
              | succ j' =>
                simp only [foldPairs, List.getD_cons_succ]
                have h1 := hrest.2 j' (by omega)
                simpa [show 2 * (j' + 1) = 2 * j' + 2 by omega] using h1
        have h2k : l.length = 2 * 2 ^ k := by rw [hl, pow_succ, mul_comm]
        have hp := hfold (2 ^ k) l h2k
        change multilinearEval (foldPairs r l) rs = _
        rw [ih rs (foldPairs r l) hpt hp.1]
        have hsum_even_odd : ∀ m : ℕ, ∀ f : ℕ → E,
            ∑ i ∈ Finset.range (2 * m), f i =
              ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
          intro m f
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ihm, Finset.sum_range_succ]
            ring
        rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ, mul_comm], hsum_even_odd (2 ^ k)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_range.mp hj
        rw [hp.2 j hj']
        have heq0 : eqAt (r :: rs) (2 * j) = (1 + r) * eqAt rs j := by
          rw [eqAt_cons, show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega]
          simp
        have heq1 : eqAt (r :: rs) (2 * j + 1) = r * eqAt rs j := by
          rw [eqAt_cons, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]
          simp
        rw [heq0, heq1]
        ring
  exact hml n zeta v.toList hzeta (by simp)

/-- Sum of `eqAt zeta x` over `x < 2 ^ n` is `1`. -/
theorem sum_eqAt_eq_one : ∀ (zeta : List E),
    ∑ x ∈ Finset.range (2 ^ zeta.length), eqAt zeta x = 1
  | [] => by simp [eqAt]
  | r :: rs => by
    have hsum_even_odd : ∀ m : ℕ, ∀ f : ℕ → E,
        ∑ i ∈ Finset.range (2 * m), f i =
          ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
      intro m f
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ihm, Finset.sum_range_succ]
        ring
    simp only [List.length_cons, pow_succ, mul_comm (2 ^ rs.length) 2]
    rw [hsum_even_odd (2 ^ rs.length)]
    have hterm : ∀ j, eqAt (r :: rs) (2 * j) + eqAt (r :: rs) (2 * j + 1) = eqAt rs j := fun j ↦ by
      rw [eqAt_cons, eqAt_cons, show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega,
        show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]
      simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
      linear_combination eqAt rs j * CharTwo.add_self_eq_zero r
    simp_rw [hterm]
    exact sum_eqAt_eq_one rs

/-- The core Proposition `prop:pad` identity at the GKR point `zeta`:
`evalMle (sideLeafVec ... side) zeta = tv` iff the sum over blocks on `side` of
`block.selector * ∑_{z < 2^h} eq(zeta.take h, z) * leaf(actual)` equals `(sideTotal ... tv).2`. -/
theorem evalMle_sideLeafVec_iff {c' : Verifier.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} (hval : c'.validate = true) {side : ℕ} (hs : side < 2)
    {weights zeta : List E} (hw : weights.length = 16) (hzeta : zeta.length = Verifier.busDepth c')
    (beta tv : E) (q : Column layout.stackLog) :
    let bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
    let (blocks, total) := Verifier.sideTotal c' pi weights beta zeta side bus tv
    evalMle (sideLeafVec c' pi layout side (toAlpha weights, beta) q)
        (vecOf (Verifier.busDepth c') zeta) = tv ↔
      (blocks.map fun block ↦
        let table := c'.tables.getD block.table default
        block.selector *
          ∑ z ∈ Finset.range (2 ^ table.logHeight),
            eqAt (zeta.take table.logHeight) z *
              Verifier.leaf block.flush weights beta (fun j ↦ ofK (tableCol c' layout q block.table j z))).sum =
      total := by
  intro bus
  obtain ⟨hsz, _, hs0, hblk, hvalid, _⟩ := busSide_facts hval hs
  have hwa : List.ofFn (toAlpha weights) = weights := by
    apply List.ext_getElem (by simp [hw])
    intro i hi1 hi2
    simp only [List.getElem_ofFn, toAlpha, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi2, Option.getD_some]
  have heval : evalMle (sideLeafVec c' pi layout side (toAlpha weights, beta) q)
        (vecOf (Verifier.busDepth c') zeta) =
      1 + ∑ idx ∈ Finset.range (2 ^ Verifier.busDepth c'),
        eqAt zeta idx * (1 + sideLeaf c' pi layout side (toAlpha weights, beta) q idx) := by
    rw [evalMle_vecOf_eq_sum _ hzeta]
    have hsum1 : ∑ idx ∈ Finset.range (2 ^ Verifier.busDepth c'), eqAt zeta idx = 1 := by
      rw [← hzeta]; exact sum_eqAt_eq_one zeta
    have hrew : ∑ idx ∈ Finset.range (2 ^ Verifier.busDepth c'),
          eqAt zeta idx * (1 + sideLeaf c' pi layout side (toAlpha weights, beta) q idx) =
        1 + ∑ idx ∈ Finset.range (2 ^ Verifier.busDepth c'),
          eqAt zeta idx * (sideLeafVec c' pi layout side (toAlpha weights, beta) q).toList.getD idx 0 := by
      conv_rhs => rw [← hsum1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      have hi := Finset.mem_range.mp hidx
      have hget : (sideLeafVec c' pi layout side (toAlpha weights, beta) q).toList.getD idx 0 =
          sideLeaf c' pi layout side (toAlpha weights, beta) q idx := by
        have hlt : idx < (sideLeafVec c' pi layout side (toAlpha weights, beta) q).toList.length := by
          simp [hi]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        simp [sideLeafVec]
      rw [hget, mul_add, mul_one]
    rw [hrew, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  let sel (i : ℕ) : E :=
    (Placement.mk (bus.sizes.getD i 0) ((Verifier.stackOffsets bus.sizes).1.getD i 0)).eqAbove zeta
  have hsum_used : ∑ idx ∈ Finset.range (2 ^ Verifier.busDepth c'),
        eqAt zeta idx * (1 + sideLeaf c' pi layout side (toAlpha weights, beta) q idx) =
      (if side = 0 then
        sel 0 * (1 + beta + dot weights ((Verifier.publicTupleWords c' pi).map Verifier.ew))
       else 0) +
      ∑ b ∈ Finset.range bus.blocks.length,
        let fw := if side = 0 then 1 else 0
        let (t, f) := bus.blocks.getD b (0, default)
        let tbl := c'.tables.getD t default
        sel (fw + b) *
          ((∑ z ∈ Finset.range (2 ^ tbl.logHeight),
              eqAt (zeta.take tbl.logHeight) z *
                Verifier.leaf f weights beta (fun j ↦ ofK (tableCol c' layout q t j z))) +
            (1 + Verifier.paddingCorrection tbl f weights beta (zeta.take tbl.logHeight))) := by
    have hsub := usedSet_subset hval hs
    rw [← Finset.sum_subset hsub]
    · unfold usedSet
      have hdisj_pub : Disjoint (if side = 0 then
          {(Verifier.stackOffsets bus.sizes).1.getD 0 0} else ∅)
          ((Finset.range bus.blocks.length).biUnion (blockSet c' side)) := by
        split_ifs with h0
        · subst h0; exact pub_disjoint_blocks hval
        · exact Finset.disjoint_empty_left _
      rw [Finset.sum_union hdisj_pub]
      refine congrArg₂ (· + ·) ?_ ?_
      · split_ifs with h0
        · subst h0
          rw [Finset.sum_singleton, sideLeaf_public]
          simp only [↓reduceIte] at hsz
          have hv0 := hvalid 0 (by omega)
          have h0_eq : sel 0 = eqAt zeta ((Verifier.stackOffsets bus.sizes).1.getD 0 0) := by
            have h1 := eqAbove_mul_eqAt hv0 hzeta (z := 0) (Nat.two_pow_pos _)
            rw [Nat.add_zero] at h1
            have htake : zeta.take (bus.sizes.getD 0 0) = [] := by rw [hs0 rfl]; rfl
            rw [htake, eqAt_nil, mul_one] at h1
            exact h1
          rw [h0_eq, ← dot_publicTuple_eq_fingerprint (toAlpha weights) c' pi, hwa, sub_eq_add_E]
          ring
        · simp
      · rw [Finset.sum_biUnion (fun b1 hb1 b2 hb2 hne ↦
          blockSet_disjoint hval hs (Finset.mem_range.mp hb1) (Finset.mem_range.mp hb2) hne)]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hb' := Finset.mem_range.mp hb
        have hgb : bus.blocks.getD b (0, default) = bus.blocks[b] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some]
        obtain ⟨ht_lt, hfl_mem, _, hsz_bt⟩ := hblk b hb'
        set t := bus.blocks[b].1
        set f := bus.blocks[b].2
        set tbl := c'.tables.getD t default
        set fw := if side = 0 then 1 else 0
        have hszb : bus.sizes.getD (fw + b) 0 = tbl.logHeight := by
          rw [show bus.sizes.getD (fw + b) 0 = c'.tables[t].logHeight from hsz_bt]
          dsimp only [tbl]
          rw [List.getD_eq_getElem?_getD (l := c'.tables), List.getElem?_eq_getElem ht_lt, Option.getD_some]
        have hvb := hvalid (fw + b) (by rw [hsz]; exact Nat.add_lt_add_left hb' fw)
        dsimp only [blockSet]
        rw [show ((Verifier.busBlocks c').getD side ⟨[], []⟩).blocks.getD b (0, default) =
            bus.blocks[b] from hgb]
        rw [Finset.sum_image (fun a _ b' _ hab ↦ by omega)]
        have hpull : ∀ z ∈ Finset.range (2 ^ tbl.logHeight),
            eqAt zeta ((Verifier.stackOffsets bus.sizes).1.getD (fw + b) 0 + z) *
              (1 + sideLeaf c' pi layout side (toAlpha weights, beta) q
                ((Verifier.stackOffsets bus.sizes).1.getD (fw + b) 0 + z)) =
            sel (fw + b) *
              (eqAt (zeta.take tbl.logHeight) z *
                (1 + busLeafE tbl f (toAlpha weights, beta) (fun j ↦ tableCol c' layout q t j z) z)) := by
          intro z hz
          have hz' := Finset.mem_range.mp hz
          rw [sideLeaf_block hval hs _ q hb' hz']
          have heq := eqAbove_mul_eqAt hvb hzeta (z := z) (by dsimp only; rw [hszb]; exact hz')
          dsimp only at heq
          rw [← heq, mul_assoc]
          dsimp only [sel]
          rw [hszb]
          rfl
        change (∑ z ∈ Finset.range (2 ^ tbl.logHeight),
            eqAt zeta ((Verifier.stackOffsets bus.sizes).1.getD (fw + b) 0 + z) *
              (1 + sideLeaf c' pi layout side (toAlpha weights, beta) q
                ((Verifier.stackOffsets bus.sizes).1.getD (fw + b) 0 + z))) = _
        rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
        congr 1
        have htbl_eq : tbl = c'.tables[t] := by
          simp [tbl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt]
        have htbl_lt : tbl.logHeight ≤ Verifier.busDepth c' := by
          rw [htbl_eq]; exact (busDepth_ge_tableLog hval).1 t ht_lt
        have htake_len : (zeta.take tbl.logHeight).length = tbl.logHeight := by
          rw [List.length_take_of_le (by omega)]
        have hwf_t : tbl.wellFormed (t == c'.keccakTable) = true := by
          simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval
          have hmem : (c'.tables[t], t) ∈ c'.tables.zipIdx :=
            List.mem_iff_getElem.mpr ⟨t, by simp [ht_lt], by simp⟩
          rw [htbl_eq]
          exact List.all_eq_true.mp hval.1.1 _ hmem
        have hwf_f : tbl.flushOk f = true := by
          simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf_t
          exact List.all_eq_true.mp hwf_t.2 f (htbl_eq ▸ hfl_mem)
        have hpad_corr := paddingCorrection_eq hwf_t hwf_f weights beta (zeta.take tbl.logHeight) htake_len
        have hsum1 : ∑ z ∈ Finset.range (2 ^ tbl.logHeight), eqAt (zeta.take tbl.logHeight) z = 1 := by
          have h := sum_eqAt_eq_one (zeta.take tbl.logHeight)
          rwa [htake_len] at h
        have hpoint : ∀ z ∈ Finset.range (2 ^ tbl.logHeight),
            eqAt (zeta.take tbl.logHeight) z *
              (1 + busLeafE tbl f (toAlpha weights, beta) (fun j ↦ tableCol c' layout q t j z) z) =
            eqAt (zeta.take tbl.logHeight) z *
              Verifier.leaf f weights beta (fun j ↦ ofK (tableCol c' layout q t j z)) +
            eqAt (zeta.take tbl.logHeight) z +
            (if tbl.rows ≤ z then
              eqAt (zeta.take tbl.logHeight) z *
                (Verifier.leaf f weights beta (vPadRow tbl z) + 1)
             else 0) := by
          intro z _
          unfold busLeafE
          rw [hwa]
          by_cases hzr : z < tbl.rows
          · rw [ite_eq_left hzr, ite_eq_right (by omega : ¬ tbl.rows ≤ z), add_zero]; ring
          · rw [ite_eq_right hzr, ite_eq_left (by omega : tbl.rows ≤ z)]
            ring
        rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum1]
        have hpad_sum : (∑ z ∈ Finset.range (2 ^ tbl.logHeight),
              if tbl.rows ≤ z then
                eqAt (zeta.take tbl.logHeight) z *
                  (Verifier.leaf f weights beta (vPadRow tbl z) + 1)
              else 0) =
            Verifier.paddingCorrection tbl f weights beta (zeta.take tbl.logHeight) := by
          rw [hpad_corr, ← Finset.sum_filter]
        rw [hpad_sum]
        ring
    · intro idx _ hnot
      have h1 : sideLeaf c' pi layout side (toAlpha weights, beta) q idx = 1 := by
        apply sideLeaf_outside _ q
        · intro h0 heq
          subst h0
          apply hnot
          simp only [usedSet, ↓reduceIte, Finset.mem_union, Finset.mem_singleton]
          exact Or.inl heq
        · intro b hb
          dsimp only
          rintro ⟨hle, hlt⟩
          apply hnot
          simp only [usedSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
          right
          refine ⟨b, hb, ?_⟩
          simp only [blockSet, Finset.mem_image, Finset.mem_range]
          have hgb : bus.blocks.getD b (0, default) = bus.blocks[b] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
          rw [hgb]
          dsimp only [bus] at hle hlt ⊢
          exact ⟨idx - (Verifier.stackOffsets ((Verifier.busBlocks c').getD side ⟨[], []⟩).sizes).1.getD
            ((if side = 0 then 1 else 0) + b) 0, by omega, by omega⟩
      rw [h1, CharTwo.add_self_eq_zero, mul_zero]
  dsimp only [Verifier.sideTotal]
  rw [sumE_eq_sum]
  have hblocks_sum : ∀ (g : Verifier.Block → E),
      ((bus.blocks.zipIdx.map fun ((t, f), b) ↦
          Verifier.Block.mk t f (sel ((if side = 0 then 1 else 0) + b))).map g).sum =
      ∑ b ∈ Finset.range bus.blocks.length,
        let (t, f) := bus.blocks.getD b (0, default)
        g (Verifier.Block.mk t f (sel ((if side = 0 then 1 else 0) + b))) := by
    intro g
    rw [List.map_map, ← list_sum_range_eq_finset_E]
    apply congrArg List.sum
    apply List.ext_getElem (by simp)
    intro b hb1 hb2
    simp only [List.length_map, List.length_range] at hb2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb2]
  set S_act := ((bus.blocks.zipIdx.map fun ((t, f), b) ↦
      Verifier.Block.mk t f (sel ((if side = 0 then 1 else 0) + b))).map
      fun block ↦
        let table := c'.tables.getD block.table default
        block.selector *
          ∑ z ∈ Finset.range (2 ^ table.logHeight),
            eqAt (zeta.take table.logHeight) z *
              Verifier.leaf block.flush weights beta (fun j ↦ ofK (tableCol c' layout q block.table j z))).sum
  set S_pad := ((bus.blocks.zipIdx.map fun ((t, f), b) ↦
      Verifier.Block.mk t f (sel ((if side = 0 then 1 else 0) + b))).map
      fun block ↦
        let table := c'.tables.getD block.table default
        block.selector *
          (1 + Verifier.paddingCorrection table block.flush weights beta (zeta.take table.logHeight))).sum
  have hS_add : (∑ b ∈ Finset.range bus.blocks.length,
        let fw := if side = 0 then 1 else 0
        let (t, f) := bus.blocks.getD b (0, default)
        let tbl := c'.tables.getD t default
        sel (fw + b) *
          ((∑ z ∈ Finset.range (2 ^ tbl.logHeight),
              eqAt (zeta.take tbl.logHeight) z *
                Verifier.leaf f weights beta (fun j ↦ ofK (tableCol c' layout q t j z))) +
            (1 + Verifier.paddingCorrection tbl f weights beta (zeta.take tbl.logHeight)))) =
      S_act + S_pad := by
    simp only [S_act, S_pad, hblocks_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [heval, hsum_used, hS_add]
  set pub := if side = 0 then
    sel 0 * (1 + beta + dot weights ((Verifier.publicTupleWords c' pi).map Verifier.ew))
    else 0
  constructor
  · intro h
    linear_combination h - CharTwo.add_self_eq_zero (1 : E) - CharTwo.add_self_eq_zero pub -
      CharTwo.add_self_eq_zero S_pad
  · intro h
    linear_combination h + CharTwo.add_self_eq_zero (1 : E) + CharTwo.add_self_eq_zero pub +
      CharTwo.add_self_eq_zero S_pad

/-! ## Bus phase postcondition and specification -/

/-- All table constraints vanish when weighted against `eq(zeta.take logHeight, ·)`. -/
def ConstraintsAtZeta (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout) (zeta : List E)
    (q : Column layout.stackLog) : Prop :=
  ∀ t (ht : t < c'.tables.length), ∀ e ∈ c'.tables[t].constraints,
    ∑ z ∈ Finset.range (2 ^ c'.tables[t].logHeight),
      eqAt (zeta.take c'.tables[t].logHeight) z *
        e.eval (fun j ↦ ofK (tableCol c' layout q t j z)) = 0

/-- Each side's table-form sum at `bus.zeta` equals `bus.totals[side]`, and `bus.totals[2] = 0`. -/
def FormsAtZeta (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout) (bus : Verifier.BusResult)
    (q : Column layout.stackLog) : Prop :=
  (∀ side < 2,
    ((bus.blocks.getD side []).map fun block ↦
      let table := c'.tables.getD block.table default
      block.selector *
        ∑ z ∈ Finset.range (2 ^ table.logHeight),
          eqAt (bus.zeta.take table.logHeight) z *
            Verifier.leaf block.flush bus.weights bus.beta
              (fun j ↦ ofK (tableCol c' layout q block.table j z))).sum =
    bus.totals.getD side 0) ∧
  bus.totals.getD 2 0 = 0

/-- What `busPhaseSpec` leaves: lengths, block structure, and doom on
`RegionValid ∧ ConstraintsAtZeta ∧ FormsAtZeta`. -/
def BusPhasePost (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (S : Set (Column layout.stackLog)) (bus : Verifier.BusResult) (_ : List Ev) : Prop :=
  bus.zeta.length = Verifier.busDepth c' ∧
  bus.weights.length = 16 ∧
  bus.totals.length = 3 ∧
  bus.blocks.length = 2 ∧
  (∀ side < 2, ∀ block ∈ bus.blocks.getD side [],
    ∃ ht : block.table < c'.tables.length, block.flush ∈ c'.tables[block.table].flushes) ∧
  ∀ q ∈ S, ¬ (RegionValid layout.keccakLogSteps (qkCol layout q) ∧
    ConstraintsAtZeta c' layout bus.zeta q ∧ FormsAtZeta c' layout bus q)

theorem gkrRelOut_of_good {c' : Verifier.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} (hval : c'.validate = true)
    {weights zeta tvs : List E} (hw : weights.length = 16) (hzeta : zeta.length = Verifier.busDepth c')
    (beta : E) (q : Column layout.stackLog)
    (hreg : RegionValid layout.keccakLogSteps (qkCol layout q))
    (hcons : ConstraintsAtZeta c' layout zeta q)
    (hforms : FormsAtZeta c' layout
      ⟨zeta, weights, beta,
        [(Verifier.sideTotal c' pi weights beta zeta 0
            ((Verifier.busBlocks c').getD 0 ⟨[], []⟩) (tvs.getD 0 0)).1,
         (Verifier.sideTotal c' pi weights beta zeta 1
            ((Verifier.busBlocks c').getD 1 ⟨[], []⟩) (tvs.getD 1 0)).1],
        [(Verifier.sideTotal c' pi weights beta zeta 0
            ((Verifier.busBlocks c').getD 0 ⟨[], []⟩) (tvs.getD 0 0)).2,
         (Verifier.sideTotal c' pi weights beta zeta 1
            ((Verifier.busBlocks c').getD 1 ⟨[], []⟩) (tvs.getD 1 0)).2,
         tvs.getD 2 0 + 1]⟩ q) :
    ((layerStmtOf (toAlpha weights, beta) (Verifier.busDepth c') ⟨tvs, zeta⟩,
      mkStubOracle q), ()) ∈
      Gkr.relOut 3 (Verifier.busDepth c') (circuitLeaves c' pi layout) (circuitRiders c' layout hval) := by
  simp only [Gkr.relOut, Set.mem_ofPred_eq, layerStmtOf]
  constructor
  · intro s
    fin_cases s
    · have hf0 := hforms.1 0 (by decide)
      simp only [List.getD_cons_zero] at hf0
      have h0 := (evalMle_sideLeafVec_iff hval (by decide : 0 < 2) hw hzeta beta (tvs.getD 0 0) q).mpr hf0
      show evalMle (sideLeafVec c' pi layout 0 (toAlpha weights, beta) q)
          (vecOf (Verifier.busDepth c') zeta) = tvs.getD 0 0
      exact h0
    · have hf1 := hforms.1 1 (by decide)
      simp only [List.getD_cons_succ, List.getD_cons_zero] at hf1
      have h1 := (evalMle_sideLeafVec_iff hval (by decide : 1 < 2) hw hzeta beta (tvs.getD 1 0) q).mpr hf1
      show evalMle (sideLeafVec c' pi layout 1 (toAlpha weights, beta) q)
          (vecOf (Verifier.busDepth c') zeta) = tvs.getD 1 0
      exact h1
    · have h2 : tvs.getD 2 0 = 1 := by
        have h := hforms.2
        simp only [List.getD_cons_succ, List.getD_cons_zero] at h
        linear_combination h - CharTwo.add_self_eq_zero (1 : E)
      show evalMle (Vector.replicate (2 ^ Verifier.busDepth c') (1 : E))
          (vecOf (Verifier.busDepth c') zeta) = tvs.getD 2 0
      rw [evalMle_vecOf_eq_sum _ hzeta, h2]
      have hsum1 : ∑ x ∈ Finset.range (2 ^ Verifier.busDepth c'), eqAt zeta x = 1 := by
        rw [← hzeta]; exact sum_eqAt_eq_one zeta
      conv_rhs => rw [← hsum1]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.mp hx
      simp [List.getD_eq_getElem?_getD, hx']
  · intro r hr
    unfold circuitRiders at hr
    simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at hr
    rcases hr with rfl | ⟨⟨t, ht⟩, _, e, he, rfl⟩
    · have hlp : Gkr.lowPoint (vecOf (Verifier.busDepth c') zeta) ⟨0, Nat.zero_lt_succ _⟩ = vecOf 0 [] :=
        Vector.ext fun i hi ↦ by simp at hi
      dsimp only
      rw [hlp, evalMle_vecOf_eq_sum (n := 0) _ rfl]
      simp [eqAt, hreg]
    · have hlt := (busDepth_ge_tableLog hval).1 t ht
      have hlp : Gkr.lowPoint (vecOf (Verifier.busDepth c') zeta)
            ⟨c'.tables[t].logHeight, Nat.lt_succ_of_le hlt⟩ =
          vecOf c'.tables[t].logHeight (zeta.take c'.tables[t].logHeight) := by
        apply Vector.ext
        intro i hi
        simp [Gkr.lowPoint, vecOf, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i < zeta.length)]
      change evalMle _ (Gkr.lowPoint (vecOf (Verifier.busDepth c') zeta)
          ⟨c'.tables[t].logHeight, Nat.lt_succ_of_le hlt⟩) = 0
      rw [hlp, evalMle_vecOf_eq_sum _ (by rw [List.length_take_of_le (by omega)])]
      have hsum := hcons t ht e he
      rw [← hsum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz' := Finset.mem_range.mp hz
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hz' : z < (Vector.ofFn fun z' : Fin (2 ^ c'.tables[t].logHeight) ↦ e.eval (fun j ↦ ofK (tableCol c' layout q t j z'.val))).toList.length)]

theorem busPhase_eq (c' : Verifier.Circuit) (pi : Digest256) :
    Verifier.busPhase c' pi =
      (VerifierProgram.require (Verifier.busDepth c' < 64)).bind fun _ ↦
      (VerifierProgram.grindProofOfWork (busGrindingBits (Verifier.busDepth c'))).bind fun _ ↦
      abProg.bind fun ab ↦
      (verifyGkrGrandProducts (Verifier.busDepth c')).bind fun r ↦
      (VerifierProgram.require (r.1 ≠ 0)).bind fun _ ↦
      let sides := Verifier.busBlocks c'
      let (pushBlocks, pushTotal) :=
        Verifier.sideTotal c' pi ab.1 ab.2 r.2.1 0 (sides.getD 0 ⟨[], []⟩) (r.2.2.getD 0 0)
      let (pullBlocks, pullTotal) :=
        Verifier.sideTotal c' pi ab.1 ab.2 r.2.1 1 (sides.getD 1 ⟨[], []⟩) (r.2.2.getD 1 0)
      VerifierProgram.ret ⟨r.2.1, ab.1, ab.2, [pushBlocks, pullBlocks],
        [pushTotal, pullTotal, r.2.2.getD 2 0 + 1]⟩ := by
  simp only [Verifier.busPhase, abProg, VerifierProgram.bind_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind, VerifierProgram.pure_eq]

def circuitAfterAb (c' : Verifier.Circuit) (pi : Digest256) (layout : Verifier.CircuitLayout)
    (hval : c'.validate = true) :
    Set ((((Fin 16 → E) × E) × ∀ i, TheOracle (stubInstance layout.stackLog) i) × Unit) :=
  {p | (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout 0 p.1.1 (stubStack p.1.2))[idx]) =
       (∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout 1 p.1.1 (stubStack p.1.2))[idx]) ∧
       Gkr.RidersZero (Verifier.busDepth c') (circuitRiders c' layout hval) p.1.1 p.1.2}

theorem discount_le_local (b N : ℕ) (hN : N ≤ 2 ^ (b + 3)) :
    (2 : ℝ≥0∞)⁻¹ ^ b * ((N : ℝ≥0∞) / Fintype.card E) ≤ εmsg := by
  have hN' : (N : ℝ≥0∞) ≤ 2 ^ (b + 3) := by exact_mod_cast hN
  rw [LeanVM.Protocol.card_E, εmsg, securityBits, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ b * 2 ^ b = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  calc (2 : ℝ≥0∞)⁻¹ ^ b * ((N : ℝ≥0∞) / 2 ^ 128)
      ≤ (2 : ℝ≥0∞)⁻¹ ^ b * (2 ^ (b + 3) / 2 ^ 128) := by gcongr
    _ = (2 : ℝ≥0∞)⁻¹ ^ b * 2 ^ b * (2 ^ 3 / 2 ^ 128) := by rw [pow_add, mul_div_assoc, mul_assoc]
    _ = 2 ^ 3 / 2 ^ 128 := by rw [h2, one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ ^ 125 := by
        rw [show (2 : ℝ≥0∞) ^ 128 = 2 ^ 3 * 2 ^ 125 by rw [← pow_add],
          ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp),
          mul_comm ((2 : ℝ≥0∞) ^ 3)⁻¹, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),
          mul_one, ENNReal.inv_pow]

theorem div_card_lt_one_local {N : ℕ} (hN : N ≤ 2 ^ 127) :
    (N : ℝ≥0∞) / Fintype.card E < 1 := by
  rw [LeanVM.Protocol.card_E, ENNReal.div_lt_iff (by simp) (by simp), one_mul]
  exact_mod_cast lt_of_le_of_lt hN (by norm_num)

theorem roundError_one_four_le : roundError 1 4 ≤ εmsg := by
  have h := discount_le_local 0 4 (by norm_num)
  simp only [pow_zero, one_mul] at h
  rw [roundError, Nat.card_eq_fintype_card, ENNReal.coe_div (by simp [LeanVM.Protocol.card_E]),
    ENNReal.coe_natCast, ENNReal.coe_natCast, Nat.cast_one, one_mul]
  exact h

theorem lambdaError_one_le : lambdaError 1 ≤ εmsg := by
  have h := discount_le_local 0 2 (by norm_num)
  simp only [pow_zero, one_mul] at h
  rw [lambdaError, Nat.card_eq_fintype_card, ENNReal.coe_div (by simp [LeanVM.Protocol.card_E]),
    ENNReal.coe_natCast, ENNReal.coe_natCast, Nat.cast_one, one_mul]
  exact h

theorem interpLead_one_two_le : interpLead 1 2 (lambdaError 1) ≤ εmsg := by
  rw [interpLead_eq, unitError, lambdaError]
  have h := discount_le_local 0 4 (by norm_num)
  simp only [pow_zero, one_mul] at h
  calc ((2 : ℕ) : ℝ≥0∞) * (((1 : ℕ) : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞)⁻¹) +
        ((1 : ℕ) : ℝ≥0∞) * ((((3 - 1 : ℕ) : NNReal) / (Nat.card E : NNReal) : NNReal) : ℝ≥0∞)
      = ((4 : ℕ) : ℝ≥0∞) / Fintype.card E := by
        rw [Nat.card_eq_fintype_card, ENNReal.coe_div (by simp [LeanVM.Protocol.card_E]),
          ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv, div_eq_mul_inv]
        norm_num
        ring
    _ ≤ εmsg := h

/-- Helper step of `gkrLayersSpecT` with arbitrary follower lead `T'`. -/
noncomputable def walkStepSpecT {I : M3Instance} {X : Type} {μ : ℕ}
    (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
    (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
    (cands : Word → Set (∀ i, TheOracle I i)) (data : X) {εmax T' : ℝ≥0∞}
    {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀)
    (he : roundError L₀ 4 ≤ εmax) (hT : interpLead L₀ 2 T' ≤ εmax)
    (n m : ℕ) (h : m + n = μ) (hn : n ≠ 0) (last : Bool) (s : GkrState) :
    Spec (gkrStep (ρOf n) last s) (LayersPre leaves riders cands data n m h s)
      (fun s' ↦ LayersPre leaves riders cands data (n - ρOf n) (m + ρOf n)
        (by have := ρOf_le hn; omega) s') εmax (lambdaError L₀ + 0) T' :=
  Spec.congr (gkrStep_eq_core (ρOf_le_two n) last s).symm <|
  (stepSpec leaves riders cands data (trackOf riders n m h) (T' := T') hfin
    hcard (by have := ρOf_le hn; omega)
    (le_trans (by simpa using roundError_mono L₀ (Nat.pow_le_pow_right (by norm_num)
      (ρOf_le_two n))) he)
    (le_trans (interpLead_mono L₀ (ρOf_le_two n) le_rfl) hT)
    s).mono
    (fun _ hp ↦ by unfold LayersPre at hp; simpa [hn] using hp)
    (fun s' hist hp ↦ layersPre_of_stepPost leaves riders cands data n m h hn s' hist hp)
    le_rfl le_rfl le_rfl

/-- A variant of `BusGkr.gkrLayersSpec` that threads an arbitrary follower lead `T` into the last
step's combination challenges. -/
noncomputable def gkrLayersSpecT {I : M3Instance} {X : Type} {μ : ℕ}
    (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
    (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
    (cands : Word → Set (∀ i, TheOracle I i)) (data : X) {εmax T : ℝ≥0∞}
    {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀)
    (he : roundError L₀ 4 ≤ εmax)
    (hTmid : interpLead L₀ 2 (lambdaError L₀) ≤ εmax)
    (hTlast : interpLead L₀ 2 T ≤ εmax) :
    (n m : ℕ) → (h : m + n = μ) → (s : GkrState) →
      Spec (gkrLayers n s) (LayersPre leaves riders cands data n m h s)
        (fun s' ↦ LayersPre leaves riders cands data 0 μ (by simp) s') εmax
        (if n = 0 then T else lambdaError L₀) T
  | 0, m, h, s =>
    (Spec.ret (Post := fun s' ↦ LayersPre leaves riders cands data 0 μ (by simp) s') s).mono
      (fun _ hp ↦ by unfold LayersPre at hp ⊢; simpa using hp) (fun _ _ h ↦ h) le_rfl
      (by simp) le_rfl
  | 1, m, h, s =>
    ((walkStepSpecT leaves riders cands data hfin hcard he hTlast 1 m h one_ne_zero true s).bind'
      fun s' ↦ (gkrLayersSpecT leaves riders cands data hfin hcard he hTmid hTlast 0 (m + 1)
        (by omega) s').mono
        (fun _ hp ↦ layersPre_congr leaves riders cands data (by simp [ρOf]) (by simp [ρOf]) hp)
        (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl
  | n + 2, m, h, s =>
    Spec.ite
      (fun hodd ↦
        have hρ : ρOf (n + 2) = 1 := by simp [ρOf, hodd]
        Spec.congr (by rw [hρ])
          (((walkStepSpecT leaves riders cands data hfin hcard he hTmid (n + 2) m h (by omega)
            false s).bind' fun s' ↦ (gkrLayersSpecT leaves riders cands data hfin hcard he hTmid
              hTlast (n + 1) (m + 1) (by omega) s').mono
              (fun _ hp ↦ layersPre_congr leaves riders cands data (by rw [hρ]; omega) (by rw [hρ]) hp)
              (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).mono
            (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl))
      (fun heven ↦
        have hρ : ρOf (n + 2) = 2 := by
          have : n % 2 = 0 := by omega
          simp [ρOf, this]
        let Tn := if n = 0 then T else lambdaError L₀
        have hTn : interpLead L₀ 2 Tn ≤ εmax := by
          by_cases hn0 : n = 0
          · simpa [Tn, hn0] using hTlast
          · simpa [Tn, hn0] using hTmid
        Spec.congr (by rw [hρ])
          (((walkStepSpecT leaves riders cands data hfin hcard he hTn (n + 2) m h (by omega)
            (decide (n = 0)) s).bind' fun s' ↦ (gkrLayersSpecT leaves riders cands data hfin hcard
              he hTmid hTlast n (m + 2) (by omega) s').mono
              (fun _ hp ↦ layersPre_congr leaves riders cands data (by rw [hρ]; omega) (by rw [hρ]) hp)
              (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
            (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl))

open Classical in
/-- **The bus phase** (`Verifier.busPhase`), for a finite candidate set `S` of at most `1` stack:
from "a stack is committed and no candidate in `S` is `CircuitStackGood`" to `BusPhasePost`,
every group at most `ε` after its grind, with follower lead `T`. -/
noncomputable def busPhaseSpec {c' : Verifier.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} (hval : c'.validate = true)
    {S : Set (Column layout.stackLog)} (hS : S.Finite) (hcard : S.ncard ≤ 1)
    {ε T : ℝ≥0∞} (hε : εmsg ≤ ε) (hTlast : interpLead 1 2 T ≤ ε) :
    Spec (Verifier.busPhase c' pi)
      (fun h ↦ (∃ W, firstWord h = some W) ∧ ∀ q ∈ S, ¬ CircuitStackGood c' pi layout q)
      (BusPhasePost c' layout S) ε
      (if busGrindingBits (Verifier.busDepth c') = 0 then
        ((2 ^ Verifier.busDepth c' : ℕ) : ℝ≥0∞) / Fintype.card E + 0 else 0) T :=
  let cands := liftCands S
  have hfin : ∀ W, (cands W).Finite := liftCands_finite hS
  have hnc : ∀ W, (cands W).ncard ≤ 1 := fun W ↦ by rw [liftCands_ncard W]; exact hcard
  have hμne : Verifier.busDepth c' ≠ 0 := by have := (busDepth_ge_tableLog hval).2; omega
  have hab_disc : (2 : ℝ≥0∞)⁻¹ ^ busGrindingBits (Verifier.busDepth c') *
      (((2 ^ Verifier.busDepth c' : ℕ) : ℝ≥0∞) / Fintype.card E + 0) ≤ ε := by
    rw [add_zero]
    exact le_trans (grindingBits_discount (2 ^ Verifier.busDepth c')) hε
  have hT_le : T ≤ ε := le_trans (by rw [interpLead_eq]; exact le_add_self) hTlast
  Spec.congr (busPhase_eq c' pi).symm <|
  (Spec.require (Post := fun _ h ↦ Verifier.busDepth c' < 64 ∧ (∃ W, firstWord h = some W) ∧
      ∀ q ∈ S, ¬ CircuitStackGood c' pi layout q)
    (fun _ hp hlt ↦ ⟨hlt, hp⟩)).bind' fun _ ↦
  (Spec.grindP (Post := fun _ h ↦ Verifier.busDepth c' < 64 ∧ (∃ W, firstWord h = some W) ∧
      ∀ q ∈ S, ¬ CircuitStackGood c' pi layout q)
    (busGrindingBits (Verifier.busDepth c'))
    (fun _ ⟨hlt, ⟨W, hW⟩, hbad⟩ ↦ ⟨hlt, ⟨W, firstWord_append hW _⟩, hbad⟩)
    hab_disc).bind' fun _ ↦
  if hlt : Verifier.busDepth c' < 64 then
    have hab_lt : ((2 ^ Verifier.busDepth c' : ℕ) : ℝ≥0∞) / Fintype.card E < 1 :=
      div_card_lt_one_local (Nat.pow_le_pow_right (by decide) (by omega))
    let abSpecLocal : Spec abProg
        (fun h ↦ Verifier.busDepth c' < 64 ∧ (∃ W, firstWord h = some W) ∧
          ∀ q ∈ S, ¬ CircuitStackGood c' pi layout q)
        (fun ab h ↦ ab.1.length = 16 ∧
          HDoom cands (circuitAfterAb c' pi layout hval) (toAlpha ab.1, ab.2) h)
        ε (((2 ^ Verifier.busDepth c' : ℕ) : ℝ≥0∞) / Fintype.card E + 0) 0 :=
      let core : Spec abProg
          (fun h ↦ Verifier.busDepth c' < 64 ∧ (∃ W, firstWord h = some W) ∧
            ∀ q ∈ S, ¬ CircuitStackGood c' pi layout q)
          (fun ab h ↦ HDoom cands (circuitAfterAb c' pi layout hval) (toAlpha ab.1, ab.2) h)
          ε (((2 ^ Verifier.busDepth c' : ℕ) : ℝ≥0∞) / Fintype.card E + 0) 0 :=
        Spec.ofNoMove (fun _ ha ↦ (sampleOnly_abProg.after ha).not_isMove) hab_lt fun h₀ hp ↦ by
          obtain ⟨_, ⟨W, hW⟩, hbad⟩ := hp
          let bad : (Fin 16 → E) × E → Prop := fun ab ↦
            ∃ o ∈ cands W, ((ab, o), ()) ∈ circuitAfterAb c' pi layout hval
          unfold VerifierProgram.escRet abProg
          refine le_trans (retExp_sampleN_bind_le _ h₀ 16 _
            (fun as ↦ (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ b : E, if bad (toAlpha as, b) then 1 else 0)
            (fun as l ↦ ?_) []) ?_
          · show (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ b : E,
                (if HDoom cands (circuitAfterAb c' pi layout hval) (toAlpha as, b)
                  (h₀ ++ (l ++ [Ev.sample b])) then 0 else 1) ≤ _
            gcongr with b
            by_cases h1 : HDoom cands (circuitAfterAb c' pi layout hval) (toAlpha as, b)
                (h₀ ++ (l ++ [Ev.sample b]))
            · simp [h1]
            · have h2 : bad (toAlpha as, b) := by
                by_contra h2
                exact h1 ⟨W, firstWord_append hW _, fun o ho hin ↦ h2 ⟨o, ho, hin⟩⟩
              simp [h1, h2]
          · simp only [toAlpha_ofFn]
            have hcardT : (Fintype.card ((Fin 16 → E) × E) : ℝ≥0∞) =
                (Fintype.card E : ℝ≥0∞) ^ 16 * Fintype.card E := by
              rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; push_cast; ring
            calc ((Fintype.card E : ℝ≥0∞) ^ 16)⁻¹ * ∑ v : Fin 16 → E,
                  (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ b : E, (if bad (v, b) then 1 else 0)
                = (Fintype.card ((Fin 16 → E) × E) : ℝ≥0∞)⁻¹ *
                    ((Finset.univ.filter fun ab ↦ bad ab).card : ℝ≥0∞) := by
                  rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.mul_inv (by simp) (by simp),
                    ← hcardT, ← Fintype.sum_prod_type', Finset.sum_boole]
              _ ≤ (1 : ℕ) * (((2 ^ Verifier.busDepth c' : ℕ) : ℝ≥0∞) / Fintype.card E) :=
                  card_exists_le (hfin W) (hnc W)
                    (fun o ab ↦ ((ab, o), ()) ∈ circuitAfterAb c' pi layout hval)
                    fun o ho ↦ by
                      have hq : stubStack o ∈ S := mem_liftCands_iff.mp ho
                      have ho_eq : o = mkStubOracle (stubStack o) := by
                        funext i; fin_cases i; rfl
                      rw [ho_eq]
                      have hfilt : (Finset.univ.filter fun ab : (Fin 16 → E) × E ↦
                            ((ab, mkStubOracle (stubStack o)), ()) ∈ circuitAfterAb c' pi layout hval) =
                          Finset.univ.filter fun ab : (Fin 16 → E) × E ↦
                            (∏ idx : Fin (2 ^ Verifier.busDepth c'),
                                (sideLeafVec c' pi layout 0 ab (stubStack o))[idx]) =
                              (∏ idx : Fin (2 ^ Verifier.busDepth c'),
                                (sideLeafVec c' pi layout 1 ab (stubStack o))[idx]) ∧
                            Gkr.RidersZero (Verifier.busDepth c') (circuitRiders c' layout hval) ab
                              (mkStubOracle (stubStack o)) := by
                        ext ab
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, circuitAfterAb,
                          Set.mem_ofPred_eq]
                      rw [hfilt]
                      exact busChallenge_escape_le hval (stubStack o) (hbad (stubStack o) hq)
              _ = ((2 ^ Verifier.busDepth c' : ℕ) : ℝ≥0∞) / Fintype.card E := by simp
      let G : ∀ ab : List E × E, Spec (abGuard ab)
          (fun h ↦ HDoom cands (circuitAfterAb c' pi layout hval) (toAlpha ab.1, ab.2) h)
          (fun ab h ↦ ab.1.length = 16 ∧
            HDoom cands (circuitAfterAb c' pi layout hval) (toAlpha ab.1, ab.2) h) ε 0 0 :=
        fun ab ↦ if h16 : ab.1.length = 2 ^ busBits then
          Spec.congr (p := VerifierProgram.ret ab) (by simp [abGuard, h16])
            ((Spec.ret ab).mono (fun _ hp ↦ ⟨h16, hp⟩) (fun _ _ hq ↦ hq) le_rfl le_rfl le_rfl)
        else Spec.congr (p := VerifierProgram.fail) (by simp [abGuard, h16]) Spec.fail
      Spec.congr abProg_bind_guard (core.bind' G)
    abSpecLocal.bind' fun ab ↦
    if hw16 : ab.1.length = 16 then
      let data := (toAlpha ab.1, ab.2)
      let gkrSpecLocal : Spec (verifyGkrGrandProducts (Verifier.busDepth c'))
          (fun h ↦ ab.1.length = 16 ∧ HDoom cands (circuitAfterAb c' pi layout hval) data h)
          (fun r h ↦ r.1 = 0 ∨ (r.2.1.length = Verifier.busDepth c' ∧ r.2.2.length = 3 ∧
            HDoom cands (Gkr.relOut 3 (Verifier.busDepth c') (circuitLeaves c' pi layout)
              (circuitRiders c' layout hval))
              (layerStmtOf data (Verifier.busDepth c') ⟨r.2.2, r.2.1⟩) h))
          ε 0 T :=
        (Spec.readE (Post := fun _ h ↦ HDoom cands (circuitAfterAb c' pi layout hval) data h)
          (fun _ _ ⟨_, hD⟩ ↦ hD.append _) zero_le).bind' fun shared ↦
        (Spec.readE (Post := fun count h ↦ count = 0 ∨
            HDoom cands (Gkr.relIn 3 (Verifier.busDepth c') (circuitLeaves c' pi layout)
              (circuitRiders c' layout hval)) (data, ![shared, shared, count]) h)
          (fun _ count ⟨W, hW, hR⟩ ↦ by
            by_cases hz : count = 0
            · exact .inl hz
            · right
              refine ⟨W, firstWord_append hW _, fun o ho hin ↦ hR o ho ?_⟩
              simp only [Gkr.relIn, Set.mem_ofPred_eq] at hin
              have h0 := hin.2 0
              have h1 := hin.2 1
              simp only [circuitLeaves, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
              exact ⟨h0.symm.trans h1, hin.1⟩)
          (max_le (le_trans (min_le_right _ _) hT_le) (le_trans lambdaError_one_le hε))).bind' fun count ↦
        if hz : count = 0 then
          ((alwaysSpec (T := T) (Post := fun _ _ ↦ True) (fun _ _ ↦ trivial)
            (le_trans (min_le_right _ _) hT_le)).bind' fun (s : GkrState) ↦
            (Spec.ret (count, s.point, s.values)).mono
              (fun _ _ ↦ .inl hz) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
            (fun _ _ ↦ trivial) (fun _ _ h ↦ h) le_rfl (le_max_left _ _) le_rfl
        else
          ((gkrLayersSpecT (circuitLeaves c' pi layout) (circuitRiders c' layout hval) cands data
            hfin hnc (le_trans roundError_one_four_le hε) (le_trans interpLead_one_two_le hε) hTlast
            (Verifier.busDepth c') 0 (by simp) ⟨[shared, shared, count], []⟩).bind' fun s ↦
          (Spec.ret (count, s.point, s.values)).mono
            (fun _ hp ↦ by
              unfold LayersPre at hp
              simp only [↓reduceIte] at hp
              exact .inr hp) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
            (fun _ hp ↦ by
              obtain ⟨W, hW, hR⟩ := hp.resolve_left hz
              unfold LayersPre
              simp only [hμne, ↓reduceIte]
              refine ⟨rfl, rfl, W, hW, fun o ho hin ↦ hR o ho
                ((Gkr.relIn_iff_layerRel_zero 3 (Verifier.busDepth c') (circuitLeaves c' pi layout)
                  (circuitRiders c' layout hval) _ o).mpr ?_)⟩
              have hroot : Gkr.rootStmt 3 (data, ![shared, shared, count]) =
                  layerStmtOf data 0 ⟨[shared, shared, count], []⟩ := by
                simp only [Gkr.rootStmt, layerStmtOf]
                refine Prod.ext rfl (Prod.ext (Vector.ext (n := 0) fun i hi ↦ by omega) ?_)
                funext s; fin_cases s <;> rfl
              rw [hroot]
              exact hin) (fun _ _ h ↦ h) le_rfl (by simp [hμne]) le_rfl
      gkrSpecLocal.bind' fun r ↦
      (Spec.require (Post := fun _ h ↦ r.2.1.length = Verifier.busDepth c' ∧ r.2.2.length = 3 ∧
          HDoom cands (Gkr.relOut 3 (Verifier.busDepth c') (circuitLeaves c' pi layout)
            (circuitRiders c' layout hval))
            (layerStmtOf data (Verifier.busDepth c') ⟨r.2.2, r.2.1⟩) h)
        (fun _ hp hne ↦ hp.resolve_left hne)).bind' fun _ ↦
      (Spec.ret (Verifier.BusResult.mk r.2.1 ab.1 ab.2
        [(Verifier.sideTotal c' pi ab.1 ab.2 r.2.1 0
            ((Verifier.busBlocks c').getD 0 ⟨[], []⟩) (r.2.2.getD 0 0)).1,
         (Verifier.sideTotal c' pi ab.1 ab.2 r.2.1 1
            ((Verifier.busBlocks c').getD 1 ⟨[], []⟩) (r.2.2.getD 1 0)).1]
        [(Verifier.sideTotal c' pi ab.1 ab.2 r.2.1 0
            ((Verifier.busBlocks c').getD 0 ⟨[], []⟩) (r.2.2.getD 0 0)).2,
         (Verifier.sideTotal c' pi ab.1 ab.2 r.2.1 1
            ((Verifier.busBlocks c').getD 1 ⟨[], []⟩) (r.2.2.getD 1 0)).2,
         r.2.2.getD 2 0 + 1])).mono
        (fun _ ⟨hzeta, _, W, _, hR⟩ ↦ by
          refine ⟨hzeta, hw16, rfl, rfl, ?_, fun q hq ⟨hreg, hcons, hforms⟩ ↦ ?_⟩
          · intro side hs block hblock
            have hbf := busSide_facts hval hs
            have h01 : side = 0 ∨ side = 1 := by omega
            have hmem_side : block ∈ (Verifier.sideTotal c' pi ab.1 ab.2 r.2.1 side
                ((Verifier.busBlocks c').getD side ⟨[], []⟩) (r.2.2.getD side 0)).1 := by
              rcases h01 with rfl | rfl <;> simpa using hblock
            simp only [Verifier.sideTotal, List.mem_map] at hmem_side
            obtain ⟨⟨⟨t, f⟩, b⟩, hmem_zip, rfl⟩ := hmem_side
            obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_zip
            simp only [List.length_zipIdx] at hidx
            simp only [List.getElem_zipIdx, zero_add] at hidx_eq
            obtain ⟨htf, rfl⟩ := Prod.mk.inj hidx_eq
            obtain ⟨ht_lt, hfl_mem, _, _⟩ := hbf.2.2.2.1 idx hidx
            generalize hx : ((Verifier.busBlocks c').getD side ⟨[], []⟩).blocks[idx] = x at htf ht_lt hfl_mem
            subst htf
            exact ⟨ht_lt, hfl_mem⟩
          · exact hR (mkStubOracle q) (mem_liftCands_iff.mpr hq)
              (gkrRelOut_of_good hval hw16 hzeta ab.2 q hreg hcons hforms))
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else specOfFalse fun _ hp ↦ hw16 hp.1
  else specOfFalse fun _ hp ↦ hlt hp.1

end LeanCircuitFormal.Protocol
