module

public import LeanCircuitFormal.Protocol.Soundness
public import LeanVM.Protocol.Errors
public import LeanVM.Protocol.EndToEnd.Complete.Gkr
public import LeanVM.Protocol.EndToEnd.Complete.Sizes
public import LeanVM.Protocol.EndToEnd.Complete.Ring
public import LeanVM.Protocol.Keccak.Complete
public import LeanVM.Protocol.Whir.Complete.Opening
import LeanVM.Protocol.Whir.Complete.Levels
import LeanVM.Protocol.Rpm.RpmRelabel
import LeanVM.Protocol.Rpm.RomRelabel

/-!
# Completeness of the leanCircuit SNARK

Proves completeness of `Verifier.verifyCircuitWithIv` and `Verifier.verifyCircuitWith` in both the
random-oracle model and the random-permutation model:

* `PaddingHonest`: a witness fills every user table's padding rows with its committed columns'
  declared padding words;
* `CircuitCompleteScope`: a circuit passes `Circuit.validate`, has `busDepth < 64`, satisfies
  `CircuitInScope`, and has a valid `CircuitLayout.new`;
* `stackOfWitness`: packs a witness `(w.cell, w.keccak)` into a committed stack
  `Column layout.stackLog` matching `CircuitLayout.new (Circuit.ofIr c)`, filling the Keccak
  component's padding rows with zero inputs and zero gates;
* `circuitHonestScript` / `circuitProverStrategy`: the interactive honest prover across all five
  phases (`commitPhase`, `busPhase`, `tablePhase`, `keccakPhase`, `verifyStackedOpeningWith`),
  winning every interactive run with well-shaped commitments (`runI_circuitVerifierProgram`);
* `circuitIv_completenessRom`, `circuit_completenessRom`: ROM completeness with error
  `Q · (1 - 2^-bits · (1 - 2^-64))^fuel`, where `bits = circuitMaxGrind c'` (`≤ 64`, and `≤ 27`
  for all deployed circuits);
* `circuitIv_completenessRpm`, `circuit_completenessRpm`: RPM completeness via
  `Common.keccak256_transfer2`.
-/

@[expose] public section

namespace LeanCircuitFormal.Protocol

open LeanCircuitFormal LeanCircuitFormal.Verifier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete
open LeanVM.Protocol.Ring LeanVM.Prover LeanVM.Rpm
open CompPoly CMlPolynomialEval OracleComp OracleSpec Finset
open scoped ENNReal

/-! ## Scope, honest padding, and stack construction from a witness -/

/-- **Honest padding**: on every padding row (`rows ≤ z < 2^logHeight`) of every user table, every
committed column holds its declared padding word. -/
def PaddingHonest (c : LeanCircuit.Ir.Circuit) (w : Witness) : Prop :=
  ∀ t (ht : t < c.tables.size),
    ∀ z, c.tables[t].rows.toNat ≤ z → z < 2 ^ c.tables[t].logHeight →
    ∀ j (hj : j < c.tables[t].columns.size),
    ∀ pad : UInt64, c.tables[t].columns[j].kind = .committed pad →
      w.cell t z j = word pad

/-- **A circuit is in scope for completeness**: it passes `Circuit.validate`, has `busDepth < 64`,
satisfies `CircuitInScope`, and has a valid stack layout (`CircuitLayout.new`). -/
structure CircuitCompleteScope (c' : Verifier.Circuit) : Prop where
  valid : c'.validate = true
  busDepth_lt : Verifier.busDepth c' < 64
  inScope : CircuitInScope c'
  layout_ok : ∃ layout, Verifier.CircuitLayout.new c' = some layout

/-- The Keccak row placed at row `z` of the Keccak component: the witness's row on active rows, and
zeros on padding rows. -/
def honestKeccakRow (c : LeanCircuit.Ir.Circuit) (w : Witness) (z : ℕ) : KeccakRow :=
  if z < c.keccakRows.toNat then w.keccak z
  else ⟨0, Vector.replicate 25 0, 0, 0⟩

/-- Cell value at stack index `idx` for witness `w` and layout `layout` of `Circuit.ofIr c`. -/
def stackVal (c : LeanCircuit.Ir.Circuit) (layout : Verifier.CircuitLayout) (w : Witness)
    (idx : ℕ) : K :=
  let c' := Verifier.Circuit.ofIr c
  let logSteps := layout.keccakLogSteps
  if layout.keccak.index ≤ idx ∧ idx < layout.keccak.index + 2 ^ (logSteps + 6) then
    let off := idx - layout.keccak.index
    let slot := off / 2 ^ logSteps
    let z := off % 2 ^ logSteps
    let kr := honestKeccakRow c w z
    if slot < 25 then word (Keccak.lane kr.input slot)
    else if slot < 50 then word (Keccak.lane (roundsFrom 0 12 kr.input) (slot - 25))
    else if slot = 50 then kr.req
    else if slot = 51 then kr.wide
    else if slot = 52 then kr.full
    else 0
  else
    let owners := (Verifier.committedColumns c').filter fun (t, _) ↦ t ≠ c'.keccakTable
    match owners.find? fun (t, j) ↦
      match (layout.placements.getD t []).getD j none with
      | some p => decide (p.index ≤ idx ∧ idx < p.index + 2 ^ p.variableCount)
      | none => false with
    | some (t, j) =>
      match (layout.placements.getD t []).getD j none with
      | some p => w.cell t (idx - p.index) j
      | none => 0
    | none => 0

/-- Pack a witness `w` into a committed stack `Column layout.stackLog`. -/
def stackOfWitness (c : LeanCircuit.Ir.Circuit) (layout : Verifier.CircuitLayout)
    (w : Witness) : Column layout.stackLog where
  values := Vector.ofFn fun idx : Fin (2 ^ layout.stackLog) ↦ stackVal c layout w idx.val

private theorem stackOfWitness_getD (c : LeanCircuit.Ir.Circuit) (layout : Verifier.CircuitLayout)
    (w : Witness) {idx : ℕ} (hidx : idx < 2 ^ layout.stackLog) :
    (stackOfWitness c layout w).values.getD idx 0 = stackVal c layout w idx := by
  simp [stackOfWitness, Vector.getD, hidx]

private theorem keccakComponent_committed_cols (ch : LeanCircuit.Ir.KeccakChannels) (rows : ℕ) :
    ((Verifier.keccakComponent ch rows).columns.zipIdx.filter
      (fun (col, _) ↦ col == Verifier.Column.committed)).map (·.2) = [50, 51, 52] := by
  unfold Verifier.keccakComponent
  dsimp only
  have h1 : ∀ (n k : ℕ),
      (((List.range n).map Verifier.Column.keccakIn).zipIdx k).filter
        (fun (col, _) ↦ col == Verifier.Column.committed) = [] := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro k
      rw [List.range_succ, List.map_append, List.zipIdx_append, List.filter_append, ih]
      simp
  have h2 : ∀ (n k : ℕ),
      (((List.range n).map Verifier.Column.keccakOut).zipIdx k).filter
        (fun (col, _) ↦ col == Verifier.Column.committed) = [] := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro k
      rw [List.range_succ, List.map_append, List.zipIdx_append, List.filter_append, ih]
      simp
  rw [List.zipIdx_append, List.zipIdx_append, List.zipIdx_append,
    List.filter_append, List.filter_append, List.filter_append,
    h1 25 0, h2 25 _, List.nil_append, List.nil_append]
  have hlen : (((List.range 25).map Verifier.Column.keccakIn) ++
      ((List.range 25).map Verifier.Column.keccakOut)).length = 50 := by simp
  rw [hlen]
  split_ifs <;> rfl

private theorem committedColumns_keccak_spare (c : LeanCircuit.Ir.Circuit) :
    let c' := Verifier.Circuit.ofIr c
    let k := c'.keccakTable
    let committed := Verifier.committedColumns c'
    let spare := ((committed.filter (·.1 = k)).take Verifier.qkeccakSpare).map (·.2)
    spare = [50, 51, 52] ∧
    (committed.filter fun (t, j) ↦ !(t = k ∧ spare.contains j)) =
      committed.filter fun (t, _) ↦ t ≠ k := by
  intro c' k committed spare
  have hzip : c'.tables.zipIdx = (c.tables.toList.map tableOfIr).zipIdx ++
      [(Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat, k)] := by
    simp [c', k, Verifier.Circuit.ofIr, List.zipIdx_append]
  have hfilt_user : (((c.tables.toList.map tableOfIr).zipIdx.flatMap fun (table, t) ↦
      ((table.columns.zipIdx.filter (fun (col, _) ↦ col == Verifier.Column.committed)).map
        fun (_, j) ↦ (t, j))).filter (·.1 = k)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hx
    obtain ⟨⟨tbl, t⟩, ht, ⟨col, j⟩, _, rfl⟩ := hx
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp ht
    simp only [List.getElem_zipIdx, zero_add] at hie
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hie
    simp only [List.length_zipIdx, List.length_map, Array.length_toList] at hi
    simp only [decide_eq_true_eq, k, c', Verifier.Circuit.ofIr]
    omega
  have hfilt_k : committed.filter (·.1 = k) = [(k, 50), (k, 51), (k, 52)] := by
    unfold committed Verifier.committedColumns
    rw [hzip, List.flatMap_append, List.filter_append]
    change (((c.tables.toList.map tableOfIr).zipIdx.flatMap fun (table, t) ↦
        ((table.columns.zipIdx.filter (fun (col, _) ↦ col == Verifier.Column.committed)).map
          fun (_, j) ↦ (t, j))).filter (·.1 = k)) ++ _ = _
    rw [hfilt_user, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hmap : (((Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat).columns.zipIdx.filter
        (fun (col, _) ↦ col == Verifier.Column.committed)).map fun x ↦ (k, x.2)) =
        [(k, 50), (k, 51), (k, 52)] := by
      have hk := keccakComponent_committed_cols c.keccakChannels c.keccakRows.toNat
      have h1 : (((Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat).columns.zipIdx.filter
          (fun (col, _) ↦ col == Verifier.Column.committed)).map fun x ↦ (k, x.2)) =
          ((((Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat).columns.zipIdx.filter
            (fun (col, _) ↦ col == Verifier.Column.committed)).map (·.2)).map fun j ↦ (k, j)) := by
        rw [List.map_map]; rfl
      rw [h1, hk]; rfl
    change ((((Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat).columns.zipIdx.filter
        (fun (col, _) ↦ col == Verifier.Column.committed)).map fun x ↦ (k, x.2)).filter (·.1 = k)) = _
    rw [hmap]; simp
  have hsp : spare = [50, 51, 52] := by
    dsimp only [spare]
    rw [hfilt_k]
    rfl
  refine ⟨hsp, ?_⟩
  have hmem_k : ∀ x ∈ committed, x.1 = k → x.2 ∈ spare := by
    intro x hx hxk
    have hm : x ∈ committed.filter (·.1 = k) := List.mem_filter.mpr ⟨hx, decide_eq_true hxk⟩
    rw [hfilt_k] at hm
    rw [hsp]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.mem_singleton.mp hm]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine List.filter_congr fun x hx ↦ ?_
  by_cases hxk : x.1 = k
  · have hmem := hmem_k x hx hxk
    simp [hxk, List.contains_eq_mem, hmem]
  · simp [hxk]

private theorem committedColumns_nodup (c' : Verifier.Circuit) :
    (Verifier.committedColumns c').Nodup := by
  have hsub : ∀ (l : List (Verifier.Table × ℕ)), (l.map (·.2)).Nodup →
      (l.flatMap fun (table, t) ↦
        ((table.columns.zipIdx.filter (fun (col, _) ↦ col == Verifier.Column.committed)).map
          fun (_, j) ↦ (t, j))).Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons p rest ih =>
      intro hnd
      rcases p with ⟨tbl, t⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hnd.2, ?_⟩
      · have hnd_j : ((tbl.columns.zipIdx.filter
            (fun (col, _) ↦ col == Verifier.Column.committed)).map (·.2)).Nodup := by
          have h1 : (tbl.columns.zipIdx.map (·.2)).Nodup := by
            have : tbl.columns.zipIdx.map (·.2) = List.range tbl.columns.length := by
              apply List.ext_getElem (by simp)
              intro i hi1 hi2; simp
            rw [this]; exact List.nodup_range
          exact h1.sublist (List.Sublist.map _ (List.filter_sublist))
        have hmap : ((tbl.columns.zipIdx.filter
            (fun (col, _) ↦ col == Verifier.Column.committed)).map fun x ↦ (t, x.2)) =
            (((tbl.columns.zipIdx.filter
              (fun (col, _) ↦ col == Verifier.Column.committed)).map (·.2)).map fun j ↦ (t, j)) := by
          rw [List.map_map]; rfl
        show ((tbl.columns.zipIdx.filter
          (fun (col, _) ↦ col == Verifier.Column.committed)).map fun x ↦ (t, x.2)).Nodup
        rw [hmap]
        exact hnd_j.map fun _ _ h ↦ (Prod.mk.inj h).2
      · intro a ha b hb heq
        subst heq
        simp only [List.mem_map] at ha
        obtain ⟨⟨_, j⟩, _, rfl⟩ := ha
        simp only [List.mem_flatMap, List.mem_map] at hb
        obtain ⟨⟨tbl', t'⟩, ht', ⟨_, j'⟩, _, heq'⟩ := hb
        obtain ⟨rfl, _⟩ := Prod.mk.inj heq'
        exact hnd.1 (List.mem_map.mpr ⟨(tbl', t'), ht', rfl⟩)
  unfold Verifier.committedColumns
  refine hsub c'.tables.zipIdx ?_
  have : c'.tables.zipIdx.map (·.2) = List.range c'.tables.length := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  rw [this]
  exact List.nodup_range

/-- Disjointness of all placements in `CircuitLayout.new (Circuit.ofIr c)`:
`layout.keccak` is disjoint from every user committed placement, and distinct user committed
placements are pairwise disjoint; and the Keccak table's three committed columns sit at spare slots
`50, 51, 52` inside `layout.keccak`. -/
theorem circuitLayout_disjoint {c : LeanCircuit.Ir.Circuit} {layout : Verifier.CircuitLayout}
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout) :
    let c' := Verifier.Circuit.ofIr c
    let owners := (Verifier.committedColumns c').filter fun (t, _) ↦ t ≠ c'.keccakTable
    (∀ p ∈ owners, ∃ pl, (layout.placements.getD p.1 []).getD p.2 none = some pl ∧
      (pl.index + 2 ^ pl.variableCount ≤ layout.keccak.index ∨
       layout.keccak.index + 2 ^ (layout.keccakLogSteps + 6) ≤ pl.index)) ∧
    (∀ p₁ ∈ owners, ∀ p₂ ∈ owners, p₁ ≠ p₂ →
      ∀ pl₁ pl₂, (layout.placements.getD p₁.1 []).getD p₁.2 none = some pl₁ →
        (layout.placements.getD p₂.1 []).getD p₂.2 none = some pl₂ →
        pl₁.index + 2 ^ pl₁.variableCount ≤ pl₂.index ∨
        pl₂.index + 2 ^ pl₂.variableCount ≤ pl₁.index) ∧
    (∀ s < 3,
      (layout.placements.getD c'.keccakTable []).getD (50 + s) none =
        some ⟨layout.keccakLogSteps, layout.keccak.index + (50 + s) * 2 ^ layout.keccakLogSteps⟩) := by
  intro c' owners
  have hsp_eq := committedColumns_keccak_spare c
  unfold Verifier.CircuitLayout.new at hnew
  dsimp only at hnew
  split_ifs at hnew with hk hcap
  · obtain rfl := Option.some.inj hnew
    set k := c'.keccakTable
    set logSteps := (c'.tables.getD k default).logHeight
    set committed := Verifier.committedColumns c'
    set spare := ((committed.filter (·.1 = k)).take Verifier.qkeccakSpare).map (·.2)
    set owners' := committed.filter fun (t, j) ↦ !(t = k ∧ spare.contains j)
    have hown_eq : owners' = owners := hsp_eq.2
    set sizes := (logSteps + Verifier.qkeccakSlotBits) ::
      owners'.map fun (t, _) ↦ (c'.tables.getD t default).logHeight
    set pls : List (List (Option Placement)) := c'.tables.zipIdx.map fun (table, t) ↦
      table.columns.zipIdx.map fun (column, j) ↦
        match owners'.idxOf? (t, j) with
        | some i => some ⟨(c'.tables.getD t default).logHeight, (stackOffsets sizes).1.getD (i + 1) 0⟩
        | none =>
          if t = k then
            match column with
            | .keccakIn l =>
              some ⟨logSteps, (stackOffsets sizes).1.getD 0 0 + l * 2 ^ logSteps⟩
            | .committed =>
              (spare.idxOf? j).map fun slot ↦
                ⟨logSteps, (stackOffsets sizes).1.getD 0 0 + (Verifier.qkeccakSlots + slot) * 2 ^ logSteps⟩
            | _ => none
          else none
    have hsf := (stackOffsets_facts sizes).2
    have hnd : owners'.Nodup := (committedColumns_nodup c').filter _
    have hmem_owner_pl : ∀ (t j : ℕ), (t, j) ∈ owners' →
        ∃ i, ∃ (hi : i < owners'.length), owners'[i] = (t, j) ∧
          (pls.getD t []).getD j none =
            some ⟨(c'.tables.getD t default).logHeight, (stackOffsets sizes).1.getD (i + 1) 0⟩ := by
      intro t j hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      have hidx : owners'.idxOf? (t, j) = some i :=
        List.idxOf?_eq_some_iff.mpr ⟨hi, hget, fun m hm heq ↦
          absurd (List.Nodup.getElem_inj_iff hnd |>.mp (heq.trans hget.symm)) (by omega)⟩
      have hcomm : (t, j) ∈ committed := (List.mem_filter.mp hmem).1
      simp only [committed, Verifier.committedColumns, List.mem_flatMap, List.mem_map,
        List.mem_filter] at hcomm
      obtain ⟨⟨tbl, t'⟩, ht', ⟨col, j'⟩, ⟨hj', _⟩, heq⟩ := hcomm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨it, hit, hite⟩ := List.mem_iff_getElem.mp ht'
      simp only [List.getElem_zipIdx, zero_add] at hite
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hite
      have hit' : it < c'.tables.length := by simpa using hit
      obtain ⟨ij, hij, hije⟩ := List.mem_iff_getElem.mp hj'
      simp only [List.getElem_zipIdx, zero_add] at hije
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hije
      have hij' : ij < c'.tables[it].columns.length := by simpa using hij
      refine ⟨i, hi, hget, ?_⟩
      simp only [pls, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
        List.getElem?_eq_getElem hit', List.getElem?_eq_getElem hij', Option.map_some,
        Option.getD_some, zero_add, hidx]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hp' : p ∈ owners' := hown_eq ▸ hp
      obtain ⟨i, hi, hget, hpl⟩ := hmem_owner_pl p.1 p.2 hp'
      refine ⟨_, hpl, ?_⟩
      have hd := hsf (i + 1) 0 (by simp [sizes, hi]) (by simp [sizes]) (by omega)
      have hs0 : sizes[0]'(by simp [sizes]) = logSteps + 6 := rfl
      have hsi : sizes[i + 1]'(by simp [sizes, hi]) = (c'.tables.getD p.1 default).logHeight := by
        simp [sizes, hget]
      rw [hs0, hsi] at hd
      exact hd
    · intro p₁ hp₁ p₂ hp₂ hne pl₁ pl₂ hpl₁ hpl₂
      obtain ⟨i₁, hi₁, hg₁, hp1⟩ := hmem_owner_pl p₁.1 p₁.2 (hown_eq ▸ hp₁)
      obtain ⟨i₂, hi₂, hg₂, hp2⟩ := hmem_owner_pl p₂.1 p₂.2 (hown_eq ▸ hp₂)
      change (pls.getD p₁.1 []).getD p₁.2 none = some pl₁ at hpl₁
      change (pls.getD p₂.1 []).getD p₂.2 none = some pl₂ at hpl₂
      rw [hp1] at hpl₁; rw [hp2] at hpl₂
      obtain rfl := Option.some.inj hpl₁
      obtain rfl := Option.some.inj hpl₂
      have hne_i : i₁ + 1 ≠ i₂ + 1 := fun h ↦ by
        have hi_eq : i₁ = i₂ := by omega
        subst hi_eq
        exact hne (hg₁.symm.trans hg₂)
      have hd := hsf (i₁ + 1) (i₂ + 1) (by simp [sizes, hi₁]) (by simp [sizes, hi₂]) hne_i
      have hs1 : sizes[i₁ + 1]'(by simp [sizes, hi₁]) = (c'.tables.getD p₁.1 default).logHeight := by
        simp [sizes, hg₁]
      have hs2 : sizes[i₂ + 1]'(by simp [sizes, hi₂]) = (c'.tables.getD p₂.1 default).logHeight := by
        simp [sizes, hg₂]
      rw [hs1, hs2] at hd
      exact hd
    · intro s hs
      have hkt_lt : k < c'.tables.length := by simp [k, c', Verifier.Circuit.ofIr]
      have hkt_eq : c'.tables[k] = Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat := by
        simp [k, c', Verifier.Circuit.ofIr]
      have hcol? : c'.tables[k].columns[50 + s]? = some .committed := by
        rw [hkt_eq]; unfold Verifier.keccakComponent; dsimp only
        have hlen50 : ((List.range 25).map Verifier.Column.keccakIn ++
            (List.range 25).map Verifier.Column.keccakOut).length = 50 := by simp
        rw [List.append_assoc, List.getElem?_append_right (by omega), hlen50,
          Nat.add_sub_cancel_left, List.getElem?_append_left (by simp; omega)]
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> rfl
      have hnot_own : owners'.idxOf? (k, 50 + s) = none := by
        rw [hown_eq, List.idxOf?_eq_none_iff]
        intro hm
        have := (List.mem_filter.mp hm).2
        simp [k] at this
      have hsp_idx : spare.idxOf? (50 + s) = some s := by
        have hsp' : spare = [50, 51, 52] := hsp_eq.1
        rw [hsp']
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> rfl
      change (pls.getD k []).getD (50 + s) none = _
      simp only [pls, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
        List.getElem?_eq_getElem hkt_lt, hcol?, Option.map_some, Option.getD_some, zero_add,
        hnot_own, ↓reduceIte, hsp_idx]
      rfl

/-- Reading `qkCol` on `stackOfWitness` recovers the input state, middle state, and spare slots. -/
theorem qkCol_stackOfWitness {c : LeanCircuit.Ir.Circuit} {layout : Verifier.CircuitLayout}
    (hval : (Verifier.Circuit.ofIr c).validate = true)
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (w : Witness) {slot z : ℕ} (hslot : slot < 64) (hz : z < 2 ^ layout.keccakLogSteps) :
    qkCol layout (stackOfWitness c layout w) (z + 2 ^ layout.keccakLogSteps * slot) =
      let kr := honestKeccakRow c w z
      if slot < 25 then word (Keccak.lane kr.input slot)
      else if slot < 50 then word (Keccak.lane (roundsFrom 0 12 kr.input) (slot - 25))
      else if slot = 50 then kr.req
      else if slot = 51 then kr.wide
      else if slot = 52 then kr.full
      else 0 := by
  have hcl := circuitLayout_valid hval hnew
  have hoff_lt : z + 2 ^ layout.keccakLogSteps * slot < 2 ^ (layout.keccakLogSteps + 6) := by
    rw [pow_add]
    have : 2 ^ layout.keccakLogSteps * (slot + 1) ≤ 2 ^ layout.keccakLogSteps * 64 :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hidx_lt : layout.keccak.index + (z + 2 ^ layout.keccakLogSteps * slot) < 2 ^ layout.stackLog := by
    have hfit := hcl.1.fits
    rw [hcl.2.1] at hfit
    omega
  unfold qkCol readSlice
  rw [stackOfWitness_getD c layout w hidx_lt]
  unfold stackVal
  have hcond : layout.keccak.index ≤ layout.keccak.index + (z + 2 ^ layout.keccakLogSteps * slot) ∧
      layout.keccak.index + (z + 2 ^ layout.keccakLogSteps * slot) <
        layout.keccak.index + 2 ^ (layout.keccakLogSteps + 6) := by omega
  rw [ite_eq_left hcond]
  have hsub : layout.keccak.index + (z + 2 ^ layout.keccakLogSteps * slot) - layout.keccak.index =
      z + 2 ^ layout.keccakLogSteps * slot := Nat.add_sub_cancel_left _ _
  have hdiv : (z + 2 ^ layout.keccakLogSteps * slot) / 2 ^ layout.keccakLogSteps = slot := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hz, zero_add]
  have hmod : (z + 2 ^ layout.keccakLogSteps * slot) % 2 ^ layout.keccakLogSteps = z := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  simp only [hsub, hdiv, hmod]

private theorem lane_word_lane (s : KeccakState) {l : ℕ} (hl : l < 25) :
    K.lane (word (Keccak.lane s l)) = s[l] := by
  have h1 : K.lane (word (Keccak.lane s l)) = Keccak.lane s l := rfl
  rw [h1]
  simp [Keccak.lane, hl]

/-- `KeccakGkr.inState` on segment 0 and segment 1 of `stackOfWitness`. -/
theorem inState_stackOfWitness {c : LeanCircuit.Ir.Circuit} {layout : Verifier.CircuitLayout}
    (hval : (Verifier.Circuit.ofIr c).validate = true)
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (w : Witness) {z : ℕ} (hz : z < 2 ^ layout.keccakLogSteps) :
    KeccakGkr.inState layout.keccakLogSteps (qkCol layout (stackOfWitness c layout w)) 0 z =
      (honestKeccakRow c w z).input ∧
    KeccakGkr.inState layout.keccakLogSteps (qkCol layout (stackOfWitness c layout w)) 1 z =
      roundsFrom 0 12 (honestKeccakRow c w z).input := by
  constructor
  · apply Vector.ext
    intro l hl
    have hq := qkCol_stackOfWitness hval hnew w (slot := l) (by omega) hz
    simp only [hl, ↓reduceIte] at hq
    simp only [KeccakGkr.inState, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add, hq]
    exact lane_word_lane _ hl
  · apply Vector.ext
    intro l hl
    have hq := qkCol_stackOfWitness hval hnew w (slot := 25 + l) (by omega) hz
    simp only [show ¬ (25 + l < 25) by omega, show 25 + l < 50 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left] at hq
    simp only [KeccakGkr.inState, Vector.getElem_ofFn, Nat.mul_one, hq]
    exact lane_word_lane _ hl

/-- `KeccakGkr.RegionValid` holds on `stackOfWitness`. -/
theorem regionValid_stackOfWitness {c : LeanCircuit.Ir.Circuit} {layout : Verifier.CircuitLayout}
    (hval : (Verifier.Circuit.ofIr c).validate = true)
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (w : Witness) :
    KeccakGkr.RegionValid layout.keccakLogSteps (qkCol layout (stackOfWitness c layout w)) := by
  intro z hz
  obtain ⟨h0, h1⟩ := inState_stackOfWitness hval hnew w hz
  rw [h0, h1]

/-- Reading a user table's column off `stackOfWitness` recovers `w.cell t z j`. -/
theorem tableCol_stackOfWitness_user {c : LeanCircuit.Ir.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} {w : Witness}
    (hval : (Verifier.Circuit.ofIr c).validate = true)
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (hsat : Satisfied c pi w)
    {t : ℕ} (ht : t < c.tables.size) {z : ℕ} (hz : z < 2 ^ c.tables[t].logHeight)
    {j : ℕ} (hj : j < c.tables[t].columns.size) :
    tableCol (Verifier.Circuit.ofIr c) layout (stackOfWitness c layout w) t j z = w.cell t z j := by
  set c' := Verifier.Circuit.ofIr c
  have ht' : t < c'.tables.length := by simp [c', Verifier.Circuit.ofIr]; omega
  have ht_eq : c'.tables[t] = tableOfIr c.tables[t] := by
    simp [c', Verifier.Circuit.ofIr, List.getElem_append_left, ht]
  have ht_get : c'.tables.getD t default = tableOfIr c.tables[t] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some, ht_eq]
  have hcl := circuitLayout_valid hval hnew
  have hdisj := circuitLayout_disjoint hnew
  cases hkind : c.tables[t].columns[j].kind with
  | committed pad =>
    have hcol? : (c'.tables.getD t default).column? j = some .committed := by
      rw [ht_get]; simp [Verifier.Table.column?, tableOfIr, List.getElem?_eq_getElem hj, hkind, columnOfIr]
    have hmem_own : (t, j) ∈ (Verifier.committedColumns c').filter (fun (t', _) ↦ t' ≠ c'.keccakTable) := by
      rw [List.mem_filter]
      refine ⟨?_, by simp [c', Verifier.Circuit.ofIr]; omega⟩
      unfold Verifier.committedColumns
      refine List.mem_flatMap.mpr ⟨(c'.tables[t], t),
        List.mem_iff_getElem.mpr ⟨t, by simp [ht'], by simp⟩, ?_⟩
      refine List.mem_map.mpr ⟨(c'.tables[t].columns[j]'(by rw [ht_eq]; simpa [tableOfIr] using hj), j), ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨List.mem_iff_getElem.mpr ⟨j, by rw [ht_eq]; simp [tableOfIr, hj], by simp⟩, ?_⟩
      simp [ht_eq, tableOfIr, hkind, columnOfIr]
    obtain ⟨pl, hpl_eq, hdisj_k⟩ := hdisj.1 (t, j) hmem_own
    have hvp : ValidPlacement pl layout.stackLog ∧ pl.variableCount = c.tables[t].logHeight := by
      have h1 := (hcl.2.2.2.2.2.2 t ht').2 j (by rw [ht_eq]; simpa [tableOfIr] using hj)
      have hcol_e : c'.tables[t].columns[j]'(by rw [ht_eq]; simpa [tableOfIr] using hj) = .committed := by
        simp [ht_eq, tableOfIr, hkind, columnOfIr]
      rw [hcol_e] at h1
      obtain ⟨p', hp', hvp', hvc'⟩ := h1
      rw [hpl_eq] at hp'; obtain rfl := Option.some.inj hp'
      exact ⟨hvp', by rw [hvc', ht_eq]; rfl⟩
    have hidx_lt : pl.index + z < 2 ^ layout.stackLog := by
      have := hvp.1.fits; rw [hvp.2] at this; omega
    unfold tableCol
    rw [hcol?, hpl_eq]
    dsimp only
    unfold readSlice
    rw [stackOfWitness_getD c layout w hidx_lt]
    unfold stackVal
    have hnot_k : ¬ (layout.keccak.index ≤ pl.index + z ∧
        pl.index + z < layout.keccak.index + 2 ^ (layout.keccakLogSteps + 6)) := by
      rw [hvp.2] at hdisj_k; omega
    rw [ite_eq_right hnot_k]
    set owners := (Verifier.committedColumns c').filter (fun (t', _) ↦ t' ≠ c'.keccakTable)
    have hpred : ∀ q ∈ owners,
        (match (layout.placements.getD q.1 []).getD q.2 none with
        | some p => decide (p.index ≤ pl.index + z ∧ pl.index + z < p.index + 2 ^ p.variableCount)
        | none => false) = true ↔ q = (t, j) := by
      intro q hq
      obtain ⟨pq, hpq, _⟩ := hdisj.1 q hq
      rw [hpq, decide_eq_true_eq]
      constructor
      · intro hrange
        by_contra hne
        have hd := hdisj.2.1 q hq (t, j) hmem_own hne pq pl hpq hpl_eq
        rw [hvp.2] at hd
        omega
      · rintro rfl
        rw [hpl_eq] at hpq; obtain rfl := Option.some.inj hpq
        rw [hvp.2]; omega
    have hfind : owners.find? (fun (t', j') ↦
        match (layout.placements.getD t' []).getD j' none with
        | some p => decide (p.index ≤ pl.index + z ∧ pl.index + z < p.index + 2 ^ p.variableCount)
        | none => false) = some (t, j) := by
      have hsome : (owners.find? fun (t', j') ↦
          match (layout.placements.getD t' []).getD j' none with
          | some p => decide (p.index ≤ pl.index + z ∧ pl.index + z < p.index + 2 ^ p.variableCount)
          | none => false).isSome :=
        List.find?_isSome.mpr ⟨(t, j), hmem_own, (hpred (t, j) hmem_own).mpr rfl⟩
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
      have hq_mem := List.mem_of_find?_eq_some hq
      have hq_ok := List.find?_some hq
      have hq_eq : q = (t, j) := (hpred q hq_mem).mp hq_ok
      rwa [hq_eq] at hq
    change (match owners.find? (fun (t', j') ↦
        match (layout.placements.getD t' []).getD j' none with
        | some p => decide (p.index ≤ pl.index + z ∧ pl.index + z < p.index + 2 ^ p.variableCount)
        | none => false) with
      | some (t', j') =>
        match (layout.placements.getD t' []).getD j' none with
        | some p => w.cell t' (pl.index + z - p.index) j'
        | none => 0
      | none => 0) = _
    rw [hfind]; dsimp only at hpl_eq ⊢; rw [hpl_eq]; dsimp only; rw [Nat.add_sub_cancel_left]
  | «structure» s =>
    rw [hsat.structureCols t ht z hz j hj s hkind]
    cases s with
    | separable terms =>
      have hcol? : (c'.tables.getD t default).column? j =
          some (.structure ⟨terms.toList.map fun u ↦ ⟨u.coeff, u.factors.toList⟩, none⟩) := by
        rw [ht_get]; simp [Verifier.Table.column?, tableOfIr, List.getElem?_eq_getElem hj, hkind, columnOfIr]
      unfold tableCol; rw [hcol?]
      exact vStructureEval_ofIr_separable terms z
    | registered values =>
      have hcol? : (c'.tables.getD t default).column? j =
          some (.structure ⟨[], some values.toList⟩) := by
        rw [ht_get]; simp [Verifier.Table.column?, tableOfIr, List.getElem?_eq_getElem hj, hkind, columnOfIr]
      unfold tableCol; rw [hcol?]
      exact vStructureEval_ofIr_registered values z

/-- Reading columns `50, 51, 52` (`req`, `wide`, `full`) of the Keccak table off `stackOfWitness`. -/
theorem tableCol_stackOfWitness_keccak_meta {c : LeanCircuit.Ir.Circuit}
    {layout : Verifier.CircuitLayout}
    (hval : (Verifier.Circuit.ofIr c).validate = true)
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (w : Witness) {z : ℕ} (hz : z < 2 ^ layout.keccakLogSteps) :
    let c' := Verifier.Circuit.ofIr c
    let kt := c'.keccakTable
    let q := stackOfWitness c layout w
    tableCol c' layout q kt keccakReq z = (honestKeccakRow c w z).req ∧
    tableCol c' layout q kt keccakWide z = (honestKeccakRow c w z).wide ∧
    tableCol c' layout q kt keccakFull z = (honestKeccakRow c w z).full := by
  intro c' kt q
  have hdisj := circuitLayout_disjoint hnew
  have hkt_lt : kt < c'.tables.length := by simp [kt, c', Verifier.Circuit.ofIr]
  have hkt_eq : c'.tables[kt] = Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat := by
    simp [kt, c', Verifier.Circuit.ofIr]
  have hcol_comm : ∀ s < 3, (c'.tables.getD kt default).column? (50 + s) = some .committed := by
    intro s hs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkt_lt, Option.getD_some, hkt_eq]
    unfold Verifier.Table.column? Verifier.keccakComponent
    dsimp only
    have hlen50 : ((List.range 25).map Verifier.Column.keccakIn ++
        (List.range 25).map Verifier.Column.keccakOut).length = 50 := by simp
    rw [List.append_assoc, List.getElem?_append_right (by omega), hlen50, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp; omega)]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> rfl
  have hread : ∀ s < 3, tableCol c' layout q kt (50 + s) z =
      qkCol layout q (z + 2 ^ layout.keccakLogSteps * (50 + s)) := by
    intro s hs
    unfold tableCol
    rw [hcol_comm s hs, hdisj.2.2 s hs]
    unfold readSlice qkCol readSlice
    ring_nf
  have h50 := (hread 0 (by decide)).trans (qkCol_stackOfWitness hval hnew w (slot := 50) (by decide) hz)
  have h51 := (hread 1 (by decide)).trans (qkCol_stackOfWitness hval hnew w (slot := 51) (by decide) hz)
  have h52 := (hread 2 (by decide)).trans (qkCol_stackOfWitness hval hnew w (slot := 52) (by decide) hz)
  simpa [keccakReq, keccakWide, keccakFull] using ⟨h50, h51, h52⟩

/-- On every padding row of every table (including the Keccak table), `stackOfWitness` matches
`vPadRowK` on every column. -/
theorem paddingRow_stackOfWitness {c : LeanCircuit.Ir.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} {w : Witness}
    (hval : (Verifier.Circuit.ofIr c).validate = true)
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (hsat : Satisfied c pi w) (hpad : PaddingHonest c w) :
    let c' := Verifier.Circuit.ofIr c
    let q := stackOfWitness c layout w
    ∀ t (ht : t < c'.tables.length),
      ∀ z, c'.tables[t].rows ≤ z → z < 2 ^ c'.tables[t].logHeight →
      ∀ j < c'.tables[t].width,
        tableCol c' layout q t j z = vPadRowK c'.tables[t] z j := by
  intro c' q t ht z hz_ge hz_lt j hj
  have htlen : c'.tables.length = c.tables.size + 1 := by simp [c', Verifier.Circuit.ofIr]
  by_cases htu : t < c.tables.size
  · have ht_eq : c'.tables[t] = tableOfIr c.tables[t] := by
      simp [c', Verifier.Circuit.ofIr, List.getElem_append_left, htu]
    have hj' : j < c.tables[t].columns.size := by rw [ht_eq] at hj; simpa [Verifier.Table.width, tableOfIr] using hj
    have hz_ge' : c.tables[t].rows.toNat ≤ z := by rw [ht_eq] at hz_ge; exact hz_ge
    have hz_lt' : z < 2 ^ c.tables[t].logHeight := by rw [ht_eq] at hz_lt; exact hz_lt
    rw [tableCol_stackOfWitness_user hval hnew hsat htu hz_lt' hj', ht_eq]
    cases hkind : c.tables[t].columns[j].kind with
    | committed pad =>
      rw [hpad t htu z hz_ge' hz_lt' j hj' pad hkind]
      unfold vPadRowK
      have hcol? : (tableOfIr c.tables[t]).column? j = some .committed := by
        simp [Verifier.Table.column?, tableOfIr, List.getElem?_eq_getElem hj', hkind, columnOfIr]
      rw [hcol?]
      simp [tableOfIr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', hkind, columnOfIr]
    | «structure» s =>
      rw [hsat.structureCols t htu z hz_lt' j hj' s hkind]
      cases s with
      | separable terms =>
        have hcol? : (tableOfIr c.tables[t]).column? j =
            some (.structure ⟨terms.toList.map fun u ↦ ⟨u.coeff, u.factors.toList⟩, none⟩) := by
          simp [Verifier.Table.column?, tableOfIr, List.getElem?_eq_getElem hj', hkind, columnOfIr]
        simp only [vPadRowK, hcol?]
        exact (vStructureEval_ofIr_separable terms z).symm
      | registered values =>
        have hcol? : (tableOfIr c.tables[t]).column? j =
            some (.structure ⟨[], some values.toList⟩) := by
          simp [Verifier.Table.column?, tableOfIr, List.getElem?_eq_getElem hj', hkind, columnOfIr]
        simp only [vPadRowK, hcol?]
        exact (vStructureEval_ofIr_registered values z).symm
  · have htk : t = c'.keccakTable := by simp [c', Verifier.Circuit.ofIr]; omega
    subst htk
    have hkt_eq : c'.tables[c'.keccakTable] =
        Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat := by
      simp [c', Verifier.Circuit.ofIr]
    have hcl := circuitLayout_valid hval hnew
    have hlog : layout.keccakLogSteps = c'.tables[c'.keccakTable].logHeight := by
      rw [hcl.2.2.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    have hz' : z < 2 ^ layout.keccakLogSteps := hlog ▸ hz_lt
    have hnot_act : ¬ z < c.keccakRows.toNat := by
      rw [hkt_eq] at hz_ge; change c.keccakRows.toNat ≤ z at hz_ge; omega
    have hkr : honestKeccakRow c w z = ⟨0, Vector.replicate 25 0, 0, 0⟩ := by
      simp [honestKeccakRow, hnot_act]
    have hget : c'.tables.getD c'.keccakTable default = c'.tables[c'.keccakTable] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    by_cases hj25 : j < 25
    · have hcol? : c'.tables[c'.keccakTable].column? j = some (.keccakIn j) := by
        rw [hkt_eq]; simp [Verifier.Table.column?, Verifier.keccakComponent,
          List.getElem?_append_left, hj25]
      have hpad_j : c'.tables[c'.keccakTable].padding.getD j 0 = 0 := by
        rw [hkt_eq]; unfold Verifier.keccakComponent; dsimp only
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate, ite_eq_left hj25, Option.getD_some]
      unfold tableCol vPadRowK
      rw [hget, hcol?, hpad_j]
      dsimp only
      rw [show q = stackOfWitness c layout w from rfl,
        qkCol_stackOfWitness hval hnew w (slot := j) (by omega) hz']
      simp [hj25, hkr, Keccak.lane]
    · by_cases hj50 : j < 50
      · have hcol? : c'.tables[c'.keccakTable].column? j = some (.keccakOut (j - 25)) := by
          rw [hkt_eq]; unfold Verifier.Table.column? Verifier.keccakComponent; dsimp only
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega)]
          simp [show j - 25 < 25 by omega]
        have hpad_j : c'.tables[c'.keccakTable].padding.getD j 0 =
            Keccak.lane (keccakF1600 (Vector.replicate 25 0)) (j - 25) := by
          rw [hkt_eq]; unfold Verifier.keccakComponent; dsimp only
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
          simp [show j - 25 < 25 by omega]
        unfold tableCol vPadRowK
        rw [hget, hcol?, hpad_j]
        dsimp only
        rw [show q = stackOfWitness c layout w from rfl,
          (inState_stackOfWitness hval hnew w hz').2, hkr]
        have hrr : roundsFrom 12 12 (roundsFrom 0 12 (Vector.replicate 25 0)) =
            keccakF1600 (Vector.replicate 25 0) := by
          unfold roundsFrom
          rw [← List.foldl_append]
          have hrc : (keccakRC.drop 0).take 12 ++ (keccakRC.drop 12).take 12 = keccakRC := by
            have hlen : keccakRC.length = 24 := rfl
            rw [List.drop_zero, show (keccakRC.drop 12).take 12 = keccakRC.drop 12 from
              List.take_of_length_le (by simp [hlen]), List.take_append_drop]
          rw [hrc]; rfl
        rw [hrr]; rfl
      · by_cases hj53 : j < 53
        · obtain ⟨h50, h51, h52⟩ := tableCol_stackOfWitness_keccak_meta hval hnew w hz'
          have hpad0 : c'.tables[c'.keccakTable].padding.getD j 0 = 0 := by
            rw [hkt_eq]; unfold Verifier.keccakComponent; dsimp only
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp; omega)]
            have : j - 50 = 0 ∨ j - 50 = 1 ∨ j - 50 = 2 := by omega
            rcases this with h | h | h <;> simp [h]
          have hcol? : c'.tables[c'.keccakTable].column? j = some .committed := by
            rw [hkt_eq]; unfold Verifier.Table.column? Verifier.keccakComponent; dsimp only
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
            have : j - 50 = 0 ∨ j - 50 = 1 ∨ j - 50 = 2 := by omega
            rcases this with h | h | h <;> simp [h]
          rw [vPadRowK, hcol?, hpad0, word_zero]
          rcases (show j = 50 ∨ j = 51 ∨ j = 52 by omega) with rfl | rfl | rfl
          · rw [show (50 : ℕ) = keccakReq from rfl, h50, hkr]
          · rw [show (51 : ℕ) = keccakWide from rfl, h51, hkr]
          · rw [show (52 : ℕ) = keccakFull from rfl, h52, hkr]
        · have hj53' : j = 53 := by
            rw [hkt_eq] at hj; unfold Verifier.Table.width Verifier.keccakComponent at hj
            dsimp only at hj
            split_ifs at hj
            · simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
                List.length_nil] at hj
              omega
            · simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
                List.length_nil] at hj
              omega
          subst hj53'
          have hpadded : c.keccakRows.toNat < 2 ^ c'.tables[c'.keccakTable].logHeight := by
            have hrows_k : c'.tables[c'.keccakTable].rows = c.keccakRows.toNat := by rw [hkt_eq]; rfl
            omega
          have hcol? : c'.tables[c'.keccakTable].column? 53 =
              some (.structure (paddingIndicator c.keccakRows.toNat c'.tables[c'.keccakTable].logHeight)) := by
            rw [hkt_eq]; unfold Verifier.Table.column? Verifier.keccakComponent; dsimp only
            have hdec : decide (c.keccakRows.toNat < 2 ^ max (log2Ceil c.keccakRows.toNat) keccakMinStepsLog) = true := by
              rw [decide_eq_true_eq]; rw [hkt_eq] at hpadded; exact hpadded
            rw [ite_eq_left hdec, List.getElem?_append_right (by simp)]
            simp
          unfold tableCol vPadRowK
          rw [hget, hcol?]

private theorem tableFlushes_congr_witness {c : LeanCircuit.Ir.Circuit} {w₁ w₂ : Witness}
    (hval : (Verifier.Circuit.ofIr c).validate = true)
    (hcell : ∀ t (ht : t < c.tables.size) z, z < 2 ^ c.tables[t].logHeight →
      ∀ j, j < c.tables[t].columns.size → w₁.cell t z j = w₂.cell t z j)
    (dir : LeanCircuit.Ir.Direction) :
    tableFlushes dir c w₁ = tableFlushes dir c w₂ := by
  have hwf_all : ∀ t (ht : t < (Verifier.Circuit.ofIr c).tables.length),
      (Verifier.Circuit.ofIr c).tables[t].wellFormed (t == (Verifier.Circuit.ofIr c).keccakTable) = true := by
    intro t ht
    have hval' := hval; simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
    have hmem : ((Verifier.Circuit.ofIr c).tables[t], t) ∈ (Verifier.Circuit.ofIr c).tables.zipIdx :=
      List.mem_iff_getElem.mpr ⟨t, by simp [ht], by simp⟩
    exact List.all_eq_true.mp hval'.1.1 _ hmem
  unfold tableFlushes
  refine List.flatMap_congr fun t ht_mem ↦ ?_
  have ht : t < c.tables.size := List.mem_range.mp ht_mem
  have ht' : t < (Verifier.Circuit.ofIr c).tables.length := by simp [Verifier.Circuit.ofIr]; omega
  have hteq : (Verifier.Circuit.ofIr c).tables[t] = tableOfIr c.tables[t] := by
    simp [Verifier.Circuit.ofIr, List.getElem_append_left, ht]
  have hwf := hwf_all t ht'
  have hrows_le : c.tables[t].rows.toNat ≤ 2 ^ c.tables[t].logHeight := by
    simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rw [hteq] at hwf; exact hwf.1.1.1.1.2
  have hbang : c.tables[t]! = c.tables[t] := by simp [ht]
  rw [hbang]
  refine List.flatMap_congr fun z hz_mem ↦ ?_
  have hz : z < 2 ^ c.tables[t].logHeight := lt_of_lt_of_le (List.mem_range.mp hz_mem) hrows_le
  unfold rowFlushes
  refine List.filterMap_congr fun f hf_mem ↦ ?_
  have hf_in : f ∈ c.tables[t].flushes.toList := (List.mem_filter.mp hf_mem).1
  have hfok : (Verifier.Circuit.ofIr c).tables[t].flushOk
      ⟨f.direction, f.coords.toList.map exprOfIr, f.gate, f.label⟩ = true := by
    simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf
    exact List.all_eq_true.mp hwf.2 _ (hteq ▸ List.mem_map_of_mem hf_in)
  simp only [Verifier.Table.flushOk, Bool.and_eq_true] at hfok
  have hgate_eq : f.gate.all (fun g ↦ decide (w₁.cell t z g = 1)) =
      f.gate.all (fun g ↦ decide (w₂.cell t z g = 1)) := by
    cases hg : f.gate with
    | none => rfl
    | some g =>
      simp only [hg, Option.all_some, Bool.and_eq_true] at hfok ⊢
      have hgb := hfok.2.1
      unfold Verifier.Table.gateBoolean Verifier.Table.column? at hgb
      have hglt : g < (Verifier.Circuit.ofIr c).tables[t].width := by
        by_contra hge
        rw [List.getElem?_eq_none (by unfold Verifier.Table.width at hge; omega)] at hgb
        simp at hgb
      have hglt' : g < c.tables[t].columns.size := by rw [hteq] at hglt; simpa [Verifier.Table.width, tableOfIr] using hglt
      rw [hcell t ht z hz g hglt']
  rw [hgate_eq]
  by_cases hcond : f.gate.all (fun g ↦ decide (w₂.cell t z g = 1)) = true
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    refine congrArg (fun l ↦ some (tupleOf l)) (List.map_congr_left fun e he ↦ ?_)
    apply ofK_inj
    rw [← exprOfIr_eval, ← exprOfIr_eval]
    have hin : (Verifier.Circuit.ofIr c).tables[t].inRange (exprOfIr e) = true :=
      List.all_eq_true.mp hfok.1.2 _ (List.mem_map_of_mem he)
    exact expr_eval_eq_of_inRange hin fun j hj ↦ by
      have hj' : j < c.tables[t].columns.size := by rw [hteq] at hj; simpa [Verifier.Table.width, tableOfIr] using hj
      rw [hcell t ht z hz j hj']
  · rw [ite_eq_right hcond, ite_eq_right hcond]

private theorem busBalanced_stackOfWitness {c : LeanCircuit.Ir.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} {w : Witness}
    (hval : (Verifier.Circuit.ofIr c).validate = true)
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (hsat : Satisfied c pi w) :
    (activeSideTuples (Verifier.Circuit.ofIr c) pi layout (stackOfWitness c layout w) .push :
      Multiset (Vector K 16)) =
    (activeSideTuples (Verifier.Circuit.ofIr c) pi layout (stackOfWitness c layout w) .pull :
      Multiset (Vector K 16)) := by
  have hcl := circuitLayout_valid hval hnew
  have hreg := regionValid_stackOfWitness hval hnew w
  have hwf_all : ∀ t (ht : t < (Verifier.Circuit.ofIr c).tables.length),
      (Verifier.Circuit.ofIr c).tables[t].wellFormed (t == (Verifier.Circuit.ofIr c).keccakTable) = true := by
    intro t ht
    have hval' := hval; simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
    have hmem : ((Verifier.Circuit.ofIr c).tables[t], t) ∈ (Verifier.Circuit.ofIr c).tables.zipIdx :=
      List.mem_iff_getElem.mpr ⟨t, by simp [ht], by simp⟩
    exact List.all_eq_true.mp hval'.1.1 _ hmem
  have hvec_inj : Function.Injective vecToTuple := by
    intro u v h; apply Vector.ext; intro i hi; exact congrFun h ⟨i, hi⟩
  apply Multiset.map_injective hvec_inj
  obtain ⟨hpush_eq, hpull_eq⟩ := activeSideTuples_map_eq_pushes_pulls hval hnew hreg (publicInput := pi)
  change ((activeSideTuples (Verifier.Circuit.ofIr c) pi layout (stackOfWitness c layout w) .push).map vecToTuple : Multiset Tuple) =
    ((activeSideTuples (Verifier.Circuit.ofIr c) pi layout (stackOfWitness c layout w) .pull).map vecToTuple : Multiset Tuple)
  rw [hpush_eq, hpull_eq]
  have htf : ∀ dir, tableFlushes dir c (witnessOfStack c layout (stackOfWitness c layout w)) =
      tableFlushes dir c w := fun dir ↦
    tableFlushes_congr_witness (w₁ := witnessOfStack c layout (stackOfWitness c layout w)) (w₂ := w)
      hval (fun t ht z hz j hj ↦ tableCol_stackOfWitness_user hval hnew hsat ht hz hj) dir
  have hkf : keccakFlushes c (witnessOfStack c layout (stackOfWitness c layout w)) =
      keccakFlushes c w := by
    unfold keccakFlushes
    refine List.flatMap_congr fun z hz_mem ↦ ?_
    have hz_act : z < c.keccakRows.toNat := List.mem_range.mp hz_mem
    have hkt_lt : (Verifier.Circuit.ofIr c).keccakTable < (Verifier.Circuit.ofIr c).tables.length := by
      simp [Verifier.Circuit.ofIr]
    have hkt_eq : (Verifier.Circuit.ofIr c).tables[(Verifier.Circuit.ofIr c).keccakTable] =
        Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat := by
      simp [Verifier.Circuit.ofIr]
    have hlog : layout.keccakLogSteps = (Verifier.Circuit.ofIr c).tables[(Verifier.Circuit.ofIr c).keccakTable].logHeight := by
      rw [hcl.2.2.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkt_lt, Option.getD_some]
    have hz_lt : z < 2 ^ layout.keccakLogSteps := by
      have hwf := hwf_all (Verifier.Circuit.ofIr c).keccakTable hkt_lt
      simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      rw [hlog]
      have : (Verifier.Circuit.ofIr c).tables[(Verifier.Circuit.ofIr c).keccakTable].rows = c.keccakRows.toNat := by
        rw [hkt_eq]; rfl
      omega
    have hkr_act : honestKeccakRow c w z = w.keccak z := ite_eq_left hz_act
    obtain ⟨hreq, hwide, hfull⟩ := tableCol_stackOfWitness_keccak_meta hval hnew w hz_lt
    obtain ⟨hin0, _⟩ := inState_stackOfWitness hval hnew w hz_lt
    rw [hkr_act] at hreq hwide hfull hin0
    have hkeq : (witnessOfStack c layout (stackOfWitness c layout w)).keccak z = w.keccak z := by
      have h1 : ((witnessOfStack c layout (stackOfWitness c layout w)).keccak z).req = (w.keccak z).req := hreq
      have h2 : ((witnessOfStack c layout (stackOfWitness c layout w)).keccak z).input = (w.keccak z).input := hin0
      have h3 : ((witnessOfStack c layout (stackOfWitness c layout w)).keccak z).wide = (w.keccak z).wide := hwide
      have h4 : ((witnessOfStack c layout (stackOfWitness c layout w)).keccak z).full = (w.keccak z).full := hfull
      rcases hkw1 : (witnessOfStack c layout (stackOfWitness c layout w)).keccak z with ⟨r1, i1, wi1, f1⟩
      rcases hkw2 : w.keccak z with ⟨r2, i2, wi2, f2⟩
      rw [hkw1, hkw2] at h1 h2 h3 h4
      dsimp only at h1 h2 h3 h4
      subst h1; subst h2; subst h3; subst h4; rfl
    rw [hkeq]
  unfold pushes pulls
  rw [htf .push, htf .pull, hkf]
  exact hsat.balanced

/-- **`stackOfWitness` satisfies `CircuitStackGood`** when `Satisfied c pi w`. -/
theorem circuitStackGood_stackOfWitness {c : LeanCircuit.Ir.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} {w : Witness}
    (hval : (Verifier.Circuit.ofIr c).validate = true)
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (hsat : Satisfied c pi w) :
    CircuitStackGood (Verifier.Circuit.ofIr c) pi layout (stackOfWitness c layout w) := by
  set c' := Verifier.Circuit.ofIr c
  set q := stackOfWitness c layout w
  have hcl := circuitLayout_valid hval hnew
  have hreg := regionValid_stackOfWitness hval hnew w
  have hwf_all : ∀ t (ht : t < c'.tables.length),
      c'.tables[t].wellFormed (t == c'.keccakTable) = true := by
    intro t ht
    have hval' := hval; simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
    have hmem : (c'.tables[t], t) ∈ c'.tables.zipIdx :=
      List.mem_iff_getElem.mpr ⟨t, by simp [ht], by simp⟩
    exact List.all_eq_true.mp hval'.1.1 _ hmem
  have hcons : ∀ t (ht : t < c'.tables.length), ∀ z < 2 ^ c'.tables[t].logHeight,
      ∀ e ∈ c'.tables[t].constraints, e.eval (fun j ↦ ofK (tableCol c' layout q t j z)) = 0 := by
    intro t ht z hz e he
    have hwf_t := hwf_all t ht
    by_cases htu : t < c.tables.size
    · have ht_eq : c'.tables[t] = tableOfIr c.tables[t] := by
        simp [c', Verifier.Circuit.ofIr, List.getElem_append_left, htu]
      have hz' : z < 2 ^ c.tables[t].logHeight := by rw [ht_eq] at hz; exact hz
      rw [ht_eq] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      have hin : c'.tables[t].inRange (exprOfIr e₀) = true := by
        simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf_t
        exact (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hwf_t.1.2 (exprOfIr e₀) (ht_eq ▸ List.mem_map_of_mem he₀)) |>.2
      have hcol_eq : ∀ j < c'.tables[t].width,
          ofK (tableCol c' layout q t j z) = ofK (w.cell t z j) := fun j hj ↦ by
        have hj' : j < c.tables[t].columns.size := by rw [ht_eq] at hj; simpa [Verifier.Table.width, tableOfIr] using hj
        rw [tableCol_stackOfWitness_user hval hnew hsat htu hz' hj']
      rw [expr_eval_eq_of_inRange hin hcol_eq, exprOfIr_eval,
        hsat.constraints t htu z hz' e₀ (Array.mem_toList_iff.mp he₀), ofK_zero]
    · have htk : t = c'.keccakTable := by simp [c', Verifier.Circuit.ofIr] at ht ⊢; omega
      subst htk
      have hkt_eq : c'.tables[c'.keccakTable] =
          Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat := by
        simp [c', Verifier.Circuit.ofIr]
      have hlog : layout.keccakLogSteps = c'.tables[c'.keccakTable].logHeight := by
        rw [hcl.2.2.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
      have hz' : z < 2 ^ layout.keccakLogSteps := hlog ▸ hz
      obtain ⟨_, hwide, hfull⟩ := tableCol_stackOfWitness_keccak_meta hval hnew w hz'
      have hbits : ((honestKeccakRow c w z).wide = 0 ∨ (honestKeccakRow c w z).wide = 1) ∧
          ((honestKeccakRow c w z).full = 0 ∨ (honestKeccakRow c w z).full = 1) := by
        unfold honestKeccakRow
        split_ifs with hact
        · exact hsat.keccakGates z hact
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
      rw [hkt_eq] at he
      unfold Verifier.keccakComponent at he
      dsimp only at he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_cons.mp he with rfl | he
        · rw [expr_boolean_eval, hwide]
          rcases hbits.1 with h0 | h1
          · rw [h0, ofK_zero]; simp
          · rw [h1, ofK_one, mul_one, CharTwo.add_self_eq_zero]
        · rw [List.mem_singleton.mp he, expr_boolean_eval, hfull]
          rcases hbits.2 with h0 | h1
          · rw [h0, ofK_zero]; simp
          · rw [h1, ofK_one, mul_one, CharTwo.add_self_eq_zero]
      · split_ifs at he with hpadded
        · have hrows_le : c.keccakRows.toNat ≤ 2 ^ c'.tables[c'.keccakTable].logHeight := by
            simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf_t
            have h1 := hwf_t.1.1.1.1.2
            have h2 : c'.tables[c'.keccakTable].rows = c.keccakRows.toNat := by rw [hkt_eq]; rfl
            omega
          have hcol53 : tableCol c' layout q c'.keccakTable 53 z =
              vStructureEval (paddingIndicator c.keccakRows.toNat c'.tables[c'.keccakTable].logHeight) z := by
            unfold tableCol
            have hget : c'.tables.getD c'.keccakTable default = c'.tables[c'.keccakTable] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
            rw [hget, hkt_eq]
            have hc53 : (Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat).column? 53 =
                some (.structure (paddingIndicator c.keccakRows.toNat
                  (Verifier.keccakComponent c.keccakChannels c.keccakRows.toNat).logHeight)) := by
              unfold Verifier.Table.column? Verifier.keccakComponent; dsimp only
              rw [ite_eq_left hpadded, List.getElem?_append_right (by simp)]
              simp
            rw [hc53]
          have hpad_val := vStructureEval_paddingIndicator hrows_le hz
          rcases List.mem_cons.mp he with rfl | he
          · rw [expr_product_eval, show 2 * 25 + 3 = 53 by decide, hcol53, hwide, hpad_val]
            by_cases hact : z < c.keccakRows.toNat
            · rw [ite_eq_right (by omega : ¬ c.keccakRows.toNat ≤ z), ofK_zero, zero_mul]
            · simp [honestKeccakRow, hact]
          · rw [List.mem_singleton.mp he, expr_product_eval, show 2 * 25 + 3 = 53 by decide,
              hcol53, hfull, hpad_val]
            by_cases hact : z < c.keccakRows.toNat
            · rw [ite_eq_right (by omega : ¬ c.keccakRows.toNat ≤ z), ofK_zero, zero_mul]
            · simp [honestKeccakRow, hact]
        · cases he
  exact ⟨hcons, hreg, busBalanced_stackOfWitness hval hnew hsat⟩

/-- On `stackOfWitness`, when `PaddingHonest c w`, every padding row's `busLeafE` is `1`, so the
push and pull leaf vectors have identical products for every challenge `(α, β)`. -/
theorem sideLeafVec_prod_eq_of_honest {c : LeanCircuit.Ir.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} {w : Witness}
    (hval : (Verifier.Circuit.ofIr c).validate = true)
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (hsat : Satisfied c pi w) (hpad : PaddingHonest c w)
    (ab : (Fin 16 → E) × E) :
    ((sideLeafVec (Verifier.Circuit.ofIr c) pi layout 0 ab (stackOfWitness c layout w)).toList).prod =
      ((sideLeafVec (Verifier.Circuit.ofIr c) pi layout 1 ab (stackOfWitness c layout w)).toList).prod := by
  set c' := Verifier.Circuit.ofIr c
  set q := stackOfWitness c layout w
  have hgood := circuitStackGood_stackOfWitness hval hnew hsat
  have hpr := paddingRow_stackOfWitness hval hnew hsat hpad
  have hside_prod : ∀ side < 2,
      ((sideLeafVec c' pi layout side ab q).toList).prod =
        sideProduct ab.1 ab.2 (activeSideTuples c' pi layout q (sideDir side)) := by
    intro side hs
    have hlist_fin : ((sideLeafVec c' pi layout side ab q).toList).prod =
        ∏ idx : Fin (2 ^ Verifier.busDepth c'), (sideLeafVec c' pi layout side ab q)[idx] := by
      have h1 : (sideLeafVec c' pi layout side ab q).toList =
          (List.range (2 ^ Verifier.busDepth c')).map fun i ↦
            (sideLeafVec c' pi layout side ab q).toList.getD i 0 := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi1, Option.getD_some]
      rw [h1, list_prod_range_eq_finset, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun idx _ ↦ ?_
      have hi : idx.val < (sideLeafVec c' pi layout side ab q).toList.length := by simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rfl
    rw [hlist_fin, prod_sideLeafVec hval hs ab q]
    obtain ⟨_, _, _, hblk, _, _⟩ := busSide_facts hval hs
    set bus := (Verifier.busBlocks c').getD side ⟨[], []⟩
    have hblocks_eq : bus.blocks = c'.tables.zipIdx.flatMap fun (table, t) ↦
        (table.flushes.filter (·.direction = sideDir side)).map fun f ↦ (t, f) := by
      rcases (show side = 0 ∨ side = 1 by omega) with rfl | rfl
      · show ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).blocks = _; rw [busBlocks_getD_0]; rfl
      · show ((Verifier.busBlocks c').getD 1 ⟨[], []⟩).blocks = _; rw [busBlocks_getD_1]; rfl
    have hact_eq : activeSideTuples c' pi layout q (sideDir side) =
        (if side = 0 then [vPublicTuple c' pi] else []) ++
        (List.range bus.blocks.length).flatMap fun b ↦
          let (t, f) := bus.blocks.getD b (0, default)
          let tbl := c'.tables.getD t default
          (List.range tbl.rows).filterMap fun z ↦
            if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
              some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
            else none := by
      unfold activeSideTuples
      have hpub : (if sideDir side = .push then [vPublicTuple c' pi] else []) =
          (if side = 0 then [vPublicTuple c' pi] else []) := by
        by_cases h0 : side = 0 <;> simp [sideDir, h0]
      rw [hpub]; congr 1
      have hflat : ((List.range bus.blocks.length).flatMap fun b ↦
            let (t, f) := bus.blocks.getD b (0, default)
            let tbl := c'.tables.getD t default
            (List.range tbl.rows).filterMap fun z ↦
              if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
                some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
              else none) =
          bus.blocks.flatMap fun (t, f) ↦
            let tbl := c'.tables.getD t default
            (List.range tbl.rows).filterMap fun z ↦
              if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
                some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
              else none := by
        have hr : bus.blocks = (List.range bus.blocks.length).map (fun b ↦ bus.blocks.getD b (0, default)) := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2; simp only [List.length_map, List.length_range] at hi2
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
        conv_rhs => rw [hr]
        rw [List.flatMap_map]
      rw [hflat, hblocks_eq, List.flatMap_assoc]
      refine List.flatMap_congr fun ⟨tbl, t⟩ htmem ↦ ?_
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp htmem
      simp only [List.getElem_zipIdx, zero_add] at hie
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hie
      have hi' : i < c'.tables.length := by simpa using hi
      rw [List.flatMap_map]
      refine List.flatMap_congr fun f _ ↦ ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hblk_prod : ∀ b (hb : b < bus.blocks.length),
        let (t, f) := bus.blocks.getD b (0, default)
        let tbl := c'.tables.getD t default
        (∏ z ∈ Finset.range (2 ^ tbl.logHeight),
          busLeafE tbl f ab (fun j ↦ tableCol c' layout q t j z) z) =
        sideProduct ab.1 ab.2 ((List.range tbl.rows).filterMap fun z ↦
          if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
            some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
          else none : List _) := by
      intro b hb
      have hgb : bus.blocks.getD b (0, default) = bus.blocks[b] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      obtain ⟨ht_lt, hfl_mem, _, _⟩ := hblk b hb
      set t := bus.blocks[b].1
      set f := bus.blocks[b].2
      have htbl_eq : c'.tables.getD t default = c'.tables[t] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt, Option.getD_some]
      have hwf : c'.tables[t].wellFormed (t == c'.keccakTable) = true := by
        have hval' := hval; simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
        have hmem : (c'.tables[t], t) ∈ c'.tables.zipIdx :=
          List.mem_iff_getElem.mpr ⟨t, by simp [ht_lt], by simp⟩
        exact List.all_eq_true.mp hval'.1.1 _ hmem
      have hrows_le : c'.tables[t].rows ≤ 2 ^ c'.tables[t].logHeight := by
        simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
        exact hwf.1.1.1.1.2
      have hfok : c'.tables[t].flushOk f = true := by
        simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf
        exact List.all_eq_true.mp hwf.2 f hfl_mem
      have hstruct : ∀ z j s, c'.tables[t].column? j = some (.structure s) →
          tableCol c' layout q t j z = vStructureEval s z := fun z j s hc ↦ by
        unfold tableCol; rw [htbl_eq, hc]
      have hbool_act : ∀ z < 2 ^ c'.tables[t].logHeight, ∀ g, f.gate = some g →
          tableCol c' layout q t g z = 0 ∨ tableCol c' layout q t g z = 1 := fun z hz g hg ↦ by
        have hfok' := hfok
        simp only [Verifier.Table.flushOk, Bool.and_eq_true, hg, Option.all_some] at hfok'
        exact (gateBoolean_spec hwf hz hfok'.2.1 (hstruct z) (hgood.constraintsHold t ht_lt z hz)).1
      rw [hgb]; dsimp only; rw [htbl_eq]
      have hsplit : 2 ^ c'.tables[t].logHeight =
          c'.tables[t].rows + (2 ^ c'.tables[t].logHeight - c'.tables[t].rows) := by omega
      rw [hsplit, Finset.prod_range_add]
      have hpad_one : (∏ k ∈ Finset.range (2 ^ c'.tables[t].logHeight - c'.tables[t].rows),
          busLeafE c'.tables[t] f ab
            (fun j ↦ tableCol c' layout q t j (c'.tables[t].rows + k))
            (c'.tables[t].rows + k)) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hk' : k < 2 ^ c'.tables[t].logHeight - c'.tables[t].rows := Finset.mem_range.mp hk
        have hz_lt : c'.tables[t].rows + k < 2 ^ c'.tables[t].logHeight := by omega
        have hrow_pad : ∀ j < c'.tables[t].width,
            ofK (tableCol c' layout q t j (c'.tables[t].rows + k)) =
              vPadRow c'.tables[t] (c'.tables[t].rows + k) j := fun j hj ↦ by
          rw [hpr t ht_lt (c'.tables[t].rows + k) (Nat.le_add_right _ _) hz_lt j hj, ofK_vPadRowK]
        unfold busLeafE
        rw [ite_eq_right (by omega : ¬ (c'.tables[t].rows + k < c'.tables[t].rows))]
        have hleaf_eq : Verifier.leaf f (List.ofFn ab.1) ab.2
            (fun j ↦ ofK (tableCol c' layout q t j (c'.tables[t].rows + k))) =
            Verifier.leaf f (List.ofFn ab.1) ab.2 (vPadRow c'.tables[t] (c'.tables[t].rows + k)) :=
          leaf_eq_of_flushOk hfok (List.ofFn ab.1) ab.2 hrow_pad
        rw [hleaf_eq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [hpad_one, mul_one]
      have hlist : ∀ (n : ℕ) (hn : n ≤ c'.tables[t].rows),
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
            simp only [Verifier.Table.flushOk, Bool.and_eq_true, decide_eq_true_eq] at hfok
            exact leaf_eq_of_bool_gate ab.1 ab.2 f hfok.1.1 _ (hbool_act m (by omega))
          rw [hbm]
          split_ifs
          · simp only [sideProduct, ← Multiset.coe_add, Multiset.map_add, Multiset.prod_add,
              Multiset.coe_singleton, Multiset.map_singleton, Multiset.prod_singleton]
          · simp only [sideProduct, List.append_nil, mul_one]
      exact hlist c'.tables[t].rows le_rfl
    have hprod_all : ∀ (n : ℕ) (hn : n ≤ bus.blocks.length),
        (∏ b ∈ Finset.range n,
          let (t, f) := bus.blocks.getD b (0, default)
          ∏ z ∈ Finset.range (2 ^ (c'.tables.getD t default).logHeight),
            busLeafE (c'.tables.getD t default) f ab (fun j ↦ tableCol c' layout q t j z) z) =
        sideProduct ab.1 ab.2 ((List.range n).flatMap (fun b ↦
          let (t, f) := bus.blocks.getD b (0, default)
          let tbl := c'.tables.getD t default
          (List.range tbl.rows).filterMap fun z ↦
            if f.gate.all (fun g ↦ tableCol c' layout q t g z = 1) then
              some (vFlushTuple f (fun j ↦ tableCol c' layout q t j z))
            else none) : List _) := by
      intro n hn
      induction n with
      | zero => simp [sideProduct]
      | succ m ih =>
        have hm := hblk_prod m (by omega)
        have hm' : (let (t, f) := bus.blocks.getD m (0, default)
            ∏ z ∈ Finset.range (2 ^ (c'.tables.getD t default).logHeight),
              busLeafE (c'.tables.getD t default) f ab (fun j ↦ tableCol c' layout q t j z) z) =
            sideProduct ab.1 ab.2 ((List.range (c'.tables.getD (bus.blocks.getD m (0, default)).1 default).rows).filterMap fun z ↦
              if (bus.blocks.getD m (0, default)).2.gate.all (fun g ↦ tableCol c' layout q (bus.blocks.getD m (0, default)).1 g z = 1) then
                some (vFlushTuple (bus.blocks.getD m (0, default)).2 (fun j ↦ tableCol c' layout q (bus.blocks.getD m (0, default)).1 j z))
              else none : List _) := hm
        rw [Finset.prod_range_succ, ih (by omega), hm',
          List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        simp only [sideProduct, ← Multiset.coe_add, Multiset.map_add, Multiset.prod_add]
    rw [hprod_all bus.blocks.length le_rfl, hact_eq]
    split_ifs with h0
    · simp only [sideProduct, List.cons_append, List.nil_append, ← Multiset.cons_coe,
        Multiset.map_cons, Multiset.prod_cons]
    · simp
  rw [hside_prod 0 (by decide), hside_prod 1 (by decide)]
  simp only [sideDir, ↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
  rw [hgood.busBalanced]

/-! ## Honest phase scripts and `Follows` proofs -/

/-- Honest prover for `Verifier.commitPhase`. -/
noncomputable def hCommitPhase (layout : Verifier.CircuitLayout) (ρ : ℕ)
    (q : Column layout.stackLog) : Script (ℕ × StackClaim) :=
  (Script.sendE (eOfNat ρ)).bind fun _ ↦
  (Script.commitS (stackWord layout.stackLog ρ q)).bind fun _ ↦
  (hOod q).bind fun ood ↦
  .ret (ρ, ood)

/-- Honest prover for `Verifier.busPhase`. -/
noncomputable def hBusPhase (c' : Verifier.Circuit) (pi : Digest256)
    (layout : Verifier.CircuitLayout) (q : Column layout.stackLog) : Script Verifier.BusResult :=
  let sides := Verifier.busBlocks c'
  let depth := Verifier.busDepth c'
  (Script.grindBits (Verifier.busGrindingBits depth)).bind fun _ ↦
  (Script.sampleN (2 ^ busBits)).bind fun weights ↦
  Script.sampleE.bind fun beta ↦
  let ab := (toAlpha weights, beta)
  let L₀ := (sideLeafVec c' pi layout 0 ab q).toList
  let L₁ := (sideLeafVec c' pi layout 1 ab q).toList
  let L₂ := List.replicate (2 ^ depth) (1 : E)
  (hGkr depth L₀ L₁ L₂).bind fun (_, zeta, treeValues) ↦
  let (pushBlocks, pushTotal) :=
    Verifier.sideTotal c' pi weights beta zeta 0 (sides.getD 0 ⟨[], []⟩) (treeValues.getD 0 0)
  let (pullBlocks, pullTotal) :=
    Verifier.sideTotal c' pi weights beta zeta 1 (sides.getD 1 ⟨[], []⟩) (treeValues.getD 1 0)
  .ret ⟨zeta, weights, beta, [pushBlocks, pullBlocks],
    [pushTotal, pullTotal, treeValues.getD 2 0 + 1]⟩

/-- What the honest bus phase hands to the table phase. -/
structure CircuitBusGood (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (q : Column layout.stackLog) (bus : Verifier.BusResult) : Prop where
  zeta_len : bus.zeta.length = Verifier.busDepth c'
  weights_len : bus.weights.length = 16
  totals_len : bus.totals.length = 3
  blocks_valid : ∀ side < 2, ∀ block ∈ bus.blocks.getD side [],
    ∃ ht : block.table < c'.tables.length, block.flush ∈ c'.tables[block.table].flushes
  constraintsAtZeta : ConstraintsAtZeta c' layout bus.zeta q
  formsAtZeta : FormsAtZeta c' layout bus q

/-- The honest table-sumcheck running claim after high-to-low challenges `pre`. -/
noncomputable def tableClaimOf (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (bus : Verifier.BusResult) (xi : E) (q : Column layout.stackLog) (pre : List E) : E :=
  let n := tauMax c'
  let rem := n - pre.length
  ∑ y : Fin (2 ^ rem),
    (circuitTableVirtual c' layout bus).summand ((xi, mkStubOracle q), ())
      (vecOf n (boolPoint rem y.val ++ pre.reverse))

/-- The honest per-table column evaluations at `point`. -/
noncomputable def honestTableEvals (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (q : Column layout.stackLog) (point : List E) : List (List E) :=
  c'.tables.zipIdx.map fun (table, t) ↦
    (List.range table.width).map fun j ↦
      evalMle (Vector.ofFn fun z : Fin (2 ^ table.logHeight) ↦ ofK (tableCol c' layout q t j z.val))
        (vecOf table.logHeight (point.take table.logHeight))

/-- Honest script sending each table's evaluation list and returning all of them. -/
noncomputable def hSendTableEvals : List (List E) → Script (List (List E))
  | [] => .ret []
  | ev :: evs =>
    (Script.sendList ev).bind fun _ ↦
    (hSendTableEvals evs).bind fun rest ↦
    .ret (ev :: rest)

/-- Honest prover for `Verifier.tablePhase`. -/
noncomputable def hTablePhase (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (q : Column layout.stackLog) (bus : Verifier.BusResult) :
    Script (List E × List (List E)) :=
  (Script.grindBits (grindingBits (nPowers c' - 1))).bind fun _ ↦
  Script.sampleE.bind fun xi ↦
  (hSumcheck 4 (tableClaimOf c' layout bus xi q) (List.replicate (tauMax c') none) []).bind
    fun (challenges, _) ↦
  let point := challenges.reverse
  (hSendTableEvals (honestTableEvals c' layout q point)).bind fun evaluations ↦
  .ret (point, evaluations)

/-- Honest prover for `Verifier.ringSwitchWith`. -/
def hRingWith (bits : ℕ) (point slices : List E) : Script (E × (List E → E)) :=
  (Script.grindBits bits).bind fun _ ↦
  (Script.sampleN 16).bind fun ch ↦
  .ret (Ring.ringTarget slices (ch.take 8) (ch.drop 8),
    fun rPrime ↦ ringWeight point rPrime (Ring.ringCoefficients (ch.take 8) (ch.drop 8)))

/-- Honest prover for `Verifier.keccakPhase`. -/
noncomputable def hKeccakPhase (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (q : Column layout.stackLog) (point : List E) (evaluations : List (List E)) :
    Script (StackClaim × List StackClaim) :=
  let table := c'.tables.getD c'.keccakTable default
  (KeccakGkr.hKeccak (layout.keccakLogSteps - 4) (qkCol layout q) (point.take table.logHeight)
    (Verifier.outputLanes table (evaluations.getD c'.keccakTable []))).bind
      fun (outputs, inputPoint, slices) ↦
  let qk := layout.keccak
  let outputClaims : List StackClaim := outputs.map fun claim ↦
    (fun x ↦ eqEval (qk.stackPoint claim.point layout.stackLog) x, claim.value)
  (hRingWith (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout)) inputPoint slices).bind
    fun (target, weight) ↦
  .ret ((fun x ↦ qk.eqAbove x * weight (x.take qk.variableCount), target), outputClaims)

/-- **The honest interactive prover script** for `Verifier.circuitVerifierProgram`. -/
noncomputable def circuitHonestScript (c : LeanCircuit.Ir.Circuit) (pi : Digest256)
    (layout : Verifier.CircuitLayout) (ρ : ℕ) (w : Witness) : Script Unit :=
  let c' := Verifier.Circuit.ofIr c
  let q := stackOfWitness c layout w
  (hCommitPhase layout ρ q).bind fun (logInvRate, ood) ↦
  (hBusPhase c' pi layout q).bind fun bus ↦
  (hTablePhase c' layout q bus).bind fun (point, evaluations) ↦
  (hKeccakPhase c' layout q point evaluations).bind fun (ringClaim, outputClaims) ↦
  (honestOpening layout.stackLog logInvRate q
    (ringClaim :: Verifier.columnClaims c' layout point evaluations ++ outputClaims ++ [ood])).bind
    fun _ ↦ .ret ()

/-- **The honest strategy** for `Verifier.circuitVerifierProgram`. -/
noncomputable def circuitProverStrategy (c : LeanCircuit.Ir.Circuit) (pi : Digest256)
    (layout : Verifier.CircuitLayout) (ρ : ℕ) (w : Witness) : Strategy :=
  Strategy.ofScript (circuitHonestScript c pi layout ρ w) 0

private theorem multilinearEval_replicate_one : ∀ (n : ℕ) (pt : List E), pt.length = n →
    multilinearEval (List.replicate (2 ^ n) (1 : E)) pt = 1
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, [], h => by simp at h
  | n + 1, r :: rs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have hfp : ∀ m : ℕ, foldPairs r (List.replicate (2 * m) (1 : E)) = List.replicate m (1 : E) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, List.replicate_succ, List.replicate_succ,
          foldPairs, ih, List.replicate_succ]
        congr 1
        linear_combination CharTwo.add_self_eq_zero r
    change multilinearEval (foldPairs r (List.replicate (2 ^ (n + 1)) (1 : E))) rs = 1
    rw [show 2 ^ (n + 1) = 2 * 2 ^ n by rw [pow_succ, mul_comm], hfp]
    exact multilinearEval_replicate_one n rs h

private theorem vecOf_boolPoint_eq_boolVec (n : ℕ) (y : Fin (2 ^ n)) :
    vecOf n (boolPoint n y.val) = boolVec y := by
  apply Vector.ext
  intro k hk
  have hk' : k < (boolPoint n y.val).length := by rw [Front.length_boolPoint]; exact hk
  simp only [vecOf, Vector.getElem_ofFn, boolVec, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk', Option.getD_some, getElem_boolPoint]

private theorem vecOf_set_eq_boolPoint_cons {n m : ℕ} (hm : m < n) (y : ℕ) (pre : List E)
    (hpre : pre.length = n - (m + 1)) (x : E) :
    (vecOf n (boolPoint m y ++ (0 : E) :: pre)).set m x hm =
      vecOf n (boolPoint m y ++ x :: pre) := by
  apply Vector.ext
  intro k hk
  have hlen0 : (boolPoint m y ++ (0 : E) :: pre).length = n := by
    simp [Front.length_boolPoint, hpre]; omega
  have hlenx : (boolPoint m y ++ x :: pre).length = n := by
    simp [Front.length_boolPoint, hpre]; omega
  by_cases hkm : k = m
  · subst hkm
    rw [Vector.getElem_set_self]
    simp only [vecOf, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hlenx]; exact hk), Option.getD_some]
    rw [List.getElem_append_right (by rw [Front.length_boolPoint])]
    simp [Front.length_boolPoint]
  · rw [Vector.getElem_set_ne hm hk (Ne.symm hkm)]
    simp only [vecOf, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hlen0]; exact hk),
      List.getElem?_eq_getElem (by rw [hlenx]; exact hk), Option.getD_some]
    by_cases hlt : k < m
    · rw [List.getElem_append_left (by rw [Front.length_boolPoint]; exact hlt),
        List.getElem_append_left (by rw [Front.length_boolPoint]; exact hlt)]
    · have hgt : m < k := by omega
      rw [List.getElem_append_right (by rw [Front.length_boolPoint]; omega),
        List.getElem_append_right (by rw [Front.length_boolPoint]; omega)]
      simp only [Front.length_boolPoint]
      obtain ⟨j, hj⟩ : ∃ j, k - m = j + 1 := ⟨k - m - 1, by omega⟩
      simp [hj]

private theorem boolPoint_succ_high (m y : ℕ) (hy : y < 2 ^ m) :
    boolPoint (m + 1) y = boolPoint m y ++ [0] ∧
    boolPoint (m + 1) (y + 2 ^ m) = boolPoint m y ++ [1] := by
  have h0 := boolPoint_add_two_pow_mul m 1 y 0 hy
  have h1 := boolPoint_add_two_pow_mul m 1 y 1 hy
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h0 h1
  have hb0 : boolPoint 1 0 = [0] := by simp [boolPoint]
  have hb1 : boolPoint 1 1 = [1] := by simp [boolPoint]
  rw [hb0] at h0; rw [hb1] at h1
  exact ⟨h0, h1⟩

private theorem tableClaimOf_split (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (bus : Verifier.BusResult) (xi : E) (q : Column layout.stackLog)
    {ext : List E} (hext : ext.length < tauMax c') :
    tableClaimOf c' layout bus xi q (ext ++ [0]) + tableClaimOf c' layout bus xi q (ext ++ [1]) =
      tableClaimOf c' layout bus xi q ext := by
  set n := tauMax c'
  set m := n - (ext.length + 1)
  have hrem0 : n - (ext ++ [0]).length = m := by simp [m]
  have hrem1 : n - (ext ++ [1]).length = m := by simp [m]
  have hrem : n - ext.length = m + 1 := by omega
  let F := (circuitTableVirtual c' layout bus).summand ((xi, mkStubOracle q), ())
  have hL0 : tableClaimOf c' layout bus xi q (ext ++ [0]) =
      ∑ y ∈ Finset.range (2 ^ m), F (vecOf n (boolPoint m y ++ 0 :: ext.reverse)) := by
    unfold tableClaimOf
    have h := Fin.sum_univ_eq_sum_range (n := 2 ^ (n - (ext ++ [0]).length))
      (fun y ↦ F (vecOf n (boolPoint (n - (ext ++ [0]).length) y ++ (ext ++ [0]).reverse)))
    refine h.trans ?_
    rw [hrem0]
    simp
  have hL1 : tableClaimOf c' layout bus xi q (ext ++ [1]) =
      ∑ y ∈ Finset.range (2 ^ m), F (vecOf n (boolPoint m y ++ 1 :: ext.reverse)) := by
    unfold tableClaimOf
    have h := Fin.sum_univ_eq_sum_range (n := 2 ^ (n - (ext ++ [1]).length))
      (fun y ↦ F (vecOf n (boolPoint (n - (ext ++ [1]).length) y ++ (ext ++ [1]).reverse)))
    refine h.trans ?_
    rw [hrem1]
    simp
  have hR : tableClaimOf c' layout bus xi q ext =
      ∑ y ∈ Finset.range (2 ^ (m + 1)), F (vecOf n (boolPoint (m + 1) y ++ ext.reverse)) := by
    unfold tableClaimOf
    have h := Fin.sum_univ_eq_sum_range (n := 2 ^ (n - ext.length))
      (fun y ↦ F (vecOf n (boolPoint (n - ext.length) y ++ ext.reverse)))
    exact h.trans (by rw [hrem])
  rw [hL0, hL1, hR, pow_succ, mul_two, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y hy ↦ ?_) (Finset.sum_congr rfl fun y hy ↦ ?_)
  · have hy' := Finset.mem_range.mp hy
    rw [(boolPoint_succ_high m y hy').1, List.append_assoc, List.singleton_append]
  · have hy' := Finset.mem_range.mp hy
    rw [add_comm (2 ^ m) y, (boolPoint_succ_high m y hy').2, List.append_assoc, List.singleton_append]

private theorem tableClaimOf_polyLE {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {bus : Verifier.BusResult} (hval : c'.validate = true)
    (hblks : ∀ side < 2, ∀ block ∈ bus.blocks.getD side [],
      ∃ ht : block.table < c'.tables.length, block.flush ∈ c'.tables[block.table].flushes)
    (xi : E) (q : Column layout.stackLog) {ext : List E} (hext : ext.length < tauMax c') :
    PolyLE 3 fun x ↦ tableClaimOf c' layout bus xi q (ext ++ [x]) := by
  set n := tauMax c'
  set m := n - (ext.length + 1)
  have hm : m < n := by omega
  have hdeg := circuitTableVirtual_degree (layout := layout) hval hblks ((xi, mkStubOracle q), ())
  let F := (circuitTableVirtual c' layout bus).summand ((xi, mkStubOracle q), ())
  have hterm : ∀ y : Fin (2 ^ m),
      PolyLE 3 fun x ↦ F (vecOf n (boolPoint m y.val ++ x :: ext.reverse)) := by
    intro y
    obtain ⟨p, hp, hev⟩ := hdeg m (vecOf n (boolPoint m y.val ++ (0 : E) :: ext.reverse)) hm
    refine ⟨p, hp, fun x ↦ ?_⟩
    dsimp only
    rw [← vecOf_set_eq_boolPoint_cons hm y.val ext.reverse (by simp [m]; omega) x]
    exact hev x
  refine (PolyLE.sum Finset.univ fun y _ ↦ hterm y).congr fun x ↦ ?_
  unfold tableClaimOf
  have hrem : n - (ext ++ [x]).length = m := by simp [m]
  have h1 := Fin.sum_univ_eq_sum_range (n := 2 ^ m)
    (fun y ↦ F (vecOf n (boolPoint m y ++ x :: ext.reverse)))
  have h2 := Fin.sum_univ_eq_sum_range (n := 2 ^ (n - (ext ++ [x]).length))
    (fun y ↦ F (vecOf n (boolPoint (n - (ext ++ [x]).length) y ++ (ext ++ [x]).reverse)))
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [hrem]
  simp

section PhaseFollows
attribute [local irreducible] Follows

theorem follows_commitPhase {layout : Verifier.CircuitLayout} {ρ : ℕ}
    (hwin : Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (q : Column layout.stackLog) :
    Follows (fun cs' a b ↦ cs' = [stackCommit layout.stackLog ρ q] ∧ a = b ∧
        b.1 = ρ ∧ StackClaim.Holds layout.stackLog b.2 q ∧
        IsMultilinearFn layout.stackLog b.2.1)
      (hCommitPhase layout ρ q) (Verifier.commitPhase layout) [] := by
  have hadm : Whir.Admissible layout.stackLog ρ := ⟨hwin.1, hwin.2, hρ.1, hρ.2⟩
  unfold hCommitPhase Verifier.commitPhase
  simp only [VerifierProgram.bind_eq]
  refine Follows.bind (fun cs₁ _ rate h₁ ↦ ?_) _ _ _ (Follows.sendE_readE (eOfNat ρ) [])
  obtain ⟨rfl, rfl⟩ := h₁
  have h1 : (eOfNat ρ).limb 1 = 0 := eOfNat_limb_one ρ
  have h2 : kToNat ((eOfNat ρ).limb 0) = ρ := kToNat_eOfNat (by omega)
  rw [require_bind_of h1, h2, require_bind_of hρ]
  refine Follows.bind (fun cs₂ _ _ h₂ ↦ ?_) _ _ _ (follows_commitStack hadm q [])
  subst h₂
  refine Follows.bind (fun cs₃ ood ood' h₃ ↦ ?_) _ _ _ (follows_readOod q _)
  obtain ⟨rfl, rfl, hoh, hom⟩ := h₃
  exact Follows.ret_ret ⟨rfl, rfl, rfl, hoh, hom⟩

theorem follows_busPhase {c : LeanCircuit.Ir.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} {w : Witness}
    (hval : (Verifier.Circuit.ofIr c).validate = true)
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (hdepth : Verifier.busDepth (Verifier.Circuit.ofIr c) < 64)
    (hsat : Satisfied c pi w) (hpad : PaddingHonest c w) (cs : Commits) :
    let c' := Verifier.Circuit.ofIr c
    let q := stackOfWitness c layout w
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ CircuitBusGood c' layout q b)
      (hBusPhase c' pi layout q) (Verifier.busPhase c' pi) cs := by
  intro c' q
  have hgood := circuitStackGood_stackOfWitness hval hnew hsat
  unfold hBusPhase Verifier.busPhase
  simp only [VerifierProgram.bind_eq]
  rw [require_bind_of hdepth]
  refine Follows.bind (fun cs₁ _ _ h₁ ↦ ?_) _ _ _ (Follows.grindBits_grindP _ cs)
  subst h₁
  refine Follows.bind (fun cs₂ weights weights' h₂ ↦ ?_) _ _ _ (Follows.sampleN_sampleN cs₁ (2 ^ busBits))
  obtain ⟨rfl, rfl, hwlen⟩ := h₂
  refine Follows.bind (fun cs₃ beta beta' h₃ ↦ ?_) _ _ _ (Follows.sampleE_sampleE cs₂)
  obtain ⟨rfl, rfl⟩ := h₃
  set ab := (toAlpha weights, beta)
  set L₀ := (sideLeafVec c' pi layout 0 ab q).toList
  set L₁ := (sideLeafVec c' pi layout 1 ab q).toList
  set L₂ := List.replicate (2 ^ Verifier.busDepth c') (1 : E)
  have hprod01 : L₀.prod = L₁.prod := sideLeafVec_prod_eq_of_honest hval hnew hsat hpad ab
  have hprod2 : L₂.prod = 1 := List.prod_replicate _ _ |>.trans (one_pow _)
  refine Follows.bind (fun cs₄ r r' h₄ ↦ ?_) _ _ _
    (follows_verifyGkrGrandProducts (Verifier.busDepth c') L₀ L₁ L₂ (by simp [L₀]) (by simp [L₁])
      (by simp [L₂]) hprod01 cs₃)
  obtain ⟨rfl, rfl, hcr, hzeta, hvals⟩ := h₄
  obtain ⟨countRoot, zeta, treeValues⟩ := r
  dsimp only at hcr hzeta hvals
  rw [require_bind_of (by rw [hcr, hprod2]; exact one_ne_zero)]
  refine Follows.ret_ret ⟨rfl, rfl, ?_⟩
  have hw16 : weights.length = 16 := hwlen
  have htv0 : treeValues.getD 0 0 = evalMle (sideLeafVec c' pi layout 0 ab q) (vecOf (Verifier.busDepth c') zeta) := by
    rw [hvals]; simp only [List.getD_cons_zero]
    rw [← multilinearEval_eq_evalMle, toList_vecOf _ hzeta]
  have htv1 : treeValues.getD 1 0 = evalMle (sideLeafVec c' pi layout 1 ab q) (vecOf (Verifier.busDepth c') zeta) := by
    rw [hvals]; simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← multilinearEval_eq_evalMle, toList_vecOf _ hzeta]
  have htv2 : treeValues.getD 2 0 = 1 := by
    rw [hvals]; simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact multilinearEval_replicate_one (Verifier.busDepth c') zeta hzeta
  refine ⟨hzeta, hw16, rfl, ?_, ?_, ?_⟩
  · intro side hs blk hblk
    have hsf := busSide_facts hval hs
    rcases (show side = 0 ∨ side = 1 by omega) with rfl | rfl
    · simp only [List.getD_cons_zero, Verifier.sideTotal, List.mem_map] at hblk
      obtain ⟨⟨⟨t, f⟩, b⟩, hmem, rfl⟩ := hblk
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.getElem_zipIdx, zero_add] at hie
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hie
      have hi' : i < ((Verifier.busBlocks c').getD 0 ⟨[], []⟩).blocks.length := by simpa using hi
      have hbi := hsf.2.2.2.1 i hi'
      rw [h1] at hbi
      exact ⟨hbi.1, hbi.2.1⟩
    · simp only [List.getD_cons_succ, List.getD_cons_zero, Verifier.sideTotal, List.mem_map] at hblk
      obtain ⟨⟨⟨t, f⟩, b⟩, hmem, rfl⟩ := hblk
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.getElem_zipIdx, zero_add] at hie
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hie
      have hi' : i < ((Verifier.busBlocks c').getD 1 ⟨[], []⟩).blocks.length := by simpa using hi
      have hbi := hsf.2.2.2.1 i hi'
      rw [h1] at hbi
      exact ⟨hbi.1, hbi.2.1⟩
  · intro t ht e he
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    rw [hgood.constraintsHold t ht z (Finset.mem_range.mp hz) e he, mul_zero]
  · refine ⟨fun side hs ↦ ?_, ?_⟩
    · rcases (show side = 0 ∨ side = 1 by omega) with rfl | rfl
      · exact (evalMle_sideLeafVec_iff hval (by decide : 0 < 2) hw16 hzeta beta (treeValues.getD 0 0) q).mp htv0.symm
      · exact (evalMle_sideLeafVec_iff hval (by decide : 1 < 2) hw16 hzeta beta (treeValues.getD 1 0) q).mp htv1.symm
    · simp only [List.getD_cons_succ, List.getD_cons_zero, htv2, CharTwo.add_self_eq_zero]

private theorem follows_sendTableEvals : ∀ (ts : List Verifier.Table) (evs : List (List E))
    (_hlen : List.Forall₂ (fun t ev ↦ ev.length = t.width) ts evs) (cs : Commits),
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ b = evs)
      (hSendTableEvals evs) (ts.mapM fun table ↦ VerifierProgram.readScalars table.width) cs
  | [], [], _, cs => Follows.ret_ret ⟨rfl, rfl, rfl⟩
  | t :: ts, ev :: evs, List.Forall₂.cons h1 h2, cs => by
    have hmap : (t :: ts).mapM (fun table ↦ VerifierProgram.readScalars table.width) =
        (VerifierProgram.readScalars t.width).bind fun x ↦
          (ts.mapM fun table ↦ VerifierProgram.readScalars table.width).bind fun xs ↦
            VerifierProgram.ret (x :: xs) := by
      have hloop : ∀ (l : List Verifier.Table) (acc : List (List E)),
          List.mapM.loop (fun table : Verifier.Table ↦ VerifierProgram.readScalars table.width) l acc =
            (List.mapM.loop (fun table : Verifier.Table ↦ VerifierProgram.readScalars table.width) l []).bind
              fun xs ↦ VerifierProgram.ret (acc.reverse ++ xs) := by
        intro l
        induction l with
        | nil => intro acc; simp [List.mapM.loop, Pure.pure, VerifierProgram.ret_bind]
        | cons x xs ih =>
          intro acc
          simp only [List.mapM.loop, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
          refine congrArg (VerifierProgram.bind _) (funext fun b ↦ ?_)
          rw [ih (b :: acc), ih [b], VerifierProgram.bind_assoc]
          congr 1; funext ys
          simp [VerifierProgram.ret_bind, List.append_assoc]
      change List.mapM.loop _ (t :: ts) [] = _
      simp only [List.mapM.loop, VerifierProgram.bind_eq]
      refine congrArg (VerifierProgram.bind _) (funext fun x ↦ ?_)
      rw [hloop ts [x]]; rfl
    rw [hmap, ← h1]
    unfold hSendTableEvals
    refine Follows.bind (fun cs₁ _ x hx ↦ ?_) _ _ _ (Follows.sendList_readN cs ev)
    obtain ⟨rfl, rfl⟩ := hx
    refine Follows.bind (fun cs₂ a b hb ↦ ?_) _ _ _ (follows_sendTableEvals ts evs h2 cs₁)
    obtain ⟨rfl, rfl, rfl⟩ := hb
    exact Follows.ret_ret ⟨rfl, rfl, rfl⟩

theorem follows_tablePhase {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {bus : Verifier.BusResult} {q : Column layout.stackLog}
    (hval : c'.validate = true) (hnew : Verifier.CircuitLayout.new c' = some layout)
    (hreg : KeccakGkr.RegionValid layout.keccakLogSteps (qkCol layout q))
    (hbus : CircuitBusGood c' layout q bus) (cs : Commits) :
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ b.1.length = tauMax c' ∧
        (∀ cl ∈ Verifier.columnClaims c' layout b.1 b.2,
          StackClaim.Holds layout.stackLog cl q ∧ IsMultilinearFn layout.stackLog cl.1) ∧
        outClaimsTrueMid layout.keccakLogSteps (qkCol layout q)
          (b.1.take layout.keccakLogSteps)
          (Verifier.outputLanes (c'.tables.getD c'.keccakTable default)
            (b.2.getD c'.keccakTable [])) ∧
        midAgree layout.keccakLogSteps (qkCol layout q) (b.1.take layout.keccakLogSteps))
      (hTablePhase c' layout q bus) (Verifier.tablePhase c' bus) cs := by
  have hcl := circuitLayout_valid hval hnew
  rw [tablePhase_eq]
  unfold hTablePhase
  refine Follows.bind (fun cs₁ _ _ h₁ ↦ ?_) _ _ _ (Follows.grindBits_grindP _ cs)
  subst h₁
  refine Follows.bind (fun cs₂ xi xi' h₂ ↦ ?_) _ _ _ (Follows.sampleE_sampleE cs₁)
  obtain ⟨rfl, rfl⟩ := h₂
  dsimp only
  have hstart : dot ((powers xi (nPowers c')).drop (nConstraints c')) bus.totals =
      tableClaimOf c' layout bus xi q [] := by
    rw [← powerBatch_claimed_eq_dot c' bus hbus.totals_len xi,
      ← (trueValues_eq_claimed_iff q).mpr ⟨hbus.constraintsAtZeta, hbus.formsAtZeta⟩,
      ← weightedSum_circuitTableVirtual hval hbus.zeta_len hbus.blocks_valid xi q]
    unfold tableClaimOf Sumcheck.weightedSum Sumcheck.unitWeights
    simp only [List.length_nil, Nat.sub_zero, List.reverse_nil, List.append_nil]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcw : cubeWeight (fun _ : Fin (tauMax c') ↦ ((1 : E), (1 : E))) y = 1 := by
      simp [cubeWeight, bitWeight]
    rw [hcw, one_mul, vecOf_boolPoint_eq_boolVec]
  rw [hstart]
  refine Follows.bind (fun cs₃ r r' h₃ ↦ ?_) _ _ _
    (follows_sumcheck 4 (by decide) (tableClaimOf c' layout bus xi q)
      (List.replicate (tauMax c') none) [] cs₂
      (fun ext hext ↦ by
        simp only [List.nil_append, List.length_replicate] at hext ⊢
        exact tableClaimOf_polyLE hval hbus.blocks_valid xi q hext)
      (fun ext hext ↦ by
        simp only [List.length_replicate] at hext
        simp only [List.getElem_replicate, RoundSplit, List.nil_append]
        exact tableClaimOf_split c' layout bus xi q hext))
  obtain ⟨rfl, rfl, hch_len, hclaim_end⟩ := h₃
  obtain ⟨challenges, claim⟩ := r
  simp only [List.length_replicate, List.nil_append] at hch_len hclaim_end
  set point := challenges.reverse
  have hpt_len : point.length = tauMax c' := by simp [point, hch_len]
  have hforall2 : List.Forall₂ (fun t ev ↦ ev.length = t.width) c'.tables
      (honestTableEvals c' layout q point) := by
    have hgen : ∀ (l : List Verifier.Table) (k : ℕ),
        List.Forall₂ (fun t ev ↦ ev.length = t.width) l
          ((l.zipIdx k).map fun (table, t) ↦
            (List.range table.width).map fun j ↦
              evalMle (Vector.ofFn fun z : Fin (2 ^ table.logHeight) ↦ ofK (tableCol c' layout q t j z.val))
                (vecOf table.logHeight (point.take table.logHeight))) := by
      intro l
      induction l with
      | nil => intro _; exact List.Forall₂.nil
      | cons t ts ih =>
        intro k
        simp only [List.zipIdx_cons, List.map_cons]
        exact List.Forall₂.cons (by simp) (ih (k + 1))
    exact hgen c'.tables 0
  refine Follows.bind (fun cs₄ evs evs' h₄ ↦ ?_) _ _ _
    (follows_sendTableEvals c'.tables (honestTableEvals c' layout q point) hforall2 cs₃)
  obtain ⟨rfl, rfl, rfl⟩ := h₄
  have hwf_all : ∀ t (ht : t < c'.tables.length), c'.tables[t].wellFormed (t == c'.keccakTable) = true := by
    intro t ht
    have hval' := hval; simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
    have hmem : (c'.tables[t], t) ∈ c'.tables.zipIdx :=
      List.mem_iff_getElem.mpr ⟨t, by simp [ht], by simp⟩
    exact List.all_eq_true.mp hval'.1.1 _ hmem
  have hev_get : ∀ t (ht : t < c'.tables.length), ∀ j (hj : j < c'.tables[t].width),
      ((honestTableEvals c' layout q point).getD t []).getD j 0 =
        evalMle (Vector.ofFn fun z : Fin (2 ^ c'.tables[t].logHeight) ↦ ofK (tableCol c' layout q t j z.val))
          (vecOf c'.tables[t].logHeight (point.take c'.tables[t].logHeight)) := by
    intro t ht j hj
    unfold honestTableEvals
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem ht, Option.map_some, Option.getD_some, zero_add,
      List.getElem?_range hj]
  have hstruct_ok : Verifier.structuresMatch c' point (honestTableEvals c' layout q point) = true := by
    unfold Verifier.structuresMatch
    rw [List.all_eq_true]
    rintro ⟨tbl, t⟩ htmem
    obtain ⟨it, hit, hite⟩ := List.mem_iff_getElem.mp htmem
    simp only [List.getElem_zipIdx, zero_add] at hite
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hite
    have hit' : it < c'.tables.length := by simpa using hit
    rw [List.all_eq_true]
    rintro ⟨col, j⟩ hjmem
    obtain ⟨ij, hij, hije⟩ := List.mem_iff_getElem.mp hjmem
    simp only [List.getElem_zipIdx, zero_add] at hije
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hije
    have hij' : ij < c'.tables[it].columns.length := by simpa using hij
    cases hcol : c'.tables[it].columns[ij] with
    | committed => rfl
    | keccakIn _ => rfl
    | keccakOut _ => rfl
    | «structure» s =>
      simp only [decide_eq_true_eq]
      have htake : (point.take c'.tables[it].logHeight).length = c'.tables[it].logHeight := by
        rw [List.length_take_of_le (hpt_len ▸ tauMax_ge_tableLog c' hit')]
      rw [hev_get it hit' ij hij', evalMle_vecOf_eq_sum _ htake]
      have hwf := hwf_all it hit'
      have hst_ok : c'.tables[it].structureOk ij s = true := by
        simp only [Verifier.Table.wellFormed, Bool.and_eq_true] at hwf
        have h1 := List.all_eq_true.mp hwf.1.1.1.2 (c'.tables[it].columns[ij], ij)
          (List.mem_iff_getElem.mpr ⟨ij, by simp [hij'], by simp⟩)
        simpa [hcol] using h1
      have hrows_le : c'.tables[it].rows ≤ 2 ^ c'.tables[it].logHeight := by
        simp only [Verifier.Table.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
        exact hwf.1.1.1.1.2
      have hcol_some : c'.tables[it].columns[ij]? = some (.structure s) := by
        rw [List.getElem?_eq_getElem hij', hcol]
      rw [structure_mleWithKernel_eq hst_ok hrows_le hcol_some _ htake]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz' := Finset.mem_range.mp hz
      have hcol? : (c'.tables.getD it default).column? ij = some (.structure s) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hit', Option.getD_some]
        exact hcol_some
      have hgetv : (Vector.ofFn fun z' : Fin (2 ^ c'.tables[it].logHeight) ↦
            ofK (tableCol c' layout q it ij z'.val)).toList.getD z 0 = ofK (vStructureEval s z) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hz']), Option.getD_some]
        simp only [Vector.getElem_toList, Vector.getElem_ofFn, tableCol, hcol?]
      rw [hgetv]
  have hterm_ok : Verifier.tableTerminal c' bus
        ((powers xi (nPowers c')).take (nConstraints c'))
        ((powers xi (nPowers c')).drop (nConstraints c'))
        (tableWeights (c'.tables.map (·.logHeight)) bus.zeta point)
        (honestTableEvals c' layout q point) = claim := by
    rw [tableTerminal_eq_tableFormula hval hbus.blocks_valid xi point hpt_len]
    have hvals_eq : flattenEvals c' (honestTableEvals c' layout q point) =
        (circuitTableVirtual c' layout bus).values ((xi, mkStubOracle q), ()) (vecOf (tauMax c') point) := by
      apply Vector.ext
      intro k hk
      obtain ⟨⟨t, j⟩, htj⟩ := (colPos c').surjective ⟨k, hk⟩
      have hk_eq : k = (colPos c' ⟨t, j⟩).val := (congrArg Fin.val htj).symm
      subst hk_eq
      change (flattenEvals c' (honestTableEvals c' layout q point))[colPos c' ⟨t, j⟩] =
        ((circuitTableVirtual c' layout bus).values ((xi, mkStubOracle q), ())
          (vecOf (tauMax c') point))[colPos c' ⟨t, j⟩]
      rw [flattenEvals_colPos, hev_get t.val t.isLt j.val j.isLt]
      simp only [Sumcheck.Virtual.values, circuitTableVirtual, Fin.getElem_fin, Vector.getElem_ofFn]
      rw [evalMle_colTable]
      congr 1
      apply Vector.ext
      intro i hi
      simp only [getElem_lowCoords _ _ hi, vecOf, Vector.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    rw [hvals_eq, hclaim_end]
    unfold tableClaimOf
    have hsub0 : tauMax c' - challenges.length = 0 := by omega
    have hsum := Fin.sum_univ_eq_sum_range (n := 2 ^ (tauMax c' - challenges.length))
      (fun y ↦ (circuitTableVirtual c' layout bus).summand ((xi, mkStubOracle q), ())
        (vecOf (tauMax c') (boolPoint (tauMax c' - challenges.length) y ++ challenges.reverse)))
    rw [hsum, hsub0]
    simp [boolPoint, point, Sumcheck.Virtual.summand]
    rfl
  rw [require_bind_of hstruct_ok, require_bind_of hterm_ok]
  refine Follows.ret_ret ⟨rfl, rfl, hpt_len, ?_, ?_, ?_⟩
  · intro cl hcl_mem
    unfold Verifier.columnClaims at hcl_mem
    simp only [List.mem_flatMap, List.mem_filterMap] at hcl_mem
    obtain ⟨⟨tbl, t⟩, htmem, ⟨po, j⟩, hjmem, hsome⟩ := hcl_mem
    obtain ⟨it, hit, hite⟩ := List.mem_iff_getElem.mp htmem
    simp only [List.getElem_zipIdx, zero_add] at hite
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hite
    have hit' : it < c'.tables.length := by simpa using hit
    obtain ⟨ij, hij, hije⟩ := List.mem_iff_getElem.mp hjmem
    simp only [List.getElem_zipIdx, zero_add] at hije
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hije
    have hplen := (hcl.2.2.2.2.2.2 it hit').1
    have hij' : ij < c'.tables[it].columns.length := by
      have : ij < (layout.placements.getD it []).length := by simpa using hij
      omega
    cases hpo : (layout.placements.getD it [])[ij]'(by simpa using hij) with
    | none => rw [hpo] at hsome; simp at hsome
    | some p =>
      rw [hpo] at hsome
      simp only [Option.map_some, Option.some.injEq] at hsome
      subst hsome
      have hpo' : (layout.placements.getD it []).getD ij none = some p := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hpo]
      have hvp_read : ValidPlacement p layout.stackLog ∧ p.variableCount = c'.tables[it].logHeight ∧
          ∀ z < 2 ^ c'.tables[it].logHeight, readSlice p q z = tableCol c' layout q it ij z := by
        have hv := (hcl.2.2.2.2.2.2 it hit').2 ij hij'
        cases hcol : c'.tables[it].columns[ij] with
        | committed =>
          rw [hcol] at hv
          obtain ⟨p', hp', hvp', hvc'⟩ := hv
          rw [hpo'] at hp'; obtain rfl := Option.some.inj hp'
          refine ⟨hvp', hvc', fun z _ ↦ ?_⟩
          have hcol? : (c'.tables.getD it default).column? ij = some .committed := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hit', Option.getD_some]
            simp [Verifier.Table.column?, List.getElem?_eq_getElem hij', hcol]
          unfold tableCol; rw [hcol?, hpo']
        | keccakIn l =>
          rw [hcol] at hv
          obtain ⟨htk, _, hp', hvp'⟩ := hv
          rw [hpo'] at hp'; obtain rfl := Option.some.inj hp'
          have hlog_eq : layout.keccakLogSteps = c'.tables[it].logHeight := by
            rw [hcl.2.2.1, ← htk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hit',
              Option.getD_some]
          refine ⟨hvp', hlog_eq, fun z _ ↦ ?_⟩
          have htr := tableCol_keccakIn hval hnew q (z := z) hit' hij' hcol
          rw [hpo'] at htr
          exact htr
        | «structure» s => rw [hcol] at hv; rw [hpo'] at hv; cases hv
        | keccakOut l => rw [hcol] at hv; rw [hpo'] at hv; cases hv
      have htake : (point.take c'.tables[it].logHeight).length = p.variableCount := by
        rw [hvp_read.2.1, List.length_take_of_le (hpt_len ▸ tauMax_ge_tableLog c' hit')]
      constructor
      · rw [stackClaim_placement_iff hvp_read.1 htake]
        have hget_ev : ((honestTableEvals c' layout q point).getD it []).getD ij 0 =
            evalMle (Vector.ofFn fun z : Fin (2 ^ c'.tables[it].logHeight) ↦ ofK (tableCol c' layout q it ij z.val))
              (vecOf c'.tables[it].logHeight (point.take c'.tables[it].logHeight)) :=
          hev_get it hit' ij hij'
        rw [hget_ev, evalMle_vecOf_eq_sum _ (hvp_read.2.1 ▸ htake), hvp_read.2.1]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hz' := Finset.mem_range.mp hz
        rw [hvp_read.2.2 z hz']
        have hgetv : (Vector.ofFn fun z' : Fin (2 ^ c'.tables[it].logHeight) ↦
              ofK (tableCol c' layout q it ij z'.val)).toList.getD z 0 =
            ofK (tableCol c' layout q it ij z) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hz']), Option.getD_some]
          simp
        rw [hgetv]
      · have hml := isMultilinearFn_eqEval (p.stackPoint (point.take c'.tables[it].logHeight) layout.stackLog)
        have hsp_len : (p.stackPoint (point.take c'.tables[it].logHeight) layout.stackLog).length =
            layout.stackLog := by
          rw [stackPoint_aligned, List.length_append, htake, Front.length_boolPoint]
          have := hvp_read.1.v_le; omega
        rwa [hsp_len] at hml
  · have hval' := hval; simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
    cases hk : c'.tables[c'.keccakTable]? with
    | none => rw [hk] at hval'; simp at hval'
    | some kt =>
      rw [hk] at hval'
      have hkt_lt : c'.keccakTable < c'.tables.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
      have hkt_eq : c'.tables[c'.keccakTable] = kt := by
        rw [List.getElem?_eq_getElem hkt_lt] at hk; exact Option.some.inj hk
      have hkt_get : c'.tables.getD c'.keccakTable default = kt := by
        rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
      have hkeq : kt = Verifier.keccakComponent c'.keccakChannels kt.rows := beq_iff_eq.mp hval'.2
      have hlog : layout.keccakLogSteps = kt.logHeight := by rw [hcl.2.2.1, hkt_get]
      have htake : (point.take layout.keccakLogSteps).length = layout.keccakLogSteps := by
        rw [List.length_take_of_le (hpt_len ▸ (keccakLogSteps_le_tauMax hval hnew).1)]
      intro l hl
      rw [hkt_get]
      have hget_out : (Verifier.outputLanes kt ((honestTableEvals c' layout q point).getD c'.keccakTable [])).getD l 0 =
          ((honestTableEvals c' layout q point).getD c'.keccakTable []).getD
            (kt.columns.idxOf (.keccakOut l)) 0 := by
        unfold Verifier.outputLanes
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
        simp
      have hidx_l : kt.columns.idxOf (.keccakOut l) = 25 + l := by
        rw [hkeq]; unfold Verifier.keccakComponent; dsimp only
        have hnot_in : Verifier.Column.keccakOut l ∉ (List.range 25).map Verifier.Column.keccakIn := by
          simp
        have hmem_out : Verifier.Column.keccakOut l ∈ (List.range 25).map Verifier.Column.keccakOut :=
          List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩
        have hidx_out : ((List.range 25).map Verifier.Column.keccakOut).idxOf (.keccakOut l) = l := by
          have hgen : ∀ n, l < n → ((List.range n).map Verifier.Column.keccakOut).idxOf (.keccakOut l) = l := by
            intro n hn
            induction n with
            | zero => omega
            | succ m ih =>
              rw [List.range_succ, List.map_append, List.map_singleton]
              by_cases hlm : l < m
              · rw [List.idxOf_append_of_mem (List.mem_map.mpr ⟨l, List.mem_range.mpr hlm, rfl⟩), ih hlm]
              · have hle : l = m := by omega
                subst hle
                rw [List.idxOf_append_of_notMem (by simp), List.idxOf_cons_self,
                  List.length_map, List.length_range, add_zero]
          exact hgen 25 hl
        rw [List.append_assoc, List.append_assoc, List.idxOf_append_of_notMem hnot_in,
          List.idxOf_append_of_mem hmem_out, hidx_out]
        simp
      have h25_lt : 25 + l < c'.tables[c'.keccakTable].width := by
        rw [hkt_eq, hkeq]; unfold Verifier.Table.width Verifier.keccakComponent; dsimp only
        split_ifs <;> simp <;> omega
      rw [hget_out, hidx_l, hev_get c'.keccakTable hkt_lt (25 + l) h25_lt, hkt_eq, ← hlog,
        evalMle_vecOf_eq_sum _ htake]
      unfold stepMle
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz' := Finset.mem_range.mp hz
      have hcol? : (c'.tables.getD c'.keccakTable default).column? (25 + l) = some (.keccakOut l) := by
        rw [hkt_get, hkeq]; simp [Verifier.Table.column?, Verifier.keccakComponent,
          List.getElem?_append_right, List.getElem?_append_left, hl]
      have hgetv : (Vector.ofFn fun z' : Fin (2 ^ layout.keccakLogSteps) ↦
            ofK (tableCol c' layout q c'.keccakTable (25 + l) z'.val)).toList.getD z 0 =
          ofK (laneWord (roundsFrom 12 12 (KeccakGkr.inState layout.keccakLogSteps (qkCol layout q) 1 z)) l) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hz']), Option.getD_some]
        simp only [Vector.getElem_toList, Vector.getElem_ofFn, tableCol, hcol?]
      rw [hgetv]
  · intro l hl
    unfold stepMle
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    dsimp only
    rw [← hreg z (Finset.mem_range.mp hz)]
    simp [laneWord, Keccak.lane, KeccakGkr.inState, hl]

theorem follows_ringSwitchWith {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (hnew : Verifier.CircuitLayout.new c' = some layout)
    (bits : ℕ) {q : Column layout.stackLog} (r : List E × List E)
    (hr : slicesTrue layout.keccakLogSteps (qkCol layout q) r.1 r.2) (cs : Commits) :
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧
        StackClaim.Holds layout.stackLog (circuitRingClaim layout b) q ∧
        IsMultilinearFn layout.stackLog (circuitRingClaim layout b).1)
      (hRingWith bits r.1 r.2) (Verifier.ringSwitchWith bits r.1 r.2) cs := by
  rw [ringSwitchWith_eq, hRingWith]
  refine Follows.bind (fun cs₀ _ _ h ↦ ?_) _ _ _ (Follows.grindBits_grindP bits cs)
  subst h
  refine Follows.bind (fun cs₁ ch ch' h ↦ ?_) _ _ _ (Follows.sampleN_sampleN cs₀ 16)
  obtain ⟨rfl, rfl, hch⟩ := h
  refine Follows.ret_ret ⟨rfl, rfl, ?_, ?_⟩
  · obtain ⟨hpt, hsv, hsl⟩ := hr
    unfold StackClaim.Holds
    rw [Ring.take_eq_ofFn_fOf hch, Ring.drop_eq_ofFn_gOf hch,
      pair_circuitRingClaim hval hnew q hpt _ _ _]
    have hsvf : r.2 = List.ofFn fun i : Fin 64 ↦ sliceExt layout.keccakLogSteps (qkCol layout q) r.1 i := by
      apply List.ext_getElem (by simp [hsv])
      intro i h1 h2
      have := hsl i (by simpa using h2)
      rw [List.getD_eq_getElem _ _ h1] at this
      rw [this, List.getElem_ofFn]; rfl
    rw [hsvf, Ring.ringTarget_eq]
    rfl
  · exact isMultilinearFn_ringWeight layout.stackLog layout.keccak r.1 _

theorem follows_keccakPhase {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    {q : Column layout.stackLog} {point : List E} {evaluations : List (List E)}
    (hval : c'.validate = true) (hnew : Verifier.CircuitLayout.new c' = some layout)
    (hpt : point.length = tauMax c')
    (hout : outClaimsTrueMid layout.keccakLogSteps (qkCol layout q)
      (point.take layout.keccakLogSteps)
      (Verifier.outputLanes (c'.tables.getD c'.keccakTable default)
        (evaluations.getD c'.keccakTable [])))
    (hmid : midAgree layout.keccakLogSteps (qkCol layout q) (point.take layout.keccakLogSteps))
    (cs : Commits) :
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧
        StackClaim.Holds layout.stackLog b.1 q ∧ IsMultilinearFn layout.stackLog b.1.1 ∧
        b.2.length = 1 ∧
        ∀ cl ∈ b.2, StackClaim.Holds layout.stackLog cl q ∧ IsMultilinearFn layout.stackLog cl.1)
      (hKeccakPhase c' layout q point evaluations)
      (Verifier.keccakPhase c' layout point evaluations) cs := by
  have hcl := circuitLayout_valid hval hnew
  have h9 := keccakLogSteps_ge_nine hval hnew
  have hP : layout.keccakLogSteps - 4 + 4 = layout.keccakLogSteps := by omega
  have hlog : (c'.tables.getD c'.keccakTable default).logHeight = layout.keccakLogSteps - 4 + 4 := by
    rw [← hcl.2.2.1, hP]
  have hi : (point.take (layout.keccakLogSteps - 4 + 4)).length =
      layout.keccakLogSteps - 4 + 4 := by
    rw [List.length_take_of_le (by rw [hpt, hP]; exact (keccakLogSteps_le_tauMax hval hnew).1)]
  have ho : (Verifier.outputLanes (c'.tables.getD c'.keccakTable default)
      (evaluations.getD c'.keccakTable [])).length = 25 := by
    simp [Verifier.outputLanes]
  have hout' : outClaimsTrueMid (layout.keccakLogSteps - 4 + 4) (qkCol layout q)
      (point.take (layout.keccakLogSteps - 4 + 4))
      (Verifier.outputLanes (c'.tables.getD c'.keccakTable default)
        (evaluations.getD c'.keccakTable [])) := by
    rw [hP]; exact hout
  have hmid' : midAgree (layout.keccakLogSteps - 4 + 4) (qkCol layout q)
      (point.take (layout.keccakLogSteps - 4 + 4)) := by
    rw [hP]; exact hmid
  unfold hKeccakPhase Verifier.keccakPhase
  dsimp only
  simp only [VerifierProgram.bind_eq]
  rw [hlog]
  refine Follows.bind (fun cs₁ a b h₁ ↦ ?_) _ _ _
    (KeccakGkr.follows_keccak (layout.keccakLogSteps - 4) (qkCol layout q) hi ho hout' hmid' cs)
  obtain ⟨rfl, rfl, hcols, hsl, hlen1⟩ := h₁
  obtain ⟨outputs, inputPoint, slices⟩ := a
  dsimp only at hcols hsl hlen1
  have hsl' : slicesTrue layout.keccakLogSteps (qkCol layout q) inputPoint slices := by
    rwa [hP] at hsl
  refine Follows.bind (fun cs₂ r r' h₂ ↦ ?_) _ _ _
    (follows_ringSwitchWith hval hnew (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
      (inputPoint, slices) hsl' cs₁)
  obtain ⟨rfl, rfl, hrh, hrm⟩ := h₂
  refine Follows.ret_ret ⟨rfl, rfl, hrh, hrm, by simp [hlen1], fun cl hcl_mem ↦ ?_⟩
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcl_mem
  obtain ⟨_, hcpt, hceval⟩ := hcols c₀ hc₀
  rw [hP] at hcpt hceval
  have hpt_vc : c₀.point.length = layout.keccak.variableCount := by rw [hcl.2.1]; exact hcpt
  constructor
  · rw [stackClaim_placement_iff hcl.1 hpt_vc, hcl.2.1]
    exact hceval.symm
  · have hml := isMultilinearFn_eqEval (layout.keccak.stackPoint c₀.point layout.stackLog)
    have hsp_len : (layout.keccak.stackPoint c₀.point layout.stackLog).length = layout.stackLog := by
      rw [stackPoint_aligned, List.length_append, hpt_vc, Front.length_boolPoint]
      have hv : layout.keccak.variableCount ≤ layout.stackLog := hcl.1.v_le
      change layout.keccak.variableCount + (layout.stackLog - layout.keccak.variableCount) = layout.stackLog
      omega
    rwa [hsp_len] at hml

/-- **Perfect completeness of `Verifier.verifyStackedOpeningWith`**: mirrors
`Whir.Complete.openingComplete` (`Whir/Complete/OpeningProof.lean`) with parameterized batching
grinding bits `bits`. -/
theorem follows_verifyStackedOpeningWith {μ R bits : ℕ} (hadm : Whir.Admissible μ R)
    (q : Column μ) (claims : List StackClaim)
    (hreq : claims.length ≤ Verifier.maxBatchedClaims ∧ Verifier.batchGrindingBitsFor claims.length ≤ bits)
    (hholds : ∀ cl ∈ claims, StackClaim.Holds μ cl q)
    (hml : ∀ cl ∈ claims, IsMultilinearFn μ cl.1) :
    Follows (fun _ _ _ ↦ True) (honestOpening μ R q claims)
      (Verifier.verifyStackedOpeningWith bits μ R claims) [stackCommit μ R q] := by
  obtain ⟨q₀, rest, hc, -⟩ := exists_ladder hadm
  have hμ6 : laneBits ≤ μ := le_trans (by decide) hadm.1
  have hμ30 : μ ≤ 30 := hadm.2.1
  unfold Verifier.verifyStackedOpeningWith honestOpening
  simp only [VerifierProgram.bind_eq, Script.bind_eq]
  rw [require_bind_of hreq]
  refine Follows.bind (fun cs c c' h ↦ ?_) _ _ _ (Follows.sampleE_sampleE _)
  obtain ⟨rfl, rfl⟩ := h
  simp only [verifyWhir, hc, Verifier.liftOption, VerifierProgram.bind_eq, VerifierProgram.ret_bind,
    List.head?_cons, Option.map_some, Option.getD_some]
  set scales := powers c claims.length
  have hst : (stackTable μ q).toArray.size = (2 ^ (μ - laneBits) + 0) * 2 ^ laneBits := by
    simp [← pow_add, Nat.sub_add_cancel hμ6]
  have hbs : (basisTable μ scales claims).toArray.size = 2 ^ (μ - laneBits) * 2 ^ laneBits := by
    simp [basisTable, ← pow_add, Nat.sub_add_cancel hμ6]
  refine follows_levelsA μ laneBits _ (⟨laneBits, R, q₀⟩ :: rest) 0 μ _ _ _ _ (stackWord μ R q)
    (2 ^ laneBits) (ladderOK_of_ladder hadm hc) rfl ?_
  intro level hl
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl
  subst hl
  refine ⟨rfl, hbs, hst, ?_, ?_, ?_, ?_, ?_⟩
  · have : 2 ^ (μ - laneBits) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (2 : ℕ) ^ 30 + 6 ≤ 2 ^ 61 := by norm_num
    simp only [laneBits] at *
    omega
  · rw [dot_values_eq_dot hμ6 q scales claims hholds,
      LeanVM.Protocol.Whir.Complete.dot_eq_sum _ _ (by simp [basisTable])]
    simp only [List.size_toArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      ← List.getD_eq_getElem?_getD]
  · simp only [List.length_nil]; omega
  · intro x hx
    simp only [runW, List.nil_append, List.foldl_nil]
    simp only at hx
    rw [multilinearEval_basisTable hμ6 scales claims hml x (by rw [hx]; omega)]
    rfl
  · intro p hp
    have h := laneCodes_eq (μ - laneBits) laneBits (stackTable μ q)
      (by simp [← pow_add, Nat.sub_add_cancel hμ6]) p
    simp only [vfold, List.foldl_nil, lanesOfV, ite_true]
    rw [readRow_stackWord hμ6 q hp]
    exact h

/-- The honest script follows `Verifier.circuitVerifierProgram` to `true`. -/
theorem follows_circuitVerifierProgram {c : LeanCircuit.Ir.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} {ρ : ℕ} {w : Witness}
    (hscope : CircuitCompleteScope (Verifier.Circuit.ofIr c))
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hsat : Satisfied c pi w) (hpad : PaddingHonest c w) :
    Follows (fun _ _ b ↦ b = true)
      (circuitHonestScript c pi layout ρ w)
      (Verifier.circuitVerifierProgram (Verifier.Circuit.ofIr c) pi) [] := by
  set c' := Verifier.Circuit.ofIr c
  have hval := hscope.valid
  have hcl := circuitLayout_valid hval hnew
  have hwin : Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack :=
    ⟨hcl.2.2.2.1, hcl.2.2.2.2.1⟩
  have hadm : Whir.Admissible layout.stackLog ρ := ⟨hwin.1, hwin.2, hρ.1, hρ.2⟩
  have hmax : Verifier.stackedClaims layout ≤ Verifier.maxBatchedClaims :=
    hscope.inScope.2 layout hnew
  unfold Verifier.circuitVerifierProgram circuitHonestScript
  simp only [VerifierProgram.bind_eq, Verifier.liftOption, hnew, VerifierProgram.pure_eq]
  rw [require_bind_of hval, VerifierProgram.ret_bind]
  refine Follows.bind (fun cs₁ a b h₁ ↦ ?_) _ _ _ (follows_commitPhase hwin hρ (stackOfWitness c layout w))
  obtain ⟨rfl, rfl, hrate, ho_hold, ho_ml⟩ := h₁
  obtain ⟨logInvRate, ood⟩ := a
  dsimp only at hrate ho_hold ho_ml
  subst hrate
  refine Follows.bind (fun cs₂ bus bus' h₂ ↦ ?_) _ _ _
    (follows_busPhase hval hnew hscope.busDepth_lt hsat hpad _)
  obtain ⟨rfl, rfl, hbus⟩ := h₂
  refine Follows.bind (fun cs₃ pe pe' h₃ ↦ ?_) _ _ _
    (follows_tablePhase hval hnew (regionValid_stackOfWitness hval hnew w) hbus _)
  obtain ⟨rfl, rfl, hpt, hcc, hout, hmid⟩ := h₃
  obtain ⟨point, evaluations⟩ := pe
  dsimp only at hpt hcc hout hmid
  refine Follows.bind (fun cs₄ kr kr' h₄ ↦ ?_) _ _ _
    (follows_keccakPhase hval hnew hpt hout hmid _)
  obtain ⟨rfl, rfl, hrh, hrm, hout_len, hout_cl⟩ := h₄
  obtain ⟨ringClaim, outputClaims⟩ := kr
  dsimp only at hrh hrm hout_len hout_cl
  set claims := ringClaim :: Verifier.columnClaims c' layout point evaluations ++ outputClaims ++ [ood]
  have hcl_len : claims.length = Verifier.stackedClaims layout :=
    length_circuitClaims hcl.2.2.2.2.2.1 ringClaim point evaluations outputClaims hout_len ood
  have hreq : claims.length ≤ Verifier.maxBatchedClaims ∧
      Verifier.batchGrindingBitsFor claims.length ≤
        Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout) :=
    ⟨hcl_len ▸ hmax, by rw [hcl_len]⟩
  have hholds : ∀ cl ∈ claims, StackClaim.Holds layout.stackLog cl (stackOfWitness c layout w) := by
    intro cl hmem
    simp only [claims, List.cons_append, List.mem_cons, List.mem_append] at hmem
    rcases hmem with rfl | (hm | hm) | hm
    · exact hrh
    · exact (hcc cl hm).1
    · exact (hout_cl cl hm).1
    · rcases hm with rfl | hm
      · exact ho_hold
      · cases hm
  have hml : ∀ cl ∈ claims, IsMultilinearFn layout.stackLog cl.1 := by
    intro cl hmem
    simp only [claims, List.cons_append, List.mem_cons, List.mem_append] at hmem
    rcases hmem with rfl | (hm | hm) | hm
    · exact hrm
    · exact (hcc cl hm).2
    · exact (hout_cl cl hm).2
    · rcases hm with rfl | hm
      · exact ho_ml
      · cases hm
  refine Follows.bind (fun cs₅ _ _ _ ↦ Follows.ret_ret (a := ()) (b := true) rfl) _ _ _
    (follows_verifyStackedOpeningWith hadm (stackOfWitness c layout w) claims hreq hholds hml)

end PhaseFollows

/-- **The honest strategy wins every interactive run** of `Verifier.circuitVerifierProgram`, with
well-shaped commitments. -/
theorem runI_circuitVerifierProgram {c : LeanCircuit.Ir.Circuit} {pi : Digest256}
    {layout : Verifier.CircuitLayout} {ρ : ℕ} {w : Witness}
    (hscope : CircuitCompleteScope (Verifier.Circuit.ofIr c))
    (hnew : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) = some layout)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hsat : Satisfied c pi w) (hpad : PaddingHonest c w)
    (chal : List Ev → E) :
    runI (Verifier.circuitVerifierProgram (Verifier.Circuit.ofIr c) pi)
        (circuitProverStrategy c pi layout ρ w) chal = some true ∧
      shapedI (Verifier.circuitVerifierProgram (Verifier.Circuit.ofIr c) pi)
        (circuitProverStrategy c pi layout ρ w) chal := by
  unfold runI shapedI
  have h := runFrom_of_follows' (h₀ := []) (H := circuitHonestScript c pi layout ρ w)
    (circuitProverStrategy c pi layout ρ w) chal
    (ofScript_agrees (circuitHonestScript c pi layout ρ w) [])
    (follows_circuitVerifierProgram hscope hnew hρ hsat hpad)
  refine ⟨?_, by with_reducible exact h.2⟩
  obtain ⟨b, hb, -, -, hbt⟩ := h.1
  rw [← hbt]
  with_reducible exact hb

/-! ## Proof-of-work grinding bound for `circuitVerifierProgram` -/

/-- Maximum grinding difficulty (in bits) of any proof-of-work step in `circuitVerifierProgram c'`.
At most `64` for every circuit in `CircuitCompleteScope`, and at most `27` whenever `busDepth c' ≤ 30`
and `nConstraints c' + 2 ≤ 2 ^ 30` (in particular for all deployed circuits). -/
def circuitMaxGrind (c' : Verifier.Circuit) : ℕ :=
  max 17 (max (Verifier.busGrindingBits (Verifier.busDepth c')) (grindingBits (nPowers c' - 1)))

theorem circuitMaxGrind_le_sixtyFour {c' : Verifier.Circuit} (hscope : CircuitCompleteScope c') :
    circuitMaxGrind c' ≤ 64 := by
  unfold circuitMaxGrind
  have hb : Verifier.busGrindingBits (Verifier.busDepth c') ≤ 64 := by
    have hlt := hscope.busDepth_lt
    unfold Verifier.busGrindingBits grindingBits securityBits
    have hlog : Nat.log2 (2 ^ Verifier.busDepth c' - 1) ≤ Verifier.busDepth c' := by
      cases hd : Verifier.busDepth c' with
      | zero => simp
      | succ k =>
        have : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) := by have := Nat.two_pow_pos (k + 1); omega
        exact (Nat.log2_lt (by have := Nat.two_pow_pos (k + 1); omega)).mpr this |>.le
    split_ifs <;> omega
  have ht : grindingBits (nPowers c' - 1) ≤ 64 :=
    grindingBits_le_sixtyFour (by dsimp only [nPowers]; have := hscope.inScope.1; omega)
  omega

section GrindMoves
attribute [local irreducible] Moves

private theorem moves_readTables_le (M : ℕ) : ∀ (ts : List Verifier.Table),
    Moves (· ≤ M) False (fun _ ↦ True) (fun _ ↦ False)
      (ts.mapM fun table ↦ VerifierProgram.readScalars table.width)
  | [] => Moves.pure trivial
  | t :: ts => by
    have hmap : (t :: ts).mapM (fun table ↦ VerifierProgram.readScalars table.width) =
        (VerifierProgram.readScalars t.width).bind fun b ↦
          (ts.mapM fun table ↦ VerifierProgram.readScalars table.width).bind fun bs ↦
            VerifierProgram.ret (b :: bs) := by
      have hloop : ∀ (l : List Verifier.Table) (acc : List (List E)),
          List.mapM.loop (fun table : Verifier.Table ↦ VerifierProgram.readScalars table.width) l acc =
            (List.mapM.loop (fun table : Verifier.Table ↦ VerifierProgram.readScalars table.width) l []).bind
              fun bs ↦ VerifierProgram.ret (acc.reverse ++ bs) := by
        intro l
        induction l with
        | nil => intro acc; simp [List.mapM.loop, Pure.pure, VerifierProgram.ret_bind]
        | cons x xs ih =>
          intro acc
          simp only [List.mapM.loop, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
          refine congrArg (VerifierProgram.bind _) (funext fun b ↦ ?_)
          rw [ih (b :: acc), ih [b], VerifierProgram.bind_assoc]
          congr 1; funext ys
          simp [VerifierProgram.ret_bind, List.append_assoc]
      change List.mapM.loop _ (t :: ts) [] = _
      simp only [List.mapM.loop, VerifierProgram.bind_eq]
      refine congrArg (VerifierProgram.bind _) (funext fun b ↦ ?_)
      rw [hloop ts [b]]; rfl
    rw [hmap]
    exact Moves.bind (Moves.readN t.width)
      (fun _ _ ↦ Moves.bind (moves_readTables_le M ts) (fun _ _ ↦ Moves.ret trivial)
        fun _ _ (h : False) ↦ h.elim)
      fun _ _ (h : False) ↦ h.elim

theorem moves_circuitVerifierProgram_maxGrind {c' : Verifier.Circuit}
    (hscope : CircuitCompleteScope c') (pi : Digest256) :
    Moves (· ≤ circuitMaxGrind c') True (fun _ ↦ True) (fun _ ↦ False)
      (Verifier.circuitVerifierProgram c' pi) := by
  set M := circuitMaxGrind c'
  have h17 : grindCap ≤ M := le_max_left _ _
  have hbusM : Verifier.busGrindingBits (Verifier.busDepth c') ≤ M :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have htabM : grindingBits (nPowers c' - 1) ≤ M :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  let liftM {α : Type} {Q : α → Prop} {p : VerifierProgram α}
      (h : Moves (· ≤ M) False Q (fun _ ↦ False) p) :
      Moves (· ≤ M) True Q (fun _ ↦ False) p :=
    h.mono (fun _ h ↦ h) False.elim (fun _ h ↦ h) (fun _ h ↦ h)
  unfold Verifier.circuitVerifierProgram
  refine Moves.seq' (liftM (Moves.require _)) fun _ hval ↦ ?_
  refine Moves.seq' (liftM (Moves.liftOption _)) fun layout hlay ↦ ?_
  have hcl := circuitLayout_valid hval hlay
  have h0 : layout.stackLog ≠ 0 := by
    have := hcl.2.2.2.1; simp only [Whir.minLogStack] at this; omega
  have hbg : Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout) ≤ M :=
    le_trans (batchGrindingBitsFor_le_of_le_maxBatched (hscope.inScope.2 layout hlay)) h17
  have hcommit : Moves (· ≤ M) True (fun _ ↦ True) (fun _ ↦ False) (Verifier.commitPhase layout) := by
    unfold Verifier.commitPhase
    refine Moves.seq' Moves.readE fun _ _ ↦
      Moves.seq' (Moves.require _) fun _ _ ↦
        Moves.seq' (Moves.require _) fun _ _ ↦
          Moves.seq' (moves_commitStack_le _ _) fun _ _ ↦
            Moves.seq' (liftM (moves_readOod_le h17 h0)) fun _ _ ↦ Moves.pure trivial
  have hbus : Moves (· ≤ M) False (fun _ ↦ True) (fun _ ↦ False) (Verifier.busPhase c' pi) := by
    unfold Verifier.busPhase
    refine Moves.seq' (Moves.require _) fun _ _ ↦
      Moves.seq (Moves.grindP fun _ ↦ hbusM)
        (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦
          Moves.seq' Moves.sampleE fun _ _ ↦
            Moves.seq' (moves_verifyGkrGrandProducts_le h17 _) fun r _ ↦ by
              obtain ⟨_, _, _⟩ := r
              exact Moves.seq' (Moves.require _) fun _ _ ↦ Moves.pure trivial)
        fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by decide) _
  have htab : ∀ bus, Moves (· ≤ M) False (fun _ ↦ True) (fun _ ↦ False) (Verifier.tablePhase c' bus) := fun bus ↦ by
    rw [tablePhase_eq]
    have h4 : 4 ≤ 2 ^ (M + 3) := by
      have : 2 ^ 3 ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    refine Moves.bind (Moves.grindP fun _ ↦ htabM)
      (fun _ _ ↦ Moves.bind Moves.sampleE (fun _ _ ↦
        Moves.bind (moves_sumcheck_le h4 _ _) (fun sc _ ↦
          Moves.bind (moves_readTables_le M c'.tables) (fun _ _ ↦
            Moves.bind (Moves.require _) (fun _ _ ↦
              Moves.bind (Moves.require _) (fun _ _ ↦ Moves.ret trivial)
                fun _ _ (h : False) ↦ h.elim)
            fun _ _ (h : False) ↦ h.elim) fun _ _ (h : False) ↦ h.elim)
        fun _ _ (h : False) ↦ h.elim) fun _ _ (h : False) ↦ h.elim)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenge _
  have hkeccak : ∀ pt evs, Moves (· ≤ M) False (fun _ ↦ True) (fun _ ↦ False)
      (Verifier.keccakPhase c' layout pt evs) := fun pt evs ↦ by
    unfold Verifier.keccakPhase
    refine Moves.seq' (moves_verifyKeccak_le h17 _ _ _) fun r _ ↦ ?_
    obtain ⟨_, ip, sl⟩ := r
    exact Moves.seq' (moves_ringSwitchWith (g := (· ≤ M)) (fun _ ↦ hbg) ip sl) fun _ _ ↦ Moves.pure trivial
  have hwhir : ∀ ρ cls, Moves (· ≤ M) True (fun _ ↦ True) (fun _ ↦ False)
      (Verifier.verifyStackedOpeningWith (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
        layout.stackLog ρ cls) := fun ρ cls ↦ by
    unfold Verifier.verifyStackedOpeningWith
    exact Moves.seq' (liftM (Moves.require _)) fun _ _ ↦
      Moves.seq' Moves.sampleE fun _ _ ↦ moves_verifyWhir_le h17 _ _ _ _
  refine Moves.seq' hcommit fun p _ ↦
    Moves.seq' (liftM hbus) fun bus _ ↦
      Moves.seq' (liftM (htab bus)) fun r _ ↦
        Moves.seq' (liftM (hkeccak r.1 r.2)) fun kr _ ↦
          Moves.seq' (hwhir p.1 _) fun _ _ ↦ Moves.pure trivial

end GrindMoves

/-! ## Honest oracle provers and query/cost/duplex bounds -/

/-- **Honest prover against `KeccakCalls` for `verifyCircuitWithIv`**: runs `Rom.honestComp` on
`circuitProverStrategy` when the circuit has a valid layout, otherwise returns the empty proof. -/
noncomputable def circuitIvHonestComp (c : LeanCircuit.Ir.Circuit) (iv pi : Digest256) (ρ : ℕ)
    (w : Witness) (fuel : ℕ) : OracleComp KeccakCalls Proof :=
  match Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) with
  | some layout =>
    Rom.honestComp (circuitIvSeed iv pi) (Verifier.circuitVerifierProgram (Verifier.Circuit.ofIr c) pi)
      (circuitProverStrategy c pi layout ρ w) fuel
  | none => pure ⟨[], []⟩

/-- **Honest prover against `KeccakCalls` for `verifyCircuitWith`**: computes the Fiat-Shamir IV
against the hash oracle, then runs `circuitIvHonestComp`. -/
noncomputable def circuitHonestComp (c : LeanCircuit.Ir.Circuit) (pi : Digest256) (ρ : ℕ)
    (w : Witness) (fuel : ℕ) : OracleComp KeccakCalls Proof := do
  let iv ← fiatShamirIvWithHash callKeccak256 (Verifier.Circuit.ofIr c)
  circuitIvHonestComp c iv pi ρ w fuel

/-- Total queries of the honest prover and verifier for `verifyCircuitWithIv`. -/
def circuitIvCompletenessQueries (c' : Verifier.Circuit) (fuel : ℕ) : ℕ :=
  1 + circuitCost c' * proverFactor costHeight fuel + circuitQueryBound c'

/-- Total queries of the honest prover and verifier for `verifyCircuitWith`. -/
def circuitCompletenessQueries (c' : Verifier.Circuit) (fuel : ℕ) : ℕ :=
  ivHashCount c' + (1 + circuitCost c' * proverFactor costHeight fuel) + circuitWithQueryBound c'

/-- ROM completeness error for `verifyCircuitWithIv`. -/
noncomputable def circuitIvCompletenessRomError (c' : Verifier.Circuit) (fuel : ℕ) : ℝ≥0∞ :=
  (circuitIvCompletenessQueries c' fuel : ℝ≥0∞) * missK (circuitMaxGrind c') ^ fuel

/-- ROM completeness error for `verifyCircuitWith`. -/
noncomputable def circuitCompletenessRomError (c' : Verifier.Circuit) (fuel : ℕ) : ℝ≥0∞ :=
  (circuitCompletenessQueries c' fuel : ℝ≥0∞) * missK (circuitMaxGrind c') ^ fuel

/-- Permutation-call bound for the honest prover + verifier of `verifyCircuitWithIv`. -/
def circuitIvCompletenessPermCalls (c' : Verifier.Circuit) (fuel : ℕ) : ℕ :=
  circuitIvCompletenessQueries c' fuel * 2 ^ 30

/-- Permutation-call bound for the honest prover + verifier of `verifyCircuitWith`. -/
def circuitCompletenessPermCalls (c' : Verifier.Circuit) (fuel : ℕ) : ℕ :=
  ivPermCalls c' + (1 + circuitCost c' * proverFactor costHeight fuel) * 2 ^ 30 +
    circuitWithPermCalls c'

/-- RPM completeness error for `verifyCircuitWithIv`. -/
noncomputable def circuitIvCompletenessRpmError (c' : Verifier.Circuit) (fuel : ℕ) : ℝ≥0∞ :=
  circuitIvCompletenessRomError c' fuel + rpmError (circuitIvCompletenessPermCalls c' fuel)

/-- RPM completeness error for `verifyCircuitWith`. -/
noncomputable def circuitCompletenessRpmError (c' : Verifier.Circuit) (fuel : ℕ) : ℝ≥0∞ :=
  circuitCompletenessRomError c' fuel + rpmError (circuitCompletenessPermCalls c' fuel)

private theorem isTotalQueryBound_circuitIvHonestComp (c : LeanCircuit.Ir.Circuit)
    (iv pi : Digest256) (ρ : ℕ) (w : Witness) (fuel : ℕ) :
    IsTotalQueryBound (circuitIvHonestComp c iv pi ρ w fuel)
      (1 + circuitCost (Verifier.Circuit.ofIr c) * proverFactor costHeight fuel) := by
  unfold circuitIvHonestComp
  cases hlay : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) with
  | none =>
    exact (isTotalQueryBound_pure' _ 0).mono (Nat.zero_le _)
  | some layout =>
    have h := Rom.isTotalQueryBound_honestComp
      (costLE_circuitVerifierProgram (Verifier.Circuit.ofIr c) pi)
      (circuitProverStrategy c pi layout ρ w) fuel (σ := circuitIvSeed iv pi)
    simpa [circuitIvSeed] using h

private theorem isTotalQueryBound_circuitHonestComp (c : LeanCircuit.Ir.Circuit)
    (pi : Digest256) (ρ : ℕ) (w : Witness) (fuel : ℕ) :
    IsTotalQueryBound (circuitHonestComp c pi ρ w fuel)
      (ivHashCount (Verifier.Circuit.ofIr c) +
        (1 + circuitCost (Verifier.Circuit.ofIr c) * proverFactor costHeight fuel)) :=
  isTotalQueryBound_bind (isTotalQueryBound_fiatShamirIv _) fun iv ↦
    isTotalQueryBound_circuitIvHonestComp c iv pi ρ w fuel

private theorem allQ_circuitIvHonestComp {c : LeanCircuit.Ir.Circuit} {iv pi : Digest256} {ρ : ℕ}
    {w : Witness} (hscope : CircuitCompleteScope (Verifier.Circuit.ofIr c))
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hsat : Satisfied c pi w) (hpad : PaddingHonest c w) (fuel : ℕ) :
    AllQueriesSatisfy (circuitIvHonestComp c iv pi ρ w fuel) Short := by
  unfold circuitIvHonestComp
  cases hlay : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) with
  | none => exact allQ_pure _
  | some layout =>
    unfold Rom.honestComp
    refine allQueriesSatisfy_bind ?_ fun seed ↦
      allQueriesSatisfy_bind
        (allQ_proveM _ _ seed fuel (widthsLE_circuitVerifierProgram _ _)
          (fun chal ↦ (runI_circuitVerifierProgram hscope hlay hρ hsat hpad chal).2))
        fun _ ↦ allQ_pure _
    simp only [circuitIvSeed, Seed.run]
    exact allQ_queryF _

private theorem duplexVm_circuitIvHonestComp (c : LeanCircuit.Ir.Circuit) (iv pi : Digest256)
    (ρ : ℕ) (w : Witness) (fuel : ℕ) :
    DuplexVm (circuitIvHonestComp c iv pi ρ w fuel) [] := by
  unfold circuitIvHonestComp
  cases hlay : Verifier.CircuitLayout.new (Verifier.Circuit.ofIr c) with
  | none => trivial
  | some layout =>
    rw [duplexVm_iff_duplexP]
    simp only [Rom.honestComp, circuitIvSeed, Seed.run, proveM, bind_assoc]
    have hseed : DuplexP (callKeccakF1600 (seedInput iv pi)) [] fun seed h' ↦ seed ∈ h' := by
      rw [show callKeccakF1600 (seedInput iv pi) =
          callKeccakF1600 (seedInput iv pi) >>= fun s ↦ pure s by simp, duplexP_queryF_bind]
      refine ⟨Or.inl fun i hi ↦ ?_, fun y ↦ List.mem_cons_self⟩
      simp [seedInput, Vector.getElem_ofFn, show ¬ (i.val < 4) by omega,
        show ¬ (i.val < 8) by omega]
    exact hseed.bind fun seed h' hs ↦
      (duplexP_proveFromM _ _ _ _ _ _ _ hs).bind fun _ _ _ ↦ trivial

private theorem duplexVm_circuitHonestComp (c : LeanCircuit.Ir.Circuit) (pi : Digest256) (ρ : ℕ)
    (w : Witness) (fuel : ℕ) :
    DuplexVm (circuitHonestComp c pi ρ w fuel) [] := by
  rw [duplexVm_iff_duplexP]
  unfold circuitHonestComp
  refine ((hOnly_fiatShamirIv _).duplexP []).bind fun iv h' hh ↦ ?_
  subst hh
  exact (duplexVm_iff_duplexP _ _).mp (duplexVm_circuitIvHonestComp c iv pi ρ w fuel)

/-! ## Random-oracle completeness theorems -/

/-- **ROM completeness for `Verifier.verifyCircuitWithIv`**: on any circuit in
`CircuitCompleteScope`, valid rate `1 ≤ ρ ≤ 4`, satisfying witness with honest padding, and
`fuel ≤ 2^64`, the verifier rejects the honest prover's proof with probability at most
`circuitIvCompletenessRomError (Circuit.ofIr c) fuel`. -/
theorem circuitIv_completenessRom {c : LeanCircuit.Ir.Circuit} {iv pi : Digest256} {ρ : ℕ}
    {w : Witness} (hscope : CircuitCompleteScope (Verifier.Circuit.ofIr c))
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hsat : Satisfied c pi w) (hpad : PaddingHonest c w)
    {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let z ← LeanVM.Protocol.Rom.romExperiment (circuitIvHonestComp c iv pi ρ w fuel)
        (fun proof ↦ verifyCircuitWithIvHash callKeccak256 callKeccakF1600
          (Verifier.Circuit.ofIr c) iv pi proof)}[z.1.2 = false] ≤
      circuitIvCompletenessRomError (Verifier.Circuit.ofIr c) fuel := by
  set c' := Verifier.Circuit.ofIr c
  obtain ⟨layout, hlay⟩ := hscope.layout_ok
  have hcomp : circuitIvHonestComp c iv pi ρ w fuel =
      Rom.honestComp (circuitIvSeed iv pi) (Verifier.circuitVerifierProgram c' pi)
        (circuitProverStrategy c pi layout ρ w) fuel := by
    simp [circuitIvHonestComp, c', hlay]
  have hver : (fun proof ↦ verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof) =
      verifierComp (circuitIvSeed iv pi) (Verifier.circuitVerifierProgram c' pi) :=
    funext fun proof ↦ verifierComp_circuitIv c' iv pi proof
  rw [hcomp, hver]
  have hrun := runI_circuitVerifierProgram hscope hlay hρ hsat hpad
  generalize circuitProverStrategy c pi layout ρ w = S at hrun ⊢
  have h := Rom.romComplete (Verifier.circuitVerifierProgram c' pi) S (circuitIvSeed iv pi)
    (bits := circuitMaxGrind c') (circuitMaxGrind_le_sixtyFour hscope) hfuel
    (grindThenSample_circuitVerifierProgram c' pi)
    (fun _ _ _ hg _ ↦ ((moves_circuitVerifierProgram_maxGrind hscope pi).after hg).1)
    (fun chal ↦ (hrun chal).1) (fun chal ↦ (hrun chal).2)
    (costLE_circuitVerifierProgram c' pi)
  refine h.trans (le_of_eq ?_)
  unfold circuitIvCompletenessRomError circuitIvCompletenessQueries circuitQueryBound circuitIvSeed
  simp [Nat.add_assoc]

/-- **ROM completeness for `Verifier.verifyCircuitWith`**: on any circuit in
`CircuitCompleteScope`, valid rate `1 ≤ ρ ≤ 4`, satisfying witness with honest padding, and
`fuel ≤ 2^64`, the verifier rejects the honest prover's proof with probability at most
`circuitCompletenessRomError (Circuit.ofIr c) fuel`. -/
theorem circuit_completenessRom {c : LeanCircuit.Ir.Circuit} {pi : Digest256} {ρ : ℕ}
    {w : Witness} (hscope : CircuitCompleteScope (Verifier.Circuit.ofIr c))
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hsat : Satisfied c pi w) (hpad : PaddingHonest c w)
    {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let z ← LeanVM.Protocol.Rom.romExperiment (circuitHonestComp c pi ρ w fuel)
        (fun proof ↦ verifyCircuitWithHash callKeccak256 callKeccakF1600
          (Verifier.Circuit.ofIr c) pi proof)}[z.1.2 = false] ≤
      circuitCompletenessRomError (Verifier.Circuit.ofIr c) fuel := by
  set c' := Verifier.Circuit.ofIr c
  obtain ⟨layout, hlay⟩ := hscope.layout_ok
  by_cases hfuel0 : fuel = 0
  · subst hfuel0
    refine (prEvent_le_one _).trans ?_
    rw [circuitCompletenessRomError, pow_zero, mul_one]
    have hpos : 1 ≤ circuitCompletenessQueries c' 0 := by
      unfold circuitCompletenessQueries; omega
    exact_mod_cast hpos
  have hrun := runI_circuitVerifierProgram hscope hlay hρ hsat hpad
  have h := prEvent_romExperiment_le_powPot (bits := circuitMaxGrind c') (fuel := fuel)
    (circuitMaxGrind_le_sixtyFour hscope) hfuel
    (circuitHonestComp c pi ρ w fuel)
    (fun proof ↦ verifyCircuitWithHash callKeccak256 callKeccakF1600 c' pi proof)
    (isTotalQueryBound_circuitHonestComp c pi ρ w fuel)
    (fun proof ↦ isTotalQueryBound_circuitWith c' pi proof)
    (fun _ ↦ True) fun ℓ proof _ hA hV ↦ by
      unfold circuitHonestComp at hA
      rw [simulateQ_bind] at hA
      obtain ⟨iv₁, hiv₁, hA'⟩ := Option.bind_eq_some_iff.mp hA
      unfold verifyCircuitWithHash at hV
      rw [simulateQ_bind] at hV
      obtain ⟨iv₂, hiv₂, hV'⟩ := Option.bind_eq_some_iff.mp hV
      have hiv : iv₁ = iv₂ := Option.some.inj (hiv₁.symm.trans hiv₂)
      subst hiv
      have hcomp : circuitIvHonestComp c iv₁ pi ρ w fuel =
          Rom.honestComp (circuitIvSeed iv₁ pi) (Verifier.circuitVerifierProgram c' pi)
            (circuitProverStrategy c pi layout ρ w) fuel := by
        simp [circuitIvHonestComp, c', hlay]
      rw [hcomp] at hA'
      rw [← verifierComp_circuitIv c' iv₁ pi proof] at hV'
      exact one_le_powPot_of_look hfuel hfuel0
        (grindThenSample_circuitVerifierProgram c' pi)
        (fun chal ↦ (hrun chal).1) (fun chal ↦ (hrun chal).2)
        (fun _ _ _ hg _ ↦ ((moves_circuitVerifierProgram_maxGrind hscope pi).after hg).1)
        hA' hV'
  simpa only [true_and, circuitCompletenessRomError, circuitCompletenessQueries] using h

/-! ## Random-permutation completeness theorems -/

private theorem circuit_run'_bind_eq (X : OracleComp KeccakCalls Proof)
    (V : Proof → OracleComp KeccakCalls Bool) :
    (simulateQ KeccakCalls.randomOracle (X >>= V)).run' ∅ =
      (fun z ↦ z.1.2) <$> LeanVM.Protocol.Rom.romExperiment X V := by
  simp only [LeanVM.Protocol.Rom.romExperiment, simulateQ_map, StateT.run_map, map_bind,
    simulateQ_bind, StateT.run'_eq, StateT.run_bind]
  refine bind_congr fun p ↦ ?_
  simp

/-- Self-contained ROM-to-RPM completeness transfer (mirrors `LeanVM.Rpm.rpm_le_of_rom`). -/
theorem circuit_rpm_le_of_rom (X : OracleComp KeccakCalls Proof)
    (V : Proof → OracleComp KeccakCalls Bool)
    {N : ℕ} (hd : DuplexVm (X >>= V) []) (hN : Common.QueryCostAtMost (X >>= V) hashBlocks N)
    {ε : ℝ≥0∞} (hrom : Pr{let z ← LeanVM.Protocol.Rom.romExperiment X V}[z.1.2 = false] ≤ ε) :
    Pr{let v ← (simulateQ keccakCallsOverRandomPermutation (X >>= V)).run' []}[v = false] ≤
      ε + rpmError N := by
  have hG : Common.QueryCostAtMost (honestGame (X >>= V)) circuitGameCost N := by
    rw [honestGame, Common.rpmGame2, simulateQ_pure, pure_bind, simulateQ_pure, pure_bind]
    exact isWeightBound_hfEmbed_toRHF' hN
  rw [(rpmHonest_evalDistEq _).prEvent_eq, honestGame]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ (pure () : OracleComp RSpec Unit))
    (fun _ _ ↦ simulateQ toRHF (X >>= V)) (fun _ _ ↦ duplex_toRHF' _ [] hd) N hG (· = false)
  refine h1.trans (add_le_add (le_of_eq_of_le ?_ hrom) le_rfl)
  have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.keccakPadding Common.KState.zero
        ((fun _ ↦ (pure () : OracleComp RSpec Unit)) x) >>= fun a ↦
          (fun _ _ ↦ simulateQ toRHF (X >>= V)) x a) =
      (simulateQ HFS.romImpl (simulateQ toRHF (X >>= V))).run' ∅ := by
    simp [Common.romRun2, Common.advS2]
  rw [e1, (run'_toRHF _ _).prEvent_eq, cmap_empty, circuit_run'_bind_eq, prEvent_map]

/-- Random-permutation completeness experiment for `Verifier.verifyCircuitWithIv`: run the honest
prover `circuitIvHonestComp` over the random permutation, then verify with `Verifier.verifyCircuitWithIv`
over the same random permutation. -/
noncomputable def circuitIvCompletenessExperiment (c : LeanCircuit.Ir.Circuit) (iv pi : Digest256)
    (ρ : ℕ) (w : Witness) (fuel : ℕ) : ProbComp Bool :=
  Common.runWithRandomPermutation do
    let proof ← simulateQ circuitKeccakOverPerm (circuitIvHonestComp c iv pi ρ w fuel)
    Verifier.verifyCircuitWithIv Common.queryPermutation (Verifier.Circuit.ofIr c) iv pi proof

/-- Random-permutation completeness experiment for `Verifier.verifyCircuitWith`: run the honest
prover `circuitHonestComp` over the random permutation, then verify with `Verifier.verifyCircuitWith`
over the same random permutation. -/
noncomputable def circuitCompletenessExperiment (c : LeanCircuit.Ir.Circuit) (pi : Digest256)
    (ρ : ℕ) (w : Witness) (fuel : ℕ) : ProbComp Bool :=
  Common.runWithRandomPermutation do
    let proof ← simulateQ circuitKeccakOverPerm (circuitHonestComp c pi ρ w fuel)
    Verifier.verifyCircuitWith Common.queryPermutation (Verifier.Circuit.ofIr c) pi proof

/-- **Completeness of `Verifier.verifyCircuitWithIv` in the random-permutation model.** -/
theorem circuitIv_completenessRpm {c : LeanCircuit.Ir.Circuit} {iv pi : Digest256} {ρ : ℕ}
    {w : Witness} (hscope : CircuitCompleteScope (Verifier.Circuit.ofIr c))
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hsat : Satisfied c pi w) (hpad : PaddingHonest c w)
    {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let ok ← circuitIvCompletenessExperiment c iv pi ρ w fuel}[ok = false] ≤
      circuitIvCompletenessRpmError (Verifier.Circuit.ofIr c) fuel := by
  set c' := Verifier.Circuit.ofIr c
  have hexp : circuitIvCompletenessExperiment c iv pi ρ w fuel =
      (simulateQ keccakCallsOverRandomPermutation
        (circuitIvHonestComp c iv pi ρ w fuel >>= fun proof ↦
          verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof)).run' [] := by
    unfold circuitIvCompletenessExperiment Common.runWithRandomPermutation
    simp only [verifyCircuitWithIv_queryPermutation, ← simulateQ_bind,
      simulateQ_lazy_circuitKeccakOverPerm]
    rfl
  rw [hexp]
  have hdup : DuplexVm (circuitIvHonestComp c iv pi ρ w fuel >>= fun proof ↦
      verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof) [] :=
    (duplexVm_circuitIvHonestComp c iv pi ρ w fuel).bind fun proof ↦
      duplexVm_circuitIv c' iv pi proof
  have hwt : Common.QueryCostAtMost (circuitIvHonestComp c iv pi ρ w fuel >>= fun proof ↦
      verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof) hashBlocks
      (circuitIvCompletenessPermCalls c' fuel) := by
    have hN : IsTotalQueryBound (circuitIvHonestComp c iv pi ρ w fuel >>= fun proof ↦
        verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof)
        (circuitIvCompletenessQueries c' fuel) :=
      isTotalQueryBound_bind (isTotalQueryBound_circuitIvHonestComp c iv pi ρ w fuel) fun proof ↦
        isTotalQueryBound_circuitIv c' iv pi proof
    have hQ : AllQueriesSatisfy (circuitIvHonestComp c iv pi ρ w fuel >>= fun proof ↦
        verifyCircuitWithIvHash callKeccak256 callKeccakF1600 c' iv pi proof) Short :=
      allQueriesSatisfy_bind (allQ_circuitIvHonestComp hscope hρ hsat hpad fuel) fun proof ↦
        allQ_circuitIv c' iv pi proof
    exact isWeightBound_of_isTotalQueryBound hashBlocks (2 ^ 30) hN
      (hQ.mono fun _ h ↦ hashBlocks_le_of_short h)
  exact circuit_rpm_le_of_rom _ _ hdup hwt (circuitIv_completenessRom hscope hρ hsat hpad hfuel)

/-- **Completeness of `Verifier.verifyCircuitWith` in the random-permutation model.** -/
theorem circuit_completenessRpm {c : LeanCircuit.Ir.Circuit} {pi : Digest256} {ρ : ℕ}
    {w : Witness} (hscope : CircuitCompleteScope (Verifier.Circuit.ofIr c))
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hsat : Satisfied c pi w) (hpad : PaddingHonest c w)
    {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let ok ← circuitCompletenessExperiment c pi ρ w fuel}[ok = false] ≤
      circuitCompletenessRpmError (Verifier.Circuit.ofIr c) fuel := by
  set c' := Verifier.Circuit.ofIr c
  have hexp : circuitCompletenessExperiment c pi ρ w fuel =
      (simulateQ keccakCallsOverRandomPermutation
        (circuitHonestComp c pi ρ w fuel >>= fun proof ↦
          verifyCircuitWithHash callKeccak256 callKeccakF1600 c' pi proof)).run' [] := by
    unfold circuitCompletenessExperiment Common.runWithRandomPermutation
    simp only [verifyCircuitWith_queryPermutation, ← simulateQ_bind,
      simulateQ_lazy_circuitKeccakOverPerm]
    rfl
  rw [hexp]
  have hdup : DuplexVm (circuitHonestComp c pi ρ w fuel >>= fun proof ↦
      verifyCircuitWithHash callKeccak256 callKeccakF1600 c' pi proof) [] :=
    (duplexVm_circuitHonestComp c pi ρ w fuel).bind fun proof ↦
      duplexVm_circuitWith c' pi proof
  have hwt : Common.QueryCostAtMost (circuitHonestComp c pi ρ w fuel >>= fun proof ↦
      verifyCircuitWithHash callKeccak256 callKeccakF1600 c' pi proof) hashBlocks
      (circuitCompletenessPermCalls c' fuel) := by
    have hprover : Common.QueryCostAtMost (circuitHonestComp c pi ρ w fuel) hashBlocks
        (ivPermCalls c' + (1 + circuitCost c' * proverFactor costHeight fuel) * 2 ^ 30) := by
      unfold circuitHonestComp
      refine (isWeightBound_fiatShamirIv c').bind fun iv ↦ ?_
      exact isWeightBound_of_isTotalQueryBound hashBlocks (2 ^ 30)
        (isTotalQueryBound_circuitIvHonestComp c iv pi ρ w fuel)
        ((allQ_circuitIvHonestComp hscope hρ hsat hpad fuel).mono fun _ h ↦ hashBlocks_le_of_short h)
    exact hprover.bind fun proof ↦ isWeightBound_circuitWith c' pi proof
  exact circuit_rpm_le_of_rom _ _ hdup hwt (circuit_completenessRom hscope hρ hsat hpad hfuel)

end LeanCircuitFormal.Protocol
