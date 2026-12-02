module

public import LeanCircuitFormal.Da.Build
public import LeanCircuitFormal.Bus
public import LeanCircuitFormal.Xmss.Inventory.Requests
public import LeanCircuitFormal.Xmss.Lookups.Basic

/-!
# The bus links of `buildFixedDaCircuit`

Derives `DaLinks w.cell pi` from `buildFixedDaCircuit = .ok c` and `Satisfied c pi w`:
row constraints, all channel wires/lookups (`public`, `weight`, `acc`, `z`, `blobRoot`, `active`,
`count`), and every Keccak permutation call across the six tables.
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.FixedDa
open LeanCircuitFormal.Xmss (gp chanId kch shared16 RowOk gated ind kin kout0 kout1 kout2
  oneBlockLanes KCall unw word_unw unw_word chanId_not_mem_kch kch_nodup rowOk_of_getElem?
  tableFlushes_six flatMap_rows reqs reqs_nil reqs_cons reqs_append reqs_flatMap reqs_eq_nil
  reqs_gated chanId_ne_in0 reqs_chan reqs_kin reqs_kout0 reqs_kout1 reqs_kout2 block_sublist
  chanId_ne gp_inj gp_congr mem_gated ind_eq_one list_eq_of_tupleOf lanes_eq_map InPulled)
open LeanVM.Semantics (KeccakState keccakF1600)
open List (mem_append_left mem_append_right mem_singleton_self mem_cons_self mem_cons_of_mem)

/-- **The bus links** on a satisfying witness `C = w.cell` and public input `pi`. -/
structure DaLinks (C : Nat → Nat → Nat → K) (pi : LeanVM.Protocol.Digest256) : Prop where
  cellsRow : ∀ z < 32768, CellsRow z (C 0 z)
  weightsRow : ∀ z < 16384, WeightsRow z (C 1 z)
  blobsRow : ∀ b < 32, BlobsRow (C 3 b)
  cellsWeight : ∀ z < 32768, ∀ s < 17, (s < 9 ∨ z % 8 ≠ 7) →
    C 0 z (91 + 2 * s) = C 1 (128 * ((z % 1024) / 8) + 17 * (z % 8) + s) 89 ∧
    C 0 z (92 + 2 * s) = C 1 (128 * ((z % 1024) / 8) + 17 * (z % 8) + s) 90
  accStart : ∀ b < 32, C 0 (1024 * b) 125 = 0 ∧ C 0 (1024 * b) 126 = 0
  accNext : ∀ z < 32768, z % 1024 ≠ 1023 →
    C 0 (z + 1) 125 = cellsSum0 (C 0 z) ∧ C 0 (z + 1) 126 = cellsSum1 (C 0 z)
  accEnd : ∀ b < 32, cellsSum0 (C 0 (1024 * b + 1023)) = 0 ∧ cellsSum1 (C 0 (1024 * b + 1023)) = 0
  zStart : C 1 0 2 = C 4 0 33 ∧ C 1 0 3 = C 4 0 34
  zNext : ∀ i < 16383, C 1 (i + 1) 2 = C 1 i 2 ∧ C 1 (i + 1) 3 = C 1 i 3
  blobRoot : ∀ b < 32, ∀ l < 4, C 3 b l = C 2 (15 + b / 2) (16 * (b % 2) + l)
  activeStart : C 3 0 4 = 1
  activeNext : ∀ b < 31, C 3 (b + 1) 4 = C 3 b 5
  activeEnd : C 3 31 5 = 0
  countLink : ∃ b < 32, C 3 b 6 = 1 ∧ C 4 0 16 = word (b + 1).toUInt64
  cellsA : ∀ z < 32768, KCall (absorbAt (C 0 z) 34 0) (fun l ↦ C 0 z (59 + l)) 25
  cellsB : ∀ z < 32768, z % 8 ≠ 0 → KCall (absorbAt (C 0 (z - 1)) 59 17) (fun l ↦ C 0 z (34 + l)) 25
  merkleLeaf : ∀ leaf < 4096,
    KCall (absorbAt (C 0 (8 * leaf + 7)) 59 17) (fun l ↦ C 2 (2047 + leaf / 2) (16 * (leaf % 2) + l)) 16
  merkleInner : ∀ z < 2047, ∀ side < 2,
    KCall (oneBlockLanes
      [C 2 (2 * z + 1 + side) 0, C 2 (2 * z + 1 + side) 1, C 2 (2 * z + 1 + side) 2, C 2 (2 * z + 1 + side) 3,
       C 2 (2 * z + 1 + side) 16, C 2 (2 * z + 1 + side) 17, C 2 (2 * z + 1 + side) 18, C 2 (2 * z + 1 + side) 19])
      (fun l ↦ C 2 z (16 * side + l)) 16
  headRoot :
    KCall (oneBlockLanes [C 2 0 0, C 2 0 1, C 2 0 2, C 2 0 3, C 2 0 16, C 2 0 17, C 2 0 18, C 2 0 19])
      (fun l ↦ C 4 0 l) 16
  headCommit :
    KCall (oneBlockLanes [C 4 0 0, C 4 0 1, C 4 0 2, C 4 0 3, C 4 0 16, 0, 0, 0]) (fun l ↦ C 4 0 (17 + l)) 16
  stmtDaDigest :
    KCall (oneBlockLanes [C 4 0 17, C 4 0 18, C 4 0 19, C 4 0 20, C 4 0 33, C 4 0 34, 0, 0])
      (fun l ↦ C 5 0 (16 + l)) 16
  stmtCall : KCall (oneBlockLanes (daStmtMsg (C 5 0))) (fun l ↦ C 5 0 l) 16
  stmtPublic : ∀ i (hi : i < 4), C 5 0 i = word pi[i]

/-! ## Inventory and Keccak discipline -/

private structure DaCtx (c : Circuit) (pi : LeanVM.Protocol.Digest256) (w : Witness) : Prop where
  build : buildFixedDaCircuit = .ok c
  sat : Satisfied c pi w

section Context

variable {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}

private theorem DaCtx.publicChannel (h : DaCtx c pi w) : c.publicChannel = chanId 1 :=
  (build_ok h.build).1

private theorem DaCtx.keccakChannels (h : DaCtx c pi w) : c.keccakChannels = kch :=
  (build_ok h.build).2.1

private theorem DaCtx.flushes (h : DaCtx c pi w) :
    tableFlushes .push c w =
      (List.range 32768).flatMap (fun z ↦ cellsPushes z (w.cell 0 z)) ++
      ((List.range 16384).flatMap (fun z ↦ weightsPushes z (w.cell 1 z)) ++
      ((List.range 4095).flatMap (fun z ↦ merklePushes z (w.cell 2 z)) ++
      ((List.range 32).flatMap (fun z ↦ blobsPushes z (w.cell 3 z)) ++
      ((List.range 1).flatMap (fun _ ↦ headPushes (w.cell 4 0)) ++
      (List.range 1).flatMap (fun _ ↦ ([] : List Tuple)))))) ∧
    tableFlushes .pull c w =
      (List.range 32768).flatMap (fun z ↦ cellsPulls z (w.cell 0 z)) ++
      ((List.range 16384).flatMap (fun z ↦ weightsPulls z (w.cell 1 z)) ++
      ((List.range 4095).flatMap (fun z ↦ merklePulls z (w.cell 2 z)) ++
      ((List.range 32).flatMap (fun z ↦ blobsPulls z (w.cell 3 z)) ++
      ((List.range 1).flatMap (fun _ ↦ headPulls (w.cell 4 0)) ++
      (List.range 1).flatMap (fun _ ↦ daStmtPulls (w.cell 5 0)))))) ∧
    (∀ z < 32768, CellsRow z (w.cell 0 z)) ∧
    (∀ z < 16384, WeightsRow z (w.cell 1 z)) ∧
    (∀ z < 32, BlobsRow (w.cell 3 z)) := by
  obtain ⟨-, -, t0, t1, t2, t3, t4, t5, hT, ⟨r0, l0, c0⟩, ⟨r1, l1, c1⟩, ⟨r2, l2, c2⟩,
    ⟨r3, l3, c3⟩, ⟨r4, l4, c4⟩, ⟨r5, l5, c5⟩⟩ := build_ok h.build
  have k0 := fun z (hz : z < 32768) ↦
    c0 z hz _ (rowOk_of_getElem? h.sat (t := 0) (by rw [hT]; rfl) (by rw [l0]; exact hz))
  have k1 := fun z (hz : z < 16384) ↦
    c1 z hz _ (rowOk_of_getElem? h.sat (t := 1) (by rw [hT]; rfl) (by rw [l1]; exact hz))
  have k2 := fun z (hz : z < 4095) ↦
    c2 z hz _ (rowOk_of_getElem? h.sat (t := 2) (by rw [hT]; rfl) (by rw [l2]; omega))
  have k3 := fun z (hz : z < 32) ↦
    c3 z hz _ (rowOk_of_getElem? h.sat (t := 3) (by rw [hT]; rfl) (by rw [l3]; exact hz))
  have k4 : ∀ z < 1, rowFlushes .push t4 (w.cell 4 z) = headPushes (w.cell 4 0) ∧
      rowFlushes .pull t4 (w.cell 4 z) = headPulls (w.cell 4 0) := by
    intro z hz; obtain rfl : z = 0 := by omega
    exact c4 _ (rowOk_of_getElem? h.sat (t := 4) (by rw [hT]; rfl) (by rw [l4]; exact hz))
  have k5 : ∀ z < 1, rowFlushes .push t5 (w.cell 5 z) = [] ∧
      rowFlushes .pull t5 (w.cell 5 z) = daStmtPulls (w.cell 5 0) := by
    intro z hz; obtain rfl : z = 0 := by omega
    exact c5 _ (rowOk_of_getElem? h.sat (t := 5) (by rw [hT]; rfl) (by rw [l5]; exact hz))
  refine ⟨?_, ?_, fun z hz ↦ (k0 z hz).1, fun z hz ↦ (k1 z hz).1, fun z hz ↦ (k3 z hz).1⟩
  · rw [tableFlushes_six hT, flatMap_rows (by rw [r0]; rfl) fun z hz ↦ (k0 z hz).2.1,
      flatMap_rows (by rw [r1]; rfl) fun z hz ↦ (k1 z hz).2.1,
      flatMap_rows (by rw [r2]; rfl) fun z hz ↦ (k2 z hz).1,
      flatMap_rows (by rw [r3]; rfl) fun z hz ↦ (k3 z hz).2.1,
      flatMap_rows (by rw [r4]; rfl) fun z hz ↦ (k4 z hz).1,
      flatMap_rows (by rw [r5]; rfl) fun z hz ↦ (k5 z hz).1]
  · rw [tableFlushes_six hT, flatMap_rows (by rw [r0]; rfl) fun z hz ↦ (k0 z hz).2.2,
      flatMap_rows (by rw [r1]; rfl) fun z hz ↦ (k1 z hz).2.2,
      flatMap_rows (by rw [r2]; rfl) fun z hz ↦ (k2 z hz).2,
      flatMap_rows (by rw [r3]; rfl) fun z hz ↦ (k3 z hz).2.2,
      flatMap_rows (by rw [r4]; rfl) fun z hz ↦ (k4 z hz).2,
      flatMap_rows (by rw [r5]; rfl) fun z hz ↦ (k5 z hz).2]

private theorem DaCtx.mem_tablePushes (h : DaCtx c pi w) {u : Tuple} :
    u ∈ tableFlushes .push c w ↔
      (∃ z < 32768, u ∈ cellsPushes z (w.cell 0 z)) ∨
      (∃ z < 16384, u ∈ weightsPushes z (w.cell 1 z)) ∨
      (∃ z < 4095, u ∈ merklePushes z (w.cell 2 z)) ∨
      (∃ z < 32, u ∈ blobsPushes z (w.cell 3 z)) ∨
      u ∈ headPushes (w.cell 4 0) := by
  rw [h.flushes.1]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, Nat.lt_one_iff, exists_eq_left,
    List.not_mem_nil, or_false]

private theorem DaCtx.mem_pushes (h : DaCtx c pi w) {u : Tuple} :
    u ∈ pushes c pi w ↔
      u = publicTuple c pi ∨
      (∃ z < 32768, u ∈ cellsPushes z (w.cell 0 z)) ∨
      (∃ z < 16384, u ∈ weightsPushes z (w.cell 1 z)) ∨
      (∃ z < 4095, u ∈ merklePushes z (w.cell 2 z)) ∨
      (∃ z < 32, u ∈ blobsPushes z (w.cell 3 z)) ∨
      u ∈ headPushes (w.cell 4 0) ∨
      u ∈ keccakFlushes c w := by
  rw [LeanCircuitFormal.mem_pushes, h.mem_tablePushes]
  simp only [or_assoc]

private theorem DaCtx.mem_pulls (h : DaCtx c pi w) {u : Tuple} :
    u ∈ pulls c w ↔
      (∃ z < 32768, u ∈ cellsPulls z (w.cell 0 z)) ∨
      (∃ z < 16384, u ∈ weightsPulls z (w.cell 1 z)) ∨
      (∃ z < 4095, u ∈ merklePulls z (w.cell 2 z)) ∨
      (∃ z < 32, u ∈ blobsPulls z (w.cell 3 z)) ∨
      u ∈ headPulls (w.cell 4 0) ∨
      u ∈ daStmtPulls (w.cell 5 0) := by
  rw [LeanCircuitFormal.mem_pulls, h.flushes.2.1]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, Nat.lt_one_iff, exists_eq_left]

private theorem DaCtx.pull_cells (h : DaCtx c pi w) {z : Nat} (hz : z < 32768) {u : Tuple}
    (hu : u ∈ cellsPulls z (w.cell 0 z)) : u ∈ pulls c w := h.mem_pulls.2 (.inl ⟨z, hz, hu⟩)

private theorem DaCtx.pull_weights (h : DaCtx c pi w) {z : Nat} (hz : z < 16384) {u : Tuple}
    (hu : u ∈ weightsPulls z (w.cell 1 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inl ⟨z, hz, hu⟩))

private theorem DaCtx.pull_merkle (h : DaCtx c pi w) {z : Nat} (hz : z < 4095) {u : Tuple}
    (hu : u ∈ merklePulls z (w.cell 2 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inl ⟨z, hz, hu⟩)))

private theorem DaCtx.pull_blobs (h : DaCtx c pi w) {z : Nat} (hz : z < 32) {u : Tuple}
    (hu : u ∈ blobsPulls z (w.cell 3 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inr (.inl ⟨z, hz, hu⟩))))

private theorem DaCtx.pull_head (h : DaCtx c pi w) {u : Tuple}
    (hu : u ∈ headPulls (w.cell 4 0)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inr (.inr (.inl hu)))))

private theorem DaCtx.pull_stmt (h : DaCtx c pi w) {u : Tuple}
    (hu : u ∈ daStmtPulls (w.cell 5 0)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inr (.inr (.inr hu)))))

/-! ### Push membership characterizations -/

private theorem mem_cellsPushes {z : Nat} {r : Row} {u : Tuple} :
    u ∈ cellsPushes z r ↔
      u = tupleOf [word accCh, gp (1025 * (z / 1024) + z % 1024 + 1), cellsSum0 r, cellsSum1 r] := by
  simp [cellsPushes]

private theorem mem_weightsPushes {z : Nat} {r : Row} {u : Tuple} :
    u ∈ weightsPushes z r ↔
      u = tupleOf [word zCh, gp (z + 1), r 2, r 3] ∨
      ∃ b < 32, u = tupleOf [word weightCh, gp (16384 * b + z), r 89, r 90] := by
  simp only [weightsPushes, List.mem_cons, List.mem_map, List.mem_range, eq_comm]

private theorem mem_merklePushes {z : Nat} {r : Row} {u : Tuple} :
    u ∈ merklePushes z r ↔
      (15 ≤ z ∧ z < 31) ∧
      (u = tupleOf [word blobRootCh, gp (2 * (z - 15)), r 0, r 1, r 2, r 3] ∨
       u = tupleOf [word blobRootCh, gp (2 * (z - 15) + 1), r 16, r 17, r 18, r 19]) := by
  simp only [merklePushes, mem_gated, ind_eq_one, List.mem_cons, List.not_mem_nil, or_false]

private theorem mem_blobsPushes {z : Nat} {r : Row} {u : Tuple} :
    u ∈ blobsPushes z r ↔
      u = tupleOf [word activeCh, gp (z + 1), r 5] ∨
      (r 6 = 1 ∧ u = tupleOf [word countCh, word (z + 1).toUInt64]) := by
  simp only [blobsPushes, List.mem_append, List.mem_singleton, mem_gated]

private theorem mem_headPushes {r : Row} {u : Tuple} :
    u ∈ headPushes r ↔
      u = tupleOf [word zCh, gp 0, r 33, r 34] ∨
      (∃ b < 32, u = tupleOf [word accCh, gp (1025 * b), 0, 0]) ∨
      u = tupleOf [word activeCh, gp 0, 1] := by
  simp only [headPushes, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range, eq_comm,
    or_assoc]

/-! ### Keccak discipline -/

private theorem reqs_cellsPulls (z : Nat) (r : Row) :
    reqs (cellsPulls z r) = (List.range 2).map fun s ↦ gp (4098 + 2 * z + s) := by
  have hg : ∀ g l, reqs l = [] → reqs (gated g l) = [] := fun g l h ↦
    List.eq_nil_of_sublist_nil (h ▸ reqs_gated g l)
  have hw : reqs (cellsWeightPulls z r) = [] := by
    apply reqs_eq_nil
    intro u hu
    obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 hu
    split_ifs at hs
    · rw [List.mem_singleton.1 hs]
      exact chanId_ne_in0 (n := 7) (by decide) (by decide)
    · rw [List.mem_singleton.1 (mem_gated.1 hs).2]
      exact chanId_ne_in0 (n := 7) (by decide) (by decide)
  rw [cellsPulls, reqs_append, reqs_append, reqs_append, reqs_append, reqs_append,
    reqs_kin, reqs_kout0, reqs_kout1, reqs_kout2, reqs_nil, reqs_kin,
    hg _ _ (by rw [reqs_kout0, reqs_kout1, reqs_kout2, reqs_nil]), hw,
    reqs_chan (n := 8) (by decide) (by decide), reqs_nil]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, Nat.add_zero]
  rw [show 4099 + 2 * z = 4098 + 2 * z + 1 by omega]

private theorem reqs_weightsPulls (z : Nat) (r : Row) : reqs (weightsPulls z r) = [] := by
  rw [weightsPulls, reqs_chan (n := 9) (by decide) (by decide), reqs_nil]

private theorem reqs_merklePulls (z : Nat) (r : Row) :
    reqs (merklePulls z r) = (List.range 1).map fun s ↦ gp (1 + 1 * z + s) := by
  rw [merklePulls, reqs_append, reqs_kout0, reqs_kout1, reqs_kout0, reqs_kout1, reqs_nil, reqs_kin]
  simp

private theorem reqs_blobsPulls (z : Nat) (r : Row) : reqs (blobsPulls z r) = [] := by
  rw [blobsPulls, reqs_chan (n := 10) (by decide) (by decide),
    reqs_chan (n := 11) (by decide) (by decide), reqs_nil]

private theorem reqs_headPulls (r : Row) :
    reqs (headPulls r) = (List.range 2).map fun s ↦ gp (4096 + 2 * 0 + s) := by
  have hacc : reqs ((List.range 32).map fun b ↦ tupleOf [word accCh, gp (1025 * b + 1024), 0, 0]) = [] := by
    apply reqs_eq_nil
    intro u hu
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hu
    exact chanId_ne_in0 (n := 8) (by decide) (by decide)
  rw [headPulls, reqs_append, reqs_append, reqs_append, reqs_append, reqs_append, reqs_append,
    reqs_kout0, reqs_kout1, reqs_nil, reqs_kin, reqs_kout0, reqs_kout1, reqs_nil,
    reqs_kin, reqs_chan (n := 9) (by decide) (by decide), reqs_nil, hacc,
    reqs_chan (n := 11) (by decide) (by decide), reqs_chan (n := 12) (by decide) (by decide), reqs_nil]
  simp [List.range_succ]

private theorem reqs_daStmtPulls (r : Row) :
    reqs (daStmtPulls r) = (List.range 1).map fun s ↦ gp (69634 + 1 * 0 + s) := by
  rw [daStmtPulls, show shared16.publicId = chanId 1 from rfl, reqs_append, reqs_append,
    reqs_chan (n := 1) (by decide) (by decide), reqs_kout0, reqs_kout1, reqs_nil, reqs_kin,
    reqs_kout0, reqs_kout1, reqs_nil]
  simp [stmtReq]

private theorem DaCtx.discipline (h : DaCtx c pi w) : KeccakDiscipline c w where
  channels := h.keccakChannels ▸ kch_nodup
  publicChannel := by
    rw [h.keccakChannels, h.publicChannel]
    exact chanId_not_mem_kch (n := 1) (by decide) (by decide)
  tablePushes u hu := by
    rw [h.keccakChannels]
    rcases h.mem_tablePushes.1 hu with ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | hu
    · rw [mem_cellsPushes.1 hu]; exact chanId_not_mem_kch (n := 8) (by decide) (by decide)
    · rcases mem_weightsPushes.1 hu with rfl | ⟨b, -, rfl⟩
      · exact chanId_not_mem_kch (n := 9) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 7) (by decide) (by decide)
    · rcases (mem_merklePushes.1 hu).2 with rfl | rfl <;>
        exact chanId_not_mem_kch (n := 10) (by decide) (by decide)
    · rcases mem_blobsPushes.1 hu with rfl | ⟨-, rfl⟩
      · exact chanId_not_mem_kch (n := 11) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 12) (by decide) (by decide)
    · rcases mem_headPushes.1 hu with rfl | ⟨b, -, rfl⟩ | rfl
      · exact chanId_not_mem_kch (n := 9) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 8) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 11) (by decide) (by decide)
  requests := by
    rw [h.keccakChannels, h.flushes.2.1]
    change (reqs _).Nodup
    have hnil : ∀ n, (List.range n).flatMap (fun _ ↦ ([] : List K)) = [] := fun n ↦ by
      simp [List.flatMap_eq_nil_iff]
    simp only [reqs_append, reqs_flatMap, reqs_weightsPulls, reqs_blobsPulls, hnil,
      List.nil_append]
    have hsub :=
      (block_sublist 4098 2 32768 (fun z ↦ reqs (cellsPulls z (w.cell 0 z))) fun z _ ↦ by
        simp [reqs_cellsPulls]).append <|
      (block_sublist 1 1 4095 (fun z ↦ reqs (merklePulls z (w.cell 2 z))) fun z _ ↦ by
        simp [reqs_merklePulls]).append <|
      (block_sublist 4096 2 1 (fun _ ↦ reqs (headPulls (w.cell 4 0))) fun z hz ↦ by
        obtain rfl : z = 0 := by omega
        simp [reqs_headPulls]).append <|
      block_sublist 69634 1 1 (fun _ ↦ reqs (daStmtPulls (w.cell 5 0))) fun z hz ↦ by
        obtain rfl : z = 0 := by omega
        simp [reqs_daStmtPulls]
    refine List.Nodup.sublist hsub ?_
    simp only [← List.map_append]
    refine List.Nodup.map_on (fun x hx y hy hxy ↦ gpow_inj ?_ ?_ hxy) ?_
    · simp only [List.mem_append, List.mem_range'_1] at hx; omega
    · simp only [List.mem_append, List.mem_range'_1] at hy; omega
    · simp only [List.nodup_append, List.mem_append, List.mem_range'_1]
      split_ands <;> first | exact List.nodup_range' | (intro a ha b hb; omega)

/-! ### Channel push classification and distinct keys -/

private theorem DaCtx.keccak_chan (h : DaCtx c pi w) {u : Tuple} (hu : u ∈ keccakFlushes c w) :
    ∃ m : UInt64, 2 ≤ m.toNat ∧ m.toNat ≤ 6 ∧ u 0 = word (chanId m) := by
  obtain ⟨z, -, hz⟩ := mem_keccakFlushes.1 hu
  rw [h.keccakChannels] at hz
  rcases mem_keccakRowFlushes.1 hz with rfl | rfl | rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [⟨2, by decide, by decide, rfl⟩, ⟨3, by decide, by decide, rfl⟩,
    ⟨4, by decide, by decide, rfl⟩, ⟨5, by decide, by decide, rfl⟩, ⟨6, by decide, by decide, rfl⟩]

private theorem DaCtx.push_table (h : DaCtx c pi w) {u : Tuple} (hu : u ∈ pushes c pi w) {n : UInt64}
    (h0 : u 0 = word (chanId n)) (h7 : 7 ≤ n.toNat) (h16 : n.toNat < 16) :
    (∃ z < 32768, u ∈ cellsPushes z (w.cell 0 z)) ∨
    (∃ z < 16384, u ∈ weightsPushes z (w.cell 1 z)) ∨
    (∃ z < 4095, u ∈ merklePushes z (w.cell 2 z)) ∨
    (∃ z < 32, u ∈ blobsPushes z (w.cell 3 z)) ∨
    u ∈ headPushes (w.cell 4 0) := by
  rcases h.mem_pushes.1 hu with rfl | hu | hu | hu | hu | hu | hu
  · refine absurd h0 ?_
    change word c.publicChannel ≠ _
    rw [h.publicChannel]
    exact chanId_ne (by decide) h16 (by simp; omega)
  · exact .inl hu
  · exact .inr (.inl hu)
  · exact .inr (.inr (.inl hu))
  · exact .inr (.inr (.inr (.inl hu)))
  · exact .inr (.inr (.inr (.inr hu)))
  · obtain ⟨m, hm2, hm6, hm⟩ := h.keccak_chan hu
    exact absurd (hm.symm.trans h0) (chanId_ne (by omega) h16 (by omega))

set_option hygiene false in
local macro "da_chan_absurd" : tactic => `(tactic|
  (simp only [tupleOf_cons_zero] at h0
   exact absurd h0 (chanId_ne (by decide) (by decide) (by decide))))

private theorem DaCtx.push1 (h : DaCtx c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word (chanId 1)) : u = publicTuple c pi := by
  rcases h.mem_pushes.1 hu with rfl | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | hu | hu
  · rfl
  · rw [mem_cellsPushes.1 hu] at h0; da_chan_absurd
  · rcases mem_weightsPushes.1 hu with rfl | ⟨b, -, rfl⟩ <;> da_chan_absurd
  · rcases (mem_merklePushes.1 hu).2 with rfl | rfl <;> da_chan_absurd
  · rcases mem_blobsPushes.1 hu with rfl | ⟨-, rfl⟩ <;> da_chan_absurd
  · rcases mem_headPushes.1 hu with rfl | ⟨b, -, rfl⟩ | rfl <;> da_chan_absurd
  · obtain ⟨m, hm2, hm6, hm⟩ := h.keccak_chan hu
    exact absurd (hm.symm.trans h0) (chanId_ne (by omega) (by decide) (by simp; omega))

private theorem DaCtx.push7 (h : DaCtx c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word weightCh) :
    ∃ i < 16384, ∃ b < 32, u = tupleOf [word weightCh, gp (16384 * b + i), w.cell 1 i 89, w.cell 1 i 90] := by
  rcases h.push_table hu h0 (by decide) (by decide) with ⟨z, -, hu⟩ | ⟨i, hi, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | hu
  · rw [mem_cellsPushes.1 hu] at h0; da_chan_absurd
  · rcases mem_weightsPushes.1 hu with rfl | ⟨b, hb, rfl⟩
    · da_chan_absurd
    · exact ⟨i, hi, b, hb, rfl⟩
  · rcases (mem_merklePushes.1 hu).2 with rfl | rfl <;> da_chan_absurd
  · rcases mem_blobsPushes.1 hu with rfl | ⟨-, rfl⟩ <;> da_chan_absurd
  · rcases mem_headPushes.1 hu with rfl | ⟨b, -, rfl⟩ | rfl <;> da_chan_absurd

private theorem DaCtx.keys7 (h : DaCtx c pi w) :
    ∀ p ∈ pushes c pi w, ∀ q ∈ pushes c pi w, p 0 = word weightCh → q 0 = word weightCh → p 1 = q 1 → p = q := by
  intro p hp q hq hp0 hq0 h1
  obtain ⟨i, hi, b, hb, rfl⟩ := h.push7 hp hp0
  obtain ⟨i', hi', b', hb', rfl⟩ := h.push7 hq hq0
  have heq := gp_inj (by omega) (by omega) h1
  have : i = i' := by omega
  have : b = b' := by omega
  subst_vars; rfl

private theorem DaCtx.push8 (h : DaCtx c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word accCh) :
    (∃ z < 32768, u = tupleOf [word accCh, gp (1025 * (z / 1024) + z % 1024 + 1),
      cellsSum0 (w.cell 0 z), cellsSum1 (w.cell 0 z)]) ∨
    ∃ b < 32, u = tupleOf [word accCh, gp (1025 * b), 0, 0] := by
  rcases h.push_table hu h0 (by decide) (by decide) with ⟨z, hz, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | hu
  · exact .inl ⟨z, hz, mem_cellsPushes.1 hu⟩
  · rcases mem_weightsPushes.1 hu with rfl | ⟨b, -, rfl⟩ <;> da_chan_absurd
  · rcases (mem_merklePushes.1 hu).2 with rfl | rfl <;> da_chan_absurd
  · rcases mem_blobsPushes.1 hu with rfl | ⟨-, rfl⟩ <;> da_chan_absurd
  · rcases mem_headPushes.1 hu with rfl | ⟨b, hb, rfl⟩ | rfl
    · da_chan_absurd
    · exact .inr ⟨b, hb, rfl⟩
    · da_chan_absurd

private theorem DaCtx.keys8 (h : DaCtx c pi w) :
    ∀ p ∈ pushes c pi w, ∀ q ∈ pushes c pi w, p 0 = word accCh → q 0 = word accCh → p 1 = q 1 → p = q := by
  intro p hp q hq hp0 hq0 h1
  rcases h.push8 hp hp0 with ⟨z, hz, rfl⟩ | ⟨b, hb, rfl⟩ <;>
    rcases h.push8 hq hq0 with ⟨z', hz', rfl⟩ | ⟨b', hb', rfl⟩
  · have heq := gp_inj (by omega) (by omega) h1
    have : z = z' := by omega
    subst this; rfl
  · have heq := gp_inj (by omega) (by omega) h1; omega
  · have heq := gp_inj (by omega) (by omega) h1; omega
  · have heq := gp_inj (by omega) (by omega) h1
    have : b = b' := by omega
    subst this; rfl

private theorem DaCtx.push9 (h : DaCtx c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word zCh) :
    (∃ i < 16384, u = tupleOf [word zCh, gp (i + 1), w.cell 1 i 2, w.cell 1 i 3]) ∨
    u = tupleOf [word zCh, gp 0, w.cell 4 0 33, w.cell 4 0 34] := by
  rcases h.push_table hu h0 (by decide) (by decide) with ⟨z, -, hu⟩ | ⟨i, hi, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | hu
  · rw [mem_cellsPushes.1 hu] at h0; da_chan_absurd
  · rcases mem_weightsPushes.1 hu with rfl | ⟨b, -, rfl⟩
    · exact .inl ⟨i, hi, rfl⟩
    · da_chan_absurd
  · rcases (mem_merklePushes.1 hu).2 with rfl | rfl <;> da_chan_absurd
  · rcases mem_blobsPushes.1 hu with rfl | ⟨-, rfl⟩ <;> da_chan_absurd
  · rcases mem_headPushes.1 hu with rfl | ⟨b, -, rfl⟩ | rfl
    · exact .inr rfl
    · da_chan_absurd
    · da_chan_absurd

private theorem DaCtx.keys9 (h : DaCtx c pi w) :
    ∀ p ∈ pushes c pi w, ∀ q ∈ pushes c pi w, p 0 = word zCh → q 0 = word zCh → p 1 = q 1 → p = q := by
  intro p hp q hq hp0 hq0 h1
  rcases h.push9 hp hp0 with ⟨i, hi, rfl⟩ | rfl <;>
    rcases h.push9 hq hq0 with ⟨i', hi', rfl⟩ | rfl
  · have heq := gp_inj (by omega) (by omega) h1
    have : i = i' := by omega
    subst this; rfl
  · have heq := gp_inj (by omega) (by omega) h1; omega
  · have heq := gp_inj (by omega) (by omega) h1; omega
  · rfl

private theorem DaCtx.push10 (h : DaCtx c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word blobRootCh) :
    ∃ z, (15 ≤ z ∧ z < 31) ∧
      (u = tupleOf [word blobRootCh, gp (2 * (z - 15)), w.cell 2 z 0, w.cell 2 z 1, w.cell 2 z 2, w.cell 2 z 3] ∨
       u = tupleOf [word blobRootCh, gp (2 * (z - 15) + 1), w.cell 2 z 16, w.cell 2 z 17, w.cell 2 z 18, w.cell 2 z 19]) := by
  rcases h.push_table hu h0 (by decide) (by decide) with ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | hu
  · rw [mem_cellsPushes.1 hu] at h0; da_chan_absurd
  · rcases mem_weightsPushes.1 hu with rfl | ⟨b, -, rfl⟩ <;> da_chan_absurd
  · exact ⟨z, mem_merklePushes.1 hu⟩
  · rcases mem_blobsPushes.1 hu with rfl | ⟨-, rfl⟩ <;> da_chan_absurd
  · rcases mem_headPushes.1 hu with rfl | ⟨b, -, rfl⟩ | rfl <;> da_chan_absurd

private theorem DaCtx.keys10 (h : DaCtx c pi w) :
    ∀ p ∈ pushes c pi w, ∀ q ∈ pushes c pi w, p 0 = word blobRootCh → q 0 = word blobRootCh → p 1 = q 1 → p = q := by
  intro p hp q hq hp0 hq0 h1
  obtain ⟨z, ⟨hz1, hz2⟩, hp'⟩ := h.push10 hp hp0
  obtain ⟨z', ⟨hz1', hz2'⟩, hq'⟩ := h.push10 hq hq0
  rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
  · have heq := gp_inj (by omega) (by omega) h1
    have : z = z' := by omega
    subst this; rfl
  · have heq := gp_inj (by omega) (by omega) h1; omega
  · have heq := gp_inj (by omega) (by omega) h1; omega
  · have heq := gp_inj (by omega) (by omega) h1
    have : z = z' := by omega
    subst this; rfl

private theorem DaCtx.push11 (h : DaCtx c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word activeCh) :
    (∃ b < 32, u = tupleOf [word activeCh, gp (b + 1), w.cell 3 b 5]) ∨
    u = tupleOf [word activeCh, gp 0, 1] := by
  rcases h.push_table hu h0 (by decide) (by decide) with ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨b, hb, hu⟩ | hu
  · rw [mem_cellsPushes.1 hu] at h0; da_chan_absurd
  · rcases mem_weightsPushes.1 hu with rfl | ⟨b, -, rfl⟩ <;> da_chan_absurd
  · rcases (mem_merklePushes.1 hu).2 with rfl | rfl <;> da_chan_absurd
  · rcases mem_blobsPushes.1 hu with rfl | ⟨-, rfl⟩
    · exact .inl ⟨b, hb, rfl⟩
    · da_chan_absurd
  · rcases mem_headPushes.1 hu with rfl | ⟨b, -, rfl⟩ | rfl
    · da_chan_absurd
    · da_chan_absurd
    · exact .inr rfl

private theorem DaCtx.keys11 (h : DaCtx c pi w) :
    ∀ p ∈ pushes c pi w, ∀ q ∈ pushes c pi w, p 0 = word activeCh → q 0 = word activeCh → p 1 = q 1 → p = q := by
  intro p hp q hq hp0 hq0 h1
  rcases h.push11 hp hp0 with ⟨b, hb, rfl⟩ | rfl <;>
    rcases h.push11 hq hq0 with ⟨b', hb', rfl⟩ | rfl
  · have heq := gp_inj (by omega) (by omega) h1
    have : b = b' := by omega
    subst this; rfl
  · have heq := gp_inj (by omega) (by omega) h1; omega
  · have heq := gp_inj (by omega) (by omega) h1; omega
  · rfl

private theorem DaCtx.push12 (h : DaCtx c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word countCh) :
    ∃ b < 32, w.cell 3 b 6 = 1 ∧ u = tupleOf [word countCh, word (b + 1).toUInt64] := by
  rcases h.push_table hu h0 (by decide) (by decide) with ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨b, hb, hu⟩ | hu
  · rw [mem_cellsPushes.1 hu] at h0; da_chan_absurd
  · rcases mem_weightsPushes.1 hu with rfl | ⟨b, -, rfl⟩ <;> da_chan_absurd
  · rcases (mem_merklePushes.1 hu).2 with rfl | rfl <;> da_chan_absurd
  · rcases mem_blobsPushes.1 hu with rfl | ⟨h6, rfl⟩
    · da_chan_absurd
    · exact ⟨b, hb, h6, rfl⟩
  · rcases mem_headPushes.1 hu with rfl | ⟨b, -, rfl⟩ | rfl <;> da_chan_absurd

/-! ### Generic Keccak call extraction -/

private theorem DaCtx.kcall (h : DaCtx c pi w) {req : K} {I O : Nat → K} {n : Nat} (hn : n ≤ 25)
    (hI : ∀ u ∈ kin req I, u ∈ pulls c w) (h0 : kout0 req O ∈ pulls c w)
    (h1 : 2 < n → kout1 req O ∈ pulls c w) (h2 : 16 < n → kout2 req O ∈ pulls c w) :
    KCall I O n := by
  have out_state : ∀ {u : Tuple} (_ : u ∈ pulls c w) (k : Fin 3) (_ : u 0 = word (outPart kch k).1),
      ∃ s, InPulled c w (u 1) s ∧ u = tupleOf (word (outPart kch k).1 :: u 1 ::
        lanes (keccakF1600 s) (outPart kch k).2.1 (outPart kch k).2.2) := by
    intro u hu k hk
    obtain ⟨s, ha, hb, he⟩ := keccak_out h.sat h.discipline hu k (by rw [h.keccakChannels]; exact hk)
    rw [h.keccakChannels] at ha hb he
    exact ⟨s, ⟨ha, hb⟩, he⟩
  have state_eq : ∀ {s s' : KeccakState}, InPulled c w req s → InPulled c w req s' → s = s' := by
    intro s s' hs hs'
    have e0 := keccak_in_unique h.sat h.discipline hs.1 hs'.1 rfl
      (Or.inl (by rw [h.keccakChannels]; rfl)) rfl
    have e1 := keccak_in_unique h.sat h.discipline hs.2 hs'.2 rfl
      (Or.inr (by rw [h.keccakChannels]; rfl)) rfl
    have l0 := list_eq_of_tupleOf e0 (by simp) (by simp)
    have l1 := list_eq_of_tupleOf e1 (by simp) (by simp)
    simp only [List.cons.injEq, true_and] at l0 l1
    exact state_eq_of_lanes l0 l1
  have in_lanes : ∀ {s : KeccakState}, InPulled c w req s →
      ∀ l < 25, I l = word (LeanVM.Semantics.Keccak.lane s l) := by
    intro s hs
    have e0 := keccak_in_unique h.sat h.discipline (hI _ List.mem_cons_self) hs.1 rfl
      (Or.inl (by rw [h.keccakChannels]; rfl)) rfl
    have e1 := keccak_in_unique h.sat h.discipline
      (hI _ (List.mem_cons_of_mem _ List.mem_cons_self)) hs.2 rfl
      (Or.inr (by rw [h.keccakChannels]; rfl)) rfl
    have l0 := list_eq_of_tupleOf e0 (by simp) (by simp)
    have l1 := list_eq_of_tupleOf e1 (by simp) (by simp)
    simp only [List.cons.injEq, true_and, lanes_eq_map, List.map_inj_left, List.mem_range,
      Nat.zero_add] at l0 l1
    intro l hl
    by_cases hl14 : l < 14
    · exact l0 l hl14
    · have := l1 (l - 14) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this
  obtain ⟨s, hs, e0⟩ := out_state h0 0 rfl
  refine ⟨s, in_lanes hs, fun l hl ↦ ?_⟩
  by_cases h2' : l < 2
  · have l0 := list_eq_of_tupleOf e0 (by simp [outPart]) (by simp)
    simp only [outPart, List.cons.injEq, true_and, lanes_eq_map, List.map_inj_left, List.mem_range,
      Nat.zero_add] at l0
    exact l0.2 l h2'
  · by_cases h16 : l < 16
    · obtain ⟨s', hs', e1⟩ := out_state (h1 (by omega)) 1 rfl
      obtain rfl := state_eq hs hs'
      have l1 := list_eq_of_tupleOf e1 (by simp [outPart]) (by simp)
      simp only [outPart, List.cons.injEq, true_and, lanes_eq_map, List.map_inj_left, List.mem_range] at l1
      simpa [Nat.add_sub_cancel' (by omega : 2 ≤ l)] using l1.2 (l - 2) (by omega)
    · obtain ⟨s', hs', e2⟩ := out_state (h2 (by omega)) 2 rfl
      obtain rfl := state_eq hs hs'
      have l2 := list_eq_of_tupleOf e2 (by simp [outPart]) (by simp)
      simp only [outPart, List.cons.injEq, true_and, lanes_eq_map, List.map_inj_left, List.mem_range] at l2
      simpa [Nat.add_sub_cancel' (by omega : 16 ≤ l)] using l2.2 (l - 16) (by omega)

/-! ### Main theorem: `DaLinks` from a satisfying witness -/

private theorem DaCtx.links (h : DaCtx c pi w) : DaLinks w.cell pi where
  cellsRow _ hz := h.flushes.2.2.1 _ hz
  weightsRow _ hz := h.flushes.2.2.2.1 _ hz
  blobsRow _ hb := h.flushes.2.2.2.2 _ hb
  cellsWeight z hz s hs hvalid := by
    have hwmem : tupleOf [word weightCh, gp (128 * (z / 8) + 17 * (z % 8) + s),
        w.cell 0 z (91 + 2 * s), w.cell 0 z (92 + 2 * s)] ∈ cellsWeightPulls z (w.cell 0 z) := by
      rw [cellsWeightPulls, List.mem_flatMap]
      refine ⟨s, List.mem_range.2 hs, ?_⟩
      by_cases h9 : s < 9
      · simp [h9]
      · have hne7 : z % 8 ≠ 7 := by rcases hvalid with h' | h' <;> omega
        simp [h9, mem_gated, ind_eq_one, hne7]
    have hu := h.pull_cells hz (mem_append_left _ (mem_append_right _ hwmem))
    set i := 128 * ((z % 1024) / 8) + 17 * (z % 8) + s
    have hi : i < 16384 := by
      have h17 : 17 * (z % 8) + s < 128 := by rcases hvalid with h' | h' <;> omega
      omega
    have hp := h.mem_pushes.2 (.inr (.inr (.inl ⟨i, hi, mem_weightsPushes.2
      (.inr ⟨z / 1024, by omega, rfl⟩)⟩)))
    have hkey : 128 * (z / 8) + 17 * (z % 8) + s = 16384 * (z / 1024) + i := by omega
    have e := pull_eq_push h.sat h.keys7 hu hp rfl rfl (gp_congr hkey)
    exact ⟨congrFun e 2, congrFun e 3⟩
  accStart b hb := by
    have hu := h.pull_cells (z := 1024 * b) (by omega) (mem_append_right _ (mem_singleton_self _))
    have hp := h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inr (.inl (mem_headPushes.2
      (.inr (.inl ⟨b, hb, rfl⟩)))))))))
    have hkey : 1025 * (1024 * b / 1024) + 1024 * b % 1024 = 1025 * b := by omega
    have e := pull_eq_push h.sat h.keys8 hu hp rfl rfl (gp_congr hkey)
    exact ⟨congrFun e 2, congrFun e 3⟩
  accNext z hz hne := by
    have hu := h.pull_cells (z := z + 1) (by omega) (mem_append_right _ (mem_singleton_self _))
    have hp := h.mem_pushes.2 (.inr (.inl ⟨z, hz, mem_cellsPushes.2 rfl⟩))
    have hkey : 1025 * ((z + 1) / 1024) + (z + 1) % 1024 = 1025 * (z / 1024) + z % 1024 + 1 := by omega
    have e := pull_eq_push h.sat h.keys8 hu hp rfl rfl (gp_congr hkey)
    exact ⟨congrFun e 2, congrFun e 3⟩
  accEnd b hb := by
    have hu := h.pull_head (mem_append_left _ (mem_append_right _
      (List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩)))
    have hp := h.mem_pushes.2 (.inr (.inl ⟨1024 * b + 1023, by omega, mem_cellsPushes.2 rfl⟩))
    have hkey : 1025 * b + 1024 = 1025 * ((1024 * b + 1023) / 1024) + (1024 * b + 1023) % 1024 + 1 := by omega
    have e := pull_eq_push h.sat h.keys8 hu hp rfl rfl (gp_congr hkey)
    exact ⟨(congrFun e 2).symm, (congrFun e 3).symm⟩
  zStart := by
    have hu := h.pull_weights (z := 0) (by decide) (mem_singleton_self _)
    have hp := h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inr (.inl (mem_headPushes.2 (.inl rfl))))))))
    have e := pull_eq_push h.sat h.keys9 hu hp rfl rfl rfl
    exact ⟨congrFun e 2, congrFun e 3⟩
  zNext i hi := by
    have hu := h.pull_weights (z := i + 1) (by omega) (mem_singleton_self _)
    have hp := h.mem_pushes.2 (.inr (.inr (.inl ⟨i, by omega, mem_weightsPushes.2 (.inl rfl)⟩)))
    have e := pull_eq_push h.sat h.keys9 hu hp rfl rfl rfl
    exact ⟨congrFun e 2, congrFun e 3⟩
  blobRoot b hb l hl := by
    have hu := h.pull_blobs hb mem_cons_self
    have hp : (if b % 2 = 0 then
        tupleOf [word blobRootCh, gp (2 * (15 + b / 2 - 15)),
          w.cell 2 (15 + b / 2) 0, w.cell 2 (15 + b / 2) 1, w.cell 2 (15 + b / 2) 2, w.cell 2 (15 + b / 2) 3]
        else
        tupleOf [word blobRootCh, gp (2 * (15 + b / 2 - 15) + 1),
          w.cell 2 (15 + b / 2) 16, w.cell 2 (15 + b / 2) 17, w.cell 2 (15 + b / 2) 18, w.cell 2 (15 + b / 2) 19])
        ∈ pushes c pi w := by
      refine h.mem_pushes.2 (.inr (.inr (.inr (.inl ⟨15 + b / 2, by omega, mem_merklePushes.2 ⟨by omega, ?_⟩⟩))))
      split_ifs <;> simp
    by_cases hev : b % 2 = 0
    · simp only [hev, ↓reduceIte] at hp
      have e := pull_eq_push h.sat h.keys10 hu hp rfl rfl (gp_congr (by omega))
      simp only [hev, Nat.mul_zero, Nat.zero_add]
      interval_cases l <;> [exact congrFun e 2; exact congrFun e 3; exact congrFun e 4; exact congrFun e 5]
    · simp only [hev, ↓reduceIte] at hp
      have h1 : b % 2 = 1 := by omega
      have e := pull_eq_push h.sat h.keys10 hu hp rfl rfl (gp_congr (by omega))
      simp only [h1, Nat.mul_one]
      interval_cases l <;> [exact congrFun e 2; exact congrFun e 3; exact congrFun e 4; exact congrFun e 5]
  activeStart := by
    have hu := h.pull_blobs (z := 0) (by decide) (mem_cons_of_mem _ mem_cons_self)
    have hp := h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inr (.inl (mem_headPushes.2 (.inr (.inr rfl)))))))))
    exact congrFun (pull_eq_push h.sat h.keys11 hu hp rfl rfl rfl) 2
  activeNext b hb := by
    have hu := h.pull_blobs (z := b + 1) (by omega) (mem_cons_of_mem _ mem_cons_self)
    have hp := h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inl ⟨b, by omega, mem_blobsPushes.2 (.inl rfl)⟩)))))
    exact congrFun (pull_eq_push h.sat h.keys11 hu hp rfl rfl rfl) 2
  activeEnd := by
    have hu := h.pull_head (mem_append_right _ mem_cons_self)
    have hp := h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inl ⟨31, by decide, mem_blobsPushes.2 (.inl rfl)⟩)))))
    exact (congrFun (pull_eq_push h.sat h.keys11 hu hp rfl rfl rfl) 2).symm
  countLink := by
    have hu := h.pull_head (mem_append_right _ (mem_cons_of_mem _ mem_cons_self))
    obtain ⟨b, hb, h6, he⟩ := h.push12 (pull_mem_pushes h.sat hu) rfl
    exact ⟨b, hb, h6, congrFun he 1⟩
  cellsA z hz :=
    h.kcall le_rfl
      (fun _ hu ↦ h.pull_cells hz (mem_append_left _ (mem_append_left _ (mem_append_left _
        (mem_append_left _ (mem_append_left _ hu))))))
      (h.pull_cells hz (mem_append_left _ (mem_append_left _ (mem_append_left _
        (mem_append_left _ (mem_append_right _ mem_cons_self))))))
      (fun _ ↦ h.pull_cells hz (mem_append_left _ (mem_append_left _ (mem_append_left _
        (mem_append_left _ (mem_append_right _ (mem_cons_of_mem _ mem_cons_self)))))))
      (fun _ ↦ h.pull_cells hz (mem_append_left _ (mem_append_left _ (mem_append_left _
        (mem_append_left _ (mem_append_right _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))))))
  cellsB z hz h8 := by
    have hI : ∀ u ∈ kin (gp (4099 + 2 * (z - 1))) (absorbAt (w.cell 0 (z - 1)) 59 17), u ∈ pulls c w :=
      fun _ hu ↦ h.pull_cells (z := z - 1) (by omega)
        (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_right _ hu))))
    rw [show 4099 + 2 * (z - 1) = 4097 + 2 * z by omega] at hI
    have hg : ind (z % 8 ≠ 0) = 1 := ind_eq_one.2 h8
    exact h.kcall le_rfl hI
      (h.pull_cells hz (mem_append_left _ (mem_append_left _ (mem_append_right _
        (mem_gated.2 ⟨hg, mem_cons_self⟩)))))
      (fun _ ↦ h.pull_cells hz (mem_append_left _ (mem_append_left _ (mem_append_right _
        (mem_gated.2 ⟨hg, mem_cons_of_mem _ mem_cons_self⟩)))))
      (fun _ ↦ h.pull_cells hz (mem_append_left _ (mem_append_left _ (mem_append_right _
        (mem_gated.2 ⟨hg, mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)⟩)))))
  merkleLeaf leaf hleaf := by
    have hI : ∀ u ∈ kin (gp (4099 + 2 * (8 * leaf + 7))) (absorbAt (w.cell 0 (8 * leaf + 7)) 59 17),
        u ∈ pulls c w :=
      fun _ hu ↦ h.pull_cells (z := 8 * leaf + 7) (by omega)
        (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_right _ hu))))
    set z := 2047 + leaf / 2
    have hz : z < 4095 := by omega
    by_cases hev : leaf % 2 = 0
    · have hreq : merkleChildReq z 0 = gp (4099 + 2 * (8 * leaf + 7)) := by
        unfold merkleChildReq
        have hnot : ¬ (z < 2047) := by omega
        simp only [hnot, ↓reduceIte]
        exact gp_congr (by omega)
      simp only [hev, Nat.mul_zero, Nat.zero_add]
      exact h.kcall (by omega) hI
        (by rw [← hreq]; exact h.pull_merkle hz (mem_append_left _ mem_cons_self))
        (fun _ ↦ by rw [← hreq]; exact h.pull_merkle hz (mem_append_left _ (mem_cons_of_mem _ mem_cons_self)))
        (fun h' ↦ absurd h' (by decide))
    · have h1 : leaf % 2 = 1 := by omega
      have hreq : merkleChildReq z 1 = gp (4099 + 2 * (8 * leaf + 7)) := by
        unfold merkleChildReq
        have hnot : ¬ (z < 2047) := by omega
        simp only [hnot, ↓reduceIte]
        exact gp_congr (by omega)
      simp only [h1, Nat.mul_one]
      exact h.kcall (by omega) hI
        (by rw [← hreq]; exact h.pull_merkle hz (mem_append_left _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))
        (fun _ ↦ by
          rw [← hreq]
          exact h.pull_merkle hz (mem_append_left _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))))
        (fun h' ↦ absurd h' (by decide))
  merkleInner z hz side hside := by
    have hI : ∀ u ∈ kin (gp (1 + (2 * z + 1 + side))) (oneBlockLanes
        [w.cell 2 (2 * z + 1 + side) 0, w.cell 2 (2 * z + 1 + side) 1,
         w.cell 2 (2 * z + 1 + side) 2, w.cell 2 (2 * z + 1 + side) 3,
         w.cell 2 (2 * z + 1 + side) 16, w.cell 2 (2 * z + 1 + side) 17,
         w.cell 2 (2 * z + 1 + side) 18, w.cell 2 (2 * z + 1 + side) 19]), u ∈ pulls c w :=
      fun _ hu ↦ h.pull_merkle (z := 2 * z + 1 + side) (by omega) (mem_append_right _ hu)
    have hreq : merkleChildReq z side = gp (1 + (2 * z + 1 + side)) := by
      unfold merkleChildReq
      simp only [hz, ↓reduceIte]
      exact gp_congr (by omega)
    interval_cases side
    · simp only [Nat.mul_zero, Nat.zero_add]
      exact h.kcall (by omega) hI
        (by rw [← hreq]; exact h.pull_merkle (by omega) (mem_append_left _ mem_cons_self))
        (fun _ ↦ by rw [← hreq]; exact h.pull_merkle (by omega) (mem_append_left _ (mem_cons_of_mem _ mem_cons_self)))
        (fun h' ↦ absurd h' (by decide))
    · simp only [Nat.mul_one]
      exact h.kcall (by omega) hI
        (by rw [← hreq]; exact h.pull_merkle (by omega) (mem_append_left _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))
        (fun _ ↦ by
          rw [← hreq]
          exact h.pull_merkle (by omega) (mem_append_left _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))))
        (fun h' ↦ absurd h' (by decide))
  headRoot :=
    h.kcall (by omega)
      (fun _ hu ↦ h.pull_merkle (z := 0) (by decide) (mem_append_right _ hu))
      (h.pull_head (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _
        (mem_append_left _ (mem_append_left _ mem_cons_self)))))))
      (fun _ ↦ h.pull_head (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _
        (mem_append_left _ (mem_append_left _ (mem_cons_of_mem _ mem_cons_self))))))))
      (fun h' ↦ absurd h' (by decide))
  headCommit :=
    h.kcall (by omega)
      (fun _ hu ↦ h.pull_head (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _
        (mem_append_left _ (mem_append_right _ hu)))))))
      (h.pull_head (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _
        (mem_append_right _ mem_cons_self))))))
      (fun _ ↦ h.pull_head (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _
        (mem_append_right _ (mem_cons_of_mem _ mem_cons_self)))))))
      (fun h' ↦ absurd h' (by decide))
  stmtDaDigest :=
    h.kcall (by omega)
      (fun _ hu ↦ h.pull_head (mem_append_left _ (mem_append_left _ (mem_append_left _
        (mem_append_right _ hu)))))
      (h.pull_stmt (mem_append_left _ (mem_append_left _ (mem_cons_of_mem _ mem_cons_self))))
      (fun _ ↦ h.pull_stmt (mem_append_left _ (mem_append_left _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))))
      (fun h' ↦ absurd h' (by decide))
  stmtCall :=
    h.kcall (by omega)
      (fun _ hu ↦ h.pull_stmt (mem_append_left _ (mem_append_right _ hu)))
      (h.pull_stmt (mem_append_right _ mem_cons_self))
      (fun _ ↦ h.pull_stmt (mem_append_right _ (mem_cons_of_mem _ mem_cons_self)))
      (fun h' ↦ absurd h' (by decide))
  stmtPublic i hi := by
    have hu := h.pull_stmt (mem_append_left _ (mem_append_left _ mem_cons_self))
    have he := h.push1 (pull_mem_pushes h.sat hu) rfl
    have := congrFun he ⟨i + 1, by unfold busWidth; omega⟩
    interval_cases i <;> simpa [tupleOf_apply, publicTuple, List.getD_eq_getElem?_getD] using this

end Context

/-- **A satisfying witness of `buildFixedDaCircuit` satisfies `DaLinks`.** -/
theorem daLinks_of_satisfied {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}
    (hb : buildFixedDaCircuit = .ok c) (hs : Satisfied c pi w) : DaLinks w.cell pi :=
  DaCtx.links ⟨hb, hs⟩

end LeanCircuitFormal.Da

end
