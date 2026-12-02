module

public import LeanCircuitFormal.Xmss.Build
public import LeanCircuitFormal.Bus
public import LeanCircuitFormal.Xmss.Inventory.Requests

/-!
# The bus in the leaf circuit: which tables flush what
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss

/-- A witness satisfying the leaf circuit. -/
structure Ctx (c : Circuit) (pi : LeanVM.Protocol.Digest256) (w : Witness) : Prop where
  build : buildXmssCircuit 16 = .ok c
  sat : Satisfied c pi w

variable {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}

theorem Ctx.keccakChannels (h : Ctx c pi w) : c.keccakChannels = kch := (build_ok h.build).2.1

theorem Ctx.publicChannel (h : Ctx c pi w) : c.publicChannel = chanId 1 := (build_ok h.build).1

/-- The tables' flushes on their rows, and the row facts. -/
theorem Ctx.flushes (h : Ctx c pi w) :
    tableFlushes .push c w =
      (List.range 2048).flatMap (fun z ↦ chainsPushes z (w.cell 0 z)) ++
      ((List.range 128).flatMap (fun _ ↦ ([] : List Tuple)) ++
      ((List.range 16).flatMap (fun z ↦ sigPushes z (w.cell 2 z)) ++
      ((List.range 512).flatMap (fun z ↦ pathPushes z (w.cell 3 z)) ++
      ((List.range 8).flatMap (fun z ↦ claimsPushes z (w.cell 4 z)) ++
      (List.range 1).flatMap (fun _ ↦ ([] : List Tuple)))))) ∧
    tableFlushes .pull c w =
      (List.range 2048).flatMap (fun z ↦ chainsPulls z (w.cell 0 z)) ++
      ((List.range 128).flatMap (fun z ↦ leafPulls z (w.cell 1 z)) ++
      ((List.range 16).flatMap (fun z ↦ sigPulls z (w.cell 2 z)) ++
      ((List.range 512).flatMap (fun z ↦ pathPulls z (w.cell 3 z)) ++
      ((List.range 8).flatMap (fun z ↦ claimsPulls z (w.cell 4 z)) ++
      (List.range 1).flatMap (fun z ↦ stmtPulls (w.cell 5 z)))))) ∧
    (∀ z < 2048, ChainsRow z (w.cell 0 z)) ∧ (∀ z < 128, LeafRow z (w.cell 1 z)) ∧
    (∀ z < 512, PathRow (w.cell 3 z)) ∧ (∀ z < 8, ClaimsRow z (w.cell 4 z)) := by
  obtain ⟨-, -, t0, t1, t2, t3, t4, t5, hT, ⟨r0, l0, c0⟩, ⟨r1, l1, c1⟩, ⟨r2, l2, c2⟩, ⟨r3, l3, c3⟩,
    ⟨r4, l4, c4⟩, ⟨r5, l5, c5⟩⟩ := build_ok h.build
  have k0 := fun z (hz : z < 2048) ↦
    c0 z hz _ (rowOk_of_getElem? h.sat (t := 0) (by rw [hT]; rfl) (by rw [l0]; exact hz))
  have k1 := fun z (hz : z < 128) ↦
    c1 z hz _ (rowOk_of_getElem? h.sat (t := 1) (by rw [hT]; rfl) (by rw [l1]; exact hz))
  have k2 := fun z (hz : z < 16) ↦
    c2 z hz _ (rowOk_of_getElem? h.sat (t := 2) (by rw [hT]; rfl) (by rw [l2]; exact hz))
  have k3 := fun z (hz : z < 512) ↦
    c3 z hz _ (rowOk_of_getElem? h.sat (t := 3) (by rw [hT]; rfl) (by rw [l3]; exact hz))
  have k4 := fun z (hz : z < 8) ↦
    c4 z hz _ (rowOk_of_getElem? h.sat (t := 4) (by rw [hT]; rfl) (by rw [l4]; exact hz))
  have k5 : ∀ z < 1, rowFlushes .push t5 (w.cell 5 z) = [] ∧
      rowFlushes .pull t5 (w.cell 5 z) = stmtPulls (w.cell 5 z) := by
    intro z hz
    obtain rfl : z = 0 := by omega
    exact c5 _ (rowOk_of_getElem? h.sat (t := 5) (by rw [hT]; rfl) (by rw [l5]; exact hz))
  refine ⟨?_, ?_, fun z hz ↦ (k0 z hz).1, fun z hz ↦ (k1 z hz).1, fun z hz ↦ (k3 z hz).1,
    fun z hz ↦ (k4 z hz).1⟩
  · rw [tableFlushes_six hT, flatMap_rows (by rw [r0]; rfl) fun z hz ↦ (k0 z hz).2.1,
      flatMap_rows (by rw [r1]; rfl) fun z hz ↦ (k1 z hz).2.1,
      flatMap_rows (by rw [r2]; rfl) fun z hz ↦ (k2 z hz).1,
      flatMap_rows (by rw [r3]; rfl) fun z hz ↦ (k3 z hz).2.1,
      flatMap_rows (by rw [r4]; rfl) fun z hz ↦ (k4 z hz).2.1,
      flatMap_rows (by rw [r5]; rfl) fun z hz ↦ (k5 z hz).1]
  · rw [tableFlushes_six hT, flatMap_rows (by rw [r0]; rfl) fun z hz ↦ (k0 z hz).2.2,
      flatMap_rows (by rw [r1]; rfl) fun z hz ↦ (k1 z hz).2.2,
      flatMap_rows (by rw [r2]; rfl) fun z hz ↦ (k2 z hz).2,
      flatMap_rows (by rw [r3]; rfl) fun z hz ↦ (k3 z hz).2.2,
      flatMap_rows (by rw [r4]; rfl) fun z hz ↦ (k4 z hz).2.2,
      flatMap_rows (by rw [r5]; rfl) fun z hz ↦ (k5 z hz).2]

/-- **Every table push**, on the tables' rows. -/
theorem Ctx.mem_tablePushes (h : Ctx c pi w) {u : Tuple} :
    u ∈ tableFlushes .push c w ↔ (∃ z < 2048, u ∈ chainsPushes z (w.cell 0 z)) ∨
      (∃ z < 16, u ∈ sigPushes z (w.cell 2 z)) ∨ (∃ z < 512, u ∈ pathPushes z (w.cell 3 z)) ∨
      (∃ z < 8, u ∈ claimsPushes z (w.cell 4 z)) := by
  rw [h.flushes.1]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.not_mem_nil, and_false,
    exists_false, false_or, or_false]

/-- **Every pushed tuple**: the public tuple, a table row's push, or the Keccak component's. -/
theorem Ctx.mem_pushes (h : Ctx c pi w) {u : Tuple} :
    u ∈ pushes c pi w ↔ u = publicTuple c pi ∨ (∃ z < 2048, u ∈ chainsPushes z (w.cell 0 z)) ∨
      (∃ z < 16, u ∈ sigPushes z (w.cell 2 z)) ∨ (∃ z < 512, u ∈ pathPushes z (w.cell 3 z)) ∨
      (∃ z < 8, u ∈ claimsPushes z (w.cell 4 z)) ∨ u ∈ keccakFlushes c w := by
  rw [LeanCircuitFormal.mem_pushes, h.mem_tablePushes]
  simp only [or_assoc]

theorem Ctx.mem_pulls (h : Ctx c pi w) {u : Tuple} :
    u ∈ pulls c w ↔ (∃ z < 2048, u ∈ chainsPulls z (w.cell 0 z)) ∨
      (∃ z < 128, u ∈ leafPulls z (w.cell 1 z)) ∨ (∃ z < 16, u ∈ sigPulls z (w.cell 2 z)) ∨
      (∃ z < 512, u ∈ pathPulls z (w.cell 3 z)) ∨ (∃ z < 8, u ∈ claimsPulls z (w.cell 4 z)) ∨
      u ∈ stmtPulls (w.cell 5 0) := by
  rw [LeanCircuitFormal.mem_pulls, h.flushes.2.1]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, Nat.lt_one_iff, exists_eq_left]

theorem Ctx.pull_chains (h : Ctx c pi w) {z : Nat} (hz : z < 2048) {u : Tuple}
    (hu : u ∈ chainsPulls z (w.cell 0 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inl ⟨z, hz, hu⟩)

theorem Ctx.pull_leaf (h : Ctx c pi w) {z : Nat} (hz : z < 128) {u : Tuple}
    (hu : u ∈ leafPulls z (w.cell 1 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inl ⟨z, hz, hu⟩))

theorem Ctx.pull_sig (h : Ctx c pi w) {z : Nat} (hz : z < 16) {u : Tuple}
    (hu : u ∈ sigPulls z (w.cell 2 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inl ⟨z, hz, hu⟩)))

theorem Ctx.pull_path (h : Ctx c pi w) {z : Nat} (hz : z < 512) {u : Tuple}
    (hu : u ∈ pathPulls z (w.cell 3 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inr (.inl ⟨z, hz, hu⟩))))

theorem Ctx.pull_claims (h : Ctx c pi w) {z : Nat} (hz : z < 8) {u : Tuple}
    (hu : u ∈ claimsPulls z (w.cell 4 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inr (.inr (.inl ⟨z, hz, hu⟩)))))

theorem Ctx.pull_stmt (h : Ctx c pi w) {u : Tuple} (hu : u ∈ stmtPulls (w.cell 5 0)) :
    u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inr (.inr (.inr hu)))))

theorem Ctx.chainsRow (h : Ctx c pi w) {z : Nat} (hz : z < 2048) : ChainsRow z (w.cell 0 z) :=
  h.flushes.2.2.1 z hz

theorem Ctx.leafRow (h : Ctx c pi w) {z : Nat} (hz : z < 128) : LeafRow z (w.cell 1 z) :=
  h.flushes.2.2.2.1 z hz

theorem Ctx.pathRow (h : Ctx c pi w) {z : Nat} (hz : z < 512) : PathRow (w.cell 3 z) :=
  h.flushes.2.2.2.2.1 z hz

theorem Ctx.claimsRow (h : Ctx c pi w) {z : Nat} (hz : z < 8) : ClaimsRow z (w.cell 4 z) :=
  h.flushes.2.2.2.2.2 z hz

/-- **The Keccak component's discipline holds.** -/
theorem Ctx.discipline (h : Ctx c pi w) : KeccakDiscipline c w where
  channels := h.keccakChannels ▸ kch_nodup
  publicChannel := by
    rw [h.keccakChannels, h.publicChannel]
    exact chanId_not_mem_kch (n := 1) (by decide) (by decide)
  tablePushes u hu := by
    rw [h.keccakChannels]
    rcases h.mem_tablePushes.1 hu with ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩
    exacts [chainsPushes_chan hu, sigPushes_chan hu, pathPushes_chan hu, claimsPushes_chan hu]
  requests := by
    rw [h.keccakChannels, h.flushes.2.1]
    exact reqs_nodup w.cell

end LeanCircuitFormal.Xmss

end
