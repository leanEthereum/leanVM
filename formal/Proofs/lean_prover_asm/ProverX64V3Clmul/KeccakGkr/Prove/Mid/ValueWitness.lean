module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueJob
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValuePre
public import ProverAsm.Witness.Commit
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `AtInstance::value`'s job: its hypotheses hold together (x86-64)

One memory `dm` and one entry state `mW` of the trampoline on which the hypotheses that
`ValueJob` and `WorkerTls` state hold at once, so that none of them is vacuous:

- `vInv_dm`: the job's invariant `VInv`, for one worker, one task of one step, one entry of `eq`
  and of `sums`;
- `tramp_pre`: `ValueTrampSpec`'s precondition on the claim of the one task (`JobSpec`'s: the
  claim's `ClaimPre`, no heap, the runtime, the worker's scratch, the job's bytes and the stack
  off the runtime), with `WORKER_ID`'s cell apart from the job's bytes;
- `worker_dm`: `WorkerIdCell` and `WorkerTls` of the dispatch `wX` whose block of thread-local
  storage is at `0x4000`, `WORKER_ID` at its `@DTPOFF` `0x40`;
- `dispData_wX`: `ValueDispH`'s data facts at once on `wX` and `dm` (`WorkerTls`, `CellOffScratch`,
  `WorkerIdCell`, `WORKER_ID`'s cell not wrapping around) and stack sizes meeting its inequalities;
- `value_witness`: those and `tramp_pre` in one instance.

The labels put `WORKER_ID`'s `tls_index` at `0x1000`, its `@DTPOFF` at `0x40`, the runtime's GOT
slots at `8 j` and every other label at `0`; the runtime's invariant always holds, it owns nothing
and has no live block. The memory is the bytes of a list of apart regions (`Commit.storeAll`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.ValueWitness

open NativeRustcX64 ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll mapped_at mapped_of wordOf_at w z
  gotSlots_at gotWords_of gotApart_at noWrap_of)
open ProverX64V3Clmul.Mle.FillTab (Disp)

@[expose] public section

/-! ## The labels -/

/-- `WORKER_ID`'s `tls_index` at `0x1000`, its `@DTPOFF` `0x40`, the GOT slot of the `j`-th of
`runtimeSyms` at `8 j`, the rest at `0`. -/
instance (priority := high) vLabels : Kraken.Labels where
  label? l := some <|
    if l ∈ gotLabels then Int64.ofNat (8 * gotLabels.idxOf l)
    else if l = workerIdTlsIndex then 0x1000 else if l = workerIdDtpoff then 0x40 else 0

theorem addr_tls : addrOf workerIdTlsIndex = (0x1000 : BitVec 64) := by decide

theorem addr_dtpoff : addrOf workerIdDtpoff = (0x40 : BitVec 64) := by decide

/-- The slot of the `j`-th of `runtimeSyms` is at `8 j`. -/
theorem gotAddr_w : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0 + 8 * runtimeSyms.idxOf l) :=
  by decide +kernel

/-! ## The job -/

/-- The environment: the pointer chain from `0x2000`, the accumulators at `0x3000`. -/
def wE : VEnv :=
  { env := 0x2000, view := 0x2100, run := 0x2200, foldRef := 0x2300, fold := 0x2400,
    chunkP := 0x2500, ai := 0x2700, slots := 0x3000, eq := 0x2600, sums := 0x2800 }

/-- One worker, one task of one step, one entry of `eq` and of `sums`, all zero. -/
def wM : VModel :=
  { T := 1, tasks := 1, chunk := 1, eqLen := 1, sumsLen := 1, eqv := fun _ ↦ ⟨0, 0, 0⟩,
    sumv := fun _ ↦ ⟨0, 0, 0⟩ }

/-- The dispatching thread: its block at `0x4000`, `WORKER_ID` (worker `0`) at `0x4040`, its
`SCRATCH` at `0x5000`, empty. -/
def wX : Disp :=
  { T := 1, p := 0, wp := 0, tb := 0x4000, dtp := 0, cell := 0x4040, w0 := 0,
    tbs := fun _ ↦ 0x5000, off := 0 }

/-- The worker's scratch's lines: none. -/
abbrev lines : Nat → BitVec 64 × Nat := fun _ ↦ (0x40, 0)

/-! ## The memory -/

/-- The regions: the GOT slots, the `tls_index`, the pointer chain, `eq`'s and `sums`' entries,
the accumulators, `WORKER_ID`, the scratch's cell, the stack. -/
def ents : List Ent := [
  (0, 104, z 104), (0x1000, 16, z 16),
  (0x2000, 16, w 0x2100 ++ w 0x2200), (0x2100, 24, w 0x3000 ++ w 1 ++ w 1),
  (0x2200, 24, z 16 ++ w 0x2300), (0x2300, 8, w 0x2400),
  (0x2400, 32, w 0x2500 ++ w 0x2600 ++ w 1 ++ w 0x2700), (0x2500, 8, w 1), (0x2600, 24, z 24),
  (0x2700, 24, z 8 ++ w 0x2800 ++ w 1), (0x2800, 48, z 48), (0x3000, 128, z 128),
  (0x4040, 8, z 8), (0x5000, 40, w 0 ++ w 0 ++ w 0x40 ++ w 0 ++ z 8), (0xFF08, 264, z 264)]

theorem layOk : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by heavy_decide

theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by heavy_decide

/-- The memory, irreducible: unifying the states' memories would otherwise compute it. -/
@[irreducible] def dm : DataMem := storeAll {} ents

theorem hold (i : Nat) (h : i < ents.length) : HoldsAt dm ents[i].1 ents[i].2.2 := by
  unfold dm
  exact holdsAt_storeAll ents {} ents_len layOk _ (List.getElem_mem h)

theorem len_at (i : Nat) (h : i < ents.length) : ents[i].2.2.length = ents[i].2.1 :=
  ents_len _ (List.getElem_mem h)

/-- The word in the `8` bytes from byte `j` of region `i`. -/
theorem wat (i : Nat) (hi : i < ents.length) (j v : Nat) (hj : j + 8 ≤ ents[i].2.2.length)
    (hv : ((List.range 8).map fun k ↦ (ents[i].2.2.getD (j + k) 0).toNat * 256 ^ k).sum = v) :
    WordAt dm (ents[i].1 + BitVec.ofNat 64 j) 8 v :=
  ⟨mapped_at (hold i hi) j 8 hj, (wordOf_at (hold i hi) j 8 hj).trans hv⟩

/-- The word in the first `n` bytes of region `i`. -/
theorem wat0 (i : Nat) (hi : i < ents.length) (n v : Nat) (hn : n ≤ ents[i].2.2.length)
    (hv : ((List.range n).map fun k ↦ (ents[i].2.2.getD k 0).toNat * 256 ^ k).sum = v) :
    WordAt dm ents[i].1 n v :=
  ⟨mapped_of (hold i hi) n hn, (ProverAsm.Witness.Commit.wordOf_base (hold i hi) n hn).trans hv⟩

/-! ## The invariant -/

/-- **The job's invariant holds.** -/
theorem vInv_dm : VInv 0 wE wM dm where
  env j hj := by interval_cases j <;> exact wat 2 (by decide) _ _ (by decide) (by decide)
  view j hj := by interval_cases j <;> exact wat 3 (by decide) _ _ (by decide) (by decide)
  run := ⟨wat 4 (by decide) 16 _ (by decide) (by decide), mapped_of (hold 4 (by decide)) 24 (by decide)⟩
  foldRef := wat0 5 (by decide) 8 _ (by decide) (by decide)
  fold j hj := by interval_cases j <;> exact wat 6 (by decide) _ _ (by decide) (by decide)
  chunk := wat0 7 (by decide) 8 _ (by decide) (by decide)
  ai := ⟨wat 9 (by decide) 8 _ (by decide) (by decide), wat 9 (by decide) 16 _ (by decide) (by decide),
    mapped_of (hold 9 (by decide)) 24 (by decide)⟩
  tls := by
    rw [addr_tls]
    exact ⟨mapped_of (hold 1 (by decide)) 16 (by decide), wat 1 (by decide) 8 _ (by decide) (by decide)⟩
  eq t ht j hj := by
    obtain rfl : t = 0 := by change t < 1 at ht; omega
    rw [add_add]
    interval_cases j <;> exact wat 8 (by decide) _ _ (by decide) (by decide)
  sums t ht j hj := by
    obtain rfl : t = 0 := by change t < 1 at ht; omega
    rw [add_add]
    interval_cases j <;> exact wat 10 (by decide) _ _ (by decide) (by decide)
  noWrap := by
    rw [addr_tls]
    exact ⟨noWrap_of (by decide), noWrap_of (by decide), noWrap_of (by decide), noWrap_of (by decide),
      noWrap_of (by decide), noWrap_of (by decide), noWrap_of (by decide), noWrap_of (by decide),
      noWrap_of (by decide), noWrap_of (by decide), noWrap_of (by decide)⟩
  slotsMapped := mapped_of (hold 11 (by decide)) 128 (by decide)
  slotsApart p h hr := by
    simp only [VRd, addr_tls, wE, wM, InRange] at h hr
    rcases hr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> bv_omega
  steps := by decide

/-- **The job's bytes and `WORKER_ID`'s cell lie in `[0x1000, 0x4048)`.** -/
theorem vJc_range {p : BitVec 64} (h : VJc wE wM wX.cell p) : 0x1000 ≤ p.toNat ∧ p.toNat < 0x4048 := by
  simp only [VJc, VJ, VRd, addr_tls, wE, wM, wX, InRange] at h
  rcases h with ((h | h | h | h | h | h | h | h | h | h) | h) | h <;> bv_omega

/-- `WORKER_ID`'s cell is apart from the job's bytes. -/
theorem cell_apart : ∀ i < 8, ¬ VJ wE wM (wX.cell + BitVec.ofNat 64 i) := by
  intro i hi h
  simp only [VJ, VRd, addr_tls, wE, wM, wX, InRange] at h
  rcases h with (h | h | h | h | h | h | h | h | h | h) | h <;> bv_omega

/-- `WORKER_ID` holds worker `0`. -/
theorem cell_word : WordAt dm (0x4040 : BitVec 64) 8 0 :=
  wat0 12 (by decide) 8 _ (by decide) (by decide)

/-! ## The trampoline's precondition -/

/-- The trampoline's entry: RDI the environment, the claim `[0, 1)`, RSP `0x10008`. -/
def mW : MachineData :=
  { regs := { rsp := 0x10008, rdi := 0x2000, rsi := 0, rdx := 1 }, dmem := dm }

/-- The claim of the one task, by worker `0`. -/
def wc : Claim := ⟨0, 1, 0⟩

/-- The trampoline's stack. -/
abbrev wS : Nat := 256

/-- The runtime: owning nothing, no live block. -/
def σ0 : RtState := ⟨fun _ ↦ False, []⟩

theorem rsp_mW : rspOf mW = 0x10008 := rfl

/-- The stack's bytes lie in `[0xFF08, 0x10010)`. -/
theorem stack_range {p : BitVec 64} (h : scratchRet mW wS p) :
    0xFF08 ≤ p.toNat ∧ p.toNat < 0x10010 := by
  simp only [scratchRet, InRange, rsp_mW, wS] at h
  bv_omega

/-- A byte at `0x1000` or above, outside the scratch's cell, is off the runtime. -/
theorem offRt_of {p : BitVec 64} (h1 : 0x1000 ≤ p.toNat) (h2 : p.toNat < 0x5000 ∨ 0x5028 ≤ p.toNat) :
    OffRt σ0 1 wX.tbs 0 lines p := by
  refine ⟨fun h ↦ h, gotApart_at gotAddr_w (by have := p.isLt; omega) (by decide) (.inl (by omega)),
    fun i hi h ↦ ?_⟩
  simp only [InScratch, scratchCell, lineBlock, lineBytes, InRange, wX, scratchCellBytes] at h
  rcases h with h | h <;> bv_omega

/-- The worker's scratch: its cell at `0x5000`, no lines. -/
theorem tlsScratch_dm : TlsScratch σ0 1 wX.tbs 0 lines dm := by
  intro i hi
  obtain rfl : i = 0 := by omega
  have hc : scratchCell (wX.tbs 0) 0 = (0x5000 : BitVec 64) := by decide
  rw [hc]
  refine ⟨⟨wat0 13 (by decide) 8 _ (by decide) (by decide), wat 13 (by decide) 8 _ (by decide) (by decide),
    wat 13 (by decide) 16 _ (by decide) (by decide), ⟨0, wat 13 (by decide) 24 _ (by decide) (by decide),
      le_refl _⟩, ⟨0, ⟨mapped_at (hold 13 (by decide)) 32 1 (by decide),
        (wordOf_at (hold 13 (by decide)) 32 1 (by decide)).trans (by decide)⟩, .inl rfl⟩,
    by decide, noWrap_of (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _),
    mapped_of (hold 13 (by decide)) 40 (by decide), noWrap_of (by decide)⟩,
    fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij ↦ absurd (by omega) hij,
    fun _ _ ↦ ⟨fun h ↦ h, fun h ↦ by simp [InRange, lineBlock] at h⟩⟩

/-- **`ValueTrampSpec`'s precondition holds** on the claim of the one task: `WORKER_ID`'s cell
apart from the job's bytes, a claim the dispatch makes, `JobSpec`'s precondition (`ClaimPre` with no
readiness, no heap, the runtime, the worker's scratch, the job's bytes and the stack off the
runtime). -/
theorem tramp_pre :
    (∀ i < 8, ¬ VJ wE wM (wX.cell + BitVec.ofNat 64 i)) ∧ ClaimOf wM.T wM.tasks wc ∧
      ClaimPre wS (vJob wE wM) wX.cell (VInv wX.dtp wE wM) (VJc wE wM wX.cell) (fun _ _ ↦ True) wc
        mW ∧
      HeapPre wS σ0 wM.T wX.tbs 0 lines (fun _ ↦ []) mW ∧ RtAt ProverAsm.Witness.Commit.rt σ0 mW.dmem ∧
      TlsScratch σ0 wM.T wX.tbs 0 lines mW.dmem ∧
      ∀ p, VJc wE wM wX.cell p ∨ scratchRet mW wS p → OffRt σ0 wM.T wX.tbs 0 lines p := by
  have hst : rspOf mW - BitVec.ofNat 64 wS = (0xFF08 : BitVec 64) := by decide
  refine ⟨cell_apart, show 0 < 1 ∧ 1 ≤ 1 ∧ 0 < 1 by decide, ⟨rfl, by decide, by decide, ⟨by decide, by decide, ?_⟩, by decide,
      fun p hs hj ↦ ?_, cell_word, vInv_dm, trivial, rfl⟩,
    heapPre_nil, ⟨trivial, ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil,
      fun _ h ↦ absurd h List.not_mem_nil⟩, ?_⟩, tlsScratch_dm, fun p h ↦ ?_⟩
  · rw [hst]; exact mapped_of (hold 14 (by decide)) 264 (by rw [len_at 14 (by decide)]; decide)
  · have := stack_range hs
    have := vJc_range hj
    omega
  · exact gotSlots_at (g := 0) (v := 0) gotAddr_w (by heavy_decide)
      (gotWords_of (hold 0 (by decide) : HoldsAt dm (BitVec.ofNat 64 0) (z 104)) (by decide)
        (by decide)) (by decide) (fun _ h ↦ h) (fun _ h ↦ absurd h List.not_mem_nil)
  · rcases h with h | h
    · have := vJc_range h
      exact offRt_of this.1 (.inl (by omega))
    · have := stack_range h
      exact offRt_of (by omega) (.inr (by omega))

/-! ## `WORKER_ID` at the dispatch -/

/-- **`WORKER_ID`'s cell and `tls_index` at the dispatch `wX`**: the cell the block plus
`WORKER_ID`'s `@DTPOFF`, holding the dispatcher's worker `0`, the `tls_index` as `WorkerTls` has
it. -/
theorem worker_dm : WorkerIdCell wX ∧ WorkerTls (VJ wE wM) dm wX ∧ WordAt dm wX.cell 8 wX.w0 ∧
    wX.w0 < wX.T := by
  refine ⟨?_, vInv_dm.workerTls, cell_word, by decide⟩
  unfold WorkerIdCell
  rw [addr_dtpoff]
  decide

/-- **`WORKER_ID`'s cell is off the worker's `SCRATCH` cell** (`CellOffScratch`, a hypothesis of
the dispatch's pool path): `0x4040` is not among `0x5000`'s `40` bytes. -/
theorem cellOff_wX : CellOffScratch wX := by
  intro i hi j hj h
  simp only [wX, scratchCell, scratchCellBytes, InRange] at h
  bv_omega

/-- **`ValueDispH`'s data facts hold together** on `wX` and `dm`: `WORKER_ID`'s `tls_index`, its
cell off the `SCRATCH` cell, at the block plus `@DTPOFF`, not wrapping around; and a call's stack `S`
with the stacks of `drain`, the futex wake and `__tls_get_addr` within it. -/
theorem dispData_wX : WorkerTls (VJ wE wM) dm wX ∧ CellOffScratch wX ∧ WorkerIdCell wX ∧
    NoWrap wX.cell 8 ∧ ∃ S Sd Sw St : Nat, Sd + drainFrame + 8 ≤ S ∧ Sw + 8 ≤ S ∧ St + 88 ≤ Sd :=
  ⟨worker_dm.2.1, cellOff_wX, worker_dm.1, by unfold NoWrap; decide,
    88 + drainFrame + 8, 88, 0, 0, le_refl _, by omega, le_refl _⟩

/-- **`ValueDispH`'s data facts and the trampoline's precondition hold together** on `wX`, `wE`,
`wM` and `dm` (the entry state `mW` over `dm`). -/
theorem value_witness :
    (WorkerTls (VJ wE wM) dm wX ∧ CellOffScratch wX ∧ WorkerIdCell wX ∧ NoWrap wX.cell 8 ∧
      ∃ S Sd Sw St : Nat, Sd + drainFrame + 8 ≤ S ∧ Sw + 8 ≤ S ∧ St + 88 ≤ Sd) ∧
    (∀ i < 8, ¬ VJ wE wM (wX.cell + BitVec.ofNat 64 i)) ∧ ClaimOf wM.T wM.tasks wc ∧
      ClaimPre wS (vJob wE wM) wX.cell (VInv wX.dtp wE wM) (VJc wE wM wX.cell) (fun _ _ ↦ True) wc
        mW ∧
      HeapPre wS σ0 wM.T wX.tbs 0 lines (fun _ ↦ []) mW ∧ RtAt ProverAsm.Witness.Commit.rt σ0 mW.dmem ∧
      TlsScratch σ0 wM.T wX.tbs 0 lines mW.dmem ∧
      ∀ p, VJc wE wM wX.cell p ∨ scratchRet mW wS p → OffRt σ0 wM.T wX.tbs 0 lines p :=
  ⟨dispData_wX, tramp_pre⟩

end

#guard_axioms cellOff_wX
#guard_axioms vInv_dm
#guard_axioms tramp_pre
#guard_axioms worker_dm
#guard_axioms dispData_wX
#guard_axioms value_witness

end ProverX64V3Clmul.KeccakGkr.Prove.ValueWitness
