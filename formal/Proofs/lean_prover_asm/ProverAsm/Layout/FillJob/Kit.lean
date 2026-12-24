module

public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Linearize
public import ProverAsm.Runtime.Bytes

/-!
# The fills' jobs: the shared kit

The five `FillCtx::runs` trampolines (`tableFillVtables`: `Arith` for `XOR` and `MUL`, `SET`, `DEREF`, `JUMP`,
`KECCAK`) publish one job each (`fillJob`): task `t` fills rows `[32 t, min (32 (t + 1)) height)` of every window of
the height (`fillEff`, a chunked word fill, `wordsEff` of `RUN = 32` words a chunk). This module states what the
five share, apart from the machine:

- the effect as a chunked word fill (`fillEff_eq`) over the windows' addresses (`fillAddrs`) and the model's words
  (`fillVal`), each claim's footprint its rows (`fillW`) inside the windows (`fillW_windows`), the claims confined
  to it (`fill_confined`), the effect reading nothing (`fillEff_get?_congr`);
- `TABLES`' buffers (`gPowBlocks`, the job's heap) read only `TABLES`' 56 bytes (`gPowBlocks_congr`), so the heap
  reads only the job's bytes (`fill_heapReads`);
- a job whose claims are each one step is linearizable up to any reflexive `Same`, from every state
  (`linearizable_whole`), on any number of workers.
-/

namespace ProverAsm.Runtime

@[expose] public section

/-- **A job whose claims are each one step is linearizable**, from every state, up to any reflexive `Same`, on any
number of workers: an interleaving of whole claims is the run of the claims in its order, a permutation of the
tiling. -/
theorem linearizable_whole {σ L : Type} {Same : σ → σ → Prop} (hrefl : ∀ d, Same d d)
    (eff : Claim → σ → σ) (l0 : Claim → L) (T : Nat) :
    Linearizable (fun _ ↦ True) Same (fun c ↦ [fun s ↦ (eff c s.1, s.2)]) l0 eff T := by
  refine ⟨fun _ _ ↦ rfl, fun c n cs ht ι hι d _ ↦ ?_⟩
  let g : Claim → σ × (Claim → L) → σ × (Claim → L) := fun c ↦ liftStep c fun s ↦ (eff c s.1, s.2)
  have hw : workerSteps (fun c ↦ [fun s ↦ (eff c s.1, s.2)]) T cs =
      ((List.range T).map fun w ↦ cs.filter (·.worker == w)).map (List.map g) := by
    simp only [workerSteps, List.map_map]
    refine List.map_congr_left fun w _ ↦ ?_
    simp only [Function.comp, List.map_cons, List.map_nil]
    exact (List.map_eq_flatMap ..).symm
  rw [hw] at hι
  obtain ⟨π, hπ, rfl⟩ := Interleaving.of_map g hι
  have hall : cs.filter (fun c ↦ decide (c.worker < T)) = cs :=
    List.filter_eq_self.mpr fun k hk ↦ decide_eq_true (ht.worker_lt k hk)
  have hp : π.Perm cs := by
    have h1 := hπ.perm
    rw [← List.flatMap_def] at h1
    have := h1.trans (workers_perm cs T)
    rwa [hall] at this
  refine ⟨π, hp, ?_⟩
  have e : π.map g = π.flatMap fun c ↦ [fun s ↦ (eff c s.1, s.2)].map (liftStep c) := by
    simp only [List.map_cons, List.map_nil]
    exact List.map_eq_flatMap ..
  rw [e, runSteps_flatMap (fun _ _ ↦ rfl) π d l0 (hp.nodup_iff.mpr ht.nodup) fun _ _ ↦ rfl]
  exact hrefl _

end

end ProverAsm.Runtime

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- The addresses of the windows of the height, the ones a fill writes. -/
def fillAddrs (kind : TableKind) (a : FillArgs) : List (BitVec 64) := (fillCols kind a).map (·.1)

/-- The words a fill writes: word `j` of window `c` of the height, the model's column's row `j`. -/
def fillVal (kind : TableKind) (a : FillArgs) : Nat → Nat → BitVec 64 := fun c j ↦ kWord (((fillCols kind a).getD c default).2.getD j 0)

/-- **A fill's effect is a chunked word fill** of `RUN` words a chunk. -/
theorem fillEff_eq (kind : TableKind) (a : FillArgs) : fillEff kind a = wordsEff (fillAddrs kind a) runRows a.height (fillVal kind a) := rfl

/-- A claim's footprint: its rows of every window of the height. -/
def fillW (kind : TableKind) (a : FillArgs) : Claim → BitVec 64 → Prop := wordsW (fillAddrs kind a) runRows a.height

/-- The windows of the height's bytes. -/
def fillWindows (kind : TableKind) (a : FillArgs) : List (BitVec 64 × Nat) := (fillCols kind a).map fun x ↦ (x.1, 8 * a.height)

/-- The windows of the height's layout, as `FillInv`'s `ColumnsOut` states it: none wraps around, pairwise
apart. -/
structure FillLayout (kind : TableKind) (a : FillArgs) : Prop where
  noWrap : ∀ c ∈ fillAddrs kind a, NoWrap c (8 * a.height)
  apart : ((fillAddrs kind a).map fun c ↦ (c, 8 * a.height)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)

variable {kind : TableKind} {a : FillArgs}

theorem FillLayout.of_columnsOut {d : DataMem}
    (h : ColumnsOut d (fillAddrs kind a) a.height []) : FillLayout kind a :=
  ⟨fun c hc ↦ (h.1 c hc).2, h.2.1⟩

theorem fillWindows_eq : fillWindows kind a = (fillAddrs kind a).map fun c ↦ (c, 8 * a.height) := by
  simp [fillWindows, fillAddrs]

/-- **A claim's footprint is in the windows of the height.** -/
theorem fillW_windows {c : Claim} {p : BitVec 64} (h : fillW kind a c p) : InRegions (fillWindows kind a) p := by
  obtain ⟨k, hk⟩ := h
  refine ⟨((fillAddrs kind a).getD k 0, 8 * a.height), ?_, hk.inRange (Nat.min_le_right _ _)⟩
  rw [fillWindows_eq]
  exact List.mem_map.mpr ⟨_, getD_mem hk.1, rfl⟩

/-- **The claims are confined to their rows**, read nothing, and leave `WORKER_ID`'s word, off the windows. -/
theorem fill_confined (hl : FillLayout kind a) {cell : BitVec 64}
    (hcell : ∀ i < 8, ¬ InRegions (fillWindows kind a) (cell + BitVec.ofNat 64 i)) :
    Confined (fillEff kind a) (fillW kind a) (fun _ _ ↦ False) cell :=
  words_confined hl.noWrap hl.apart fun c hc i hi h ↦
    hcell i hi ⟨(c, 8 * a.height), by rw [fillWindows_eq]; exact List.mem_map.mpr ⟨c, hc, rfl⟩, h⟩

/-- **A claim leaves the bytes off its rows.** -/
theorem fillEff_get?_not (hl : FillLayout kind a) (c : Claim) (d : DataMem) {p : BitVec 64}
    (h : ¬ fillW kind a c p) : (fillEff kind a c d).get? p = d.get? p :=
  get?_wordsEff_not hl.noWrap c d fun k hk ↦ h ⟨k, hk⟩

/-- **The effect reads nothing**: on the claim's rows it writes the same bytes from any memory, elsewhere it keeps
the memory's. -/
theorem fillEff_get?_congr (hl : FillLayout kind a) (c : Claim) {d d' : DataMem} {p : BitVec 64}
    (h : fillW kind a c p ∨ d.get? p = d'.get? p) :
    (fillEff kind a c d).get? p = (fillEff kind a c d').get? p := by
  by_cases hw : fillW kind a c p
  · obtain ⟨k, hk⟩ := hw
    rw [fillEff_eq kind a, get?_wordsEff_of hl.noWrap hl.apart c d hk, get?_wordsEff_of hl.noWrap hl.apart c d' hk]
  · rw [fillEff_get?_not hl c d hw, fillEff_get?_not hl c d' hw]
    exact h.resolve_left hw

end

/-! ## `TABLES`' buffers -/

@[expose] public section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- Byte `i < n` from `a` is in the `n` bytes from `a`. -/
theorem inRange_off (a : BitVec 64) {i n : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  simp only [InRange]
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- `gPowBlocks` by its `Once` word. -/
theorem _root_.ProverAsm.Statement.Build.X64.gPowBlocks_eq (d : DataMem) : gPowBlocks d =
    if wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0 then
      (List.range 2).map fun k ↦ (BitVec.ofNat 64 (wordOf d (off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d (off (addrOf gPowTablesLabel) (24 * k)) 8)
    else [] := rfl

/-- **`TABLES`' buffers read only `TABLES`' 56 bytes.** -/
theorem gPowBlocks_congr {d d' : DataMem}
    (h : ∀ p, InRange (addrOf gPowTablesLabel) 56 p → d.get? p = d'.get? p) : gPowBlocks d = gPowBlocks d' := by
  have hw : ∀ o n, o + n ≤ 56 → wordOf d (off (addrOf gPowTablesLabel) o) n =
      wordOf d' (off (addrOf gPowTablesLabel) o) n := fun o n hon ↦
    wordOf_congr fun i hi ↦ h _ (by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ (by omega))
  have h48 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = wordOf d' (addrOf gPowTablesLabel + 48#64) 4 :=
    hw 48 4 (by decide)
  have hblk : ((List.range 2).map fun k ↦ (BitVec.ofNat 64 (wordOf d (off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d (off (addrOf gPowTablesLabel) (24 * k)) 8)) =
      (List.range 2).map fun k ↦ (BitVec.ofNat 64 (wordOf d' (off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d' (off (addrOf gPowTablesLabel) (24 * k)) 8) :=
    List.map_congr_left fun k hk ↦ by
      have hk2 : k < 2 := List.mem_range.mp hk
      rw [hw (24 * k + 8) 8 (by omega), hw (24 * k) 8 (by omega)]
  rw [gPowBlocks_eq, gPowBlocks_eq]
  simp only [h48, hblk]

/-- Built, `TABLES` has its buffers. -/
theorem gPowBlocks_ne_nil {d : DataMem} (h : TablesBuilt d) : gPowBlocks d ≠ [] := by
  unfold gPowBlocks
  simp [h]

/-- **Whether `TABLES` is built reads only `TABLES`' 56 bytes.** -/
theorem tablesBuilt_congr {d d' : DataMem}
    (h : ∀ p, InRange (addrOf gPowTablesLabel) 56 p → d.get? p = d'.get? p) : TablesBuilt d ↔ TablesBuilt d' := by
  unfold TablesBuilt
  rw [wordOf_congr fun i hi ↦ h _ (by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off _ (by omega))]

/-- **The job's heap reads only the job's bytes**: `TABLES`' 56 bytes are among what the claims read. -/
theorem fill_heapReads (kind : TableKind) (y : FillEnv) (a : FillArgs) :
    HeapReads (FillJ kind y a) gPowBlocks :=
  fun _ _ h ↦ gPowBlocks_congr fun p hp ↦ h p (.inl (.inr (.inr (.inr hp))))

end


/-! ## A block's rows: the trampolines' inlined `cols` closures

Each trampoline runs, for each task `t`, one block of `RUN` rows: it copies the padding row into a buffer of its frame
(`[[F64; RUN]; N]`, column `c`'s words at `256 c`), runs the table's block closure (`FillCtx::cols`' closure for
`XOR`, `MUL`, `SET`, `DEREF`, `JumpTable::fill`'s, `KeccakTable::fill`'s, inlined), then streams each column into its
window. `FillBlockSpec` is the contract of the inlined block closure, a piece of the trampoline's code between two of
its directives: the buffer becomes the model's block (`blockOut`), the runtime steps as a claim's may (it may build
`TABLES`), and memory changes only on the stack, in the trampoline's frame but its live slots, in `TABLES`' 56 bytes
and in the runtime's memory. It is proof-internal: the trusted surface is `FillJobSpec`. -/

@[expose] public section
open ProverAsm.Model.Witness.Tables (FillCtx Buf colsBlock arithRow setRowOf derefRow jumpBlock keccakBlock)
open ProverAsm.Statement.Commit (KsAt)

/-- The table's block closure (`TableKind.fill`'s `f` for `FillCtx.runs`). -/
def fillBlockFn (kind : TableKind) (ctx : FillCtx) :
    Nat → Nat → Buf kind.nCommittedColumns → Buf kind.nCommittedColumns :=
  match kind with
  | .arith isXor => colsBlock fun x ↦ arithRow ctx ((if isXor then ctx.trace.xor else ctx.trace.mul).getD x default)
  | .set => colsBlock fun x ↦ setRowOf ctx (ctx.trace.set.getD x default)
  | .deref => colsBlock fun x ↦ derefRow ctx (ctx.trace.deref.getD x default)
  | .jump => jumpBlock ctx
  | .keccak => keccakBlock ctx

/-- The padding block: column `c` the padding row's `c`, `RUN` times (`FillCtx.runs`' `padding`). -/
def padBuf (kind : TableKind) : Buf kind.nCommittedColumns :=
  Vector.ofFn fun c ↦ Vector.replicate runRows (kind.padding.getD c.val 0)

/-- **Block `t`'s buffer** as `fillBlock` streams it: the padding block, its trace rows written by the closure. -/
def blockOut (kind : TableKind) (a : FillArgs) (t : Nat) : Buf kind.nCommittedColumns :=
  let start := t * runRows
  let len := min runRows (a.height - start)
  let nRows := fillRows kind a.trace
  if start < nRows then fillBlockFn kind (a.ctx kind) start (min len (nRows - start)) (padBuf kind)
  else padBuf kind

/-- A block's buffer at `b`: column `c`'s `RUN` words at `b + 256 c`. -/
def BufAt {N : Nat} (d : DataMem) (b : BitVec 64) (buf : Buf N) : Prop :=
  ∀ c (h : c < N), KsAt d (b + BitVec.ofNat 64 (8 * runRows * c)) buf[c].toList

/-- The frame's word at offset `o` holds `v`. -/
def slotAt (m : MachineData) (o v : Nat) : Prop := WordAt m.dmem (rspOf m + BitVec.ofNat 64 o) 8 v

variable [Kraken.Labels]

/-- What the block closure's piece starts from, at state `m`: the trampoline's frame at RSP (`FrameAt`, the
kind's live slots: the environment's words, the task), the job's invariant, the padding block in the buffer at
`bufOff`, a task of the height, `S` bytes of stack below the frame, the direction flag clear, the runtime at `σ`
with the workers' scratches in place, the job's heap in place and off the stack, the job's bytes, the frame and
the stack off the runtime's state and the stack apart from the job's bytes; the frame mapped, not wrapping and apart
from `TABLES`' buffers; RSP 16-byte aligned (each trampoline is entered with RSP `8` modulo `16`, then pushes 48
bytes and subtracts `8` modulo `16` more: `4096 + 88`, `2328`, `4096 + 72`, `3928`; `KECCAK`'s aligns RSP down to
`32`). -/
def FillBlockPre (rt : Runtime) (S frameSize bufOff : Nat) (kind : TableKind)
    (FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (y : FillEnv) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 : DataMem) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (t : Nat) (m : MachineData) : Prop :=
  FrameAt y a t m ∧ FillInv kind y a Fresh d0 m.dmem ∧
    BufAt m.dmem (rspOf m + BitVec.ofNat 64 bufOff) (padBuf kind) ∧ t * runRows < a.height ∧
    StackOk m S ∧ m.df = false ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
    HeapPre S σ T tbs off lines gPowBlocks m ∧
    (∀ p, FillJ kind y a p ∨ scratchRet m S p ∨ InRange (rspOf m) frameSize p → OffRt σ T tbs off lines p) ∧
    (∀ p, scratchRet m S p ∨ InRange (rspOf m) frameSize p → ¬ FillJ kind y a p) ∧
    Mapped m.dmem (rspOf m) frameSize ∧ NoWrap (rspOf m) frameSize ∧ (rspOf m).toNat % 16 = 0 ∧
    ∀ b ∈ gPowBlocks m.dmem, ∀ p, InRange b.1 b.2 p → ¬ InRange (rspOf m) frameSize p

/-- Where the block closure's piece ends, from `m` to `m'`: RSP and the direction flag as before, memory kept
mapped; block `t` in the buffer (`blockOut`); the frame's live slots `keep` (offsets and byte counts) and the
registers live across the piece's end `regs` as before; the runtime stepped (`RtStep`) with the job's heap in place,
`TABLES` built or not; memory changed only on the stack, in the frame, in `TABLES`' 56 bytes and in the runtime's
memory; the blocks the piece hands out and keeps (`NewLive`) `TABLES`' buffers, a built `TABLES` as it was, a newly
built one's buffers from the runtime's memory, and the scratch lines as they were; the hole left alone
(`HoleKept`).

The `NewLive` and built-`TABLES` clauses are what `FillSame` asks of a claim, which may differ from the dispatch's
start only in `TABLES` and its buffers: the only call of the block closures that keeps a block is
`OnceLock::initialize`'s `Once::call`, whose build keeps `TABLES`' two `Vec`s (the closures allocate nothing
themselves), and a built `TABLES` is only read.
`gPowBlocks d` is `[]` exactly when the `Once` word is not `0` (`COMPLETE`): unbuilt, or mid-build on another
thread; it is nonempty exactly when `TABLES` is built. A newly built `TABLES`' buffers come from
`OnceLock::initialize`'s `malloc`, so from the runtime's memory at the piece's start (`RtMem`, `FreshD`'s `G`). The
workers' scratch lines stay as they were: no closure touches `SCRATCH` (they call `clmul`, `F64::inv`, `keccak_f` and
`OnceLock::initialize`). -/
def FillBlockPost (rt : Runtime) (S frameSize bufOff : Nat) (keep : List (Nat × Nat)) (regs : List Reg64)
    (kind : TableKind)
    (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (a : FillArgs) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (t : Nat) (m m' : MachineData) : Prop :=
  rspOf m' = rspOf m ∧ m'.df = false ∧ Kept m.dmem m'.dmem ∧
    BufAt m'.dmem (rspOf m + BitVec.ofNat 64 bufOff) (blockOut kind a t) ∧
    (∀ o ∈ keep, ∀ i < o.2, m'.dmem.get? (rspOf m + BitVec.ofNat 64 (o.1 + i)) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 (o.1 + i))) ∧ (∀ r ∈ regs, reg m' r = reg m r) ∧
    ∃ σ', RtStep rt T tbs off σ lines σ' lines m m' ∧ JobHeap σ' T tbs off lines gPowBlocks m'.dmem ∧
      GPowTablesMem (fun _ ↦ True) m'.dmem ∧
      (∀ p, NewLive σ σ' T lines lines p → InRegions (gPowBlocks m'.dmem) p) ∧
      (gPowBlocks m.dmem ≠ [] → gPowBlocks m'.dmem = gPowBlocks m.dmem) ∧
      (gPowBlocks m.dmem = [] → ∀ b ∈ gPowBlocks m'.dmem, ∀ i < b.2,
        RtMem σ T lines m.dmem (b.1 + BitVec.ofNat 64 i)) ∧
      SameOutside m.dmem m'.dmem (fun p ↦ scratch m S p ∨ InRange (rspOf m) frameSize p ∨
        InRange (addrOf gPowTablesLabel) 56 p ∨ RtMem σ T lines m.dmem p) ∧
      (gPowBlocks m.dmem ≠ [] → ∀ p, InRange (addrOf gPowTablesLabel) 56 p → m'.dmem.get? p = m.dmem.get? p) ∧
      HoleKept m m'

/-- **The block closure's contract**, a table's: the piece of its trampoline (placed at `k`) from directive `hd`
(the buffer just filled with the padding block) to directive `tl` (the streaming of the buffer into the windows),
with a frame of `frameSize` bytes from RSP, the buffer at `bufOff`, the live slots `keep`, the registers `regs`
live across `tl` and the frame's layout `FrameAt`, on every job, task and runtime state. -/
def FillBlockSpec [Host] (rt : Runtime) (S : Nat) (kind : TableKind) (k hd tl frameSize bufOff : Nat)
    (keep : List (Nat × Nat)) (regs : List Reg64) (FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop) :
    Prop :=
  ∀ T tbs off y a Fresh d0 σ lines t,
    ProverAsm.Statement.Commit.X64.FragmentOrStop (Host.addrOf (k + hd)) (Host.addrOf (k + tl))
      (FillBlockPre rt S frameSize bufOff kind FrameAt T tbs off y a Fresh d0 σ lines t)
      (FillBlockPost rt S frameSize bufOff keep regs kind T tbs off a σ lines t)

end

end ProverAsm.Contract.Layout
