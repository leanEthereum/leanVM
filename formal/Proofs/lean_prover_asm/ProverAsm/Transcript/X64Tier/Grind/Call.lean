module

public import Bridge.ProverAsm.Statement.TranscriptTier.Grind
public import ProverAsm.Transcript.X64Tier.Common
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# A call of `grind`: its parameters and its precondition's facts

A call of `ProverState::grind` (`Call`): `GrindSpec`'s parameters (the runtime, its stack, its state,
the sponge, the proof, the openings and their heap, the thread's block `tb`, `WORKER_ID`'s cell,
the pool's threads, the pool, its workers, the workers'
scratches) and the entry state. `Entry` is `GrindPre`'s facts by name (`Entry.of_pre`); the
lemmas after it unfold the regions the precondition keeps apart (`Entry.geo`).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Keccak
open ProverAsm.Commit.X64 (Apart.symm InRange.exists)
open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Statement.Commit.X64 (Scratches ScratchPre PoolReady)

@[expose] public section

/-- A call of `grind`: `GrindSpec`'s parameters and the entry state. -/
structure Call extends PsCall where
  tb : BitVec 64
  cell : BitVec 64
  T : Nat
  p : BitVec 64
  wp : BitVec 64
  sc : Scratches

instance : CoeOut Call PsCall := ⟨Call.toPsCall⟩

namespace Call

variable (c : Call)

/-- The call's stack. -/
abbrev n : Nat := grindStack c.S

/-- The call's stack region. -/
abbrev stk : Region := stackRegion c.m0 c.n

/-- The thread's `IN_TASK` byte. -/
abbrev it [Kraken.Labels] : BitVec 64 := c.tb + addrOf inTaskDtpoffLabel

/-- The regions the call's stack is apart from: `first_nonce`'s tables, the state, its blocks. -/
abbrev rest [Kraken.Labels] : List Region := tableRegions firstNonceTables ++ (c.ps, psSize) :: c.h.blocks

end Call

/-- **The entry's facts**, `GrindPre`'s by name. -/
structure Entry [Kraken.Labels] (c : Call) : Prop where
  df : c.m0.df = false
  align : (rspOf c.m0).toNat % 16 = 8
  stack : StackOk c.m0 c.n
  inv : c.rt.Inv c.σ c.m0.dmem
  liveApart : LiveApart c.σ c.m0.dmem
  scrRet : ∀ p, scratchRet c.m0 c.n p → ¬c.σ.own p
  got : GotSlots c.σ c.m0.dmem
  gotOff : GotOffStack c.m0 c.n
  ps : ProverStateAt c.σ c.m0.dmem c.ps c.sponge c.proof c.openings c.h
  disj : Statement.TranscriptTier.Disjoint (c.stk :: c.rest)
  notOwned : NotOwned c.σ ((c.ps, psSize) :: tableRegions firstNonceTables)
  gotPs : GotApart c.ps psSize
  rc : RcAt c.m0.dmem
  tables : TablesAt c.m0 c.n firstNonceTables
  tablesGot : ∀ t ∈ firstNonceTables, GotApart (Kraken.label! t.1).toBitVec t.2.length
  ground : c.sponge.ground = none
  noPanics : NoPanics c.m0.dmem
  ready : PoolReady c.σ c.T c.p c.wp c.cell c.sc c.m0.dmem
  poolPre : 2 ≤ c.T → PoolPre c.p c.wp c.T c.it c.cell c.σ c.m0.dmem
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  poolNw : NoWrap (addrOf poolLabel) poolStaticBytes
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  scratch : ScratchPre c.T c.sc (c.stk :: c.rest)
  vt : VtableSlotAt c.m0.dmem (addrOf grindVtableLabel) vtableCall (Kraken.label! grindClaimSym)
  tlsMapped : Mapped c.m0.dmem (addrOf inTaskTlsIndexLabel) 16
  tlsNw : NoWrap (addrOf inTaskTlsIndexLabel) 16
  tlsOff : WordAt c.m0.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0
  inTask : WordAt c.m0.dmem c.it 1 0
  itReads : ¬PoolReads c.p c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem c.it
  itGot : GotApart c.it 1
  itVt : Commit.X64.RegionsApart [(c.it, 1)] (vtableRegions (dispatchVtables grindVtables))
  vtRo : RodataSafe c.σ c.p c.wp c.T c.m0.dmem (vtableRegions (dispatchVtables grindVtables))
  shared : ∀ q, GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem q →
    ¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q
  workers : ∀ q, WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem q →
    ¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q
  ro : ∀ q, GrindRo q → ¬InRegions (c.stk :: (c.ps, psSize) :: c.h.blocks ++ c.sc.regions c.T) q ∧ ¬c.σ.own q
  start : StartReady c.σ c.T c.sc.tbs c.m0.dmem
  threadRo : 2 ≤ c.T → ∀ q, ThreadRo q →
    ¬InRegions (c.stk :: (c.ps, psSize) :: c.h.blocks ++ c.sc.regions c.T) q ∧ ¬c.σ.own q ∧ GotApart q 1
  lateVt : 2 ≤ c.T → ∀ q, LateMem c.σ c.T c.sc.tbs q →
    ¬InRegions (vtableRegions (dispatchVtables grindVtables) ++ [(addrOf inTaskTlsIndexLabel, 16)]) q
  lateIt : 2 ≤ c.T → ¬LateMem c.σ c.T c.sc.tbs c.it

namespace Entry

variable [Kraken.Labels]

/-- The closure's vtable's 48 bytes are none of the pool's memory. -/
theorem vtPool {c : Call} (he : Entry c) :
    ∀ i < 48, ¬PoolMem c.p c.wp c.T c.m0.dmem (addrOf grindVtableLabel + BitVec.ofNat 64 i) :=
  fun i hi ↦ ((he.vtRo _ (List.mem_singleton_self _)).2 i hi).2

/-- `GrindPre` gives the entry's facts, `tb` the dispatcher's block of thread-local storage. -/
theorem of_pre {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {σ : RtState} {T : Nat}
    {p wp : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
    {openings : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
    (htb : sc.tbs 0 = tb) (hpre : GrindPre rt S tb cell σ T p wp sc sponge proof openings h m0) :
    Entry ⟨⟨rt, S, σ, sponge, proof, openings, h, m0⟩, tb, cell, T, p, wp, sc⟩ := by
  obtain ⟨⟨hdf, hal, ⟨hst, hinv, hla, hsr, hgot, hgo⟩, hps, hdisj, hno, hgp⟩, hrc, htab, htg, hgr, hnp,
    hready, hpp, htnw, hpnw, hgnw, hscr, hvt, htm, htn, hto, hit, hitt, hitg, hitv, hvp, hsh, hro,
    hstart, hwid, hlate⟩ := hpre
  exact ⟨hdf, hal, hst, hinv, hla, hsr, hgot, hgo, hps, hdisj, hno, hgp, hrc, htab, htg, hgr, hnp, hready,
    hpp, htnw, hpnw, hgnw, hscr, hvt, htm, htn, hto, hit, hitt, hitg, hitv, hvp,
    fun q h ↦ hsh q (.inl h), fun q h ↦ hsh q (.inr h), hro, hstart, hwid, hlate, fun h2 ↦ htb ▸ (hready.2.2.2 h2).1⟩

variable {c : Call} (he : Entry c)
include he

/-- The stack, the tables, the state and its blocks: none wraps around, each apart from the
others. -/
theorem stk_apart : ∀ r ∈ c.rest, Apart c.stk.1 c.stk.2 r.1 r.2 :=
  Disjoint.head_apart he.disj

theorem stk_nw : NoWrap c.stk.1 c.stk.2 := Disjoint.noWrap he.disj _ (List.mem_cons_self ..)

theorem ps_nw : NoWrap c.ps psSize :=
  Disjoint.noWrap he.disj _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))

theorem stk_ps : Apart c.stk.1 c.stk.2 c.ps psSize :=
  he.stk_apart _ (List.mem_append_right _ (List.mem_cons_self ..))

/-- The `ProverState`'s bytes are none of the runtime's. -/
theorem psNO : ∀ i < psSize, ¬c.σ.own (c.ps + BitVec.ofNat 64 i) := fun _ hi =>
  he.notOwned _ ⟨_, List.mem_cons_self .., inRange_add c.ps hi⟩

/-- The `ProverState`'s bytes are mapped. -/
theorem psMap : Mapped c.m0.dmem c.ps psSize := fun i hi => by
  obtain ⟨hfs, ⟨⟨h0, h8, h16, -⟩, -⟩, ⟨o0, o8, o16, -⟩, -⟩ := he.ps
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have hPS : psSize = 288 := rfl
  have e8 : ∀ (a : BitVec 64) (j : Nat), a + 8#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (8 + j) :=
    fun a j => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  have e16 : ∀ (a : BitVec 64) (j : Nat),
      a + 16#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (16 + j) :=
    fun a j => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
  by_cases h1 : i < 240
  · exact FsAt.mapped hfs i h1
  by_cases h2 : i < 248
  · have := h0.1 (i - 240) (by omega)
    rwa [addr_add, hPO, show 240 + (i - 240) = i by omega] at this
  by_cases h3 : i < 256
  · have := h8.1 (i - 248) (by omega)
    rwa [e8, addr_add, hPO, show 240 + (8 + (i - 248)) = i by omega] at this
  by_cases h4 : i < 264
  · have := h16.1 (i - 256) (by omega)
    rwa [e16, addr_add, hPO, show 240 + (16 + (i - 256)) = i by omega] at this
  by_cases h5 : i < 272
  · have := o0.1 (i - 264) (by omega)
    rwa [addr_add, hOO, show 264 + (i - 264) = i by omega] at this
  by_cases h6 : i < 280
  · have := o8.1 (i - 272) (by omega)
    rwa [e8, addr_add, hOO, show 264 + (8 + (i - 272)) = i by omega] at this
  · have := o16.1 (i - 280) (by omega)
    rwa [e16, addr_add, hOO, show 264 + (16 + (i - 280)) = i by omega] at this

/-- The state's `FiatShamirState`. -/
theorem fs : FsAt c.m0.dmem c.ps c.sponge := he.ps.1

/-- A byte of the stack or of the state is no block's of the `ProverState`. -/
theorem not_block {q : BitVec 64} (hq : InRange c.stk.1 c.stk.2 q ∨ InRange c.ps psSize q)
    {b : Region} (hb : b ∈ c.h.blocks) : ¬InRange b.1 b.2 q := by
  have hd := he.disj
  have hnwb : NoWrap b.1 b.2 :=
    Disjoint.noWrap hd b (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb)))
  rcases hq with hq | hq
  · obtain ⟨j, hj, rfl⟩ := InRange.exists hq
    exact not_inRange_of_apart (he.stk_apart b (List.mem_append_right _ (List.mem_cons_of_mem _ hb)))
      he.stk_nw hnwb hj
  · obtain ⟨j, hj, rfl⟩ := InRange.exists hq
    have hps : Statement.TranscriptTier.Disjoint ((c.ps, psSize) :: c.h.blocks) :=
      Disjoint.sublist (List.Sublist.cons _ (List.sublist_append_right _ _)) hd
    exact not_inRange_of_apart (Disjoint.head_apart hps b hb) he.ps_nw hnwb hj

/-- **A byte of the proof's old block**: off the stack and the state, not `IN_TASK`, none of the
runtime's, mapped at the entry. -/
theorem old_off {q : BitVec 64} (hq : InRegions c.old q) :
    ¬InRange c.stk.1 c.stk.2 q ∧ ¬InRange c.ps psSize q ∧ ¬InRange c.it 1 q ∧ ¬c.σ.own q ∧
      (c.m0.dmem.get? q).isSome := by
  obtain ⟨b, hb, hin⟩ := hq
  have hb' : b ∈ c.h.blocks := by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)
  obtain ⟨hlive, hmap, -⟩ := he.ps.2.1.2.1 b hb
  refine ⟨fun h => he.not_block (.inl h) hb' hin, fun h => he.not_block (.inr h) hb' hin,
    fun h => ?_, ?_, ?_⟩
  · obtain ⟨i, hi, e⟩ := InRange.exists h
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero] at e
    refine (he.shared _ (.inr (.inr ?_))).1 ⟨b, List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb'))),
        show InRange b.1 b.2 c.it by rw [← e]; exact hin⟩
    show ((c.tb + addrOf inTaskDtpoffLabel) - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]; decide
  · obtain ⟨j, hj, rfl⟩ := InRange.exists hin
    exact he.liveApart.1 b hlive j hj
  · obtain ⟨j, hj, rfl⟩ := InRange.exists hin
    exact hmap j hj

end Entry

/-- The proof's old block is among the regions the stack is apart from. -/
theorem old_rest [Kraken.Labels] {c : Call} {b : Region} (hb : b ∈ c.old) : b ∈ c.stk :: c.rest :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
    (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb))))

/-- A byte off the stack, the tables, the state, its blocks and the scratches is off all of them but the tables. -/
theorem off_call [Kraken.Labels] {c : Call} {q : BitVec 64}
    (h : ¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q) :
    ¬InRegions (c.stk :: (c.ps, psSize) :: c.h.blocks ++ c.sc.regions c.T) q ∧ ¬c.σ.own q := by
  refine ⟨fun ⟨r, hr, hin⟩ ↦ h.1 ⟨r, ?_, hin⟩, h.2⟩
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
  · exact List.mem_append_right _ hr

/-! ## The memory of the pool and its threads -/

/-- **A byte of the pool's memory or of what its threads write** at their start or while they wait (`LateMem`), at the
entry: what a dispatch may write of theirs. -/
abbrev PoolByte [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop :=
  PoolMem c.p c.wp c.T c.m0.dmem q ∨ 2 ≤ c.T ∧ LateMem c.σ c.T c.sc.tbs q

section
variable [Kraken.Labels] {c : Call} {q : BitVec 64}

/-- A byte of a thread's record. -/
theorem PoolByte.of_record {i : Nat} (h0 : 0 < i) (hi : i < c.T) (h : InRange (c.σ.thr i) threadBytes q) :
    PoolByte c q := .inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl h⟩)⟩

section
variable {σ' : RtState} {f : List Region} {lines' : Nat → BitVec 64 × Nat} {d : MachineData}
  (hrt : Commit.X64.DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc f lines' c.m0 d)
include hrt

/-- The threads after calls that dispatch are the entry's. -/
theorem disp_threads : SameThreads c.σ σ' := hrt.2.2.2.2.2.2.2

/-- What the runtime owns after calls that dispatch: what it owned, the unmapped, the blocks they may hand back, the
scratches' old lines. -/
theorem disp_owns {q : BitVec 64} (h : σ'.own q) : c.σ.own q ∨ (c.m0.dmem.get? q).isNone ∨
    Commit.X64.InRegions (f ++ c.sc.blocks c.T) q := hrt.2.2.2.2.2.2.1 q h

/-- **The pool's memory after calls that dispatch**: a worker that started since adds its record. -/
theorem PoolByte.of_later (h : PoolMem c.p c.wp c.T d.dmem q) : PoolByte c q :=
  (hrt.2.2.2.1 q h).elim .inl fun ⟨_, h0, hi, h⟩ ↦ .of_record h0 hi h

/-- What the threads write after calls that dispatch is what they write at the entry. -/
theorem PoolByte.of_late (h : 2 ≤ c.T ∧ LateMem σ' c.T c.sc.tbs q) : PoolByte c q := by
  refine .inr ⟨h.1, ?_⟩
  have h' := h.2
  unfold LateMem StartMem at h' ⊢
  rwa [(disp_threads hrt).2] at h'

end

variable (he : Entry c)
include he

/-- **The pool's and its threads' bytes** are none of the call's stack, tables, state, blocks and scratches, and not
the runtime's. -/
theorem Entry.pool_off (h : PoolByte c q) :
    ¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q := by
  rcases h with h | ⟨h2, h | ⟨i, -, hi, h⟩⟩
  · exact he.shared q (.inl (.inl h))
  · exact he.workers q (.inr ⟨h2, h⟩)
  · exact he.workers q (.inl ⟨i, hi, .inr h⟩)

/-- They are data memory at the entry. -/
theorem Entry.pool_mapped (h : PoolByte c q) : (c.m0.dmem.get? q).isSome := by
  rcases h with h | ⟨h2, h | ⟨i, -, hi, h⟩⟩
  · exact (he.poolPre h.1).pool.2.2.2.2.2.2.2.2.2.2.2.1 q h
  · exact (he.start h2).1 q (.inl h)
  · exact ((he.ready.1.2.2.2.1 i hi).2.2.2.2.2.1 q (.inl h)).1

/-- They are off the statics a dispatch reads, the dispatcher's `WORKER_ID` and `GLOBAL_PANIC_COUNT`. -/
theorem Entry.pool_statics (h : PoolByte c q) :
    ¬DispatchStatics c.cell q ∧ ¬InRange (addrOf globalPanicCountLabel) 8 q :=
  h.elim (fun h ↦ (he.poolPre h.1).statics q h) fun ⟨h2, h⟩ ↦ (he.ready.2.2.1 h2 q h).2.2

/-- `IN_TASK` is none of them. -/
theorem Entry.pool_it : ¬PoolByte c c.it :=
  fun h ↦ h.elim (fun h ↦ (he.poolPre h.1).itApart h) fun ⟨h2, h⟩ ↦ he.lateIt h2 h

/-- The closure's vtable's 48 bytes are none of them. -/
theorem Entry.pool_vt : ∀ i < 48, ¬PoolByte c (addrOf grindVtableLabel + BitVec.ofNat 64 i) :=
  fun i hi h ↦ h.elim (he.vtPool i hi) fun ⟨h2, h⟩ ↦ he.lateVt h2 _ h
    ⟨(addrOf grindVtableLabel, 48), List.mem_append_left _ (List.mem_singleton_self _), inRange_add _ hi⟩

/-- **The threads' own words** (`ThreadWord`) are off the call's memory and the runtime's too. -/
theorem Entry.threadWord_off {i : Nat} (hi : i < c.T) (h : ThreadWord c.sc.tbs i q) :
    ¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q := by
  rcases h with h | ⟨h0, l, hl, h⟩
  · exact he.workers q (.inl ⟨i, hi, .inr h⟩)
  · exact he.workers q (.inr ⟨by omega, .inl ⟨i, h0, hi, .inr ⟨l, hl, h⟩⟩⟩)

end

/-! ## The outer memory -/

/-- **What a run may write besides `grind`'s frame**: the stack below the frame, the runtime's
memory, the pool's and its threads' (`PoolByte`; with two threads or more: with one the code never dispatches), the
workers' scratches and what they regrow into, and the proof's old block. -/
def Out [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop :=
  InRange c.stk.1 (c.n - 672) q ∨ c.σ.own q ∨
    (2 ≤ c.T ∧ PoolByte c q) ∨
    ScratchFree c.σ c.T c.sc.tbs c.sc.off c.sc.lines c.m0.dmem q ∨ InRegions c.old q

/-- **What a run of `grind` may release before the proof's growth**: the runtime's memory at the entry,
what was not data memory there, and the workers' scratch lines (a dispatch frees and regrows them).
The cuts up to the growth state `KeptRel (rtRel c.R0)`. -/
def Call.R0 [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop :=
  RtMem c.σ c.T c.sc.lines c.m0.dmem q

/-- **What a run of `grind` may release**: `c.R0`, and the proof's old block (its growth `realloc`s it).
The cuts from the growth on state `KeptRel (rtRel c.R0)`. -/
def Call.R [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop :=
  c.R0 q ∨ InRegions c.old q

theorem Call.R0_R [Kraken.Labels] {c : Call} {q : BitVec 64} (h : c.R0 q) : c.R q := .inl h

/-- What a run may release is outer memory. -/
theorem Call.R0_out [Kraken.Labels] {c : Call} {q : BitVec 64} (h : c.R0 q) : Out c q := by
  rcases h with h | h | ⟨i, hi, h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl (.inr (.inr h)))))
  · exact .inr (.inr (.inr (.inl (.inl ⟨i, hi, .inr h⟩))))

/-- A byte that may not be released and was data memory at the entry is still data memory. -/
theorem Call.kept_at [Kraken.Labels] {c : Call} {d : DataMem} {q : BitVec 64}
    (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel c.R0) c.m0.dmem d) (hq : ¬c.R0 q)
    (hm : (c.m0.dmem.get? q).isSome) : (d.get? q).isSome :=
  hk.getRt hq hm

/-- A cut that may release `R0`, as one that may release more. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.relax_rt [Host] {k : Nat} {m0 : MachineData} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : NativeRustcX64.Sym.Cfg.Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {R0 R : BitVec 64 → Prop}
    (hA : NativeRustcX64.Sym.Cfg.At2 k m0 fsz Out H c P g st (NativeRustcX64.Sym.Cfg.rtRel R0))
    (h : ∀ a, R0 a → R a) :
    NativeRustcX64.Sym.Cfg.At2 k m0 fsz Out H c P g st (NativeRustcX64.Sym.Cfg.rtRel R) :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept.mono_rt h, hA.frame, hA.outer, hA.born, hA.p⟩

/-- **The proof's old block as at the entry**: `Out` lets the proof's growth write it; nothing
before the growth does. -/
def OldAt [Kraken.Labels] (c : Call) (d : MachineData) : Prop :=
  ∀ q, InRegions c.old q → d.dmem.get? q = c.m0.dmem.get? q

/-- **The `ProverState` past its `FiatShamirState` as at the entry**: the proof's and the openings'
`Vec` headers, which nothing before the proof's growth writes. -/
def TailAt (c : Call) (d : MachineData) : Prop :=
  ∀ i, 240 ≤ i → i < psSize →
    d.dmem.get? (c.ps + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.ps + BitVec.ofNat 64 i)

/-- **No byte of the stack, the tables, the state or its blocks is in a worker's scratch.** -/
theorem Entry.not_scratch [Kraken.Labels] {c : Call} (he : Entry c) {q : BitVec 64}
    (hreg : InRegions (c.stk :: c.rest) q) {i : Nat} (hi : i < c.T)
    (hs : InScratch (scratchCell (c.sc.tbs i) c.sc.off) (c.sc.lines i) q) : False := by
  refine he.scratch q ?_ hreg
  simp only [InScratch] at hs
  rcases hs with hs | hs
  · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, hs⟩
  · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, hs⟩

/-- **A byte of the stack above its first `n - 672` bytes, or of the state, is no outer memory.** -/
theorem Entry.not_out [Kraken.Labels] {c : Call} (he : Entry c) {q : BitVec 64}
    (hq : InRange c.stk.1 c.stk.2 q ∨ InRange c.ps psSize q)
    (hlow : ¬InRange c.stk.1 (c.n - 672) q) : ¬Out c q := by
  have hreg : InRegions (c.stk :: c.rest) q := hq.elim (fun h ↦ ⟨_, List.mem_cons_self .., h⟩)
    fun h ↦ ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)), h⟩
  have hown : ¬c.σ.own q := hq.elim (he.scrRet q) fun h ↦
    he.notOwned q ⟨_, List.mem_cons_self .., h⟩
  have hmap : (c.m0.dmem.get? q).isSome := by
    rcases hq with h | h
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      exact he.stack.2.2 j hj
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      exact he.psMap j hj
  rintro (h | h | h | (⟨i, hi, hs⟩ | h | h) | ⟨b, hb, h⟩)
  · exact hlow h
  · exact hown h
  · exact (he.pool_off h.2).1 ⟨_, List.mem_append_left _ hreg.choose_spec.1, hreg.choose_spec.2⟩
  · exact he.not_scratch hreg hi hs
  · exact hown h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · exact he.not_block hq (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)) h

/-- **A byte of the stack or of the state is none a run may release before the growth.** -/
theorem Entry.not_R0 [Kraken.Labels] {c : Call} (he : Entry c) {q : BitVec 64}
    (hq : InRange c.stk.1 c.stk.2 q ∨ InRange c.ps psSize q) : ¬c.R0 q := by
  have hreg : InRegions (c.stk :: c.rest) q := hq.elim (fun h ↦ ⟨_, List.mem_cons_self .., h⟩)
    fun h ↦ ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)), h⟩
  have hown : ¬c.σ.own q := hq.elim (he.scrRet q) fun h ↦
    he.notOwned q ⟨_, List.mem_cons_self .., h⟩
  have hmap : (c.m0.dmem.get? q).isSome := by
    rcases hq with h | h
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      exact he.stack.2.2 j hj
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      exact he.psMap j hj
  rintro (h | h | ⟨i, hi, hs⟩)
  · exact hown h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · exact he.not_scratch hreg hi (.inr hs)

/-- **A byte of the stack or of the state is none a run may release.** -/
theorem Entry.not_R [Kraken.Labels] {c : Call} (he : Entry c) {q : BitVec 64}
    (hq : InRange c.stk.1 c.stk.2 q ∨ InRange c.ps psSize q) : ¬c.R q := by
  rintro (h | ⟨b, hb, h⟩)
  · exact he.not_R0 hq h
  · exact he.not_block hq (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)) h

theorem Call.R0_of_own [Kraken.Labels] {c : Call} {q : BitVec 64} (h : c.σ.own q) : c.R0 q := Or.inl h

/-- A byte of the stack, the tables, the state or its blocks, not the runtime's and mapped at the entry,
is none a run of `grind` may release before the proof's growth. -/
theorem not_R0_of [Kraken.Labels] {c : Call} (he : Entry c) {q : BitVec 64}
    (hq : InRegions (c.stk :: c.rest) q) (hown : ¬c.σ.own q) (hmap : (c.m0.dmem.get? q).isSome) :
    ¬c.R0 q := by
  rintro (h | h | ⟨i, hi, hs⟩)
  · exact hown h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · exact he.scratch q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, hs⟩ hq

/-- A byte off the call's memory, the workers' cells and the runtime's memory, mapped at the entry, is none a run may
release before the growth. -/
theorem not_R0_off [Kraken.Labels] {c : Call} {q : BitVec 64}
    (hoff : ¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q) (hmap : (c.m0.dmem.get? q).isSome) :
    ¬c.R0 q := by
  rintro (h | h | ⟨i, hi, hs⟩)
  · exact hoff.2 h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · exact hoff.1 ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩), hs⟩

/-- A byte of a worker's `SCRATCH` cell, mapped at the entry, is none a run may release before the growth. -/
theorem not_R0_cell [Kraken.Labels] {c : Call} (he : Entry c) {i : Nat} (hi : i < c.T) {q : BitVec 64}
    (hq : InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q)
    (hmap : (c.m0.dmem.get? q).isSome) : ¬c.R0 q := by
  have htls := he.ready.1.2.2.2.1
  rintro (h | h | ⟨j, hj, hs⟩)
  · exact ((htls i hi).2.2.2.1 q hq).1 h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · by_cases hij : i = j
    · subst hij
      exact ((htls i hi).2.2.2.1 q hq).2 hs
    · exact (htls i hi).2.2.1 j hj hij q (Or.inl hq) (Or.inr hs)

/-- **A byte of `first_nonce`'s tables**: mapped at the entry, none of the stack, not `IN_TASK`,
no outer memory. -/
theorem Entry.tables_off [Kraken.Labels] {c : Call} (he : Entry c) {q : BitVec 64}
    (hq : InRegions (tableRegions firstNonceTables) q) :
    (c.m0.dmem.get? q).isSome ∧ ¬InRange c.stk.1 c.stk.2 q ∧ ¬InRange c.it 1 q ∧ ¬Out c q := by
  obtain ⟨r, hr, hin⟩ := hq
  have hr' : r ∈ c.rest := List.mem_append_left _ hr
  have hnwr : NoWrap r.1 r.2 := Disjoint.noWrap he.disj r (List.mem_cons_of_mem _ hr')
  have hreg : InRegions (c.stk :: c.rest) q := ⟨r, List.mem_cons_of_mem _ hr', hin⟩
  have hmap : (c.m0.dmem.get? q).isSome := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, hj, rfl⟩ := InRange.exists hin
    exact (he.tables t ht).2.1 j hj
  have hstk : ¬InRange c.stk.1 c.stk.2 q := by
    obtain ⟨j, hj, rfl⟩ := InRange.exists hin
    exact not_inRange_of_apart (Apart.symm (he.stk_apart r hr')) hnwr he.stk_nw hj
  have hown : ¬c.σ.own q := he.notOwned q ⟨r, List.mem_cons_of_mem _ hr, hin⟩
  have hin' : InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q :=
    ⟨r, List.mem_append_left _ (List.mem_cons_of_mem _ hr'), hin⟩
  refine ⟨hmap, hstk, fun hit => ?_, ?_⟩
  · obtain ⟨j, hj, e⟩ := InRange.exists hit
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero] at e
    refine (he.shared _ (.inr (.inr ?_))).1 (e ▸ hin')
    show ((c.tb + addrOf inTaskDtpoffLabel) - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]; decide
  rintro (h | h | h | (⟨i, hi, hs⟩ | h | h) | ⟨b, hb, h⟩)
  · exact hstk (InRange.mono h (by show c.n - 672 ≤ c.n + 8; omega))
  · exact hown h
  · exact (he.pool_off h.2).1 hin'
  · exact he.not_scratch hreg hi hs
  · exact hown h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · have hb' : b ∈ c.h.blocks := by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)
    have hap : Apart r.1 r.2 b.1 b.2 :=
      (List.pairwise_append.mp (List.pairwise_cons.mp he.disj.2).2).2.2 r hr b
        (List.mem_cons_of_mem _ hb')
    obtain ⟨j, hj, rfl⟩ := InRange.exists hin
    exact not_inRange_of_apart hap hnwr (Disjoint.noWrap he.disj b (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_of_mem _ hb')))) hj h

end

end ProverAsm.Transcript.X64Tier.Grind
