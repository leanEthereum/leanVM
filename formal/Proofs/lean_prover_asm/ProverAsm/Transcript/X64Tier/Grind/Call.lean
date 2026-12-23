module

public import Bridge.ProverAsm.Statement.TranscriptTier.Grind
public import ProverAsm.Transcript.X64Tier.Common

/-!
# A call of `grind`: its parameters and its precondition's facts

A call of `ProverState::grind` (`Call`): `GrindSpec`'s parameters (the runtime, its stack, its state,
the sponge, the proof, the openings and their heap, the thread's block `tb`, `WORKER_ID`'s cell,
the `tls_index` and `IN_TASK`'s offset, the pool's threads, the pool, its workers, the workers'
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
  tlsIndex : BitVec 64
  dtpoff : BitVec 64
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
abbrev it : BitVec 64 := c.tb + c.dtpoff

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
  ready : PoolReady c.σ c.T c.p c.wp c.cell c.dtpoff c.sc c.m0.dmem
  poolPre : 2 ≤ c.T → PoolPre c.p c.wp c.T c.it c.cell c.σ c.m0.dmem
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  poolNw : NoWrap (addrOf poolLabel) poolStaticBytes
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  scratch : ScratchPre c.T c.sc (c.stk :: c.rest)
  vt : VtableSlotAt c.m0.dmem (addrOf grindVtableLabel) vtableCall (Kraken.label! grindClaimSym)
  tlsMapped : Mapped c.m0.dmem c.tlsIndex 16
  tlsNw : NoWrap c.tlsIndex 16
  tlsOff : WordAt c.m0.dmem (c.tlsIndex + 8#64) 8 0
  inTask : WordAt c.m0.dmem c.it 1 0
  itReads : ¬PoolReads c.p c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem c.it
  itGot : GotApart c.it 1
  itVt : Commit.X64.RegionsApart [(c.it, 1)] (vtableRegions (dispatchVtables grindVtables))
  w0 : ∃ w0, WordAt c.m0.dmem c.cell 8 w0 ∧ w0 < c.T
  vtRo : RodataSafe c.σ c.p c.wp c.T c.m0.dmem (vtableRegions (dispatchVtables grindVtables))
  shared : ∀ q, GrindShared c.p c.wp c.T c.tb c.cell c.tlsIndex c.dtpoff c.m0.dmem q →
    ¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q

namespace Entry

variable [Kraken.Labels]

/-- The closure's vtable's 48 bytes are none of the pool's memory. -/
theorem vtPool {c : Call} (he : Entry c) :
    ∀ i < 48, ¬PoolMem c.p c.wp c.T c.m0.dmem (addrOf grindVtableLabel + BitVec.ofNat 64 i) :=
  fun i hi ↦ (he.vtRo _ (List.mem_singleton_self _) i hi).2

/-- `GrindPre` gives the entry's facts. -/
theorem of_pre {rt : Runtime} {S : Nat} {tb cell tlsIndex dtpoff : BitVec 64} {σ : RtState} {T : Nat}
    {p wp : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
    {openings : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
    (hpre : GrindPre rt S tb cell tlsIndex dtpoff σ T p wp sc sponge proof openings h m0) :
    Entry ⟨⟨rt, S, σ, sponge, proof, openings, h, m0⟩, tb, cell, tlsIndex, dtpoff, T, p, wp, sc⟩ := by
  obtain ⟨⟨hdf, hal, ⟨hst, hinv, hla, hsr, hgot, hgo⟩, hps, hdisj, hno, hgp⟩, hrc, htab, htg, hgr, hnp,
    hready, hpp, htnw, hpnw, hgnw, hscr, hvt, htm, htn, hto, hit, hitt, hitg, hitv, hw0, hvp, hsh⟩ := hpre
  exact ⟨hdf, hal, hst, hinv, hla, hsr, hgot, hgo, hps, hdisj, hno, hgp, hrc, htab, htg, hgr, hnp, hready,
    hpp, htnw, hpnw, hgnw, hscr, hvt, htm, htn, hto, hit, hitt, hitg, hitv, hw0, hvp, hsh⟩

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
    refine (he.shared _ (.inr (.inr (.inr (.inr ?_))))).1 ⟨b, List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb'))),
        show InRange b.1 b.2 c.it by rw [← e]; exact hin⟩
    show ((c.tb + c.dtpoff) - (c.tb + c.dtpoff)).toNat < 1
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

/-! ## The outer memory -/

/-- **What a run may write besides `grind`'s frame**: the stack below the frame, the runtime's
memory, the pool's but the workers' array (with two threads or more: with one the code never
dispatches), the workers' scratches and what they regrow into, and the proof's old block. -/
def Out [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop :=
  InRange c.stk.1 (c.n - 672) q ∨ c.σ.own q ∨
    (2 ≤ c.T ∧ PoolMem c.p c.wp c.T c.m0.dmem q ∧ ¬InRange c.wp (workerBytes * c.T) q) ∨
    ScratchFree c.σ c.T c.sc.tbs c.sc.off c.sc.lines c.m0.dmem q ∨ InRegions c.old q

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
  · exact (he.shared q (.inl (.inl h.2.1))).1 ⟨_, List.mem_append_left _ hreg.choose_spec.1,
      hreg.choose_spec.2⟩ |>.elim
  · exact he.not_scratch hreg hi hs
  · exact hown h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · exact he.not_block hq (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)) h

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
    exact (he.tables t ht).2.1.1 j hj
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
    refine (he.shared _ (.inr (.inr (.inr (.inr ?_))))).1 (e ▸ hin')
    show ((c.tb + c.dtpoff) - (c.tb + c.dtpoff)).toNat < 1
    rw [BitVec.sub_self]; decide
  rintro (h | h | h | (⟨i, hi, hs⟩ | h | h) | ⟨b, hb, h⟩)
  · exact hstk (InRange.mono h (by show c.n - 672 ≤ c.n + 8; omega))
  · exact hown h
  · exact (he.shared q (.inl (.inl h.2.1))).1 hin'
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
