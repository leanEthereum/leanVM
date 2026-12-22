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

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Keccak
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
  ground : c.sponge.ground = none
  noPanics : NoPanics c.m0.dmem
  ready : PoolReady c.σ c.T c.p c.wp c.cell c.sc c.m0.dmem
  poolPre : 2 ≤ c.T → PoolPre c.p c.wp c.T c.it c.cell c.σ c.m0.dmem
  itNw : NoWrap c.it 1
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  poolNw : NoWrap (addrOf poolLabel) poolStaticBytes
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  scratch : ScratchPre c.T c.sc (c.stk :: c.rest)
  vt : VtableSlotAt c.m0.dmem (addrOf grindVtableLabel) vtableCall (Kraken.label! grindClaimSym)
  tlsMapped : Mapped c.m0.dmem c.tlsIndex 16
  tlsOff : WordAt c.m0.dmem (c.tlsIndex + 8#64) 8 0
  inTask : WordAt c.m0.dmem c.it 1 0
  w0 : ∃ w0, WordAt c.m0.dmem c.cell 8 w0 ∧ w0 < c.T
  vtPool : ∀ i < 48, ¬PoolMem c.p c.wp c.T c.m0.dmem (addrOf grindVtableLabel + BitVec.ofNat 64 i)
  shared : ∀ q, GrindShared c.p c.wp c.T c.tb c.cell c.tlsIndex c.dtpoff c.m0.dmem q →
    ¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q

namespace Entry

variable [Kraken.Labels]

/-- `GrindPre` gives the entry's facts. -/
theorem of_pre {rt : Runtime} {S : Nat} {tb cell tlsIndex dtpoff : BitVec 64} {σ : RtState} {T : Nat}
    {p wp : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
    {openings : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
    (hpre : GrindPre rt S tb cell tlsIndex dtpoff σ T p wp sc sponge proof openings h m0) :
    Entry ⟨⟨rt, S, σ, sponge, proof, openings, h, m0⟩, tb, cell, tlsIndex, dtpoff, T, p, wp, sc⟩ := by
  obtain ⟨⟨hdf, hal, ⟨hst, hinv, hla, hsr, hgot, hgo⟩, hps, hdisj, hno, hgp⟩, hrc, htab, hgr, hnp,
    hready, hpp, hinw, htnw, hpnw, hgnw, hscr, hvt, htm, hto, hit, hw0, hvp, hsh⟩ := hpre
  exact ⟨hdf, hal, hst, hinv, hla, hsr, hgot, hgo, hps, hdisj, hno, hgp, hrc, htab, hgr, hnp, hready,
    hpp, hinw, htnw, hpnw, hgnw, hscr, hvt, htm, hto, hit, hw0, hvp, hsh⟩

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

/-- The state's `FiatShamirState`. -/
theorem fs : FsAt c.m0.dmem c.ps c.sponge := he.ps.1

end Entry

end

end ProverAsm.Transcript.X64Tier.Grind
