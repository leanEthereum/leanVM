module

public import ProverAsm.Contract.Layout.BuildCallees

/-!
# A call of `Table::fill`: its parameters and its precondition's facts

A call of a table's fill (`Call`): `TableFillSpec`'s parameters (the runtime, its stack, its state, the pool's
threads, the pool, its workers, `WORKER_ID`'s cell, the thread's block, the workers' scratches, the table, the
arguments) and the entry state. `Entry` is `TableFillPre`'s facts by name (`Entry.of_pre`).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (TablesAt tableRegions vtableRegions dispatchVtables RodataSafe tlsIndexRegions)
open ProverAsm.Model.Witness.Tables (TableKind)

@[expose] public section

/-- A call of a table's fill: `TableFillSpec`'s parameters and the entry state. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  tb : BitVec 64
  sc : Scratches
  kind : TableKind
  a : FillArgs
  m0 : MachineData

namespace Call

variable [Kraken.Labels] (c : Call)

/-- The context (RSI). -/
abbrev ctx : BitVec 64 := reg c.m0 .rsi

/-- The windows' slices (RDX). -/
abbrev wsl : BitVec 64 := reg c.m0 .rdx

/-- The thread's `IN_TASK` byte. -/
abbrev it : BitVec 64 := c.tb + addrOf inTaskDtpoffLabel

/-- The column count. -/
abbrev n : Nat := c.kind.nCommittedColumns

/-- The bytes the fill writes besides its frame: the windows, `filled`, `IN_TASK`. -/
abbrev ws : List (BitVec 64 × Nat) := c.a.regions ++ [(off c.ctx 96, 8), (c.it, 1)]

end Call

section
variable [Kraken.Labels]

/-- `TABLES`' address. -/
abbrev gtA : BitVec 64 := addrOf gPowTablesLabel

/-- The jobs' and `TABLES`' initializer's vtables. -/
abbrev vtR : List (BitVec 64 × Nat) := vtableRegions (dispatchVtables tableFillVtables ++ [(gPowInitVtableLabel, 40)])

/-- `IN_TASK`'s `tls_index`. -/
abbrev tlR : List (BitVec 64 × Nat) := tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- The read-only data. -/
abbrev roR : List (BitVec 64 × Nat) :=
  tableRegions (tableFillTables ++ unwrittenCellTables) ++ vtR ++ [(ProverAsm.Statement.TranscriptTier.rcAddr,
    ProverAsm.Statement.TranscriptTier.rcSize), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), (gtA, 56)]

end

/-- **The entry's facts**, `TableFillPre`'s by name. -/
structure Entry [Kraken.Labels] (c : Call) : Prop where
  df : c.m0.df = false
  align : (rspOf c.m0).toNat % 16 = 8
  rtPre : RtPre c.rt c.S c.σ c.m0
  ready : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem
  tlsMapped : Mapped c.m0.dmem (addrOf inTaskTlsIndexLabel) 16
  tlsWord : WordAt c.m0.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0
  inTask : WordAt c.m0.dmem c.it 1 0
  self : SelfAt c.m0.dmem (reg c.m0 .rdi) c.kind
  rcx : (reg c.m0 .rcx).toNat = c.n
  winLen : c.a.windows.length = c.n
  ctxAt : FillCtxAt c.m0.dmem c.ctx c.kind c.a
  winAt : WindowsAt c.m0.dmem c.wsl c.a.windows
  ctxNw : NoWrap c.ctx 96
  wslNw : NoWrap c.wsl (16 * c.n)
  ctxReads : ∀ i < 96, c.a.reads (off c.ctx i)
  wslReads : ∀ i < 16 * c.n, c.a.reads (off c.wsl i)
  selfReads : ∀ x, c.kind = .arith x → c.a.reads (reg c.m0 .rdi)
  rowsReads : ∀ ta : BitVec 64, UsizeAt c.m0.dmem (off c.ctx 24) ta.toNat → ∀ i < 8,
    c.a.reads (off ta (traceRowsOff c.kind + 24 + i))
  padReads : ∀ pp : BitVec 64, UsizeAt c.m0.dmem (off c.ctx 8) pp.toNat → ∀ i < 8 * c.kind.padding.size,
    c.a.reads (off pp i)
  det : ∀ d, (∀ p, c.a.reads p → d.get? p = c.m0.dmem.get? p) →
    FillCtxAt d c.ctx c.kind c.a ∧ WindowsAt d c.wsl c.a.windows
  readsOff : ∀ p, c.a.reads p → ¬ c.σ.own p ∧ ¬ scratchRet c.m0 c.S p ∧ ¬ InRegions c.ws p ∧
    ¬ PoolMem c.pool c.wp c.T c.m0.dmem p ∧ ¬ InRegions (c.sc.regions c.T) p ∧ GotApart p 1 ∧
    ¬ InRange gtA 56 p ∧ ¬ InRegions (gPowBlocks c.m0.dmem) p
  regions : Regions c.σ c.m0 c.S (c.ws ++ vtR ++ tlR)
  wsMapped : ∀ r ∈ c.ws, Mapped c.m0.dmem r.1 r.2
  scratch : ScratchPre c.T c.sc (c.ws ++ vtR)
  scratchOff : ∀ r ∈ c.sc.regions c.T, OffStack c.m0 c.S r.1 r.2
  tables : TablesAt c.m0 c.S (tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables)
  rc : ProverAsm.Statement.TranscriptTier.RcAt c.m0.dmem
  vts : VtablesAt c.m0.dmem tableFillVtables
  gInitVt : GPowInitVtableAt c.m0.dmem
  gTables : GPowTablesAt c.σ c.m0.dmem
  gtOff : OffStack c.m0 c.S gtA 56
  gtWs : RegionsApart [(gtA, 56)] c.ws
  gbWs : RegionsApart (gPowBlocks c.m0.dmem) c.ws
  gbOff : ∀ b ∈ gPowBlocks c.m0.dmem, OffStack c.m0 c.S b.1 b.2
  panic : PanicFree c.S (c.ws ++ c.sc.regions c.T) c.m0
  rodata : RodataSafe c.σ c.pool c.wp c.T c.m0.dmem roR
  rodOff : ∀ p, InRegions (tableRegions (tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
        (addrOf gPowInitVtableLabel, 40), (gtA, 56)] ++ gPowBlocks c.m0.dmem) p →
    OffRt c.σ c.T c.sc.tbs c.sc.off c.sc.lines p ∧ ¬ scratchRet c.m0 c.S p ∧ ¬ InRegions c.ws p
  rodNw : ∀ r ∈ tableRegions (tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
        (addrOf gPowInitVtableLabel, 40)],
    NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬ InRange gtA 56 (r.1 + BitVec.ofNat 64 i)
  shared : SharedApart c.σ c.S c.pool c.wp c.T c.cell c.sc (c.ws ++ [(gtA, 56)] ++ vtR) c.m0

/-- `TableFillPre` gives the entry's facts. -/
theorem Entry.of_pre [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {kind : TableKind} {a : FillArgs} {m0 : MachineData}
    (h : TableFillPre rt S σ T pool wp cell tb sc kind a m0) : Entry ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m0⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40⟩

end

end ProverAsm.Layout.TableFill
