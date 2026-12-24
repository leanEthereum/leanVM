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
  readsMapped : ∀ p, c.a.reads p → (c.m0.dmem.get? p).isSome
  keccakIn : c.kind = .keccak → 25 * c.a.height ≤ c.a.inputs.size
  winsH : ∀ w ∈ c.a.windows, w.2 = 0 ∨ w.2 = c.a.height
  rowsLe : fillRows c.kind c.a.trace ≤ c.a.height
  readsOff : ∀ p, c.a.reads p → ¬ c.σ.own p ∧ ¬ scratchRet c.m0 c.S p ∧ ¬ InRegions c.ws p ∧
    ¬ PoolMem c.pool c.wp c.T c.m0.dmem p ∧ ¬ InRegions (c.sc.regions c.T) p ∧ GotApart p 1 ∧
    ¬ InRange gtA 56 p ∧ ¬ InRegions (gPowBlocks c.m0.dmem) p
  regions : RegionsNonempty c.σ c.m0 c.S (c.ws ++ vtR ++ tlR)
  wsMapped : ∀ r ∈ c.ws, Mapped c.m0.dmem r.1 r.2
  scratch : ScratchPre c.T c.sc (c.ws ++ vtR)
  scratchOff : RegionsOffStack c.m0 c.S (c.sc.regions c.T)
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
  rodNw : FillRodataPlaced
  gbRod : RegionsApart (gPowBlocks c.m0.dmem) (fillRodata ++ [(gtA, 56)])
  gbPool : ∀ b ∈ gPowBlocks c.m0.dmem, ∀ q, InRange b.1 b.2 q → ¬ PoolMem c.pool c.wp c.T c.m0.dmem q
  shared : SharedApart c.σ c.S c.pool c.wp c.T c.cell c.sc (c.ws ++ [(gtA, 56)] ++ vtR) c.m0

/-- A byte's range holds a byte. -/
theorem pos_of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) : 0 < n :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) h

/-- Pairwise on the nonempty regions of `l₁ ++ l₂`: a nonempty region of `l₁` and one of `l₂` are related. -/
theorem rel_filter_append {R : BitVec 64 × Nat → BitVec 64 × Nat → Prop} {l₁ l₂ : List (BitVec 64 × Nat)}
    (h : ((l₁ ++ l₂).filter (0 < ·.2)).Pairwise R) {r r' : BitVec 64 × Nat} (hr : r ∈ l₁) (hr' : r' ∈ l₂)
    (hp : 0 < r.2) (hp' : 0 < r'.2) : R r r' := by
  rw [List.filter_append, List.pairwise_append] at h
  exact h.2.2 r (List.mem_filter.mpr ⟨hr, decide_eq_true hp⟩) r' (List.mem_filter.mpr ⟨hr', decide_eq_true hp'⟩)

/-- Pairwise on the nonempty regions of `l₁ ++ l₂`, on those of `l₁`. -/
theorem pw_filter_left {R : BitVec 64 × Nat → BitVec 64 × Nat → Prop} {l₁ l₂ : List (BitVec 64 × Nat)}
    (h : ((l₁ ++ l₂).filter (0 < ·.2)).Pairwise R) : (l₁.filter (0 < ·.2)).Pairwise R := by
  rw [List.filter_append, List.pairwise_append] at h
  exact h.1

/-- **A nonempty region the fill writes, a vtable or the `tls_index`**: off the stack, none of the runtime's, apart
from its GOT slots. -/
theorem Entry.reg [Kraken.Labels] {c : Call} (he : Entry c) {r : BitVec 64 × Nat} (hr : r ∈ c.ws ++ vtR ++ tlR)
    (hp : 0 < r.2) : OffStack c.m0 c.S r.1 r.2 ∧ (∀ i < r.2, ¬ c.σ.own (off r.1 i)) ∧ GotApart r.1 r.2 :=
  he.regions.1 r (List.mem_filter.mpr ⟨hr, decide_eq_true hp⟩)

/-- **A scratch's region holding a byte is off the stack.** -/
theorem Entry.scr [Kraken.Labels] {c : Call} (he : Entry c) {r : BitVec 64 × Nat} (hr : r ∈ c.sc.regions c.T)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : OffStack c.m0 c.S r.1 r.2 :=
  he.scratchOff r hr (pos_of_inRange hq)

/-- `PanicFree` on fewer regions: drop the middle part `b`. -/
theorem panicFree_drop [Kraken.Labels] {S : Nat} {a b c : List (BitVec 64 × Nat)} {m : MachineData}
    (h : PanicFree S (a ++ b ++ c) m) : PanicFree S (a ++ c) m := by
  unfold PanicFree RegionsApart at *
  refine ⟨h.1, fun p hp hq ↦ h.2 p hp ?_⟩
  obtain ⟨r, hr, hin⟩ := hq
  exact ⟨r, by simp only [List.mem_append] at hr ⊢; tauto, hin⟩

/-- `TableFillPre` gives the entry's facts. -/
theorem Entry.of_pre [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {kind : TableKind} {a : FillArgs} {m0 : MachineData}
    (h : TableFillPre rt S σ T pool wp cell tb sc kind a m0) : Entry ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m0⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45,
    h46⟩ := h
  -- `TableFillPre`'s reads are also off `IN_TASK`'s byte, which is one of `ws`'s: `Entry` drops that clause.
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, fun p hp ↦ (h25 p hp).imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦
      h.imp_right fun h ↦ h.imp_right fun h ↦ h.2,
    h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, panicFree_drop h39, h40, h41, h42, h43, h44, h45,
    h46⟩

end

end ProverAsm.Layout.TableFill
