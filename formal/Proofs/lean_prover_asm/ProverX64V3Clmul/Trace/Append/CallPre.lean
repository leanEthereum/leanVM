module

public import ProverX64V3Clmul.Trace.Append.Table
public import ProverX64V3Clmul.Trace.Append.Resize
public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Runtime.ThereOf

/-!
# `RowSet::append`'s precondition in its caller's terms (x86-64)

A caller (`segments::finish`) knows its own values: the `RowSet`, the parts' array and what each entry points to, the
runtime, the pool and the workers' scratches (`CallG`), and where they lie: each in a live heap block it names, in
bytes
in no live block (`CallG.Fixed`, the `RowSet`'s words, the statics, the vtables' slots and the thread's
thread-locals), or,
the pool's memory, in the pool's own live blocks, none of those it names (`poolBlk`).

`AppendCallPre` is the precondition in those terms. `AppendCallSite` is a proof-side form of it, for a caller: with
it,
what a function that dispatches asks at its entry (`EntryOk`), for each of the six tables' dispatches, from which a
dispatch's precondition for the pool (`DrainSpecMachine`) follows.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-- `<RowSet>::append`'s symbol in the pinned assembly. -/
def rowSetAppendSym : Label :=
  "_RNvMs0_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceNtB5_6RowSet6append"

/-- **The caller's values at `RowSet::append`'s call**: the runtime at `σ`; the frame `F` (RSP
`F + 216` at the entry); the `RowSet` `sf` (`self`); the parts' array at `pp` of `P` entries, part
`p`'s `RowSet` at `rs p`, its offsets at `op p`, `ol p` of them. Per table `tb`: `self`'s length
`start tb` and chunks' `Vec` `hc0 tb` holding `c0 tb` chunks, chunk `c` at `cp0 tb c`; part `p`'s
`nc tb p` chunk `Vec`s at `cp tb p`, chunk `c` of `cl tb p c` rows at `src tb p c`, the rows'
bytes as the dispatch writes them `bytes tb`. The live blocks the parts' bytes lie in `Bp`;
`IN_TASK`'s block of thread-local storage `tbk`, `WORKER_ID`'s cell, `T` threads, this one `w0`;
the pool at `p`, its workers at `wp`; the workers' blocks of thread-local storage `tbs`, `SCRATCH`
at `@DTPOFF` `off`, their lines `lines`. -/
structure CallG where
  σ : RtState
  F : BitVec 64
  sf : BitVec 64
  pp : BitVec 64
  P : Nat
  rs : Nat → BitVec 64
  op : Nat → BitVec 64
  ol : Nat → Nat
  start : Tbl → Nat
  hc0 : Tbl → VecHdr
  c0 : Tbl → Nat
  cp0 : Tbl → Nat → BitVec 64
  cp : Tbl → Nat → BitVec 64
  nc : Tbl → Nat → Nat
  cl : Tbl → Nat → Nat → Nat
  src : Tbl → Nat → Nat → BitVec 64
  bytes : Tbl → Nat → Nat → UInt8
  Bp : List (BitVec 64 × Nat)
  tbk : BitVec 64
  cell : BitVec 64
  T : Nat
  w0 : Nat
  p : BitVec 64
  wp : BitVec 64
  tbs : Nat → BitVec 64
  off : Nat
  lines : Nat → BitVec 64 × Nat

namespace CallG

variable (C : CallG)

/-- Table `tb`'s parts. -/
def Q (tb : Tbl) : Parts := ⟨C.pp, C.P, C.rs, C.op, C.ol, C.cp tb, C.nc tb, C.cl tb⟩

/-- `IN_TASK`'s address. -/
abbrev it [Kraken.Labels] : BitVec 64 := C.tbk + addrOf inTaskDtpoffLabel

/-- Table `tb`'s `RowSet` words: its chunks' `Vec` and its length. -/
def Hdr (tb : Tbl) (q : BitVec 64) : Prop := InRange (C.sf + BitVec.ofNat 64 tb.H) 32 q

/-- Table `tb`'s blocks: its chunks' buffer and its chunks. -/
def sfBlk (tb : Tbl) : List (BitVec 64 × Nat) :=
  (C.hc0 tb).block 24 ++ (List.range (C.c0 tb)).map fun c ↦ (C.cp0 tb c, tb.cb)

/-- The `RowSet`'s blocks. -/
def sfBlks : List (BitVec 64 × Nat) := Tbl.all.flatMap C.sfBlk

/-- The bytes the run shares with no one: in no live block, they are `RowSet::append`'s to read
and keep. Every table's `RowSet` words and vtable's `call` slot, the statics, `IN_TASK`, `WORKER_ID`,
`IN_TASK`'s TLS descriptor. The pool's memory is not among them: it is in the pool's live
blocks (`AppendCallPre.poolBlk`). -/
def Fixed [Kraken.Labels] (_d : DataMem) (q : BitVec 64) : Prop :=
  (∃ tb, C.Hdr tb q ∨ InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨
    InRange C.it 1 q ∨ InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q

/-- **Table `tb`'s footprint**: the parts' words, its `RowSet` words, its chunks' pointers, the
parts' rows and offsets, the statics, `WORKER_ID`, its vtable's slot. -/
def FP [Kraken.Labels] (tb : Tbl) (q : BitVec 64) : Prop :=
  PartsBytes tb.H (C.Q tb) q ∨ C.Hdr tb q ∨
    (∃ c < C.c0 tb, ∃ i < 8, q = centry (C.hc0 tb).ptr c + 8#64 + BitVec.ofNat 64 i) ∨
    SrcBytes tb.kind (C.Q tb) (C.src tb) q ∨ Statics q ∨ InRange C.cell 8 q ∨
    InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q

/-- The workers' `SCRATCH` cells. -/
def Cells (q : BitVec 64) : Prop :=
  2 ≤ C.T ∧ ∃ i < C.T, InRange (scratchCell (C.tbs i) C.off) scratchCellBytes q

/-- The workers' scratches: their `SCRATCH` cells and their lines. -/
def Scr (q : BitVec 64) : Prop :=
  2 ≤ C.T ∧ ∃ i < C.T, InScratch (scratchCell (C.tbs i) C.off) (C.lines i) q

/-- The regions the call writes or gives back, but its stack and the runtime's: the `RowSet`'s words, `IN_TASK`, the
`RowSet`'s blocks and the parts' blocks. -/
def regs [Kraken.Labels] : List (BitVec 64 × Nat) := (C.sf, 192) :: (C.it, 1) :: (C.sfBlks ++ C.Bp)

end CallG

section
variable [Kraken.Labels]

/-- **`RowSet::append`'s precondition in its caller's terms**, at the entry `m`, the caller's
values `C`:
- the call: RSP `F + 216` (`F` 16-byte aligned, the stack of `S` bytes below the frame and the
  frame in memory, apart from the runtime's GOT slots), `self` `sf`, the parts' array and count in
  RDI, RSI and RDX, the direction flag clear; the futex wake's and `drain`'s stacks within `S`; the
  runtime's call precondition, the stack in no live block;
- `self`: each table's chunks' `Vec`, its length (counting `c0 tb` chunks, no more than its rows
  fill, at most the capacity) and its rows' count; each chunk's pointer; the 192 bytes not
  wrapping around;
- the parts: their words (`PartsAt`), counts that fit (`PartsFit`), each table's rows after the
  append below `2^62`, each chunk's rows' pointer and its rows (`SrcRow`);
- the blocks: `self`'s and the parts' (`Bp`) live and nonempty, two tables' distinct, a table's
  chunks not its buffer, none of them in `Bp`; the parts' array, each part's table's words, chunk
  `Vec`s, rows and offsets in a block of `Bp`;
- the bytes in no live block (`CallG.Fixed`) and the workers' cells: data memory, not the runtime's,
  in no live block, off the call's stack and the GOT slots; the `RowSet`'s words apart from the
  other fixed bytes and the pool's memory, the workers' scratches apart from the fixed bytes and the
  pool's memory, the workers' lines none of the blocks;
- two threads or more (`finish` runs only then); the thread (`PubPre`), `num_threads()` a word,
  each vtable's `call` slot holding its trampoline, apart from `IN_TASK` and from the pool;
  `IN_TASK`'s TLS descriptor's offset word `0`; the pool (`PoolPre`), each byte of its memory in a
  live block none of `self`'s or the parts' (`poolBlk`: the pool's own heap blocks); the workers'
  scratches (`TlsScratch`);
- each table's footprint (`CallG.FP`) apart from the runtime's GOT slots, its chunks at distinct
  addresses. -/
structure AppendCallPre (rt : Runtime) (S Sw Sd : Nat) (C : CallG) (m : MachineData) : Prop where
  rsp : reg m .rsp = slot C.F 216
  rdi : reg m .rdi = C.sf
  rsi : reg m .rsi = C.pp
  rdx : reg m .rdx = BitVec.ofNat 64 C.P
  df : m.df = false
  P64 : C.P < 2 ^ 64
  frameLo : S + 8 ≤ C.F.toNat
  frameHi : C.F.toNat + 224 ≤ 2 ^ 64
  align : C.F.toNat % 16 = 0
  got : GotApart (C.F - BitVec.ofNat 64 (S + 8)) (S + 184)
  sw : Sw ≤ S
  sd : Sd + drainFrame ≤ S
  pre : RtPre rt (S + 224) C.σ m
  stackLive : ∀ q, scratchRet m (S + 224) q → ¬ InLive C.σ q
  -- `self`
  sfNw : NoWrap C.sf 192
  vec : ∀ tb, RawVecAt m.dmem (C.sf + BitVec.ofNat 64 tb.H) (C.hc0 tb)
  clen : ∀ tb, WordAt m.dmem (C.sf + BitVec.ofNat 64 tb.H + 16#64) 8 (C.c0 tb)
  len : ∀ tb, WordAt m.dmem (C.sf + BitVec.ofNat 64 (tb.H + 24)) 8 (C.start tb)
  c0cap : ∀ tb, C.c0 tb ≤ (C.hc0 tb).cap.toNat
  cap63 : ∀ tb, 24 * (C.hc0 tb).cap.toNat < 2 ^ 63
  c0le : ∀ tb, C.c0 tb ≤ chunksOf (C.start tb)
  ptrs : ∀ tb, ∀ c < C.c0 tb, WordAt m.dmem (centry (C.hc0 tb).ptr c + 8#64) 8 (C.cp0 tb c).toNat
  -- the parts
  parts : ∀ tb, PartsAt tb.H (C.Q tb) m.dmem
  fit : ∀ tb, PartsFit tb.H (C.Q tb) (C.start tb)
  rowsLt : ∀ tb, C.start tb + (C.Q tb).rowsBefore C.P 0 < 2 ^ 62
  srcW : ∀ tb, ∀ p < C.P, ∀ c < C.nc tb p,
    WordAt m.dmem ((C.Q tb).vec p c + 8#64) 8 (C.src tb p c).toNat
  rows : ∀ tb, ∀ p < C.P, ∀ c < C.nc tb p, ∀ j < C.cl tb p c,
    SrcRow tb.kind (C.Q tb) (C.start tb) (C.src tb) (C.bytes tb) m.dmem p c j
  -- the blocks
  live : ∀ b ∈ C.sfBlks ++ C.Bp, b ∈ C.σ.live ∧ 0 < b.2
  sfApart : ∀ tb t, tb ≠ t → ∀ b ∈ C.sfBlk tb, b ∉ C.sfBlk t
  chunkNe : ∀ tb, ∀ c < C.c0 tb, (C.cp0 tb c, tb.cb) ≠ ((C.hc0 tb).ptr, 24 * (C.hc0 tb).cap.toNat)
  bpOther : ∀ b ∈ C.Bp, b ∉ C.sfBlks
  entB : 0 < C.P → ∃ b ∈ C.Bp, InBlock b C.pp (24 * C.P)
  rsB : ∀ tb : Tbl, ∀ p < C.P, ∃ b ∈ C.Bp, InBlock b (C.rs p + BitVec.ofNat 64 (tb.H + 8)) 16
  vecB : ∀ tb, ∀ p < C.P, ∀ c < C.nc tb p, ∃ b ∈ C.Bp, InBlock b ((C.Q tb).vec p c + 8#64) 16
  srcB : ∀ tb, ∀ p < C.P, ∀ c < C.nc tb p, ∃ b ∈ C.Bp,
    InBlock b (C.src tb p c) (tb.kind.size * C.cl tb p c)
  offsB : ∀ tb, ∀ p < C.P, ∀ c < C.nc tb p, ∃ b ∈ C.Bp, InBlock b (C.op p) (4 * C.ol p)
  -- the bytes in no live block
  fixed : ∀ q, C.Fixed m.dmem q ∨ C.Cells q → (m.dmem.get? q).isSome ∧ ¬ C.σ.own q ∧
    ¬ InLive C.σ q ∧ ¬ scratchRet m (S + 224) q ∧ GotApart q 1
  hdrApart : ∀ tb q, C.Hdr tb q → ¬ (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∧
    ¬ Statics q ∧ ¬ InRange C.it 1 q ∧ ¬ InRange C.cell 8 q ∧ ¬ InRange (addrOf inTaskTlsld) 16 q ∧
    ¬ (2 ≤ C.T ∧ PoolMem C.p C.wp C.T m.dmem q)
  scrApart : ∀ q, C.Scr q → ¬ C.Fixed m.dmem q
  scrPool : ∀ q, C.Scr q → ¬ (2 ≤ C.T ∧ PoolMem C.p C.wp C.T m.dmem q)
  linesB : 2 ≤ C.T → ∀ i < C.T, lineBlock (C.lines i) ∉ C.sfBlks ++ C.Bp
  -- the thread, the pool, the scratches
  pub : PubPre C.T C.it C.cell C.w0 C.σ m.dmem
  tlt : C.T < 2 ^ 64
  vt : ∀ tb : Tbl, WordAt m.dmem (tb.vt + BitVec.ofNat 64 vtableCall) 8
    (Kraken.label! tb.kind.trampoline).toBitVec.toNat
  vtNw : ∀ tb : Tbl, NoWrap tb.vt (vtableCall + 8)
  vtIt : ∀ tb : Tbl, ∀ i < 8, ¬ InRange C.it 1 (tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  xtlsNw : NoWrap (addrOf inTaskTlsld) 16
  xtlsOff : WordAt m.dmem (addrOf inTaskTlsld + 8#64) 8 0
  pool : 2 ≤ C.T → PoolPre C.p C.wp C.T C.it C.cell C.σ m.dmem
  poolVt : 2 ≤ C.T → ∀ tb : Tbl, ∀ i < 8,
    ¬ PoolMem C.p C.wp C.T m.dmem (tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  poolBlk : 2 ≤ C.T → ∀ q, PoolMem C.p C.wp C.T m.dmem q →
    ∃ b ∈ C.σ.live, InRange b.1 b.2 q ∧ b ∉ C.sfBlks ++ C.Bp
  scratch : 2 ≤ C.T → TlsScratch C.σ C.T C.tbs C.off C.lines m.dmem
  -- what the run reads is in no GOT slot, and its chunks are distinct
  fpGot : ∀ tb q, C.FP tb q → GotApart q 1
  chunkInj : ∀ tb c c', c < C.c0 tb → c' < C.c0 tb → c ≠ c' → C.cp0 tb c ≠ C.cp0 tb c'

/-- **`AppendCallPre`, and the pool's part as a dispatch asks it** (a proof-side form for a caller, stronger than
`AppendCallPre`): with two threads or more, for each table, the entry predicate of a function that dispatches
(`EntryOk`), for its dispatch's vtable, with the regions `CallG.regs` that the call writes or gives back; the first
worker is this thread; each vtable's `call` slot and `IN_TASK`'s `tls_index` are off what the pool's threads may write
at any
time. -/
structure AppendCallSite (rt : Runtime) (S Sw Sd : Nat) (C : CallG) (m : MachineData) : Prop
    extends AppendCallPre rt S Sw Sd C m where
  entry : 2 ≤ C.T → ∀ tb : Tbl,
    EntryOk rt (S + 224) C.σ C.T C.p C.wp C.cell ⟨C.tbs, C.off, C.lines⟩ C.regs tb.vt m
  tb0 : 2 ≤ C.T → C.tbs 0 = C.tbk
  lateVt : 2 ≤ C.T → ∀ tb : Tbl, ∀ i < 8,
    ¬ LateMem C.σ C.T C.tbs (tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  lateTls : 2 ≤ C.T → ∀ i < 16, ¬ LateMem C.σ C.T C.tbs (addrOf inTaskTlsld + BitVec.ofNat 64 i)

end

end

public section

variable [Kraken.Labels] {rt : Runtime} {S Sw Sd S' : Nat} {C : CallG} {m md : MachineData} {σ1 : RtState}
  {lines : Nat → BitVec 64 × Nat} {job : Job} {slot priv : BitVec 64 → Prop}

/-- **What `drain`'s contract asks of the pool's bytes at a dispatch of the call** (`DrainSpecMachine`'s `EntryAt.bar`
and
`EntryAt.fix`), for the job whose vtable is table `tb`'s: `AppendCallSite.entry` is the form that gives it. -/
theorem AppendCallSite.barFix (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {tb : Tbl} (hj : job.vtable = tb.vt)
    (L : CallSince C.T C.p C.wp C.regs C.σ C.lines m.dmem σ1 lines md.dmem) (A : SiteOn m md (S + 224) S' C.p slot priv)
    {c0 : Nat} {stk : Nat → BitVec 64} {mem : DataMem} {stop : MachineState → Prop} :
    BarFix (dispOf rt S' C.T C.tbs C.off job C.cell σ1 lines c0 md slot priv stop stk mem) :=
  barFix_of_since hT (sc := ⟨C.tbs, C.off, C.lines⟩) (hj ▸ h.entry hT tb) L A

/-- **The pool is there at a dispatch of the call** (`DrainSpecMachine`'s `PoolThere`), for table `tb`'s job. -/
theorem AppendCallSite.poolThere (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {tb : Tbl} (hj : job.vtable = tb.vt)
    (L : CallSince C.T C.p C.wp C.regs C.σ C.lines m.dmem σ1 lines md.dmem) (A : SiteOn m md (S + 224) S' C.p slot priv)
    (hlive : ∀ b ∈ C.σ.live, (∀ i < C.T, b ≠ lineBlock (C.lines i)) → b ∉ C.regs → b ∈ σ1.live)
    (hwp : WordAt md.dmem (C.p + BitVec.ofNat 64 poolWorkers) 8 C.wp.toNat)
    (hlen : WordAt md.dmem (C.p + BitVec.ofNat 64 poolWorkersLen) 8 C.T)
    (hro : ∀ q, ThreadRo q → md.dmem.get? q = m.dmem.get? q) :
    PoolThere S' C.T C.tbs C.off C.cell σ1 lines job C.wp md :=
  poolThere_of_since hT (sc := ⟨C.tbs, C.off, C.lines⟩) (hj ▸ h.entry hT tb) L A (fun q hq ↦ by
    rw [hj, ← ProverX64V3Clmul.Runtime.addr_of_sub' (tb.vt + BitVec.ofNat 64 vtableCall) q]
      at hq
    have hi : (q - (tb.vt + BitVec.ofNat 64 vtableCall)).toNat < 8 := by
      rwa [ProverX64V3Clmul.Runtime.addr_of_sub'] at hq
    have h1 := h.poolVt hT tb _ hi
    have h2 := h.lateVt hT tb _ hi
    rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at h1 h2
    exact ⟨h1, h2⟩) hlive hwp hlen hro

end

end ProverX64V3Clmul.Trace.Append
