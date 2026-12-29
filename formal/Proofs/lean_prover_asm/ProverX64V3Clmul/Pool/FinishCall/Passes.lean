module

public import ProverX64V3Clmul.Pool.FinishCall.SiteG
public import ProverX64V3Clmul.Pool.FinishCall.Steps
public import ProverX64V3Clmul.Trace.Append.CallPre
public import ProverAsm.Runtime.FinishSite
public import ProverAsm.Runtime.ThereOf

/-!
# `finish`'s two passes, and what holds before them (x86-64)

`segments::finish` (inlined in `segments::run`) runs two passes on the thread pool: the fixups, then the counts. This
module states what `RowSet::append`'s call after them needs:

- `FinG`: the values at `finish`'s first block (`L567`), memory `d`;
- `FixOut`, `CntOut`: what holds in memory when each pass has joined, from the memory in which it began. They are what
  a site of the pool gives at the end of its wait, in the pool's contract's own terms (`CallSince`, `RtAt`,
  `TlsScratch`, `PoolIdle`; `FixG` is what the contract leaves unstated), with the pass's own effect (`FixupsBytes`;
  the serial counts `slotNew`). They are hypotheses here: this module proves nothing about the passes;
- `FinPre`: what the caller of `finish` holds at `L567`, in parts by who supplies each.

`Firm` bytes are the ones that only the two passes may write before the call: after the passes they do not change
(`AppendCall`). `PassW` bytes are the ones that the passes write by their own effect.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (Tbl CallG InLive Parts centry chunksOf rowVal)

@[expose] public section

/-- **What `RowSet::append` reads, as `finish` finds it**: per table `tb`, the `RowSet`'s length `start tb` and its
chunks' `Vec` `hc0 tb` holding `c0 tb` chunks, chunk `c` at `cp0 tb c`; output `j`'s offsets at `op j`, `ol j` of them
(its words at `32` and `40`); output `j`'s `RowSet` (at `48`): `nc tb j` chunk `Vec`s at `cp tb j`, chunk `c` of
`cl tb j c` rows at `src tb j c`; the live blocks `Bs` that the outputs and their sources lie in. -/
structure ASrc where
  start : Tbl → Nat
  hc0 : Tbl → VecHdr
  c0 : Tbl → Nat
  cp0 : Tbl → Nat → BitVec 64
  op : Nat → BitVec 64
  ol : Nat → Nat
  cp : Tbl → Nat → BitVec 64
  nc : Tbl → Nat → Nat
  cl : Tbl → Nat → Nat → Nat
  src : Tbl → Nat → Nat → BitVec 64
  Bs : List (BitVec 64 × Nat)

namespace ASrc

variable (A : ASrc)

/-- Table `tb`'s parts, the parts' array at `pp`: output `j`'s `RowSet` at `48`. -/
def Q (base : BitVec 64) (L : Nat) (pp : BitVec 64) (tb : Tbl) : Parts :=
  ⟨pp, L, fun j ↦ outA base j + 48#64, A.op, A.ol, A.cp tb, A.nc tb, A.cl tb⟩

/-- Table `tb`'s blocks: its chunks' buffer and its chunks. -/
def sfBlk (tb : Tbl) : List (BitVec 64 × Nat) :=
  (A.hc0 tb).block 24 ++ (List.range (A.c0 tb)).map fun c ↦ (A.cp0 tb c, tb.cb)

/-- The `RowSet`'s blocks. -/
def sfBlks : List (BitVec 64 × Nat) := Tbl.all.flatMap A.sfBlk

/-- The parts' blocks: the parts' array (`24 L` bytes at `pp`, none for no output) and `Bs`. -/
def Bp (pp : BitVec 64) (L : Nat) : List (BitVec 64 × Nat) :=
  (if L = 0 then [] else [(pp, 24 * L)]) ++ A.Bs

end ASrc

/-- **The values at `finish`'s first block** (`L567`): the dispatch site's (`SiteG`: `m0` has the memory, and the RSP and the stack of `S0`
bytes of the call that the pool's precondition is stated for, `FinPool.entry`); `steps`' header at `sv` (`h0`, of `len0` states `B0`); `L`
outputs at `base`, output `j`'s `nl j` lanes at `ln j`; the `RowSet` at `rows` and what `RowSet::append` reads (`A`). The passes: segment
`k`'s fixups `fx k`; the `P` counts at `tot`, segment `k`'s at `seg k`. The stacks: `Sr` for `do_reserve_and_handle`, `Sm` for `memcpy`,
`Sa` for the allocation, `Sap` for `RowSet::append`, whose futex wake has `Sw` and whose `drain` `Sd`. -/
structure FinG extends SiteG where
  sv : BitVec 64
  h0 : VecHdr
  len0 : Nat
  B0 : List UInt8
  base : BitVec 64
  L : Nat
  ln : Nat → BitVec 64
  nl : Nat → Nat
  rows : BitVec 64
  A : ASrc
  fx : Nat → List (BitVec 64 × Nat)
  tot : BitVec 64
  seg : Nat → BitVec 64
  P : Nat
  Sr : Nat
  Sm : Nat
  Sa : Nat
  Sap : Nat
  Sw : Nat

namespace FinG

section
variable (F : FinG)

/-- The steps loop's context at `L731`, memory `m2`, the runtime at `σ2`. -/
abbrev C (σ2 : RtState) (m2 : DataMem) : SCtx :=
  ⟨F.R, F.sv, F.base, F.L, F.ln, F.nl, σ2, F.h0, m2, F.len0, F.B0, F.S, F.Sr, F.Sm⟩

variable [Kraken.Labels]

/-- What `finish` writes itself, but its stack: `steps`' header, `IN_TASK`; and what it may give back or pass on:
`steps`' block, the `RowSet` with its blocks, the outputs' blocks. -/
abbrev rs0 : List (BitVec 64 × Nat) :=
  (F.sv, 24) :: (F.it, 1) :: (F.rows, 192) :: (F.h0.block 200 ++ (F.A.sfBlks ++ F.A.Bs))

/-- **The fixups have joined** (`L608`): memory `m1`, the runtime at `σ1`, the scratches' lines `l1`. Every segment's
words are as its fixups leave them, and all else is as at `L567`, but for `FixG`; the frame's bytes `FinKept` are the
same. -/
structure FixOut (rt : Runtime) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) : Prop where
  reach : RtReach F.T F.p F.wp F.σ F.lines F.d σ1 l1 m1
  rt : RtAt rt σ1 m1
  tls : TlsScratch σ1 F.T F.tbs F.off l1 m1
  frame : FWords F.R F.d m1
  bytes : FixupsBytes F.fx F.L (F.FixG F.σ F.lines F.d) F.d m1

/-- **The count pass has joined** (`L731`): memory `m2`, the runtime at `σ2`, the scratches' lines `l2`, from `L608`'s
`m1`. Every pc's counts are serial, and all else is as at `L608`, but for `FixG`; the frame's words are the same; the
segments' counts' addresses are in the buffer at `b` (the frame's words at `528` and `536`), a block that `finish`
allocated for this pass. -/
structure CntOut (rt : Runtime) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState)
    (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64) : Prop where
  reach : RtReach F.T F.p F.wp σ1 l1 m1 σ2 l2 m2
  rt : RtAt rt σ2 m2
  tls : TlsScratch σ2 F.T F.tbs F.off l2 m2
  frame : FWords F.R m1 m2
  same : SameOutside m1 m2 fun q ↦ F.FixG σ1 l1 m1 q ∨ ∃ j < F.P, slotReg F.tot F.seg F.L j q
  counts : ∀ j < F.P, ∀ q < F.L + 1,
    WordAt m2 (countAddr F.tot F.seg j q) 4 ((slotNew F.tot F.seg F.L j m1).getD q 0 % 2 ^ 32)
  bufCap : WordAt m2 (F.R + BitVec.ofNat 64 528) 8 F.L
  buf : WordAt m2 (F.R + BitVec.ofNat 64 536) 8 b.toNat
  bufLive : F.L ≠ 0 → (b, 8 * F.L) ∈ σ2.live ∧ (∀ i < 8 * F.L, RtMem σ1 F.T l1 m1 (b + BitVec.ofNat 64 i)) ∧
    ∀ i < F.T, (b, 8 * F.L) ≠ lineBlock (l2 i)

/-! ## The bytes -/

/-- **A byte that only the two passes may write until the call**: `Still`, and none of `steps`' header and block, which
`finish` writes between the passes and the call. -/
structure Firm (q : BitVec 64) : Prop extends F.Still q where
  steps : ¬ InRegions (F.h0.block 200) q
  sv : ¬ InRange F.sv 24 q

omit [Kraken.Labels] in
/-- A byte that the passes write by their own effect: a count that a fixup adds to, or one that the count pass makes
serial. -/
def PassW (q : BitVec 64) : Prop :=
  (∃ k < F.L, segReg F.fx k q) ∨ ∃ j < F.P, slotReg F.tot F.seg F.L j q

omit [Kraken.Labels] in
/-- **The sources' bytes that a pass may write before `RowSet::append` reads them**: the outputs' rows (the fixups add
to their counts) and their offsets (which the count pass makes serial), of the outputs with a chunk of rows. -/
def SrcReads (q : BitVec 64) : Prop :=
  ∃ tb : Tbl, ∃ j < F.L, ∃ c < F.A.nc tb j,
    InRange (F.A.src tb j c) (tb.kind.size * F.A.cl tb j c) q ∨ InRange (F.A.op j) (4 * F.A.ol j) q

/-- **The other bytes that `RowSet::append` or the way to it reads**: the `RowSet`'s 192 bytes, its chunks' pointers,
the vtables' `call` slots, `IN_TASK`'s TLS descriptor, the statics, `WORKER_ID`, the sources' chunks' `Vec`s, the
outputs. -/
def Reads (q : BitVec 64) : Prop :=
  InRange F.rows 192 q ∨ (∃ tb : Tbl, ∃ c < F.A.c0 tb, InRange (centry (F.A.hc0 tb).ptr c + 8#64) 8 q) ∨
    (∃ tb : Tbl, InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ InRange (addrOf inTaskTlsld) 16 q ∨
    Statics q ∨ InRange F.cell 8 q ∨
    (∃ tb : Tbl, ∃ j < F.L, ∃ c < F.A.nc tb j, InRange ((F.A.Q F.base F.L 0 tb).vec j c + 8#64) 16 q) ∨
    InRange F.base (584 * F.L) q

/-! ## What holds at `L567` -/

/-- **`run`'s frame and stack.** Suppliers: `run`'s prologue (the words, the alignment) and its precondition on the
stack. -/
structure FinStack : Prop where
  frame : FrameFit F.S F.R
  align : F.R.toNat % 16 = 0
  sr : F.Sr ≤ F.S
  sm : F.Sm ≤ F.S
  sa : F.Sa ≤ F.S
  sap : F.Sap + 232 ≤ F.S
  sw : F.Sw ≤ F.Sap
  sd : F.Sd + drainFrame ≤ F.Sap
  L55 : F.L < 2 ^ 55
  low : ∀ q, FinishCall.stk F.R F.S q → scratchRet F.m0 F.S0 q
  noLive : ∀ q, FinishCall.stk F.R F.S q → ¬ InLive F.σ q
  wL : WordAt F.d (F.R + BitVec.ofNat 64 16) 8 F.L
  wBase : WordAt F.d (F.R + BitVec.ofNat 64 24) 8 F.base.toNat
  wEnd : WordAt F.d (F.R + BitVec.ofNat 64 104) 8 (outA F.base F.L).toNat
  wSv : WordAt F.d (F.R + BitVec.ofNat 64 272) 8 F.sv.toNat
  wMask : WordAt F.d (F.R + BitVec.ofNat 64 984) 8 (2 ^ 55 - 2)
  wRows : WordAt F.d (F.R + BitVec.ofNat 64 992) 8 F.rows.toNat

/-- **The runtime, the pool and this thread.** `entry`: what every function that dispatches asks at its entry
(`EntryOk`), for the blocks `rs0`; from `run`'s own precondition it comes by `EntryOk.later`. `pub`: the thread's
`IN_TASK` is clear and its `WORKER_ID` is `0`, by the dispatches before. `itOff`: `IN_TASK` is thread-local storage, so
data memory and in no scratch. `roPass`: no pass writes the read-only words of the
image that the pool's threads read. -/
structure FinPool (rt : Runtime) : Prop where
  entry : ∀ tb : Tbl, EntryOk rt F.S0 F.σ F.T F.p F.wp F.cell F.sc F.rs0 tb.vt F.m0
  pub : PubPre F.T F.it F.cell 0 F.σ F.d
  tlt : F.T < 2 ^ 64
  itM : (F.d.get? F.it).isSome
  itOff : OffRt F.σ F.T F.tbs F.off F.lines F.it
  roPass : 2 ≤ F.T → ∀ q, ThreadRo q → ¬ F.PassW q

/-- **`steps` and the outputs' lanes**: `steps`' header, its block (live, no scratch's line, below `2 ^ 63` bytes) and
bytes; each output's lanes, whose bytes no pass and no one else writes; the outputs' array. Supplier: the segments'
run, which fills the outputs, and `run`'s own `Vec`s. -/
structure FinSteps : Prop where
  hdr : VecHdrAt F.d F.sv F.h0 F.len0
  cap63 : 200 * F.h0.cap.toNat < 2 ^ 63
  bytes : BytesAt F.d F.h0.ptr F.B0
  B0len : F.B0.length = 200 * F.len0
  blen : F.B0.length ≤ 200 * F.h0.cap.toNat
  blk : ∀ b ∈ F.h0.block 200, b ∈ F.σ.live ∧ ∀ i < F.T, b ≠ lineBlock (F.lines i)
  svNw : NoWrap F.sv 24
  outNw : F.base.toNat + 584 * F.L < 2 ^ 64
  outLn : ∀ j < F.L, WordAt F.d (outA F.base j + 568#64) 8 (F.ln j).toNat
  outNl : ∀ j < F.L, WordAt F.d (outA F.base j + 576#64) 8 (F.nl j)
  lnNw : ∀ j < F.L, NoWrap (F.ln j) (200 * F.nl j)
  lanes : ∀ j < F.L, ∀ q, InRange (F.ln j) (200 * F.nl j) q → F.Firm q ∧ ¬ F.PassW q
  svOff : ∀ q, InRange F.sv 24 q → F.Still q ∧ ¬ F.PassW q ∧ ¬ InRegions (F.h0.block 200) q
  stepsOff : ∀ q, InRegions (F.h0.block 200) q → F.Still q ∧ ¬ F.PassW q

/-- **The words that `RowSet::append` reads**: the `RowSet`'s (its chunks' `Vec`s, their lengths, the rows' counts, the
chunks' pointers), and the outputs' (their offsets, their `RowSet`s' chunks' `Vec`s). Supplier: the segments' run,
which leaves each output's `RowSet` and offsets, and `run`'s `RowSet`. The bounds (`rowsLt`, `tasks`) say that the
rows' counts do not wrap around. -/
structure FinRows : Prop where
  sfNw : NoWrap F.rows 192
  vec : ∀ tb : Tbl, RawVecAt F.d (F.rows + BitVec.ofNat 64 tb.H) (F.A.hc0 tb)
  clen : ∀ tb : Tbl, WordAt F.d (F.rows + BitVec.ofNat 64 tb.H + 16#64) 8 (F.A.c0 tb)
  len : ∀ tb : Tbl, WordAt F.d (F.rows + BitVec.ofNat 64 (tb.H + 24)) 8 (F.A.start tb)
  c0cap : ∀ tb, F.A.c0 tb ≤ (F.A.hc0 tb).cap.toNat
  cap63 : ∀ tb, 24 * (F.A.hc0 tb).cap.toNat < 2 ^ 63
  c0le : ∀ tb, F.A.c0 tb ≤ chunksOf (F.A.start tb)
  ptrs : ∀ tb, ∀ c < F.A.c0 tb, WordAt F.d (centry (F.A.hc0 tb).ptr c + 8#64) 8 (F.A.cp0 tb c).toNat
  op : ∀ j < F.L, WordAt F.d (outA F.base j + 32#64) 8 (F.A.op j).toNat
  ol : ∀ j < F.L, WordAt F.d (outA F.base j + 40#64) 8 (F.A.ol j)
  cp : ∀ tb : Tbl, ∀ j < F.L,
    WordAt F.d (outA F.base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 8 (F.A.cp tb j).toNat
  nc : ∀ tb : Tbl, ∀ j < F.L, WordAt F.d (outA F.base j + 48#64 + BitVec.ofNat 64 (tb.H + 16)) 8 (F.A.nc tb j)
  cl : ∀ tb : Tbl, ∀ j < F.L, ∀ c < F.A.nc tb j,
    WordAt F.d ((F.A.Q F.base F.L 0 tb).vec j c + 16#64) 8 (F.A.cl tb j c)
  srcW : ∀ tb : Tbl, ∀ j < F.L, ∀ c < F.A.nc tb j,
    WordAt F.d ((F.A.Q F.base F.L 0 tb).vec j c + 8#64) 8 (F.A.src tb j c).toNat
  tasks : ∀ tb : Tbl, 32 * (F.A.Q F.base F.L 0 tb).chunksBefore F.L < 2 ^ 62
  rowsLt : ∀ tb : Tbl, F.A.start tb + (F.A.Q F.base F.L 0 tb).rowsBefore F.L 0 < 2 ^ 62

/-- **The blocks**: the `RowSet`'s and the outputs' (`Bs`) live, none `steps`' or a scratch's line, the `RowSet`'s
distinct and none of `Bs`; what `RowSet::append` reads of an output, in a block of `Bs`. Supplier: the allocator, for
each `Vec`; `vecNw` is a `Vec`'s alignment of 8 bytes, as its block ends below `2 ^ 64`. -/
structure FinBlks : Prop where
  live : ∀ b ∈ F.A.sfBlks ++ F.A.Bs, b ∈ F.σ.live
  steps : ∀ b ∈ F.A.sfBlks ++ F.A.Bs, b ∉ F.h0.block 200
  lines : ∀ b ∈ F.A.sfBlks ++ F.A.Bs, ∀ i < F.T, b ≠ lineBlock (F.lines i)
  sfApart : ∀ tb t, tb ≠ t → ∀ b ∈ F.A.sfBlk tb, b ∉ F.A.sfBlk t
  chunkNe : ∀ tb, ∀ c < F.A.c0 tb, (F.A.cp0 tb c, tb.cb) ≠ ((F.A.hc0 tb).ptr, 24 * (F.A.hc0 tb).cap.toNat)
  chunkInj : ∀ tb c c', c < F.A.c0 tb → c' < F.A.c0 tb → c ≠ c' → F.A.cp0 tb c ≠ F.A.cp0 tb c'
  bsOther : ∀ b ∈ F.A.Bs, b ∉ F.A.sfBlks
  rsNw : ∀ tb : Tbl, ∀ j < F.L, NoWrap (outA F.base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 16
  vecNw : ∀ tb : Tbl, ∀ j < F.L, NoWrap (F.A.cp tb j) (24 * F.A.nc tb j + 8)
  rsB : ∀ tb : Tbl, ∀ j < F.L, ∃ b ∈ F.A.Bs, InBlock b (outA F.base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 16
  vecB : ∀ tb : Tbl, ∀ j < F.L, ∀ c < F.A.nc tb j, ∃ b ∈ F.A.Bs,
    InBlock b ((F.A.Q F.base F.L 0 tb).vec j c + 8#64) 16
  srcB : ∀ tb : Tbl, ∀ j < F.L, ∀ c < F.A.nc tb j, ∃ b ∈ F.A.Bs,
    InBlock b (F.A.src tb j c) (tb.kind.size * F.A.cl tb j c)
  offsB : ∀ tb : Tbl, ∀ j < F.L, ∀ c < F.A.nc tb j, ∃ b ∈ F.A.Bs, InBlock b (F.A.op j) (4 * F.A.ol j)

/-- **The bytes that `RowSet::append` reads**: all `Firm`, and but for the sources' rows and offsets no pass writes them;
of the sources' rows no pass writes the pc (`pcKeep`: a fixup adds to a count, the count pass writes no row). Those of
no block are in none; the `RowSet`'s words are none of the image's or the thread's. The image: each vtable's `call`
slot, and `IN_TASK`'s TLS descriptor. Suppliers: the segments' run (the fixups' and the counts' addresses), the link. -/
structure FinBytes : Prop where
  reads : ∀ q, F.Reads q → F.Firm q ∧ ¬ F.PassW q
  srcs : ∀ q, F.SrcReads q → F.Firm q
  pcKeep : ∀ tb : Tbl, ∀ j < F.L, ∀ c < F.A.nc tb j, ∀ i < F.A.cl tb j c, ∀ b < 4,
    ¬ F.PassW (F.A.src tb j c + BitVec.ofNat 64 (tb.kind.size * i) + BitVec.ofNat 64 tb.kind.pcOff +
      BitVec.ofNat 64 b)
  noLive : ∀ q, InRange F.rows 192 q ∨ (∃ tb : Tbl, InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨
    InRange F.it 1 q ∨ InRange F.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q → ¬ InLive F.σ q
  hdrApart : ∀ q, InRange F.rows 192 q → ¬ (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∧
    ¬ Statics q ∧ ¬ InRange F.cell 8 q ∧ ¬ InRange (addrOf inTaskTlsld) 16 q
  vt : ∀ tb : Tbl, WordAt F.d (tb.vt + BitVec.ofNat 64 vtableCall) 8
    (Kraken.label! tb.kind.trampoline).toBitVec.toNat
  vtNw : ∀ tb : Tbl, NoWrap tb.vt (vtableCall + 8)
  xtlsNw : NoWrap (addrOf inTaskTlsld) 16
  xtlsOff : WordAt F.d (addrOf inTaskTlsld + 8#64) 8 0

omit [Kraken.Labels] in
/-- **Each source row's pc is below its output's offsets' count.** NOTHING ON THIS BASE SUPPLIES THIS. `RowSet::append`
indexes the offsets by the pc, with no test that this proof uses; the passes leave each pc as it is (`After.same`,
`FinBytes.pcKeep`), so the bound is about `L567`'s memory. Its producer is the segments' run: a segment's rows are the
fields of the emits of its walk (`OutsRan.rows`, at `finish`'s entry), a passing step's pc is inside the program, and an
output has one count for each instruction. That clause is a saved repair, checked only in a lane on the branch union-2b
and not ported (`proof-b/RowContent`, `hdp-segran-1`, `SegFin-4-rows`); that a step's pc is inside the program, and that
the counts are as many, are to be joined to it. -/
def SrcPcs : Prop :=
  ∀ tb : Tbl, ∀ j < F.L, ∀ c < F.A.nc tb j, ∀ i < F.A.cl tb j c, ∃ pc < F.A.ol j,
    WordAt F.d (F.A.src tb j c + BitVec.ofNat 64 (tb.kind.size * i) + BitVec.ofNat 64 tb.kind.pcOff) 4 pc

/-- **What holds at `L567`**, but for the bound on the rows' pcs (`SrcPcs`). -/
structure FinPre (rt : Runtime) : Prop where
  stack : F.FinStack
  pool : F.FinPool rt
  steps : F.FinSteps
  rows : F.FinRows
  blks : F.FinBlks
  bytes : F.FinBytes

/-- **The caller's values at `RowSet::append`'s call**, from `L731`'s memory `m2` and lines `l2`: the runtime at `σ'`, the
parts at `pp`, one per output. The rows' bytes are read in `m2`, after both passes: `bytecode_read` with its fixups,
increased by the serial count of its pc. -/
noncomputable def callG (m2 : DataMem) (l2 : Nat → BitVec 64 × Nat) (σ' : RtState) (pp : BitVec 64) : CallG where
  σ := σ'
  F := F.R - 224#64
  sf := F.rows
  pp := pp
  P := F.L
  rs j := outA F.base j + 48#64
  op := F.A.op
  ol := F.A.ol
  start := F.A.start
  hc0 := F.A.hc0
  c0 := F.A.c0
  cp0 := F.A.cp0
  cp := F.A.cp
  nc := F.A.nc
  cl := F.A.cl
  src := F.A.src
  bytes tb := (F.A.Q F.base F.L pp tb).byRow (F.A.start tb)
    (rowVal tb.kind (F.A.Q F.base F.L pp tb) (F.A.src tb) m2)
  Bp := F.A.Bp pp F.L
  tbk := F.tbs 0
  cell := F.cell
  T := F.T
  w0 := 0
  p := F.p
  wp := F.wp
  tbs := F.tbs
  off := F.off
  lines := l2

end

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall
