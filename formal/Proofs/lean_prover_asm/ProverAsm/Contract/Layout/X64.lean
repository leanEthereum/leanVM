module

public import ProverAsm.Contract.Bus.Callees

/-!
# The witness build's fragments of `cpu::prove_execution`, x86-64 `x86v3clmul`

The contracts of the code of `cpu::prove_execution` (`crates/prover/lean_vm_core/src/cpu/mod.rs:203`) that computes
the layout and the witness, inlined into it in the pinned tier (`formal/Bridge/rustc_prover/shim/asm/
prover-x86v3clmul.s`), each a fragment of `ProverX64V3Clmul.Prove.CpuProveExecution.code` from a start to its exits,
stated as `Commit.X64.CommitSpec` is: the arguments where a location (`*Loc`) says, the enclosing frame
(`OwnFrame`: `prove_execution`'s `2888` bytes, RSP `0` modulo `16`), and the result on the Rust-shaped model.

- **`layout_of` and the `mu` check** (`LayoutOfFragSpec`, directives `69` to `118`, assembly lines 100307 to 100361):
  `layout_of(log2(program.prog.len()), log2(exec.mem.len()), exec.trace.row_counts())` (`cpu/mod.rs:219`), a call
  of `cpu::layout::layout_of` whose contract is `Bus.Callees.LayoutOfSpec`, then `if layout.shape.mu >
  MAX_STACKED_LOG { return Err(WitnessOutOfRange { log_committed: mu }) }`. Two exits: `.LBB325_19` (directive
  `118`) with the model's `layoutOf` in the frame and `mu ≤ 30`, and the `Err` path's call of
  `drop_glue::<Layout>` (directive `112`) with `ProveError::WitnessOutOfRange` written to the result. A length
  that is not a power of two panics (`log2_strict_usize`'s `assert`, `.LBB325_205`).

The fragment starts at the label `.LBB325_13` (directive `69`), which the unconstrained reads' test jumps to when
there are none; directive `176`, which the B2.7 map names its end, is the `vzeroupper` before
`capacity_overflow`, inside `layout::build`, whose code starts at `.LBB325_19`.
-/

@[expose] public section

namespace ProverAsm.Contract.Layout

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.Callees

/-! ## Fragments with two exits -/

/-- **A fragment's contract with two exits**: from `start`, in any state `m` satisfying `P`, the machine
inevitably reaches `ok` in a state `m'` with `Qok m m'`, `err` in a state `m'` with `Qerr m m'`, or a stop
entry. -/
def Fragment2OrStop [Host] (start ok err : Int64) (P : MachineData → Prop)
    (Qok Qerr : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = ok ∧ Qok m st.data) ∨ (st.pc = err ∧ Qerr m st.data) ∨ AtStop st) ⟨m, start⟩

/-- **What a fragment that calls the runtime leaves**, from `m` with the runtime at `σ` to `m'` with it at
`σ'`: RSP as at the start, the runtime's invariant (`RtAt`), every live block still live, the mapped memory
kept but for what the runtime owns (it may unmap it), the runtime owning only what it owned, was unmapped or is in `W`, and memory changed only where the
runtime owns it, on the `S` bytes below RSP, where there was no data memory, and in `W`. -/
def FragRt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (W : BitVec 64 → Prop)
    (m m' : MachineData) : Prop :=
  rspOf m' = rspOf m ∧ RtAt rt σ' m'.dmem ∧ KeepsLive σ σ' ∧ KeptOff σ.own m.dmem m'.dmem ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ W p) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ scratch m S p ∨ (m.dmem.get? p).isNone ∨ W p)

/-! ## `layout_of` and the `mu` check -/

/-- The `ProveError` tag word of `WitnessOutOfRange` in a `Result<(Vec<u8>, Stats), ProveError>`: the niche
`2^63 + 3` of the `Ok`'s `Vec` capacity, the variant's field `log_committed` in the next word
(`orq $3`, assembly line 100349). -/
def witnessOutOfRangeTag : Nat := 2 ^ 63 + 3

/-- Where the `layout_of` fragment's arguments and results are at its start: `program.prog.len()`,
`exec.mem.len()` and `exec.trace.row_counts()`, and the bytes they are read from (`reads`); where `layout_of`
writes its `Layout` (208 bytes) and the row counts' array it is passed (48 bytes); `prove_execution`'s result
(16 bytes written on the `Err` exit); the enclosing frame's slots the fragment clobbers (`frame`); the registers
live at each exit (`okRegs`, `errRegs`) and the slots live at the `Ok` exit (`okSlots`), with their values; the
enclosing frame's size from RSP (`frameBytes`). `proveLayoutOfLoc` is `prove_execution`'s. -/
structure LayoutOfLoc where
  progLen : MachineData → Nat
  memLen : MachineData → Nat
  rows : MachineData → Vector Nat 6
  reads : MachineData → List (BitVec 64 × Nat)
  layout : MachineData → BitVec 64
  rowsArg : MachineData → BitVec 64
  result : MachineData → BitVec 64
  frame : MachineData → List (BitVec 64 × Nat)
  okRegs : LiveRegs
  okSlots : LiveSlots
  errRegs : LiveRegs
  frameBytes : Nat

/-- The layout `layout_of` returns at the start's lengths: the model's `layoutOf` at their log-sizes. -/
def LayoutOfLoc.layoutRs (loc : LayoutOfLoc) (m : MachineData) : ProverAsm.Model.Layout.LayoutRs :=
  ProverAsm.Model.Layout.layoutOf (loc.progLen m).log2 (loc.memLen m).log2 (loc.rows m)

/-- **The enclosing function's frame, for a fragment that does not dispatch**: the `size` bytes from RSP are data
memory, do not wrap, and with the 8 bytes below RSP (where each callee's return address goes) are none of the runtime's,
hold no byte of its GOT slots and are off every live heap block. These are the clauses of `FragmentFrame` that do not
speak of the pool. -/
structure OwnFrame [Kraken.Labels] (σ : RtState) (size : Nat) (m : MachineData) : Prop where
  low : 8 ≤ (rspOf m).toNat
  top : NoWrap (rspOf m) size
  map : Mapped m.dmem (rspOf m) size
  own : ∀ i < size + 8, ¬ σ.own (off (rspOf m - BitVec.ofNat 64 8) i)
  got : GotApart (rspOf m - BitVec.ofNat 64 8) (size + 8)
  live : StackOffLive σ (rspOf m - BitVec.ofNat 64 8) (size + 8)

/-- The fragment's entry state, with `S` bytes of stack below RSP: the direction flag clear and RSP `0` modulo
`16` (the inlining function's body, which calls `layout_of` at that RSP, so it enters at `8` modulo `16`); the
enclosing frame (`OwnFrame`: the fragment does not dispatch, so its precondition names no pool); the runtime at `σ`; the
bytes read (`reads`) mapped; the `Layout`'s and the row
counts' slots, the result and the bytes read apart, off the stack, none of the runtime's
(`layout_of`'s `Regions`); the result and the bytes read apart from the frame (the program, the execution and
the caller's result are not `prove_execution`'s locals); the sizes `layout_of`'s contract asks (`LayoutOfPre`:
`log2` of the program's length at most `31` and of the memory's at most `32`, each table at most `2^30` rows), which a
run gives: the program at most `2^30` instructions (`Program::new` refuses more than `2^MAX_LOG_BYTECODE`), the memory
at most `MAX_CELLS = 2^28` cells, each table at most
`MAX_STEPS ≤ 2^30` rows (`cpu/execute.rs:206`); the `mu` check after `layout_of` refuses the stacks past the
verifier's window. -/
def LayoutOfFragPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (loc : LayoutOfLoc)
    (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 0 ∧
    OwnFrame σ loc.frameBytes m ∧
    RtPre rt S σ m ∧ (∀ r ∈ loc.reads m, Mapped m.dmem r.1 r.2) ∧ Mapped m.dmem (loc.result m) 16 ∧
    Regions σ m S ([(loc.layout m, 208), (loc.rowsArg m, 48), (loc.result m, 16)] ++ loc.reads m) ∧
    RegionsApart ((loc.result m, 16) :: loc.reads m) [(rspOf m, loc.frameBytes)] ∧
    (loc.progLen m).log2 ≤ 31 ∧ (loc.memLen m).log2 ≤ 32 ∧ ∀ i (h : i < 6), (loc.rows m)[i] ≤ 2 ^ 30

/-- The `Ok` exit: both lengths powers of two, the model's `layoutOf` at their log-sizes at `loc.layout`, read
from its 208 bytes and heap blocks `bs` handed out during the fragment, fresh and live (`LayoutLeft`, `Fresh`: none
of the runtime's, off the stack, as the build fragment's `BuildPre` asks of its inputs), no other new block live, its
`mu` at most `MAX_STACKED_LOG` (`Whir.maxLogStack`); the runtime given nothing (`NoGift`: the frame is still none of its
memory), its threads the same; the live registers and slots hold their values; memory changed only in
the frame's clobbered slots and where `layout_of` may write (`FragRt`). -/
def LayoutOfFragOk [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (loc : LayoutOfLoc)
    (m m' : MachineData) : Prop :=
  ∃ σ' bs, FragRt rt S σ σ' (InRegions (loc.frame m)) m m' ∧ NoGift σ σ' m ∧ SameThreads σ σ' ∧
    RegsAt loc.okRegs m m' ∧
    SlotsAt (loc.okSlots m) m'.dmem ∧
    loc.progLen m = 2 ^ (loc.progLen m).log2 ∧ loc.memLen m = 2 ^ (loc.memLen m).log2 ∧
    (∀ b ∈ bs, Fresh S σ σ' m m' b.1 b.2) ∧ LayoutLeft σ σ' m m' (loc.layout m) bs (loc.layoutRs m) ∧
    (loc.layoutRs m).shape.mu ≤ Whir.maxLogStack

/-- The `Err` exit, at the call of `drop_glue::<Layout>` on the layout: both lengths powers of two, the model's
`layoutOf` at `loc.layout` in the heap blocks `bs`, as at the `Ok` exit (the drop frees them), the runtime given
nothing, its `mu` above `MAX_STACKED_LOG`, and the result
`Err(ProveError::WitnessOutOfRange { log_committed: mu })`; the live registers hold their values; memory changed
only in the frame's clobbered slots, the result and where `layout_of` may write. -/
def LayoutOfFragErr [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (loc : LayoutOfLoc)
    (m m' : MachineData) : Prop :=
  ∃ σ' bs, FragRt rt S σ σ' (fun p ↦ InRegions (loc.frame m) p ∨ InRange (loc.result m) 16 p) m m' ∧
    NoGift σ σ' m ∧ SameThreads σ σ' ∧ RegsAt loc.errRegs m m' ∧
    loc.progLen m = 2 ^ (loc.progLen m).log2 ∧ loc.memLen m = 2 ^ (loc.memLen m).log2 ∧
    (∀ b ∈ bs, Fresh S σ σ' m m' b.1 b.2) ∧ LayoutLeft σ σ' m m' (loc.layout m) bs (loc.layoutRs m) ∧
    Whir.maxLogStack < (loc.layoutRs m).shape.mu ∧
    UsizeAt m'.dmem (loc.result m) witnessOutOfRangeTag ∧
    UsizeAt m'.dmem (off (loc.result m) 8) (loc.layoutRs m).shape.mu

/-- **The `layout_of` fragment's contract**, from `start` to `ok` or `err`: under `layout_of`'s contract with `Sl`
bytes of stack (`LayoutOfSpec`, lane A's `a-layoutof`), its call taking `8` more. -/
def LayoutOfFragSpec [Host] (rt : Runtime) (S Sl : Nat) (start ok err : Int64) (loc : LayoutOfLoc) : Prop :=
  Sl + 8 ≤ S → LayoutOfSpec rt Sl → ∀ σ,
    Fragment2OrStop start ok err (LayoutOfFragPre rt S σ loc) (LayoutOfFragOk rt S σ loc)
      (LayoutOfFragErr rt S σ loc)

/-- The executor's result, `&Execution`, whose address the prologue saves at `192(%rsp)` (assembly line 100241). -/
def execAt (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (frameWord m 192)

/-- The address of `exec.trace.rows[t].len()`: the trace at `56` of `Execution` (`Stages.ExecutionAt`), each
table's rows `32` bytes, their length at `24`. -/
def rowCountAt (m : MachineData) (t : Nat) : BitVec 64 := off (execAt m) (80 + 32 * t)

/-- **The bytes of `exec` the fragment reads**: `24` to `248` of `cpu::Execution`, one range, which holds the
memory's length and the six tables' row counts. `Execution` is 296 bytes (`Stages.ExecutionAt`; `cpu::prove`
copies it with `memcpy` of 296): the memory image (`cpu::Memory`, 32 bytes: its pages' `Vec` at `0`, its length at
`24`, read at line 100317), the unconstrained reads (`Vec<u32>`, 24 bytes at `32`: `leaq 32(%rdx)` and its length
`48(%rdx)`, lines 100240 and 100242), the trace at `56` (`addq $56` before `drop_glue::<Trace>`, line 100288),
whose six tables' rows (`Rows<T>`, 32 bytes each, their length at `24`: `Build.TraceAt`) fill `56` to `248`, read
at `80`, `112`, …, `240` (lines 100327 to 100332), then the bytecode counts at `248`, `cycles` at `280` and
`mem_used` at `288`. Every byte from `24` to `248` is a field of an initialized `Execution` (a length, a `Vec`'s
capacity, pointer or length), so the range is data memory whenever `exec` is. -/
def execReads (m : MachineData) : BitVec 64 × Nat := (off (execAt m) 24, 224)

/-- **`layout_of` and the `mu` check in `cpu::prove_execution`**, from the label `.LBB325_13` (directive `69`,
assembly line 100307) to `.LBB325_19` (directive `118`, line 100361) or, `mu > 30`, the call of
`drop_glue::<Layout>` (directive `112`, line 100354):

- arguments: `program` in RSI, its `prog`'s length at `16` (line 100309); `exec` at `192(%rsp)`, its memory's
  length at `24` (line 100317) and the six tables' row counts at `80`, `112`, …, `240` (lines 100327 to 100332),
  read from `exec`'s bytes `24` to `248` (`execReads`);
- results: the `Layout` at `2432(%rsp)` (`layout_of`'s RDI, line 100340), its `mu` at `2528` (line 100345); the
  row counts' array at `480(%rsp)` (`layout_of`'s RCX); on `Err`, the tag and `mu` at R14, `prove_execution`'s
  RDI (lines 100350, 100351);
- clobbered slots: the frame but `144` (`&exec.unconstrained_reads`) and `192` (`exec`), which the `Err` path
  reads (lines 100282, 100358);
- live at `.LBB325_19`: RBP `log2` of the program's length (line 100325), R12 `program`, R13 `log_inv_rate`
  (R9), RBX `keccak_blocks` (RCX), R14 the result; slots `112(%rsp)` the program's length (line 100404) and
  `472(%rsp)` `&public_input` (R8, line 100322);
- live at the `Err` exit: RDI the `Layout`, RBX `keccak_blocks`, R14 the result, R15 the unconstrained reads'
  count (`0`, tested at line 100280 on the way out);
- the frame: `prove_execution`'s `2888` bytes, as for `proveCommitLoc`. -/
def proveLayoutOfLoc : LayoutOfLoc where
  progLen m := wordOf m.dmem (off (reg m .rsi) 16) 8
  memLen m := wordOf m.dmem (off (execAt m) 24) 8
  rows m := Vector.ofFn fun t ↦ wordOf m.dmem (rowCountAt m t.val) 8
  reads m := [(off (reg m .rsi) 16, 8), execReads m]
  layout m := frameAt m 2432
  rowsArg m := frameAt m 480
  result m := reg m .r14
  frame m := [(0, 144), (152, 40), (200, 2688)].map fun r ↦ (frameAt m r.1, r.2)
  okRegs := [(.rbp, fun m ↦ BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rsi) 16) 8).log2),
    (.r12, fun m ↦ reg m .rsi), (.r13, fun m ↦ reg m .r9), (.rbx, fun m ↦ reg m .rcx), (.r14, fun m ↦ reg m .r14)]
  okSlots m := [(frameAt m 112, 8, wordOf m.dmem (off (reg m .rsi) 16) 8), (frameAt m 472, 8, (reg m .r8).toNat)]
  errRegs := [(.rdi, fun m ↦ frameAt m 2432), (.rbx, fun m ↦ reg m .rcx), (.r14, fun m ↦ reg m .r14),
    (.r15, fun m ↦ reg m .r15)]
  frameBytes := 2888

end ProverAsm.Contract.Layout

end
