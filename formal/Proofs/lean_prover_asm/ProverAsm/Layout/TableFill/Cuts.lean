module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# `Table::fill`: the cuts the five fills share

The five `Table::fill`s (`tableKinds`: `Arith` for `XOR` and `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`) are one
code from the windows' checks on (`FillCtx::runs`, `crates/prover/lean_vm_core/src/tables.rs`): the column count
`ncols` checked against RCX and the trace's rows against the height, each window checked empty or of the height
(`assert_eq!`, tables.rs:165), `filled` set, the padding row copied into the frame's buffer `[[F64; RUN]; ncols]`, the
job's environment written in the frame, `IN_TASK` checked clear and set, then the dispatch: inline (fewer than two
tasks or threads, the trampoline called directly) or on the pool (`parallel::for_each_chunk`, inlined: the dispatch
lock, the job's words, the wake loop, `drain`, the join), `IN_TASK` cleared, the return. They differ in their frame's
size and slots, the column count, the padding's copy and the directives' indices (`Offs`).

The regions, the same in every fill:

- `0`, the frame (ghost `17`, `fsz + 8` bytes): from the frame's bottom to the entry's return address;
- `1`, the context's 96 bytes the fill reads (ghost `4`, RSI at the entry; `filled`, at `96`, is region `10`);
- `2`, the windows' slices, 16 bytes a column (ghost `3`, RDX at the entry);
- `3` to `7`, read-only data at their labels (ghosts `18` to `22`): `TOPOLOGY`'s 20 bytes, `POOL`'s 12,
  `GLOBAL_PANIC_COUNT`'s 8, the GOT slots of `syscall` and `memcpy`;
- from the head (`c1`) on: `8`, the trace's row count of the table (ghost `23`, the trace's address at `24` in the
  context plus the rows' length's offset); `9`, the padding row (ghost `24`, the context's word `0` of its `Vec`'s
  pointer at `8`), 8 bytes a column; `10`, `filled` (ghost `25`, the context plus `96`);
- after the dispatch (`cBack`), only the frame and `1`, `IN_TASK`'s byte (ghost `26`, the thread's block of
  thread-local storage plus `IN_TASK`'s `@DTPOFF`).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- **What differs between the fills**: the entry's frame (`fsz`, the entry RSP's offset in region `0`: the
frame, the six pushes and the 8 bytes below the frame), the column count, the offset of the table's rows' length
in the trace (`traceRowsOff + 24`). -/
structure Offs where
  fsz : Nat
  nCols : Nat
  rowsLen : Nat

variable (O : Offs)

/-- The labels of the read-only data the fills read, regions `3` to `7`. -/
def labs : List (Label × Nat) :=
  [(topologyLabel, 20), (poolLabel, 12), (globalPanicCountLabel, 8), (gotLabel "syscall", 8),
    (gotLabel "memcpy", 8)]

/-- The words the entry knows of them: `TOPOLOGY`'s and `POOL`'s `Once` states complete (`0`), no thread
panicking, the GOT slots. -/
def labWords : List Write :=
  [⟨3, 16, 4, .lit 0⟩, ⟨4, 8, 4, .lit 0⟩, ⟨5, 0, 8, .lit 0⟩, ⟨6, 0, 8, .label "syscall"⟩,
    ⟨7, 0, 8, .label "memcpy"⟩]

/-- The frame words at the offsets `os` (from the frame's bottom) as the memory holds them: a word the entry does not
know but a later cut names by a ghost (a slot the code writes on some paths only). -/
def selfWords (os : List Nat) : List Write := os.map fun o => ⟨0, o, 8, .load 0 o 8⟩

/-- **The entry**: the frame, the context's 96 bytes (RSI), the windows' slices (RDX); the frame's words at `os` as
they are (`selfWords`). -/
def c0 (os : List Nat) : Cut2 :=
  Cut2.entry O.fsz [(4, 96), (3, 16 * O.nCols)] labs (labWords ++ selfWords os) 0 [1, 2, 3, 4, 5, 6, 7]

/-- The regions from the head on. -/
def rsH : List (Nat × Nat) :=
  [(17, O.fsz + 8), (4, 96), (3, 16 * O.nCols), (18, 20), (19, 12), (20, 8), (21, 8), (22, 8), (23, 8),
    (24, 8 * O.nCols), (25, 8)]

/-- The read-only regions from the head on: all but the frame, `filled` and `IN_TASK`. -/
def roH : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The labels' regions. -/
def labsR : List (Label × Nat) := labs.mapIdx fun j q => (q.1, 3 + j)

/-- The aliases from the head on: the trace's word, the padding row, `filled`. -/
def aliasH : List (Sym × Nat × Int) :=
  [(.load 1 24 8, 8, -(O.rowsLen : Int)), (.load 1 8 8, 9, 0), (.ptr 1 96, 10, 0)]

/-- The callee-saved registers as at the entry. -/
def savedRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]

/-- The saved registers' words, the return address. -/
def savedWords : List Write :=
  [⟨0, O.fsz, 8, .var 16⟩, ⟨0, O.fsz - 48, 8, .var 1⟩, ⟨0, O.fsz - 40, 8, .var 12⟩, ⟨0, O.fsz - 32, 8, .var 13⟩,
    ⟨0, O.fsz - 24, 8, .var 14⟩, ⟨0, O.fsz - 16, 8, .var 15⟩, ⟨0, O.fsz - 8, 8, .var 7⟩]

/-- **The head**, after the prologue (directive `i`): RSP 8 into the frame, RSI the context, RDX the windows' slices,
RCX the column count, the callee-saved registers as at the entry; the frame's words `fw` (`selfWords`' ghosts). -/
def c1 (i : Nat) (fw : List Write) : Cut2 where
  i := i
  rs := rsH O
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0), (.rcx, .var 2), (.rdi, .var 5)] ++ savedRegs
  words := savedWords O ++ labWords ++ fw
  aliases := aliasH O
  dirty := [(0, 0, O.fsz)]
  labels := labsR
  ro := roH

/-- **After the dispatch** (directive `i`): RSP 8 into the frame, RBP `IN_TASK`'s byte (region `1`, ghost `26`); the
saved registers' words and the return address. The dispatch's end enters the fill again here (`Dispatch.AtBack`), so
the cut holds only what the return reads. -/
def cBack (i : Nat) : Cut2 where
  i := i
  rs := [(17, O.fsz + 8), (26, 1)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0)]
  words := savedWords O
  dirty := [(0, 0, O.fsz), (1, 0, 1)]

/-- The edge from the entry to the head: the new regions' bases. -/
def σ1 : List (Nat × Sym) :=
  [(23, .bin .add .W64 (.load 1 24 8) (.lit O.rowsLen)), (24, .load 1 8 8),
    (25, .bin .add .W64 (.var 4) (.lit 96))]

end

end ProverAsm.Layout.TableFill
