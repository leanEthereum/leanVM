module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The threads' scratch

Each thread of the pool keeps a scratch for the NTT's passes between calls: the thread-local
`ntt::scratch::SCRATCH` of `with_scratch`, a `RefCell<Vec<Line>>` (`ScratchAt`). Its lines are a
heap block that the passes grow (`realloc`) and never free while the thread lives. Every worker has
its own, in its own block of thread-local storage (`TlsScratch`).

A dispatch runs every claim on the dispatcher in its sequential view (`ProverAsm.Runtime.DrainSpec`),
so in that view the claims grow the dispatcher's scratch, where in the concurrent run each grows its
own worker's. What a scratch holds between passes is no result: a job that uses it names the
workers' scratches, with the runtime's memory they may grow into, as the memory the dispatch leaves
unstated (`Free` in `DrainSpecRaceFree`, `ScratchFree` here).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- Bytes of a thread's `SCRATCH`, the thread-local `RefCell<Vec<Line>>`, with its state byte. -/
def scratchCellBytes : Nat := 40

/-- Bytes of a `Line`, eight words, 64-byte aligned. -/
def lineBytes : Nat := 64

/-- **A thread's scratch at `cell`, its lines' buffer `line`** (an address and a capacity in
lines): the 40 bytes of `SCRATCH` (`.tdata`, the pinned assembly's
`…with_scratch7SCRATCH…VAL`, read at `@DTPOFF` and `@DTPOFF+8`, its state byte at `@DTPOFF+32`)
hold the `RefCell`'s borrow flag `0` (no pass holds it between calls), its `Vec<Line>`'s capacity at
`8`, buffer at `16` and length at `24`, at most the capacity, and the thread-local's state byte at
`32`: `0` (alive) or `1` (initial, as `.tdata` holds it: the first use registers the thread's
destructor, `CxaThreadAtexitSpec`, and sets it to `0`; the destroyed state `2` panics). The buffer
is 64-byte aligned, does not wrap around and is data memory; with capacity `0` it holds nothing, and
its address is not stated (Rust's dangling `0x40`, which `scratchEmpty` holds, is not asked). The cell's 40 bytes, its padding after the state byte included, are data
memory and do not wrap around (the thread's block of thread-local storage holds them whole). -/
def ScratchAt (d : DataMem) (cell : BitVec 64) (line : BitVec 64 × Nat) : Prop :=
  WordAt d cell 8 0 ∧ WordAt d (cell + 8#64) 8 line.2 ∧ WordAt d (cell + 16#64) 8 line.1.toNat ∧
    (∃ len, WordAt d (cell + 24#64) 8 len ∧ len ≤ line.2) ∧
    (∃ s, WordAt d (cell + 32#64) 1 s ∧ (s = 0 ∨ s = 1)) ∧
    line.1.toNat % lineBytes = 0 ∧ NoWrap line.1 (lineBytes * line.2) ∧
    Mapped d line.1 (lineBytes * line.2) ∧ Mapped d cell scratchCellBytes ∧
    NoWrap cell scratchCellBytes

/-- The heap block a scratch's lines occupy, in bytes. -/
def lineBlock (line : BitVec 64 × Nat) : BitVec 64 × Nat := (line.1, lineBytes * line.2)

/-- The scratch a thread starts with, as `.tdata` holds it (the pinned assembly's 40 bytes of
`…with_scratch7SCRATCH…VAL`: borrow flag, capacity and length `0`, buffer the dangling `0x40`, state
byte `1`): no lines. -/
def scratchEmpty : BitVec 64 × Nat := (0x40#64, 0)

/-- The byte `p` is one of a scratch's: its cell's at `cell` or its lines'. -/
def InScratch (cell : BitVec 64) (line : BitVec 64 × Nat) (p : BitVec 64) : Prop :=
  InRange cell scratchCellBytes p ∨ InRange (lineBlock line).1 (lineBlock line).2 p

/-- The `SCRATCH` of the thread whose block of thread-local storage is at `tb`, `off` its
`@DTPOFF`. -/
def scratchCell (tb : BitVec 64) (off : Nat) : BitVec 64 := tb + BitVec.ofNat 64 off

/-- **The workers' scratches**: worker `i < T`'s block of thread-local storage is at `tbs i` (the
dispatcher's, worker `0`, is the contracts' `tb`), its `SCRATCH` holds the lines `lines i`, a live
heap block unless empty, no byte is in the scratches of two workers, and no byte of a `SCRATCH`
cell is the runtime's, a byte of the runtime's GOT slots (`GotApart`) or a byte of its own lines.

The last clause has three parts. Its first part is glibc's: a thread's block of thread-local
storage is the loader's, but once it exists the runtime never writes the module's thread-local data
in it while the thread lives. The pinned prover links its thread-locals into the executable's
static TLS block, which `pthread_create` places with the thread's descriptor in the thread's own
stack mapping and copies
`.tdata` into; a module loaded by `dlopen` would instead get a block that `__tls_get_addr` allocates
on the thread's first access, and that block too is handed out to the thread, as `malloc`'s blocks
are, not kept by the runtime. Its second part is the loader's layout: each thread's static TLS
block (the dispatcher's from the loader; each worker's from pthread's mmap'd stack area) lies
outside the program image, so its `SCRATCH` cell is apart from the GOT. No proof checks this fact;
it is true in the pinned binary. Its third part holds because the lines are a block `malloc` handed
out, which never overlaps the thread's block of thread-local storage that holds the cell. -/
def TlsScratch [Kraken.Labels] (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (d : DataMem) : Prop :=
  ∀ i < T, ScratchAt d (scratchCell (tbs i) off) (lines i) ∧
    (0 < (lines i).2 → lineBlock (lines i) ∈ σ.live) ∧
    (∀ j < T, i ≠ j → ∀ p, InScratch (scratchCell (tbs i) off) (lines i) p →
      ¬ InScratch (scratchCell (tbs j) off) (lines j) p) ∧
    ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p →
      ¬ σ.own p ∧ GotApart p 1 ∧ ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p

/-- **What the workers' scratches may change in a dispatch**: their cells and lines, and the
memory the runtime owns or that is unmapped, from which a pass regrows its lines. -/
def ScratchFree (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (d : DataMem) (p : BitVec 64) : Prop :=
  (∃ i < T, InScratch (scratchCell (tbs i) off) (lines i) p) ∨ σ.own p ∨ (d.get? p).isNone

end

end ProverAsm.Runtime
