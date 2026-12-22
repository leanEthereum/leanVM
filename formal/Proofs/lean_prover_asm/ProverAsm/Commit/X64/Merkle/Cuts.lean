module

public import ProverAsm.Commit.X64.Merkle.Stop
public import ProverAsm.Commit.X64.Merkle.Eval
public meta import ProverAsm.Commit.X64.Merkle.Stop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderNew
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderNew

/-!
# `MerkleBuilder::new`'s cuts and walks

The pinned `x86v3clmul` tier's `MerkleBuilder::new` (`ProverX64V3Clmul.Commit.MerkleBuilderNew.code`, 330
directives): the asserts on its arguments, `malloc` of the nodes, `keccak_f` `zb` times on a zeroed state
(the zero prefix), the leaf hasher written to the frame, `malloc` of the counters' outer box, `calloc` of
each level's counters, and the stores of the builder.

The frame (region 0) is the 608 bytes below the entry RSP and the return address; RSP is at its offset `8`
after the prologue, so `X(%rsp)` is offset `X + 8`. Region 1 is the result (RDI, 328 bytes), regions 2 to 5
the GOT slots of `malloc`, `calloc`, `realloc` and `free`; in the levels' loop region 6 is the current level's
16 bytes of the counters' outer box (born). The ghosts past the fixed ones (`0`-`15` the entry registers,
`16` the return address, `17` the frame's base, `18`-`21` the GOT slots):

| ghost | value |
| --- | --- |
| `22` | the cut, `4` or `0` (`8(%rsp)`) |
| `23` | the nodes' length, `(2N >> cut) - 1` |
| `24` | the nodes' bytes, `32` times the length |
| `25` | the nodes' buffer (`24(%rsp)`) |
| `26`, `27` | `keccak_f`'s calls left, the zero blocks `zb` |
| `28`, `29` | the row's and the leaf's bytes |
| `30` | the counters' outer box |
| `31`, `32`, `33` | `lzcnt N`, the levels `64 - lzcnt N`, `16` times the levels |
| `40`, `41` | the level `j`, the top level `log2 N` |
| `42`, `46` | level `j`'s 16 bytes in the outer box, `8` past them (R12) |
| `43`, `44`, `45` | `calloc`'s block, the level's units, `8` times the units |

The cuts: `entry`; `cA` after `malloc` of the nodes; `cK` after a `keccak_f`; `cM` at `malloc` of the
outer box; `cB` after it; `cL` the levels' loop; `cC2` after a level's `calloc`; `cC1` after the top
level's. Each walk's calls return to its cut's `ret`; the other call sites (the panics, `handle_error`, the
`realloc` and `free` the run never reaches) and the branches the run never takes (`45`, `167`, `197`) are
cut indices, where the walks stop.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderNew

@[expose] public section

/-- The GOT slots, label regions `2` to `5`. -/
def gotLabs : List (Label × Nat) :=
  [("malloc@GOTPCREL", 8), ("calloc@GOTPCREL", 8), ("realloc@GOTPCREL", 8), ("free@GOTPCREL", 8)]

/-- Each GOT slot holds its function's address. -/
def gotWords : List Write :=
  [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "calloc"⟩, ⟨4, 0, 8, .label "realloc"⟩,
    ⟨5, 0, 8, .label "free"⟩]

/-- The entry: the frame, the result (RDI), the GOT slots; the walks' calls return to directive 40. -/
def entry : Cut2 := Cut2.entry 608 [(5, 328)] gotLabs gotWords 40

/-- The regions of every later cut. -/
def rs0 : List (Nat × Nat) := [(17, 616), (5, 328), (18, 8), (19, 8), (20, 8), (21, 8)]

/-- The label regions of every later cut. -/
def labs0 : List (Label × Nat) := gotLabs.mapIdx fun j q => (q.1, 2 + j)

/-- The words of every later cut: the GOT slots, the return address, the six pushed registers, the
result's address (`16(%rsp)`) and the cut (`8(%rsp)`). -/
def words0 : List Write := gotWords ++ [⟨0, 608, 8, .var 16⟩, ⟨0, 560, 8, .var 1⟩,
  ⟨0, 568, 8, .var 12⟩, ⟨0, 576, 8, .var 13⟩, ⟨0, 584, 8, .var 14⟩, ⟨0, 592, 8, .var 15⟩,
  ⟨0, 600, 8, .var 7⟩, ⟨0, 24, 8, .ptr 1 0⟩, ⟨0, 16, 8, .var 22⟩]

/-- `cA`: after `malloc` of the nodes, RAX the buffer. -/
def cA : Cut2 where
  i := 40
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 25), (.rbx, .var 2), (.rbp, .var 24), (.r12, .var 3),
    (.r13, .var 8), (.r14, .var 4), (.r15, .var 23)]
  words := words0
  dirty := [(0, 0, 608)]
  labels := labs0
  ret := 83

/-- The words from the zero prefix's loop on: the length (`(%rsp)`) and the nodes' buffer
(`24(%rsp)`). -/
def wordsK : List Write := words0 ++ [⟨0, 8, 8, .var 23⟩, ⟨0, 32, 8, .var 25⟩]

/-- `cK`: after a `keccak_f` of the state at `128(%rsp)`, `26` calls left of `27`. -/
def cK : Cut2 where
  i := 83
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 27), (.rbp, .ptr 0 136), (.r12, .var 28),
    (.r13, .var 29), (.r14, .var 4), (.r15, .var 26)]
  words := wordsK
  dirty := [(0, 0, 608)]
  labels := labs0
  ret := 83

/-- The words from the leaf hasher on: and the `OnceLock`'s state, `3` (`120(%rsp)`). -/
def wordsM : List Write := wordsK ++ [⟨0, 128, 4, .lit 3⟩]

/-- `cM`: at `malloc` of the outer box, its bytes in RDI. -/
def cM : Cut2 where
  i := 127
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rdi, .var 33), (.r13, .var 33), (.r14, .var 4),
    (.r15, .var 32)]
  words := wordsM
  dirty := [(0, 0, 608)]
  labels := labs0
  ret := 128

/-- `cB`: after `malloc` of the outer box, RAX the box. -/
def cB : Cut2 where
  i := 128
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 30), (.rbx, .var 31), (.r13, .var 33), (.r14, .var 4),
    (.r15, .var 32)]
  words := wordsM
  dirty := [(0, 0, 608)]
  labels := labs0
  ret := 154

/-- The words of the levels: the box (`64(%rsp)`, `88(%rsp)`), the top level (`72(%rsp)`), the levels
(`80(%rsp)`). -/
def wordsL : List Write := wordsM ++ [⟨0, 72, 8, .var 30⟩, ⟨0, 80, 8, .var 41⟩, ⟨0, 88, 8, .var 32⟩,
  ⟨0, 96, 8, .var 30⟩]

/-- The regions of the levels: and level `j`'s 16 bytes of the box. -/
def rsL : List (Nat × Nat) := rs0 ++ [(42, 16)]

/-- `cL`: the head of the levels' loop, level `j` below the top. -/
def cL : Cut2 where
  i := 176
  rs := rsL
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 41), (.rbp, .var 40), (.r12, .var 46), (.r14, .var 4)]
  words := wordsL
  aliases := [(.var 46, 6, 8)]
  dirty := [(0, 0, 608), (6, 0, 16)]
  labels := labs0
  born := [6]
  ret := 190

/-- `cC2`: after `calloc` of level `j`'s counters, RAX the block. -/
def cC2 : Cut2 where
  i := 190
  rs := rsL
  regs := [(.rsp, .ptr 0 8), (.rax, .var 43), (.rbx, .var 41), (.rbp, .var 40), (.r12, .var 46),
    (.r13, .var 45), (.r14, .var 4), (.r15, .var 44)]
  words := wordsL
  aliases := [(.var 46, 6, 8)]
  dirty := [(0, 0, 608), (6, 0, 16)]
  labels := labs0
  born := [6]
  ret := 154

/-- The top level's 16 bytes of the box, as the code addresses them. -/
def slotS : Sym := .bin .add .W64 (.var 30) (.bin .shl .W64 (.var 40) (.lit 4))

/-- `cC1`: after `calloc` of the top level's counters, RAX the block; `32(%rsp)` 16-aligned. -/
def cC1 : Cut2 where
  i := 154
  rs := rsL
  regs := [(.rsp, .ptr 0 8), (.rax, .var 43), (.rbx, .var 44), (.rbp, .var 40), (.r13, .var 45),
    (.r14, .var 4)]
  words := wordsL
  aliases := [(slotS, 6, 0)]
  bounds := [alignFactAt 0 40 16]
  dirty := [(0, 0, 608), (6, 0, 16)]
  labels := labs0
  born := [6]

/-- The cut indices: the cuts, the branches the run never takes, the other call sites. -/
def cuts : List Nat := [40, 83, 127, 128, 176, 190, 154, 45, 167, 197, 30, 280, 288, 299, 293, 195,
  220, 233]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S
sym_walk wA := run code (jumpTable code) cuts cA.i cA.S
sym_walk wK := run code (jumpTable code) cuts cK.i cK.S
sym_walk wM := run code (jumpTable code) cuts cM.i cM.S
sym_walk wB := run code (jumpTable code) cuts cB.i cB.S
sym_walk wL := run code (jumpTable code) cuts cL.i cL.S
sym_walk wC2 := run code (jumpTable code) cuts cC2.i cC2.S
sym_walk wC1 := run code (jumpTable code) cuts cC1.i cC1.S

-- The calls of the stop entries: `capacity_overflow`, `panic_fmt` (twice), `handle_error` (three times).
sym_walk wS30 := run code (jumpTable code) [] 30 stopS
sym_walk wS280 := run code (jumpTable code) [] 280 stopS
sym_walk wS288 := run code (jumpTable code) [] 288 stopS
sym_walk wS299 := run code (jumpTable code) [] 299 stopS
sym_walk wS293 := run code (jumpTable code) [] 293 stopS
sym_walk wS195 := run code (jumpTable code) [] 195 stopS

end ProverAsm.Commit.X64.Merkle
