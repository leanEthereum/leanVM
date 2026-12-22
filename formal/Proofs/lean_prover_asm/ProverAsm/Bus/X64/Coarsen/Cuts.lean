module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrCoarsen
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrCoarsen

/-!
# `gkr::coarsen`'s cuts

`coarsen(ones, 1)` (`lean_vm_core::gkr`, the shift folded in) of the pinned `x86v3clmul` tier, as the
ingested code `ProverX64V3Clmul.Bus.GkrCoarsen.code`: a first loop (`.LBB392_1`) skips the runs that
coarsen to nothing; at the first that does not, `malloc(64)` through the GOT, the run stored, then a
second loop (`.LBB392_5`) pushes each nonempty coarsened run, growing the `Vec` through
`do_reserve_and_handle` when it is full.

The frame (region 0) is the six pushes, 40 bytes of locals and the callee's return slot: 96 bytes
below the return address. The `Vec` under construction is at `8(%rsp)`, the frame's offset 16:
its capacity, pointer and length at 16, 24 and 32; `32(%rsp)` (offset 40) keeps RDI. Region 1 is the
result's 24 bytes at RDI.

The cuts, with their directives:

- `entry` (0): the frame, the result, `malloc`'s GOT slot (region 2);
- `h1` (11), `l1` (14): the first loop's head and the run it reads (region 3, read-only), RSI;
- `pm` (28): after `malloc`, RAX its result (ghost 22);
- `blk` (30): the block `malloc` handed out, 64 bytes (region 2, born);
- `h2` (39), `l2` (41): the second loop's head and the run it reads (region 2, read-only), R13;
- `rv` (59): after `do_reserve_and_handle`, the `Vec`'s new capacity and pointer (ghosts 30, 31);
- `t` (62): the slot the run is stored in (region 2, born), at RAX + 16 · R14.

Ghosts: 3, 4, 5 the entry's RDX, RSI, RDI; 19 the slice's end; 20 the run's address; 21 the bytes
left (first loop); 22 `malloc`'s result; 23, 24 the first stored run; 25 the `Vec`'s pointer, 26 its
length, 27 its capacity; 28, 29 the run about to be stored; 30, 31 the capacity and pointer after
`do_reserve_and_handle`; 32 the slot's address.
-/

namespace ProverAsm.Bus.X64.Coarsen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrCoarsen

set_option Elab.async false

@[expose] public section

/-- The entry: the frame, the result (RDI, 24 bytes), `malloc`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot 96 [(5, 24)] ["malloc"]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 96, 8, .var 16⟩, ⟨0, 88, 8, .var 7⟩, ⟨0, 80, 8, .var 15⟩, ⟨0, 72, 8, .var 14⟩,
    ⟨0, 64, 8, .var 13⟩, ⟨0, 56, 8, .var 12⟩, ⟨0, 48, 8, .var 1⟩]

/-- `malloc`'s GOT slot (region 2) and its word. -/
def gotW : List Write := [⟨2, 0, 8, .label "malloc"⟩]

/-- The first loop's head: RSI the run's address (ghost 20), RDX the bytes left (21), R12 the end
(19). -/
def h1 : Cut2 where
  i := 11
  rs := [(17, 104), (5, 24), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .var 20), (.rdx, .var 21), (.r12, .var 19),
    (.rbp, .var 7), (.r15, .var 15)]
  words := pushW ++ gotW
  dirty := [(0, 0, 96)]
  labels := [(gotLabel "malloc", 2)]
  ro := [2]

/-- The first loop's body: the run at RSI (region 3, read-only); `malloc` returns to 28. -/
def l1 : Cut2 where
  i := 14
  rs := [(17, 104), (5, 24), (18, 8), (20, 16)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .ptr 3 0), (.rdx, .var 21), (.r12, .var 19),
    (.rbp, .var 7), (.r15, .var 15)]
  words := pushW ++ gotW
  dirty := [(0, 0, 96)]
  labels := [(gotLabel "malloc", 2)]
  ro := [2, 3]
  ret := 28

/-- RDI kept at `32(%rsp)`. -/
def rdiW : Write := ⟨0, 40, 8, .ptr 1 0⟩

/-- After `malloc`: RAX its result (22), RBX and R14 the run (23, 24), R13 the next run (20);
`handle_error` returns to 94. -/
def pm : Cut2 where
  i := 28
  rs := [(17, 104), (5, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 22), (.rbx, .var 23), (.r14, .var 24), (.r13, .var 20),
    (.r12, .var 19), (.rbp, .var 7), (.r15, .var 15)]
  words := pushW ++ [rdiW]
  dirty := [(0, 0, 96)]
  ret := 94

/-- The block `malloc` handed out (region 2, born, 64 bytes). -/
def blk : Cut2 where
  i := 30
  rs := [(17, 104), (5, 24), (22, 64)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 2 0), (.rbx, .var 23), (.r14, .var 24), (.r13, .var 20),
    (.r12, .var 19), (.rbp, .var 7), (.r15, .var 15)]
  words := pushW ++ [rdiW]
  dirty := [(0, 0, 96), (2, 0, 64)]
  born := [2]

/-- The `Vec` at `8(%rsp)`: capacity (27), pointer (25), length (26). -/
def vecW : List Write := [⟨0, 16, 8, .var 27⟩, ⟨0, 24, 8, .var 25⟩, ⟨0, 32, 8, .var 26⟩, rdiW]

/-- The second loop's head: R13 the run's address (20), R14 the length (26), RAX the pointer (25),
RDI the `Vec`. -/
def h2 : Cut2 where
  i := 39
  rs := [(17, 104), (5, 24)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 0 16), (.rax, .var 25), (.r14, .var 26), (.r13, .var 20),
    (.r12, .var 19)]
  words := pushW ++ vecW
  dirty := [(0, 0, 96)]

/-- The second loop's body: the run at R13 (region 2, read-only); `do_reserve_and_handle` returns
to 59. -/
def l2 : Cut2 where
  i := 41
  rs := [(17, 104), (5, 24), (20, 16)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 0 16), (.rax, .var 25), (.r14, .var 26), (.r13, .ptr 2 0),
    (.r12, .var 19)]
  words := pushW ++ vecW
  dirty := [(0, 0, 96)]
  ro := [2]
  ret := 59

/-- After `do_reserve_and_handle`: the `Vec`'s capacity (30) and pointer (31), R13 the `Vec`, RBP the
next run (20), R15 and RBX the run to store (28, 29). -/
def rv : Cut2 where
  i := 59
  rs := [(17, 104), (5, 24)]
  regs := [(.rsp, .ptr 0 8), (.r13, .ptr 0 16), (.r14, .var 26), (.rbp, .var 20), (.r15, .var 28),
    (.rbx, .var 29), (.r12, .var 19)]
  words := pushW ++ [⟨0, 16, 8, .var 30⟩, ⟨0, 24, 8, .var 31⟩, ⟨0, 32, 8, .var 26⟩, rdiW]
  dirty := [(0, 0, 96)]

/-- The store: the slot at RAX + 16 · R14 (region 2, born, base ghost 32). -/
def t : Cut2 where
  i := 62
  rs := [(17, 104), (5, 24), (32, 16)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 0 16), (.rax, .var 25), (.r14, .var 26), (.rbp, .var 20),
    (.r15, .var 28), (.rbx, .var 29), (.r12, .var 19)]
  words := pushW ++ vecW
  dirty := [(0, 0, 96), (2, 0, 16)]
  born := [2]
  aliases := [(.bin .add .W64 (.var 25) (.bin .shl .W64 (.var 26) (.lit 4)), 2, 0)]

/-- The cuts' directives. -/
def cuts : List Nat := [11, 14, 30, 39, 41, 62]

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wH1 := run code (jumpTable code) cuts h1.i h1.S

sym_walk wL1 := run code (jumpTable code) cuts l1.i l1.S

sym_walk wPm := run code (jumpTable code) cuts pm.i pm.S

sym_walk wBlk := run code (jumpTable code) cuts blk.i blk.S

sym_walk wH2 := run code (jumpTable code) cuts h2.i h2.S

sym_walk wL2 := run code (jumpTable code) cuts l2.i l2.S

sym_walk wRv := run code (jumpTable code) cuts rv.i rv.S

sym_walk wT := run code (jumpTable code) cuts t.i t.S

end

end ProverAsm.Bus.X64.Coarsen
