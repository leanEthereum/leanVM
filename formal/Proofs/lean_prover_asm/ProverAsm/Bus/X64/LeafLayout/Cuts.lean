module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLayout

/-!
# `leaf::layout`'s cuts

`leaf::layout` of the pinned `x86v3clmul` tier, as the ingested code `ProverX64V3Clmul.Bus.LeafLayout.code`. The
frame (region 0) is the five pushes, the 32 bytes of `stack_offsets`' result and the callee's return slot: 80 bytes
below the return address, the result at offset 8. Region 1 is `layout`'s result's 32 bytes at RDI, regions 2 and 3 the
GOT slots of `malloc` and `free`. A cut's own regions follow, from 4.

The kappas' buffer `layout` allocates (`8 n` bytes) and the slice of blocks (`40 n` bytes) have no region of their
own (a region's size is a constant): a copy loop places the blocks it reads (region 4, read-only) and the words it
stores (region 5, born) as regions at their addresses (`aliases`), its facts saying what the rest holds.

The cuts, with their directives:

- `entry` (0): the regions above; no blocks to `so`, else `malloc` returns to 15;
- `pm` (15): after `malloc`, RAX its result (ghost 21); `handle_error` returns to 147;
- `v16` (40): the vector loop, sixteen blocks a step: the 640 bytes it reads (region 4) at RDX − 624, the 128
  bytes it stores (region 5) at R14 + 8 RSI;
- `v4` (91): the four-block loop: the 160 bytes it reads at RDX − 144, the 32 bytes it stores at R14 + 8 RCX;
- `v1` (109): the scalar loop: the `kappa` it reads at RCX, the word it stores at R14 + 8 RAX;
- `so` (116): the call of `stack_offsets` into the frame, which returns to 121;
- `rt` (121): after it: the result copied, then the tail call of `free` or (no blocks) the return.

Ghosts: 0 to 16 the entry's registers and return address, 17 the frame's base, 18 and 19 the GOT slots' bases; 20
the buffer's byte count `8 n`, 21 the buffer, 22 the blocks a loop reads, 23 the words it stores, 24 the loop's
position (blocks), 25 its end, 26 RDX or RCX (the address the loop reads from), 27 the vector loop's remainder; 28
to 31 the words `stack_offsets` returns.
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The GOT slots `layout` calls through. -/
def syms : List Label := ["malloc", "free"]

/-- The GOT slots' words. -/
def gotW : List Write := gotWords 1 syms

/-- The read-only regions: the GOT slots. -/
def roL : List Nat := [2, 3]

/-- The entry: the frame, the result (RDI, 32 bytes), the GOT slots; `malloc` returns to 15. -/
def entry : Cut2 := Cut2.entryGot 80 [(5, 32)] syms 15

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 88), (5, 32), (18, 8), (19, 8)]

/-- The GOT slots' label regions. -/
def labels0 : List (Label × Nat) := (gotLabs syms).mapIdx fun j q => (q.1, 2 + j)

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var 15⟩, ⟨0, 64, 8, .var 14⟩, ⟨0, 56, 8, .var 13⟩,
    ⟨0, 48, 8, .var 12⟩, ⟨0, 40, 8, .var 1⟩]

/-- The words every cut knows. -/
def words0 : List Write := pushW ++ gotW

/-- The registers every cut keeps: RSP, the result, `n`, RBP. -/
def keep0 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rbx, .var 3), (.rbp, .var 7)]

/-- The registers from `malloc` to the copy's end: the blocks, `8 n`, the buffer. -/
def keep : List (Reg64 × Sym) := keep0 ++ [(.r12, .var 4), (.r13, .var 20), (.r14, .var 21)]

/-- After `malloc`: RAX its result (ghost 21). -/
def pm : Cut2 where
  i := 15
  rs := rs0
  regs := keep0 ++ [(.r12, .var 4), (.r13, .var 20), (.r14, .var 14), (.rax, .var 21)]
  words := words0
  dirty := [(0, 0, 80)]
  labels := labels0
  ro := roL
  ret := 147

/-- The word a copy loop stores at element RSI, RCX or RAX (ghost 24) of the buffer. -/
def dstS : Sym := .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 24) (.lit 8))

/-- The vector loop: RSI the blocks copied (24), RAX its end (25), RCX the remainder (27), RDX (26) 624 bytes into
the 640 it reads (region 4); the 128 bytes it stores (region 5, born). -/
def v16 : Cut2 where
  i := 40
  rs := rs0 ++ [(22, 640), (23, 128)]
  regs := keep ++ [(.rsi, .var 24), (.rax, .var 25), (.rcx, .var 27), (.rdx, .var 26)]
  words := words0
  dirty := [(0, 0, 80), (5, 0, 128)]
  born := [5]
  labels := labels0
  ro := roL ++ [4]
  aliases := [(.var 26, 4, 624), (dstS, 5, 0)]

/-- The four-block loop: RCX the blocks copied (24), RAX its end (25), RDX (26) 144 bytes into the 160 it reads
(region 4); the 32 bytes it stores (region 5, born). -/
def v4 : Cut2 where
  i := 91
  rs := rs0 ++ [(22, 160), (23, 32)]
  regs := keep ++ [(.rcx, .var 24), (.rax, .var 25), (.rdx, .var 26)]
  words := words0
  dirty := [(0, 0, 80), (5, 0, 32)]
  born := [5]
  labels := labels0
  ro := roL ++ [4]
  aliases := [(.var 26, 4, 144), (dstS, 5, 0)]

/-- The scalar loop: RAX the blocks copied (24), RCX (26) the `kappa` it reads (region 4); the word it stores
(region 5, born). -/
def v1 : Cut2 where
  i := 109
  rs := rs0 ++ [(22, 8), (23, 8)]
  regs := keep ++ [(.rax, .var 24), (.rcx, .var 26)]
  words := words0
  dirty := [(0, 0, 80), (5, 0, 8)]
  born := [5]
  labels := labels0
  ro := roL ++ [4]
  aliases := [(.var 26, 4, 0), (dstS, 5, 0)]

/-- The call of `stack_offsets` on the buffer (R14, ghost 21), which returns to 121. -/
def so : Cut2 where
  i := 116
  rs := rs0
  regs := keep0 ++ [(.r14, .var 21)]
  words := words0
  dirty := [(0, 0, 80)]
  labels := labels0
  ro := roL
  ret := 121

/-- After `stack_offsets`: its result's words in the frame (ghosts 28 to 31). -/
def ret : Cut2 where
  i := 121
  rs := rs0
  regs := keep0 ++ [(.r14, .var 21)]
  words := words0 ++ [⟨0, 8, 8, .var 28⟩, ⟨0, 16, 8, .var 29⟩, ⟨0, 24, 8, .var 30⟩, ⟨0, 32, 8, .var 31⟩]
  dirty := [(0, 0, 80)]
  labels := labels0
  ro := roL

/-- The cuts' directives. -/
def cuts : List Nat := [15, 40, 91, 109, 116, 121]

end

end ProverAsm.Bus.X64.LeafLayout
