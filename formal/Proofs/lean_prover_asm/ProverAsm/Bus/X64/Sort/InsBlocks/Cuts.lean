module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure03

/-!
# `insertion_sort_shift_left<&LeafBlock>`'s cuts

`core::slice::sort::shared::smallsort::insertion_sort_shift_left` for `build_leaves`' `group.sort_by_key(|b| b.offset)`,
as the ingested code `ProverX64V3Clmul.Bus.LeafLeafBlockClosure03.code`. No frame: region 0 is the return address's 8
bytes. A word the code reaches at a computed address is a region of its own from 1 (`aliases`): of the slice, or a
block's `offset` at `p + 32`.

- `h` (17): the outer loop's head, the slice's words `i - 1` and `i` (region 1);
- `c` (20): `tmp = v[i]` (ghost 22) and `v[i - 1]` (23) read, their blocks' `offset`s (regions 1, 2);
- `i` (26): the inner loop's store of `v[p - 1]` (ghost 27) at `p` (region 1, ghost 26 `8 p`);
- `k` (29): the inner loop's read of `v[p - 2]` (region 1) and `tmp`'s `offset` (region 2);
- `j` (32): the inner compare, `v[p - 2]`'s `offset` (region 1), `tmp`'s key (ghost 31);
- `t` (10): the insert of `tmp` in the hole (region 1, ghost 29).

Ghosts: 18 the slice's end, 19 `v + 8 i`, 20 `v + 8 (i - 1)`, 21 `8 i`, 24, 25, 28, 30 the regions' bases. RBX,
RBP and R12 to R15, which the code neither saves nor writes, are kept.
-/

namespace ProverAsm.Bus.X64.Sort.InsBlocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

def entry : Cut2 := Cut2.entry 0 [] [] []

def retW : List Write := [⟨0, 0, 8, .var 16⟩]

def keep : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rdi, .var 5), (.rax, .var 18), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12),
    (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]

def h : Cut2 where
  i := 17
  rs := [(17, 8), (20, 16)]
  regs := keep ++ [(.rdx, .var 20), (.r8, .var 19), (.rcx, .var 21)]
  words := retW
  ro := [1]
  aliases := [(.var 20, 1, 0), (.var 19, 1, 8)]

def c : Cut2 where
  i := 20
  rs := [(17, 8), (24, 8), (25, 8)]
  regs := keep ++ [(.rdx, .var 19), (.rcx, .var 21), (.rsi, .var 22), (.r9, .var 23)]
  words := retW
  ro := [1, 2]
  aliases := [(.var 22, 1, -32), (.var 23, 2, -32)]

def i : Cut2 where
  i := 26
  rs := [(17, 8), (28, 8)]
  regs := keep ++ [(.rdx, .var 19), (.rcx, .var 21), (.rsi, .var 22), (.r8, .var 26), (.r9, .var 27)]
  words := retW
  aliases := [(.bin .add .W64 (.var 5) (.var 26), 1, 0)]

def k : Cut2 where
  i := 29
  rs := [(17, 8), (30, 8), (24, 8)]
  regs := keep ++ [(.rdx, .var 19), (.rcx, .var 21), (.rsi, .var 22), (.r8, .var 26)]
  words := retW
  ro := [1, 2]
  aliases := [(.bin .add .W64 (.var 5) (.var 26), 1, 16), (.var 22, 2, -32)]

def j : Cut2 where
  i := 32
  rs := [(17, 8), (25, 8)]
  regs := keep ++ [(.rdx, .var 19), (.rcx, .var 21), (.rsi, .var 22), (.r8, .var 26), (.r9, .var 27),
    (.r10, .var 31)]
  words := retW
  ro := [1]
  aliases := [(.var 27, 1, -32)]

def t : Cut2 where
  i := 10
  rs := [(17, 8), (29, 8)]
  regs := keep ++ [(.rdx, .var 19), (.rcx, .var 21), (.rsi, .var 22), (.r8, .var 29)]
  words := retW
  aliases := [(.var 29, 1, 0)]

def cuts : List Nat := [17, 20, 26, 29, 32, 10]

end

end ProverAsm.Bus.X64.Sort.InsBlocks
