module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure04

/-!
# `insertion_sort_shift_left`'s cuts

`core::slice::sort::shared::smallsort::insertion_sort_shift_left` for `stack_offsets`' sort, as the
ingested code `ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code`. The frame (region 0)
is the five pushes and a callee's return slot, 48 bytes below the return address; region 1 the
closure's 16 bytes at RDX (`sizes`' pointer and length), read-only. A word the code reaches at a
computed address is a region of its own from 2 (`aliases`): of the slice or of `sizes`.

- `h` (22): the outer loop's head, the slice's words `i - 1` and `i` (region 2);
- `h2` (27): after `tmp`'s bounds check;
- `c` (31): after `v[i - 1]`'s, the two sizes' words (regions 2, 3);
- `i` (43): the inner loop's store of `v[p - 1]` at `p` (region 2);
- `k` (47): the inner loop's read of `v[p - 2]` (region 2, from `p - 2`);
- `j` (54): the inner compare, the two sizes' words;
- `t` (14): the insert of `tmp` in the hole (region 2).

Ghosts: 18 the slice's end, 19 `v + 8 i`, 20 `v + 8 (i - 1)`, 21 `-8 (i - 1)`, 22 `tmp`, 23 and 25
the word compared, 24 `sizes`, 26 `-8 (i - p)`, 27, 28, 29, 31, 32 the regions' bases, 33 `sizes`'
length. R12 and R13, which the code neither saves nor writes, are kept.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

def entry : Cut2 := Cut2.entry 48 [(3, 16)] [] [] 0 [1]

def pushW : List Write :=
  [⟨0, 8, 8, .var 0⟩, ⟨0, 16, 8, .var 1⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 32, 8, .var 15⟩,
    ⟨0, 40, 8, .var 7⟩, ⟨0, 48, 8, .var 16⟩]

def rs0 : List (Nat × Nat) := [(17, 56), (3, 16)]

def keep : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rdi, .var 5), (.rdx, .ptr 1 0), (.rcx, .var 18), (.r8, .var 19),
    (.r14, .var 20), (.r9, .var 21), (.r12, .var 12), (.r13, .var 13)]

def h : Cut2 where
  i := 22
  rs := rs0 ++ [(20, 16)]
  regs := keep
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1]
  aliases := [(.var 20, 2, 0), (.var 19, 2, 8)]
  ret := 89

def h2 : Cut2 where
  i := 27
  rs := rs0 ++ [(20, 16)]
  regs := keep ++ [(.rbx, .var 22), (.rsi, .var 33)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1]
  aliases := [(.var 20, 2, 0), (.var 19, 2, 8)]
  ret := 85

def c : Cut2 where
  i := 31
  rs := rs0 ++ [(28, 8), (29, 8)]
  regs := keep ++ [(.rbx, .var 22), (.rax, .var 23), (.rsi, .var 24)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1, 2, 3]
  aliases := [(.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 22) (.lit 8)), 2, 0),
    (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 23) (.lit 8)), 3, 0)]

def i : Cut2 where
  i := 43
  rs := rs0 ++ [(27, 8)]
  regs := keep ++ [(.rbx, .var 22), (.rax, .var 25), (.r15, .var 26)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1]
  aliases := [(.bin .add .W64 (.var 19) (.var 26), 2, 0)]

def k : Cut2 where
  i := 47
  rs := rs0 ++ [(31, 24)]
  regs := keep ++ [(.rbx, .var 22), (.r15, .var 26)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1]
  aliases := [(.bin .add .W64 (.var 19) (.var 26), 2, 16)]
  ret := 80

def j : Cut2 where
  i := 54
  rs := rs0 ++ [(28, 8), (29, 8)]
  regs := keep ++ [(.rbx, .var 22), (.rax, .var 25), (.rsi, .var 24), (.r15, .var 26)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1, 2, 3]
  aliases := [(.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 22) (.lit 8)), 2, 0),
    (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 25) (.lit 8)), 3, 0)]

def t : Cut2 where
  i := 14
  rs := rs0 ++ [(32, 8)]
  regs := keep ++ [(.rbx, .var 22), (.r15, .var 32)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1]
  aliases := [(.var 32, 2, 0)]

def cuts : List Nat := [22, 27, 31, 43, 47, 54, 14]

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins
