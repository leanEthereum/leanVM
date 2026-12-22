module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt4

/-!
# `insertion_sort_shift_left<(usize, usize)>`'s cuts

`core::slice::sort::shared::smallsort::insertion_sort_shift_left` for `(usize, usize)` by `<`, as the ingested code
`ProverX64V3Clmul.Std.UsizeUsizeLt4.code`. No frame: region 0 is the return address's 8 bytes. Region 1 is the slice's
part the cut reads or writes.

- `h` (18): the outer loop's head, the slice's pairs `i - 1` and `i` (region 1 at `v + 16 (i - 1)`, ghost 19);
- `i` (33): the inner loop's copy of `v[p - 1]` to `p` (region 1 at `v + 16 (p - 1)`, ghost 25; ghost 24 `16 p`);
- `k` (38): the inner compare of `tmp` with `v[p - 2]` (region 1 at `v + 16 (p - 2)`, ghost 27);
- `t` (10): the insert of `tmp` in the hole (region 1 at ghost 26).

Ghosts: 18 the slice's end, 20 `v + 16 i`, 21 `16 i`, 22 and 23 `tmp`'s words. RBX, RBP and R12 to R15, which the code
neither saves nor writes, are kept.
-/

namespace ProverAsm.Bus.X64.Sort.InsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

def entry : Cut2 := Cut2.entry 0 [] [] []

def retW : List Write := [⟨0, 0, 8, .var 16⟩]

def keep : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rdi, .var 5), (.rsi, .var 18), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12),
    (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]

def h : Cut2 where
  i := 18
  rs := [(17, 8), (19, 32)]
  regs := keep ++ [(.rcx, .var 19), (.r9, .var 20), (.rax, .var 21)]
  words := retW
  ro := [1]
  aliases := [(.var 19, 1, 0), (.var 20, 1, 16)]

def i : Cut2 where
  i := 33
  rs := [(17, 8), (25, 32)]
  regs := keep ++ [(.rcx, .var 20), (.rax, .var 21), (.rdx, .var 22), (.r8, .var 23), (.r9, .var 24)]
  words := retW
  aliases := [(.bin .add .W64 (.var 5) (.var 24), 1, 16)]

def k : Cut2 where
  i := 38
  rs := [(17, 8), (27, 32)]
  regs := keep ++ [(.rcx, .var 20), (.rax, .var 21), (.rdx, .var 22), (.r8, .var 23), (.r9, .var 24)]
  words := retW
  ro := [1]
  aliases := [(.bin .add .W64 (.var 5) (.var 24), 1, 32)]

def t : Cut2 where
  i := 10
  rs := [(17, 8), (26, 16)]
  regs := keep ++ [(.rcx, .var 20), (.rax, .var 21), (.rdx, .var 22), (.r8, .var 23), (.r9, .var 26)]
  words := retW
  aliases := [(.var 26, 1, 0)]

def cuts : List Nat := [18, 33, 38, 10]

end

end ProverAsm.Bus.X64.Sort.InsUU
