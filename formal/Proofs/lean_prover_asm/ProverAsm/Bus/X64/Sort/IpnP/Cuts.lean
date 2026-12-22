module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure0

/-!
# `ipnsort<(usize, Placement)>`'s cuts

`ipnsort(v, len)` for `split_stack`'s `order.sort_unstable_by_key(|(_, p)| p.index)`, as the ingested code
`ProverX64V3Clmul.Witness.SplitStackClosure1Closure0.code`: 24-byte elements, the key the word at `16`. No push: the
frame (region 0) is the return address alone.

The cuts, with their directives:
- `entry` (0); `c0` (1): the first two elements (region 1, read only);
- `dn` (9), `up` (20): the scan of a strictly descending, or a non-descending, run at element `i` (RDX, ghost 20), its
  key's word at R8 (region 1, ghost 22); RAX, RCX the first two keys (ghosts 18, 19), R9 the key before `i` (21);
- `fin` (33): the run is the whole slice;
- `rv` (43): the reverse's swap (RSI and R8 its scratch) of the elements at byte offsets RDX (ghost 24) and RCX (ghost 25) (regions 1 and 2,
  ghosts 26 and 27), RAX its end offset (ghost 23).

Every other path ends at the return (57) or the tail call of `quicksort` (65).
-/

namespace ProverAsm.Bus.X64.Sort.IpnP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entry: the return address. -/
def entry : Cut2 := Cut2.entry 0 [] [] []

/-- The return address. -/
def retW : List Write := [⟨0, 0, 8, .var 16⟩]

/-- The callee-saved registers, which the function keeps. -/
def saved : List (Reg64 × Sym) :=
  [(.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]

/-- The registers every cut has: RSP at the return address, the slice and its length. -/
def base : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.rsi, .var 4)] ++ saved

/-- The first two elements (region 1, at the slice). -/
def c0 : Cut2 where
  i := 1
  rs := [(17, 8), (5, 48)]
  regs := base ++ [(.rdi, .var 5)]
  words := retW
  dirty := [(0, 0, 0)]
  ro := [1]
  aliases := [(.var 5, 1, 0)]

/-- The scan's registers: the first two keys, `i`, the key before `i`, `i`'s key's word (region 1). -/
def scanR : List (Reg64 × Sym) :=
  base ++ [(.rdi, .var 5), (.rax, .var 18), (.rcx, .var 19), (.rdx, .var 20), (.r9, .var 21), (.r8, .ptr 1 0)]

/-- The scan of a strictly descending run. -/
def dn : Cut2 where
  i := 9
  rs := [(17, 8), (22, 8)]
  regs := scanR
  words := retW
  dirty := [(0, 0, 0)]
  ro := [1]

/-- The scan of a non-descending run. -/
def up : Cut2 := { dn with i := 20 }

/-- The run is the whole slice: the first two keys. -/
def fin : Cut2 where
  i := 33
  rs := [(17, 8)]
  regs := base ++ [(.rdi, .var 5), (.rax, .var 18), (.rcx, .var 19)]
  words := retW
  dirty := [(0, 0, 0)]

/-- `v + o`. -/
def at5 (o : Nat) : Sym := .bin .add .W64 (.var 5) (.var o)

/-- The reverse's swap of the elements at byte offsets RDX and RCX (regions 1 and 2). -/
def rv : Cut2 where
  i := 43
  rs := [(17, 8), (26, 24), (27, 24)]
  regs := [(.rsp, .ptr 0 0)] ++ saved ++ [(.rdi, .var 5), (.rax, .var 23), (.rdx, .var 24), (.rcx, .var 25)]
  words := retW
  dirty := [(0, 0, 0)]
  aliases := [(at5 24, 1, 0), (at5 25, 2, 0)]

/-- The cuts' directives. -/
def cuts : List Nat := [c0.i, dn.i, up.i, fin.i, rv.i]

end

end ProverAsm.Bus.X64.Sort.IpnP
