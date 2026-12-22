module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt

/-!
# `ipnsort<(usize, usize)>`'s cuts

`shapes.sort_unstable()`, as the ingested code `ProverX64V3Clmul.Std.UsizeUsizeLt.code`: 16-byte elements by `<`,
lexicographic. The function pushes RBX: the frame (region 0) is RBX's slot at `0` and the return address at `8`.
The cuts, with their directives:
- `entry` (0); `c0` (1): the first two elements (region 1, read only), before the push;
- `dn` (16), `up` (36): the scan of a strictly descending, or a non-descending, run at element `i` (R8, ghost 21),
  its 16 bytes region 1 (base ghost 22; R9 at its second word, ghost 23); RCX, RDX the element before `i` (ghosts 19, 20); RAX
  the direction, `1` down (ghost 18);
- `fin` (58): the run is the whole slice;
- `rv` (75), `tl` (93): the reverse's step and its last swap, as `ipnsort<Range<usize>>`'s (`IpnRange`).
-/

namespace ProverAsm.Bus.X64.Sort.IpnUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entry: the return address, `8` bytes of frame below it. -/
def entry : Cut2 := Cut2.entry 8 [] [] []

/-- The return address. -/
def retW : Write := ⟨0, 8, 8, .var 16⟩

/-- The pushed RBX and the return address. -/
def pushW : List Write := [retW, ⟨0, 0, 8, .var 1⟩]

/-- The callee-saved registers the function does not write. -/
def saved : List (Reg64 × Sym) :=
  [(.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]

/-- The first two elements (region 1, at the slice), before the push. -/
def c0 : Cut2 where
  i := 1
  rs := [(17, 16), (5, 32)]
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 4), (.rdi, .var 5), (.rbx, .var 1)] ++ saved
  words := [retW]
  dirty := [(0, 0, 8)]
  ro := [1]
  aliases := [(.var 5, 1, 0)]

/-- The scan's registers. -/
def scanR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rsi, .var 4), (.rdi, .var 5)] ++ saved ++
    [(.rax, .var 18), (.rcx, .var 19), (.rdx, .var 20), (.r8, .var 21), (.r9, .var 23)]

/-- The scan of a strictly descending run. -/
def dn : Cut2 where
  i := 16
  rs := [(17, 16), (22, 16)]
  regs := scanR
  words := pushW
  dirty := [(0, 0, 8)]
  ro := [1]
  aliases := [(.var 23, 1, 8)]

/-- The scan of a non-descending run. -/
def up : Cut2 := { dn with i := 36 }

/-- The scan's cut: a strictly descending run's, or a non-descending one's. -/
def scanCut : Bool → Cut2
  | true => dn
  | false => up

/-- The run is the whole slice: the direction. -/
def fin : Cut2 where
  i := 58
  rs := [(17, 16)]
  regs := [(.rsp, .ptr 0 0), (.rsi, .var 4), (.rdi, .var 5), (.rax, .var 18)] ++ saved
  words := pushW
  dirty := [(0, 0, 8)]

end

end ProverAsm.Bus.X64.Sort.IpnUU
