module

public import ProverAsm.Bus.X64.Sort.IpnKey.Cuts
public import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt

/-!
# `ipnsort<(usize, usize)>`'s cuts

`shapes.sort_unstable()`, as the ingested code `ProverX64V3Clmul.Std.UsizeUsizeLt.code`: 16-byte elements by `<`,
lexicographic. The function pushes RBX: the frame (region 0) is RBX's slot at `0` and the return address at `8`.
The scan's cuts are `IpnKey`'s (`shape`), with their directives:
- `c0` (1): before the push;
- `dn` (16), `up` (36): R8 `i` (ghost 20), its 16 bytes region 1 (base ghost 22; R9 at its second word, ghost 23);
  RCX, RDX the element before `i` (ghosts 19, 21); RAX the direction, `1` down (ghost 18);
- `fin` (58): the run is the whole slice, RAX the direction;
- the reverse's (`Ipn16`), at directives 75 and 93.
-/

namespace ProverAsm.Bus.X64.Sort.IpnUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Sort.IpnKey

@[expose] public section

/-- The return address. -/
def retW : Write := ⟨0, 8, 8, .var 16⟩

/-- The pushed RBX and the return address. -/
def pushW : List Write := [retW, ⟨0, 0, 8, .var 1⟩]

/-- The callee-saved registers the function does not write. -/
def saved : List (Reg64 × Sym) :=
  [(.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]

/-- The scan's cuts. -/
def shape : Shape where
  F := 8
  c0R := [(.rsp, .ptr 0 8), (.rsi, .var 4), (.rdi, .var 5), (.rbx, .var 1)] ++ saved
  c0W := [retW]
  scanR := [(.rsp, .ptr 0 0), (.rsi, .var 4), (.rdi, .var 5)] ++ saved ++
    [(.rax, .var 18), (.rcx, .var 19), (.rdx, .var 21), (.r8, .var 20), (.r9, .var 23)]
  finR := [(.rsp, .ptr 0 0), (.rsi, .var 4), (.rdi, .var 5), (.rax, .var 18)] ++ saved
  words := pushW
  rsz := 16
  al := [(.var 23, 1, 8)]
  dnI := 16
  upI := 36
  finI := 58

end

end ProverAsm.Bus.X64.Sort.IpnUU
