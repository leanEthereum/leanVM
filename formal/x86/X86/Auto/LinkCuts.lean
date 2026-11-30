module

public import X86.Auto.Cuts
public import X86.Code.F.Link_365d34c1
public meta import X86.Code.F.Link_365d34c1
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `Mem::link` (`Link_365d34c1`): a skeleton probe

Named values: `a`, `b` (18, 19: RSI, RDX). The caller's `Mem` header (144 bytes at RDI) is a region. The frame is 96
bytes below the return address (six pushes, 40 bytes, a callee's return address). Cuts: the loop's head (inferred
from the entry edge alone: the turn as the literal `0`), back from `Mem::at` (RAX the cell's address, 21).

The head's walk reaches `Mem::at`; the walk from `cA` is stuck at its first instruction (`cmpb $0, 20(%rax)`, the
cell's state byte, a byte of a page the `Mem` owns and no region names). With the turn born at the head (`init`) the
head's walk is stuck at `movl 24(%rsp,%rax,8)` (the stack array `[(a, b), (b, a)]` indexed by the turn), and the
array's 4-byte frame words are not kept by the inference. See scratchpad/auto-feedback.md.
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Code.F.Link_365d34c1

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 4), (19, .var 3)]

def cE : Cut2H :=
  { toCut2 := Cut2.entry 96 [(5, 144)] [] [] (retOf code jumps (heads code jumps)
      { toCut2 := Cut2.entry 96 [(5, 144)] [] [] }) }

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 96
  entry := cE
  named := named
  regions := [(5, 144)]
  cuts := [.head 0, .call 1 [(.rax, 21)]]

auto_cuts [cH, cA] := sk

end

end X86.Auto.Link
