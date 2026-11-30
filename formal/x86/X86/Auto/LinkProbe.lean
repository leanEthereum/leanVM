module

public import X86.Auto.Cuts
public import X86.Code.F.Link_365d34c1
public import X86.Code.Loc.Link_365d34c1
public import X86.Code.F.At_69501356
public import X86.Code.F.Get_or_insert_9a0e55ef
public meta import X86.Code.F.Link_365d34c1
public meta import X86.Code.Loc.Link_365d34c1
public meta import X86.Code.F.At_69501356
public meta import X86.Code.F.Get_or_insert_9a0e55ef
public meta import X86.Sym
public meta import X86.Auto.Cuts

namespace X86.Auto.LinkProbe

open X86 X86.Sym X86.Cfg X86.Code.F.Link_365d34c1

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 4), (19, .var 3)]

def j3 : Nat := labelAt code ".LLink_365d34c1_3"

def cE : Cut2H := entryCut code jumps 96 [(5, 144)] [j3]

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 96
  entry := cE
  named := named
  regions := [(5, 144)]
  dirty := [(1, 0, 144)]
  cuts := [.head 0 (srcs := [0]),
    .callRet (callAt code locFiles locs X86.Code.F.At_69501356.sym) [(.rax, 21)],
    .heapAdd 2 (.var 21, .lit 24),
    .carve 3 22 (.var 21) 24 0,
    .stop j3 (heap := some [(.var 21, .lit 24)]) (srcs := [4]),
    .heapDrop 5,
    .callRet (callAt code locFiles locs X86.Code.F.Get_or_insert_9a0e55ef.sym) [(.rax, 23)]
      (born := [(24, .load 1 72 4)])]

auto_cuts [cH0, cA0, cO0, cC0, cJ0, cD0, cG0] := sk

end

end X86.Auto.LinkProbe
