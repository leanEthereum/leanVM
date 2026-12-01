module

public import X86.Auto.Cuts
public import X86.Code.F.New_354f5ef1
public import X86.Code.Loc.New_354f5ef1
public import X86.Code.F.From_elem_7ea7f35c
public meta import X86.Code.F.New_354f5ef1
public meta import X86.Code.Loc.New_354f5ef1
public meta import X86.Code.F.From_elem_7ea7f35c
public meta import X86.Sym
public meta import X86.Auto.Cuts
public import X86.Auto.BornInfer
public meta import X86.Auto.BornInfer

/-!
# `Projection::new` (`New_354f5ef1`): the skeleton

`Projection { terms, last: None, q: vec![F128::ZERO; patterns.len() * blocks.len()], rings: one zero run per ring,
blocks }`: RDI the result (592 bytes), RSI `terms`, RDX `blocks.start`, RCX `blocks.end`. Named values: the result (18),
`terms` (19), the range (20, 21), the rings' count (22, read from `terms`), the rings' block (23, born at
`posix_memalign`), the runs left (24).
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Code.F.New_354f5ef1

@[expose] public section

def named : List (Nat × Sym) :=
  [(18, .var 5), (19, .var 4), (20, .var 3), (21, .var 2)]

/-- The rings' block: `3136` bytes a run. -/
def heapN : List (Sym × Sym) := [(.var 23, .bin .mul .W64 (.var 30) (.lit 3136))]

/-- Run `i`. -/
def runX : Sym :=
  .bin .add .W64 (.var 23) (.bin .mul .W64 (.bin .sub .W64 (.var 30) (.var 24)) (.lit 3136))

def zL : Nat := labelAt code ".LNew_354f5ef1_5"

auto_cut cE := entryCut code jumps 96 [(5, 592), (4, 72)] []

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 96
  entry := cE
  named := named
  heap := heapN
  keepCalls := true
  wordsLin := true
  regions := [(5, 592), (4, 72)]
  dirty := [(1, 0, 8), (1, 520, 592), (0, 16, 24)]
  locs := [(4, [(.rbp, runX), (.rbx, .var 30), (.r13, .var 24)], [⟨0, 16, 8, .var 30⟩])]
  unlocs := [(4, [.rax])]
  cuts := [.callRet (callAt code locFiles locs X86.Code.F.From_elem_7ea7f35c.sym) [],
    .callRet (callAt code locFiles locs "posix_memalign") [(.rax, 25)] (some heapN) [(30, .load 2 64 8)] [(0, 16, 23)],
    .stop zL (some []) (init := [(30, .load 2 64 8)]) (srcs := [1]), .stop zL (some heapN) (srcs := [2]),
    .head 0 (init := [(24, .var 30)]) (forms := [runX]) (stepped := some [24]) (srcs := [4]),
    .carve 5 26 runX 3136 0]

/-- The cuts, with the call back from `memset` inferred from the other six (the full skeleton's pruning drops the
head's pointer). -/
def cuts7 : List Cut2H :=
  let cs := autoCuts sk
  cs ++ [(sk.infer1 (sk.entry :: cs) 6 (.call 6 [])).getD sk.entry]

auto_cuts_from [c1, c2, c3, c4, c5, c6, c7] := cuts7

end

end X86.Auto.ProjNew
