module

public import X86.Auto.Cuts
public import X86.Auto.BornInfer
public import X86.Code.F.Block_6b0bc3d6
public import X86.Code.Loc.Block_6b0bc3d6
public meta import X86.Code.F.Block_6b0bc3d6
public meta import X86.Code.Loc.Block_6b0bc3d6
public meta import X86.Sym
public meta import X86.Auto.Cuts
public meta import X86.Auto.BornInfer

/-!
# `Sequences::block` (`Block_6b0bc3d6`): the skeleton

`block(&self, m, j, h, out)`: RDI `self` (tag, then the variant's words), RSI `m`, RDX `j`, RCX `h`, R8 `out`
(512 bytes, a heap range written by element). Three paths from the tag: `Lanes` (row, then `memset`/`memcpy` as tail
jumps), `StackXf` (row, 64 `x_at::<F64>` calls) and `FoldedXf` (the `&Folded` loaded through `self`, row, 64
`x_at::<F128>` calls through a frame pair).
-/

namespace X86.Auto.SBlock

open X86 X86.Sym X86.Cfg X86.Code.F.Block_6b0bc3d6

@[expose] public section

def l4 : Nat := labelAt code ".LBlock_6b0bc3d6_4"
def l6 : Nat := labelAt code ".LBlock_6b0bc3d6_6"

def atX : Sym := .bin .shl .W64 (.var 2) (.lit 6)
def named : List (Nat × Sym) := [(18, atX)]
/-- Element `i` of `out`. -/
def oX : Sym := .bin .add .W64 (.var 8) (.bin .mul .W64 (.var 22) (.lit 8))

def cE : Cut2H := entryCut code jumps 200 [(5, 32)] [] (some [l4, l6])

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 200
  entry := cE
  named := named
  heap := [(.var 8, .lit 512)]
  regions := [(5, 32)]
  stepped := some [22]
  bounds := [(84, .var 3, 2)]
  locs := [(2, [(.r14, .bin .add .W64 (.var 18) (.var 22)), (.r13, .bin .mul .W64 (.var 22) (.lit 8))], []),
    (13, [(.r14, .bin .add .W64 (.var 18) (.var 22)), (.rbp, .bin .mul .W64 (.var 22) (.lit 8))], [])]
  cuts := [.heapAdd 0 (.var 8, .lit 512),
    .call 1 [(.rax, 30), (.rdx, 31)],
    .head 0 (init := [(22, .lit 0)]),
    .call 3 [(.rax, 32)],
    .carve 4 40 oX 8 0,
    .stop l4,
    .call 6 [(.rax, 26), (.rdx, 27)],
    .stop l6,
    .stop 68 (init := [(24, .load 1 8 8)]),
    .heapAdd 9 (.var 24, .lit 40),
    .carve 10 41 (.var 24) 40 1,
    .call 11 [(.rax, 28), (.rdx, 29)],
    .heapDrop 12,
    .head 1 (init := [(22, .lit 0)]),
    .call 14 [(.rax, 33), (.rdx, 34)],
    .stop 84,
    .carve 16 42 oX 8 0]

auto_cuts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17] := sk

end

end X86.Auto.SBlock
