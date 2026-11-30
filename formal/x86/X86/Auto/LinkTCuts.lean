module

public import X86.Auto.Cuts
public import X86.Code.F.Link_365d34c1
public import X86.Code.Loc.Link_365d34c1
public import X86.Code.F.At_69501356
public import X86.Code.F.Get_or_insert_9a0e55ef
public import X86.Code.F.Grow_one_ba66cf3c
public meta import X86.Code.F.Link_365d34c1
public meta import X86.Code.Loc.Link_365d34c1
public meta import X86.Code.F.At_69501356
public meta import X86.Code.F.Get_or_insert_9a0e55ef
public meta import X86.Code.F.Grow_one_ba66cf3c
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `Mem::link` (`Link_365d34c1`): the cuts

Named values: `a`, `b` (18, 19). The `Mem`'s header (144 bytes at RDI) is region 1, dirty. Each turn (unrolled):
the head, back from `Mem::at` (the cell, 21), the cell as a heap range and carved, the join after its state byte,
back from `get_or_insert` (the chain `i`, 23; the chains' length before, 24), back from `grow_one` on the chains (or
the jump past it: the chains' length 25, their block 33), the new chain's slot carved, the join at the edges, back
from `grow_one` on the edges (the edges' length 27, their block 32, the chains' block 33), the new edge's slot and
the chain's slot carved, the last edge's slot (30, 31) carved where the chain has one, the join after the chain's
tail, the slots given back.
-/

namespace X86.Auto.LinkT

open X86 X86.Sym X86.Cfg X86.Code.F.Link_365d34c1

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 4), (19, .var 3)]

def j3 : Nat := labelAt code ".LLink_365d34c1_3"
def j4 : Nat := labelAt code ".LLink_365d34c1_4"
/-- After the chains' block is loaded (`chains.push`). -/
def jC : Nat := labelAt code ".LLink_365d34c1_11" + 2
/-- After the edges' block is loaded (`edges.push`). -/
def jE : Nat := labelAt code ".LLink_365d34c1_6" + 2
/-- After the chains' block is loaded again (`self.chains[i]`). -/
def jI : Nat := labelAt code ".LLink_365d34c1_6" + 10
/-- The last edge's next written (`edges[last].1 = e`), after the bounds check. -/
def jL : Nat := labelAt code ".LLink_365d34c1_8" - 2
/-- The join before the chain's tail is written. -/
def jJ : Nat := labelAt code ".LLink_365d34c1_14"
/-- After the chain's tail is written. -/
def jT : Nat := labelAt code ".LLink_365d34c1_14" + 2

def extra : List Nat := [j3, jC, j4, jE, jI, jL, jJ, jT]

def cE : Cut2H := entryCut code jumps 96 [(5, 144)] extra

def atC : Nat := callAt code locFiles locs X86.Code.F.At_69501356.sym
def goiC : Nat := callAt code locFiles locs X86.Code.F.Get_or_insert_9a0e55ef.sym
def grC : Nat := callAt code locFiles locs X86.Code.F.Grow_one_ba66cf3c.sym
def grE : Nat := callAt code locFiles locs X86.Code.F.Grow_one_ba66cf3c.sym (nth := 1)

/-- Turn `t`'s named value `j` (turn 0's ghosts `21..35`, turn 1's `41..55`). -/
def gv (t j : Nat) : Nat := j + 20 * t

/-- The new chain's slot. -/
def chS (t : Nat) : Sym := .bin .add .W64 (.var (gv t 33)) (.bin .mul .W64 (.var (gv t 25)) (.lit 8))
/-- The new edge's slot. -/
def edS (t : Nat) : Sym := .bin .add .W64 (.var (gv t 32)) (.bin .mul .W64 (.var (gv t 27)) (.lit 8))
/-- The chain's slot. -/
def ciS (t : Nat) : Sym := .bin .add .W64 (.var (gv t 34)) (.bin .mul .W64 (.un .trunc .W32 (.var (gv t 23))) (.lit 8))
/-- The last edge's slot. -/
def lsS (t : Nat) : Sym := .bin .add .W64 (.var (gv t 32)) (.bin .mul .W64 (.var (gv t 30)) (.lit 8))

/-- A turn's cuts, the turn's head the cut `b + 1`. -/
def turn (t b : Nat) : List CutKind :=
  [.head 0 (srcs := [b]),
    .call (b + 1) [(.rax, gv t 21)],
    .heapAdd (b + 2) (.var (gv t 21), .lit 24),
    .carve (b + 3) (gv t 22) (.var (gv t 21)) 24 0,
    .stop j3 (heap := some [(.var (gv t 21), .lit 24)]) (srcs := [b + 4]),
    .heapDrop (b + 5),
    .call (b + 6) [(.rax, gv t 23)] (born := [(gv t 24, .load 1 72 4)]),
    .call (b + 7) [] (born := [(gv t 25, .load 1 72 8)]),
    .stop jC (init := [(gv t 33, .load 1 64 8)]) (srcs := [b + 8]),
    .heapAdd (b + 9) (chS t, .lit 8),
    .carve (b + 10) (gv t 26) (chS t) 8 0,
    .stop j4 (heap := some [(chS t, .lit 8)]) (srcs := [b + 11]),
    .heapDrop (b + 12),
    .call (b + 13) [] (born := [(gv t 27, .load 1 96 8)]),
    .stop jE (init := [(gv t 32, .load 1 88 8)]) (srcs := [b + 14]),
    .heapAdd (b + 15) (edS t, .lit 8),
    .carve (b + 16) (gv t 28) (edS t) 8 0,
    .stop jI (heap := some [(edS t, .lit 8)]) (init := [(gv t 34, .load 1 64 8)]) (srcs := [b + 17]),
    .heapAdd (b + 18) (ciS t, .lit 8),
    .carve (b + 19) (gv t 29) (ciS t) 8 1,
    .stop jL (heap := some [(edS t, .lit 8), (ciS t, .lit 8)]) (init := [(gv t 30, .load 2 4 4)])
      (srcs := [b + 20]),
    .heapAdd (b + 21) (lsS t, .lit 8),
    .carve (b + 22) (gv t 31) (lsS t) 8 2,
    .stop jJ (heap := some [(edS t, .lit 8), (ciS t, .lit 8), (lsS t, .lit 8)]) (srcs := [b + 23]),
    .heapDrop (b + 24),
    .carve (b + 25) (gv t 35) (ciS t) 8 1,
    .stop jT (heap := some [(edS t, .lit 8), (ciS t, .lit 8)]) (srcs := [b + 26]),
    .heapDrop (b + 27),
    .heapDrop (b + 28)]

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 96
  entry := cE
  named := named
  regions := [(5, 144)]
  dirty := [(1, 0, 144)]
  cuts := turn 0 0 ++ turn 1 29

auto_cuts [cH0, cA0, cO0, cC0, cJ0, cD0, cG0, cR0, cS0, cP0, cQ0, cF0, cT0, cRe0, cE0, cU0, cV0, cI0, cW0, cX0, cL0,
  cY0, cZ0, cN0, cM0, cK0, cB0, cDa0, cDb0, cH1, cA1, cO1, cC1, cJ1, cD1, cG1, cR1, cS1, cP1, cQ1, cF1, cT1, cRe1,
  cE1, cU1, cV1, cI1, cW1, cX1, cL1, cY1, cZ1, cN1, cM1, cK1, cB1, cDa1, cDb1] := sk

end

end X86.Auto.LinkT
