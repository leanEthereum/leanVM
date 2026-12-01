module

public import X86.Auto.Cuts
public import X86.Code.F.Witness_split_stack_7bdb14c1
public import X86.Code.Loc.Witness_split_stack_7bdb14c1
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public meta import X86.Code.F.Witness_split_stack_7bdb14c1
public meta import X86.Code.Loc.Witness_split_stack_7bdb14c1
public meta import X86.Code.F.Rustc_rust_alloc_f38707ec
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `witness::split_stack` (`Witness_split_stack_7bdb14c1`): the skeleton

`split_stack(q, placements)`: RDI the output `Vec` (24 bytes), RSI `q`, RDX its length, RCX the placements (16 bytes
each, `n_vars` first), R8 their count. Named values: `n` (18), the block `p` (19, `__rust_alloc`'s), the placements
(20), `q` (21) and its length (22). Loops: the fill of the block with empty slices (`.L4`, byte offset 24), the levels
`30 .. 0` (`.L8`: level 25, the running pointer 26 and the remaining length 27), the placements (`.L10`: offset 28).
-/

namespace X86.Auto.WSplit

open X86 X86.Sym X86.Cfg X86.Code.F.Witness_split_stack_7bdb14c1

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 8), (20, .var 2), (21, .var 4), (22, .var 3)]

def x16 (x : Sym) : Sym := .bin .shl .W64 x (.lit 4)

/-- The placements (read-only), the block. -/
def pH : Sym × Sym := (.var 20, x16 (.var 18))
def bH : Sym × Sym := (.var 19, x16 (.var 18))

def l4 : Nat := labelAt code ".LWitness_split_stack_7bdb14c1_4"
def l8 : Nat := labelAt code ".LWitness_split_stack_7bdb14c1_8"
def l10 : Nat := labelAt code ".LWitness_split_stack_7bdb14c1_10"

/-- The first store into the block's element, after the level and the underflow tests. -/
def l55 : Nat := 55

def stops : List Nat := [l4, l8, l10, l55]

def cE : Cut2H := entryCut code jumps 80 [(5, 24)] [] (some stops)

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 80
  entry := cE
  named := named
  heap := [pH, bH]
  regions := [(5, 24)]
  dirty := [(0, 0, 80), (1, 0, 24)]
  stepped := some [24]
  stopList := some stops
  defAt := some fun j => match j with | 2 => some 2 | 4 => some 4 | 5 => some 5 | 7 => some 7 | _ => none
  cuts := [.heapAdd 0 (.var 2, x16 (.var 8)),
    .callRet (callAt code locFiles locs X86.Code.F.Rustc_rust_alloc_f38707ec.sym) [(.rax, 19)] (some [pH, bH]),
    .stop l4 none [(24, .lit 0)] [] [] [2, 4],
    .carve 3 25 (.bin .add .W64 (.var 19) (.var 24)) 16 1,
    .stop l8 none [(26, .var 21), (27, .var 22), (28, .lit 30)] [] [] [4, 7, 9] (some [26, 27, 28]),
    .stop l10 none [(29, .lit 0)] [] [] [5, 7, 9] (some [26, 27, 29]),
    .carve 6 30 (.bin .add .W64 (.var 29) (.var 20)) 16 0,
    .stop l55 none [] [] [] [7] (some []),
    .carve 8 31 (.bin .add .W64 (.var 19) (.var 29)) 16 1]

auto_cuts [cH, cA, cL, cC, cO, cI, cP, cS, cB] := sk

end

end X86.Auto.WSplit
