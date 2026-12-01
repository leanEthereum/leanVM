module

public import X86.Auto.Cuts
public import X86.Auto.BornInfer
public import X86.Code.F.Ring_switch_apply_map_4f483979
public import X86.Code.F.Field_mul_34eb0621
public import X86.Code.F.Try_map_d5110cf3
public import X86.Code.Loc.Ring_switch_apply_map_4f483979
public meta import X86.Code.F.Ring_switch_apply_map_4f483979
public meta import X86.Code.Loc.Ring_switch_apply_map_4f483979
public meta import X86.Code.F.Field_mul_34eb0621
public meta import X86.Code.F.Try_map_d5110cf3
public meta import X86.Sym
public meta import X86.Auto.Cuts
public meta import X86.Auto.BornInfer

/-!
# `ring_switch::apply_map` (`Ring_switch_apply_map_4f483979`): the skeleton

The outer loop over `[(g, 1), (f, 8)]` (a frame array walked with the turn as a literal) is not a stop: walks pass its
head, so two turns have their own cuts at the coefficient loop's head (directive 39) and at the squaring loop's head
(53), the calls' returns between. Named: the challenges' base (18), the value's words (19, 20), the coefficient's
address (21, the register `r8`, stepped), the accumulator (22, 23) and the base (24, 25) at the coefficient head.
The squaring's inner loop (59) is unrolled by the walks. The challenges are a heap range, the coefficient an element.
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Code.F.Ring_switch_apply_map_4f483979

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 3), (19, .var 5), (20, .var 4)]

def heapN : List (Sym × Sym) := [(.var 18, .lit 256)]

def heapE : List (Sym × Sym) := heapN.map fun p => (Skel.substV named p.1, Skel.substV named p.2)

def stops : List Nat := [23, 39, 56]

def cE : Cut2H := { entryCut code jumps 280 [] [] (some stops) 4 with heap := heapE }

/-- Turn 1's flag word: `cl = 1` merged into the end pointer. -/
def flagE : Sym := .bin .merge .W8 (.bin .add .W64 (.var 18) (.lit 256)) (.lit 1)

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 280
  entry := cE
  named := named
  heap := heapN
  stopList := some stops
  align := 4
  stepped := some [21, 22, 23, 24, 25]
  keepCalls := true
  locs := [(1, [(.r8, .var 21), (.rax, .var 22), (.rdx, .var 23), (.r13, .var 24), (.rbp, .var 25)],
      [⟨0, 56, 8, .lit 0⟩]),
    (6, [(.r8, .var 21), (.rax, .var 22), (.rdx, .var 23), (.r13, .var 24), (.rbp, .var 25)], [⟨0, 56, 8, .var 32⟩]),
    (8, [(.r12, .var 30)], [])]
  unlocs := [(1, [.rdi, .r9, .r10, .r11, .r12, .rsi, .rcx]), (6, [.rdi, .r12, .rsi, .rcx]), (3, [.rax, .rdx]),
    (8, [.rax, .rdx])]
  cuts := [.stop 23 (srcs := [0]),
    .stop 39 (init := [(22, .lit 0), (23, .lit 0), (24, .var 19), (25, .var 20)]) (elems := [(21, 16, 0)])
      (srcs := [1]),
    .call 2 [(.rax, 40), (.rdx, 41)],
    .stop 56 (srcs := [3]),
    .call 4 [],
    .stop 23 (srcs := [5]),
    .stop 39 (init := [(22, .lit 0), (23, .lit 0), (24, .bin .xor .W64 (.var 22) (.var 40)),
      (25, .bin .xor .W64 (.var 23) (.var 41)), (32, flagE)]) (elems := [(21, 16, 0)]) (srcs := [6]),
    .call 7 [(.rax, 40), (.rdx, 41)],
    .stop 56 (init := [(30, .lit 0)]) (stepped := some [30, 24, 25]) (srcs := [8]),
    .call 9 []]

auto_cuts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] := sk.autoBorn 44

end

end X86.Auto.ApM
