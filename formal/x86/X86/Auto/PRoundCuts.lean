module

public import X86.Auto.Cuts
public import X86.Auto.BornInfer
public import X86.Code.F.Layer_position_round_e793e44d
public meta import X86.Code.F.Layer_position_round_e793e44d
public meta import X86.Sym
public meta import X86.Auto.Cuts
public meta import X86.Auto.BornInfer

/-!
# `keccak_gkr::layer::position_round` (`Layer_position_round_e793e44d`): the skeleton

Named values: `t`'s base (18), the bytes of whole chunks `(16 len) & ~127` (19), `kappa`'s words
(20, 21), the chunk's byte offset
`128 p` (22, born at the head); heap range: the chunks, a read-only cell. Chunk `p` is carved (23) at the head, then the
three `mul_add` calls' returns.
-/

namespace X86.Auto.PRound

open X86 X86.Sym X86.Cfg X86.Code.F.Layer_position_round_e793e44d

@[expose] public section

def nbX : Sym := .bin .and .W64 (.bin .shl .W64 (.var 3) (.lit 4)) (.lit 9223372036854775680)

def named : List (Nat × Sym) := [(18, .var 4), (19, nbX), (20, .var 2), (21, .var 8)]

def chX : Sym := .var 22
def eX : Sym := .bin .add .W64 (.var 18) chX

def cE : Cut2H := { toCut2 := Cut2.entry 368 [(5, 64)] [] [] }

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 368
  entry := cE
  named := named
  heap := [(.var 18, .var 19)]
  regions := [(5, 64)]
  stepped := some [22]
  locs := [(1, [(.rbp, chX)], [])]
  cuts := [.heapAdd 0 (.var 4, nbX),
    .head 0 (init := [(22, .lit 0)]),
    .carve 2 23 eX 128 0,
    .call 3 [] (born := [(40, .load 2 32 8), (41, .bin .xor .W64 (.load 2 96 8) (.load 2 32 8)), (42, .load 2 40 8),
      (43, .bin .xor .W64 (.load 2 104 8) (.load 2 40 8))]),
    .carve 4 24 eX 128 0, .call 5 [], .carve 6 25 eX 128 0, .call 7 []]

auto_cuts [c1, c2, c3, c4, c5, c6, c7, c8] := sk

end

end X86.Auto.PRound
