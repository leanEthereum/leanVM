module

public import X86.Auto.RulesE
public import X86.Auto.Cuts
public import X86.Code.F.Dedup_by_afb84cc7
public meta import X86.Code.F.Dedup_by_afb84cc7
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `Vec<usize>::dedup_by_key` (`Dedup_by_afb84cc7`): the skeleton

`sorted_firsts`' closure `|i| &claims[*i]` compares 64-byte claims. Named values: the claims' base (18) and count `n`
(19), the vector's length (20) and block (21). Phase one scans while nothing is dropped (`w` = read = write, 22): the
pair `v[w - 1], v[w]` is one element (23, the two read through one register sum), the byte loop's claims `v[w]` (27,
RDI's `r9`) and `v[w - 1]` (28) are its elements, its counter (40) bounded by 64 (`bounds`). Phase two has `read`
(29) and `write` (30): `v[read]` (31) and the pair `v[write - 1], v[write]` (32) carved at once (`.carve2`), the byte
loop's claims (35, 36) and counter (41), `v[read]`'s value (37) kept to the store, `v[write]` (39) carved at it.
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 4), (19, .var 3), (20, .load 1 16 8), (21, .load 1 8 8)]

/-- The vector's block and the claims. -/
def heapN : List (Sym × Sym) :=
  [(.var 21, .bin .shl .W64 (.var 20) (.lit 3)), (.var 18, .bin .shl .W64 (.var 19) (.lit 6))]

def heapE : List (Sym × Sym) := heapN.map fun p => (Skel.substV named p.1, Skel.substV named p.2)

/-- `v[j]`'s address, `ptr + 8 j`. -/
def at8 (j : Sym) : Sym := .bin .add .W64 (.var 21) (.bin .mul .W64 j (.lit 8))
/-- `v[j - 1]`'s address. -/
def at8m (j : Sym) : Sym := .bin .sub .W64 (at8 j) (.lit 8)

def cE : Cut2H := { toCut2 := Cut2.entry 24 [(5, 24)] [] [], heap := heapE }

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 24
  entry := cE
  named := named
  heap := heapN
  regions := [(5, 24)]
  dirty := [(1, 16, 24)]
  stopList := some [9, b6Offset, b10Offset, b14Offset, b15Offset]
  bounds := [(b6Offset, .var 40, 64), (b14Offset, .var 41, 64)]
  locs := [(2, [(.r9, .var 27), (.r10, .var 28)], []), (5, [(.rbx, .var 35), (.r11, .var 36)], [])]
  unlocs := [(3, [.r11])]
  cuts := [.stop 9 (init := [(22, .lit 1)]),
    .carve 1 23 (at8m (.var 22)) 16 0,
    .stop b6Offset (init := [(40, .lit 0)]) (elems := [(27, 64, 1), (28, 64, 1)]),
    .stop b10Offset (init := [(29, .bin .add .W64 (.var 22) (.lit 1)), (30, .var 22)]),
    .carve2 4 31 (at8 (.var 29)) 8 32 (at8m (.var 30)) 16 0,
    .stop b14Offset (init := [(41, .lit 0), (37, .load 2 0 8)]) (elems := [(35, 64, 1), (36, 64, 1)]),
    .stop b15Offset,
    .carve 7 39 (at8 (.var 30)) 8 0]

auto_cuts [c1, c2, c3, c4, c5, c6, c7, c8] := sk

end

end X86.Auto.DedupBy
