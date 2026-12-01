module

public import X86.Auto.Cuts
public import X86.Auto.BornInfer
public import X86.Code.F.Misfit_51015c8e
public import X86.Code.Loc.Misfit_51015c8e
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public import X86.Code.F.Memcpy
public import X86.Code.F.Execute_fault_890cbd70
public meta import X86.Code.F.Misfit_51015c8e
public meta import X86.Code.Loc.Misfit_51015c8e
public meta import X86.Code.F.Rustc_rust_alloc_f38707ec
public meta import X86.Code.F.Memcpy
public meta import X86.Code.F.Execute_fault_890cbd70
public meta import X86.Sym
public meta import X86.Auto.Cuts
public meta import X86.Auto.BornInfer

/-!
# `Advice::misfit` (`Misfit_51015c8e`): the skeleton

`misfit(&self, name, stream, len) -> Box<Fault>`: RDI `self` (the `Advice`: `next`'s pointer at 8 and length at 16,
`witness`'s pointer at 24 and length at 32), RSI:RDX `name`, RCX `stream`'s tag (1: `Some`), R8 its index `i`, R9D
`len`. `String::from(name)` is `__rust_alloc` and `memcpy` (not for an empty name), then the `Fault` is built in the
frame and boxed by `fault`. Named values: `name`'s pointer (18) and length (19), `witness`'s pointer (20) and length
(21), `next`'s pointer (22) and length (23), `i` (24); `self`'s fields are its words (`defsOf`, `entryCutD`). Heap
ranges: the name, `witness`, `next`, then the `String`'s buffer (the block `__rust_alloc` returns, empty and dangling
for an empty name), then `witness[i]`'s entries. `fault` is reached from four states, one call cut each (`.callFrom`);
the `__rust_alloc` call has a cut of its own (`.stop 22`) so that the entry's walk reaches one call.
-/

namespace X86.Auto.Misfit

open X86 X86.Sym X86.Cfg X86.Code.F.Misfit_51015c8e

@[expose] public section

def named : List (Nat × Sym) :=
  [(18, .var 4), (19, .var 3), (20, .load 1 24 8), (21, .load 1 32 8), (22, .load 1 8 8), (23, .load 1 16 8),
    (24, .var 8)]

def heapN : List (Sym × Sym) :=
  [(.var 18, .var 19), (.var 20, .bin .mul .W64 (.var 21) (.lit 48)), (.var 22, .bin .shl .W64 (.var 23) (.lit 3))]

def heapE : List (Sym × Sym) := heapN.map fun p => (Skel.substV named p.1, Skel.substV named p.2)

/-- The `.stop` directives: the `__rust_alloc` call, the loads of `witness[i]`'s entries' count, of `next[i]`, of
`E[n]`'s field, after it. -/
def stopsL : List Nat := [b3Offset + 3, b11Offset + 3, b11Offset + 5, b12Offset + 3, b12Offset + 4]

def cE : Cut2H := { entryCutD code jumps 136 [(5, 40)] named stopsL with heap := heapE }

/-- `witness[i]`'s address, `next[i]`'s. -/
def xw : Sym := .bin .add .W64 (.var 20) (.bin .mul .W64 (.var 24) (.lit 48))
def xn : Sym := .bin .add .W64 (.var 22) (.bin .mul .W64 (.var 24) (.lit 8))

/-- The `String`'s buffer, then the entries of `witness[i]` (its block and count read from the carved element). -/
def buf : Sym × Sym := (.var 25, .var 19)
def ents : Sym × Sym := (.var 29, .bin .mul .W64 (.var 31) (.lit 24))
/-- Entry `n`'s address. -/
def xe : Sym := .bin .add .W64 (.var 29) (.bin .mul .W64 (.var 30) (.lit 24))

/-- The skeleton, before `autoBorn` names the values the templates drop. -/
def sk0 : Skel where
  code := code
  jumps := jumps
  fsz := 136
  entry := cE
  named := named
  heap := heapN
  regions := [(5, 40)]
  known := defsOf cE named
  joins := true
  locs := [(4, [(.rax, .var 26)], [])]
  cuts := [.stop (b3Offset + 3),
    .callRet (callAt code locFiles locs X86.Code.F.Rustc_rust_alloc_f38707ec.sym) [(.rax, 25)]
      (some (heapN ++ [buf])),
    .heapDrop 2,
    .call 3 [],
    .stop (b11Offset + 3) (init := [(26, .var 19)]),
    .carve 5 27 xw 48 1,
    .stop (b11Offset + 5) (init := [(31, .load 2 40 8)]) (elems := [(27, 48, 1)]),
    .carve 7 28 xn 8 2,
    .stop (b12Offset + 3) (init := [(29, .load 2 32 8), (30, .load 3 0 8)]),
    .heapAdd 9 ents,
    .carve 10 48 xe 24 3,
    .stop (b12Offset + 4) (heap := some (heapN ++ [ents])),
    .heapDrop 12,
    .callFrom 0 (b15Offset + 10) [(.rax, 40)] (some heapN), .callFrom 4 (b15Offset + 10) [(.rax, 40)],
    .callFrom 8 (b15Offset + 10) [(.rax, 40)], .callFrom 13 (b15Offset + 10) [(.rax, 40)]]

def sk : Skel := sk0.autoBorn 34

auto_hints sk0 34

auto_cuts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17] := sk

end

end X86.Auto.Misfit
