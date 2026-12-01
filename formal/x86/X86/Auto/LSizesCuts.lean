module

public import X86.Auto.Cuts
public import X86.Code.F.Layout_sizes_dc7c4f73
public import X86.Code.Loc.Layout_sizes_dc7c4f73
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public meta import X86.Code.F.Layout_sizes_dc7c4f73
public meta import X86.Code.Loc.Layout_sizes_dc7c4f73
public meta import X86.Code.F.Rustc_rust_alloc_f38707ec
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `verifier::layout::sizes` (`Layout_sizes_dc7c4f73`): the skeleton (test bed of label regions and carves across heaps)

`sizes(bytecode_len, log_memory, table_rows) -> Result<Sizes, VerifierError>`: RDI the result (64 bytes), RSI
`bytecode_len`, RDX `log_memory`, RCX `table_rows`' pointer, R8 its length. Named values: the result (20),
`bytecode_len` (21), `log_memory` (22), the rows' pointer (23) and count (24). `TABLE_LOG_FLOORS` and
`STACKED_WIDTHS` are label regions (base ghosts 40, 41: `entryCutL`, `Skel.labels`), their words known
(`Skel.known`). The rows are a heap range read by the range check (loop 0) and by the heights' loop (head 1); the
heights' block (28, born at `__rust_alloc`) is written by the heights' loop: `rows[i]` and `heights[i]` are carved one
after the other (`carveOkD`).
-/

namespace X86.Auto.LSizes

open X86 X86.Sym X86.Cfg X86.Code.F.Layout_sizes_dc7c4f73

@[expose] public section

def floorsL : Label := ".Lanon.5c204f2643b2"
def widthsL : Label := ".Lanon.8326bf15d5f4"
def labs : List (Label × Nat) := [(floorsL, 48), (widthsL, 48)]

def floorsV : List Nat := [0, 0, 0, 0, 0, 9]
def widthsV : List Nat := [13, 13, 7, 14, 14, 28]

/-- The tables' words, by base ghost. -/
def tabs : List (Nat × Nat × Nat × Sym) :=
  floorsV.zipIdx.map (fun (v, i) => (40, 8 * i, 8, .lit v)) ++ widthsV.zipIdx.map fun (v, i) => (41, 8 * i, 8, .lit v)

/-- The same words in the entry (the labels' regions are its regions 2 and 3). -/
def known : List Write :=
  floorsV.zipIdx.map (fun (v, i) => (⟨2, 8 * i, 8, .lit v⟩ : Write)) ++
    widthsV.zipIdx.map (fun (v, i) => (⟨3, 8 * i, 8, .lit v⟩ : Write))

def named : List (Nat × Sym) := [(20, .var 5), (21, .var 4), (22, .var 3), (23, .var 2), (24, .var 8)]

def heapN : List (Sym × Sym) := [(.var 23, .bin .mul .W64 (.var 24) (.lit 8))]

def heapE : List (Sym × Sym) := heapN.map fun p => (Skel.substV named p.1, Skel.substV named p.2)

/-- The rows and the heights' block (`8 min(n, 6)` bytes, 48 past the bounds check). -/
def heapB : List (Sym × Sym) := heapN ++ [(.var 28, .lit 48)]

def cE : Cut2H := { entryCutL code jumps 144 [(5, 64)] labs 40 known with heap := heapE }

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 144
  entry := cE
  named := named
  heap := heapN
  regions := [(5, 64), (40, 48), (41, 48)]
  labels := [(40, floorsL), (41, widthsL)]
  known := tabs
  bounds := [(52, .var 29, 6)]
  cuts := [.head 0 (init := [(26, .lit 0)]) (stepped := some [26]),
    .carve 1 27 (.bin .add .W64 (.var 23) (.var 26)) 8 0,
    .callRet (callAt code locFiles locs X86.Code.F.Rustc_rust_alloc_f38707ec.sym) [(.rax, 28)] (some heapB),
    .stop 52 (some heapB) [(29, .lit 0)],
    .carve 4 30 (.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 29) (.lit 8))) 8 0,
    .carve 5 31 (.bin .add .W64 (.var 28) (.bin .mul .W64 (.var 29) (.lit 8))) 8 1]

auto_cuts [c1, c2, c3, c4, c5, c6] := sk

end

end X86.Auto.LSizes
