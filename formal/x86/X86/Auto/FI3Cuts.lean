module

public import X86.Auto.Cuts
public import X86.Pilot.FI3Walks
public import X86.Code.Loc.From_iter_1798d114
public import X86.Code.F.Coord_83ad8409
public meta import X86.Pilot.FI3Walks
public meta import X86.Code.Loc.From_iter_1798d114
public meta import X86.Code.F.Coord_83ad8409
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `Vec<Coord>::from_iter` (`From_iter_3`): the skeleton

Named values: `n` (19, the element count `(e - q) / 24`), the slice's start `q` (20), the closure's pointer
to `base` (21), the buffer (22, `__rust_alloc`'s result), the turn `j` (18, born at the loop's head), element `j`'s
slot (23). Heap ranges: the buffer (`32 n` bytes), `base`'s word. The caller's `out` (24 bytes) stays a region.
-/

namespace X86.Auto.FI3

open X86 X86.Sym X86.Cfg X86.Code.F.From_iter_1798d114

@[expose] public section

/-- `n = (e - q) / 24`, the binary's magic-number division read as the division (`lin`). -/
def nX : Sym := .bin .udiv .W64 (.bin .sub .W64 (.load 1 8 8) (.load 1 0 8)) (.lit 24)

def named : List (Nat × Sym) := [(19, nX), (20, .load 1 0 8), (21, .load 1 16 8)]

/-- The buffer and `base`'s word. -/
def buf : Sym × Sym := (.var 22, .bin .shl .W64 (.var 19) (.lit 5))
def cpw : Sym × Sym := (.var 21, .lit 8)

/-- Element `j`'s slot, `pb + 32 j`, and the slice's element `j`, `q + 24 j`. -/
def elemX : Sym := .bin .add .W64 (.var 22) (.bin .mul .W64 (.var 18) (.lit 32))
def itemX : Sym := .bin .add .W64 (.var 20) (.bin .mul .W64 (.var 18) (.lit 24))

/-- The entry: the frame (128 bytes below the return address), the iterator, `out`; its walk's call returns where
the walk says. -/
def cE : Cut2H :=
  { toCut2 := Cut2.entry 128 [(4, 24), (5, 24)] [] [] (retOf code jumps (heads code jumps)
      { toCut2 := Cut2.entry 128 [(4, 24), (5, 24)] [] [] }) }

/-- Back from `__rust_alloc`, the loop's head (anchored at its Rust line, `tables.rs:363`, the `map` closure; `j = 0`
first, `base`'s word read), back from `coord` (anchored by its callee), slot `j`. -/
def sk : Skel where
  code := code
  jumps := jumps
  fsz := 128
  entry := cE
  named := named
  regions := [(4, 24), (5, 24)]
  cuts := [.call 0 [(.rax, 22)] (some [buf]),
    .head (headAt code jumps locFiles locs "lean_vm_core/src/tables.rs" 363) (some [buf, cpw])
      [(18, .lit 0), (21, .load 1 16 8)] [(21, 8, 1)] [elemX, itemX],
    .callRet (callAt code locFiles locs X86.Code.F.Coord_83ad8409.sym) [],
    .carve 3 23 elemX 32 0]

auto_cuts [cA, cH, cC, cS] := sk

end

end X86.Auto.FI3
