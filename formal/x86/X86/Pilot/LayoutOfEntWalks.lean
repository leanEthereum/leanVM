module

public import X86.Pilot.LayoutOfFinWalks2
public meta import X86.Pilot.LayoutOfFinWalks2

/-!
# `cpu::layout::layout_of`: the entry's walks

From the entry to `boundary_blocks(false)` (`e0`: the pushes, `table_logs`' six turns unrolled; regions 1 `rows` at
RCX, 2 `TABLE_LOG_FLOORS`), back from it to `boundary_blocks(true)` (`e34`), back from that to the tables' loop
(`e41`: the `count` header, the table order). Region 0 is the frame from 16 below RSP inside the body.
-/

namespace X86.Pilot.LayoutOfFinWalks

open X86.Sym X86.Code.F.Layout_layout_of_b7fbef7d

@[expose] public section

def ec : List Nat := [34, 41, 50]

def SE0 : SState := ((init [960, 48, 48] [(.rsp, .ptr 0 952)]
  [(".Lanon.5c204f2643b2", 2)]).withAlign 0 4).withAlias (.reg .rcx) 1 0

sym_walk e0 := run code jumps ec 0 SE0
sym_walk e34 := run code jumps ec 34 SF
sym_walk e41 := run code jumps ec 41 SF

/-- `rows[t]` and its floor, as the walk loads them. -/
def rowS (t : Nat) : Sym := .load 1 (8 * t) 8
def fS (t : Nat) : Sym := .load 2 (8 * t) 8
/-- `64 - lzcnt(rows[t] - 1)`. -/
def xS (t : Nat) : Sym :=
  .bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .add .W64 (rowS t) (.lit 18446744073709551615)))
/-- `taus[t]` as the walk computes it. -/
def tauS (t : Nat) : Sym :=
  .ite (.cmp .ult .W64 (rowS t) (.lit 2)) (fS t)
    (.ite (.or (.cmp .ult .W64 (xS t) (fS t)) (.cmp .eq .W64 (xS t) (fS t))) (fS t) (xS t))

end

end X86.Pilot.LayoutOfFinWalks
