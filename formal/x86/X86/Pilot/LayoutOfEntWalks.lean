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

open X86.Sym X86.Code.F.Layout_layout_of

@[expose] public section

def ec : List Nat := [34, 41, 50]

def SE0 : SState := ((init [960, 48, 48] [(.rsp, .ptr 0 952)]
  [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]).withAlign 0 4).withAlias (.reg .rcx) 1 0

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

theorem e0_ok : (kps e0.S0 [.rbp, .r12, .r13] && e0.S0.reg .rbx == some (.reg .rsi) &&
    e0.S0.reg .rcx == some (.reg .rdx) && e0.S0.reg .rdx == some (.reg .rsi) && e0.S0.reg .rsi == some (.lit 0) &&
    e0.S0.reg .rdi == some (.ptr 0 288) && e0.S0.reg .rsp == some (.ptr 0 8) && e0.S0.reg .r14 == some (.reg .rdx) &&
    e0.S0.reg .r15 == some (.lit 0) && loadSym e0.S0.mem 0 8 8 == .retAddr && loadSym e0.S0.mem 0 144 8 == .reg .rcx &&
    loadSym e0.S0.mem 0 240 8 == .reg .rdi && loadSym e0.S0.mem 0 904 8 == .reg .rbx &&
    loadSym e0.S0.mem 0 912 8 == .reg .r12 && loadSym e0.S0.mem 0 920 8 == .reg .r13 &&
    loadSym e0.S0.mem 0 928 8 == .reg .r14 && loadSym e0.S0.mem 0 936 8 == .reg .r15 &&
    loadSym e0.S0.mem 0 944 8 == .reg .rbp &&
    (List.range 6).all (fun t => loadSym e0.S0.mem 0 (472 + 8 * t) 8 == tauS t) &&
    writesWithin e0.S0 [(0, 8, 16), (0, 144, 152), (0, 240, 248), (0, 472, 520), (0, 904, 952)] &&
    e0.S0.regions == [960, 48, 48]) = true := by
  decide +kernel

theorem e34_ok : (kps e34.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && e34.S0.reg .rcx == some (.reg .r14) &&
    e34.S0.reg .rdx == some (.reg .rbx) && e34.S0.reg .rsi == some (.lit 1) && e34.S0.reg .rdi == some (.ptr 0 312) &&
    e34.S0.reg .rsp == some (.ptr 0 8) && loadSym e34.S0.mem 0 8 8 == .retAddr &&
    loadSym e34.S0.mem 0 248 8 == .reg .r14 && loadSym e34.S0.mem 0 88 8 == .reg .rbx &&
    writesWithin e34.S0 [(0, 8, 16), (0, 88, 96), (0, 248, 256)] && e34.S0.regions == [960]) = true := by
  decide +kernel

theorem e41_ok : (kps e41.S0 [.rbx, .r12, .r14, .r15] && e41.S0.reg .rbp == some (.lit 0) &&
    e41.S0.reg .rsp == some (.ptr 0 16) && e41.S0.reg .r13 == some (.ptr 0 176) &&
    loadSym e41.S0.mem 0 336 8 == .reg .r15 && loadSym e41.S0.mem 0 344 8 == .lit 8 &&
    loadSym e41.S0.mem 0 352 8 == .reg .r15 && loadSym e41.S0.mem 0 464 8 == .reg .r15 &&
    loadSym e41.S0.mem 0 456 4 == .lit 50462976 && loadSym e41.S0.mem 0 460 2 == .lit 1284 &&
    writesWithin e41.S0 [(0, 336, 360), (0, 456, 472)] && e41.S0.regions == [960]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutOfFinWalks
