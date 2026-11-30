module

public import X86.Pilot.DropCoord
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Ptr_drop_glue_177f19e7
public meta import X86.Code.F.Ptr_drop_glue_177f19e7
public meta import X86.Sym

/-!
# The drop glue of `Vec<Coord>`: the walks

Region 0 is `self` (24 bytes), region 1 the frame (56 bytes from 48 below the return address: the pushes at 8 to 48, a
call's return address at 0), region 2 the current element. Cuts: the loop's head (12), after the element (17), the
exit (21). `wE` runs the pushes to the exit (no elements) or the head; `wH` tests the tag and calls itself on the
element's vector; `wB` steps to the next element or the exit; `wX` returns or jumps to `free`.
-/

namespace X86.Pilot.DropCoord

open X86.Sym X86.Code.F.Ptr_drop_glue_177f19e7

@[expose] public section

def cuts : List Nat := [12, 17, 21]

def eS : SState := init [24, 56] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 48)]
def hS : SState := init [24, 56, 32] [(.rsp, .ptr 1 8), (.r14, .ptr 0 0), (.rbx, .load 0 8 8), (.r15, .ptr 2 8)]
def xS : SState := init [24, 56] [(.rsp, .ptr 1 8), (.r14, .ptr 0 0), (.rbx, .load 0 8 8)]

sym_walk wE := run code jumps cuts 0 eS
sym_walk wH := run code jumps cuts 12 hS
sym_walk wB := run code jumps cuts 17 hS
sym_walk wX := run code jumps cuts 21 xS

/-- The saves: offsets in region 1. -/
def saves : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r14, 32), (.r15, 40)]

/-- What every point knows: `self`'s pointer in RBX, `self` in R14, RBP and R13 untouched. -/
def com (S : SState) : Bool :=
  S.reg .rbx == some (.load 0 8 8) && S.reg .r14 == some (.ptr 0 0) && S.reg .rbp == some (.reg .rbp) &&
    S.reg .r13 == some (.reg .r13)

def savesOk (S : SState) : Bool := saves.all fun p => loadSym S.mem 1 p.2 8 == .reg p.1

theorem wE_ok : (com wE.S0 && com wE.S1 && wE.S0.reg .rsp == some (.ptr 1 8) && wE.S1.reg .rsp == some (.ptr 1 8) &&
    wE.S1.reg .r12 == some (.load 0 16 8) && wE.S1.reg .r15 == some (.bin .add .W64 (.load 0 8 8) (.lit 8)) &&
    writesWithin wE.S0 [(1, 8, 48)] && writesWithin wE.S1 [(1, 8, 48)] && savesOk wE.S0 && savesOk wE.S1 &&
    wE.S0.regions == [24, 56] && wE.S1.regions == [24, 56]) = true := by decide +kernel

theorem wH_ok : (com wH.S0 && com wH.S1 && wH.S0.reg .rsp == some (.ptr 1 8) && wH.S1.reg .rsp == some (.ptr 1 0) &&
    wH.S0.reg .r15 == some (.ptr 2 8) && wH.S1.reg .r15 == some (.ptr 2 8) && wH.S0.reg .r12 == some (.reg .r12) &&
    wH.S1.reg .r12 == some (.reg .r12) && wH.S1.reg .rdi == some (.ptr 2 8) && wH.S0.mem == [] &&
    writesWithin wH.S1 [(1, 0, 8)] && wH.S0.regions == [24, 56, 32] && wH.S1.regions == [24, 56, 32]) = true := by
  decide +kernel

theorem wB_ok : (com wB.S0 && wB.S0.reg .rsp == some (.ptr 1 8) && wB.S0.reg .r15 == some (.ptr 2 40) &&
    wB.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) && wB.S0.mem == [] &&
    wB.S0.regions == [24, 56, 32]) = true := by decide +kernel

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 1 56) && wX.S1.reg .rsp == some (.ptr 1 48) &&
    wX.S1.reg .rdi == some (.load 0 8 8) && popsOk wX.S0 1 saves && popsOk wX.S1 1 saves && wX.S0.mem == [] &&
    wX.S1.mem == [] && wX.S0.regions == [24, 56] && wX.S1.regions == [24, 56]) = true := by decide +kernel

end

end X86.Pilot.DropCoord
