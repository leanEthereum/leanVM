module

public import X86.Spec.Kit
public import X86.Code.F.New_call_35
public meta import X86.Code.F.New_call_35
public meta import X86.Sym
public import X86.Pilot.NC35FinDiv
public meta import X86.Pilot.NC35FinDiv

/-!
# `Terms::project`'s pool task (`New_call_35`): `finish`'s walks (claims and frees)

From 600: to `end_run` (`w600`), to `from_elem` (`w607`), the range test to the `DIV` (`w612`), past it to the
claims (`w622`), a pattern's head (`w633`), a claim's head to `dot` (`w649`), back from `dot` (`w684`), to the rings
(`w702`), the vector's move and the frees (`w835`, `w845`). Region 0 is the frame from 32 below RSP (5920 bytes), so
RSP-relative `n` is region offset `n + 32`.
-/

namespace X86.Pilot.NC35FinWalks

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35FinDiv

@[expose] public section

def fcuts : List Nat := [600, 633, 649, 702, 724, 735, 775, 782, 790, 818, 835, 852, 865]

/-- The frame. -/
def SF : SState := (init [5920] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- The frame and `Terms` (RBX). -/
def SR : SState := ((init [5920, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rbx) 1 0

def r612 : Option (List Leaf) := run code jumps fcuts 612 SR
/-- `divq 80(%rsp)`'s operand. -/
def dvO : RegOrMem .W64 := .mem ⟨some (.reg .rsp), none, .int64 80⟩
/-- Past the `DIV`, from `w612`'s leaf. -/
def S622 : SState := (divStateRM .W64 dvO (leafState r612 1 SR)).getD SR

/-- Pattern `p` (RAX) at `patterns + 1048 p`. -/
def patS : Sym := .bin .add .W64 (.load 0 448 8) (.bin .mul .W64 (.reg .rax) (.lit 1048))
def S633 : SState := ((init [5920, 24] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias patS 1 0
/-- Claim `c` (region 1's word) at `claims + 40 c` (`Terms`, region 2). -/
def claS : Sym := .bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (.bin .add .W64 (.load 1 0 8)
  (.bin .mul .W64 (.load 1 0 8) (.lit 4))) (.lit 8))
def S649 : SState := ((((init [5920, 8, 72, 40] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.reg .r13) (.reg .r14)) 1 0).withAlias (.reg .r8) 2 0).withAlias claS 3 0
/-- The row's element `c` (R12). -/
def rowS : Sym := .bin .add .W64 (.load 0 256 8) (.bin .shl .W64 (.reg .r12) (.lit 4))
def S684 : SState := ((init [5920, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias rowS 1 0
/-- The frame and `Terms` (R8, frame 16). -/
def S702 : SState := (((init [5920, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r8) 1 0).withAlias
  (.load 0 48 8) 1 0

sym_walk w600 := run code jumps fcuts 600 SF
sym_walk w607 := run code jumps fcuts 607 SR
sym_walk w612 := run code jumps fcuts 612 SR
sym_walk w622 := run code jumps fcuts 622 S622
sym_walk w633 := run code jumps fcuts 633 S633
/-- The claims' inner loop's cuts: also past the range's `max` (659) and `min` (664). -/
def ccuts : List Nat := fcuts ++ [659, 664]
sym_walk w649 := run code jumps ccuts 649 S649
/-- Past the `max` and the `min`: claim `c` also at `claims + 8 (5 c)` (RCX, RDX). -/
def S659 : SState := S649.withAlias (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdx) (.lit 8))) 3 0
sym_walk w659 := run code jumps ccuts 659 S659
sym_walk w664 := run code jumps ccuts 664 S659
sym_walk w684 := run code jumps fcuts 684 S684
sym_walk w702 := run code jumps fcuts 702 S702
/-- The frees' cuts: the two `free` calls return to different addresses, so a walk ends at 846 between them. -/
def ecuts : List Nat := [846, 852, 865]
sym_walk w835 := run code jumps ecuts 835 SF
sym_walk w845 := run code jumps ecuts 845 SF
sym_walk w846 := run code jumps ecuts 846 SF

theorem l612 : leafState r612 1 SR = w612.S1 := by rw [r612, w612]; rfl

/-- The registers a state leaves as they were. -/
def kps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem w600_ok : (w600.S0.reg .rsp == some (.ptr 0 24) && kps w600.S0 [.rdi, .rsi, .rbx, .rbp, .r12, .r13, .r14,
    .r15] && loadSym w600.S0.mem 0 480 8 == .load 0 1144 8 && loadSym w600.S0.mem 0 512 8 == .load 0 1168 8 &&
    writesWithin w600.S0 [(0, 24, 32), (0, 480, 488), (0, 512, 520)] && w600.S0.regions == [5920]) = true := by
  decide +kernel

theorem w607_ok : (w607.S0.reg .rsp == some (.ptr 0 24) && w607.S0.reg .rdi == some (.ptr 0 224) &&
    w607.S0.reg .rsi == some (.bin .add .W64 (.load 1 16 8) (.bin .shl .W64 (.load 1 64 8) (.lit 7))) &&
    kps w607.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && writesWithin w607.S0 [(0, 24, 32)] &&
    w607.S0.regions == [5920, 72]) = true := by
  decide +kernel

theorem w612_div : (w612.S1.readRM dvO == some (.load 0 112 8) && (divStateRM .W64 dvO w612.S1).isSome) = true := by
  decide +kernel

theorem w612_ok : (w612.S1.reg .rax == some (.load 0 120 8) && w612.S1.reg .rcx == some (.load 1 40 8) &&
    w612.S1.getR (.low .rdx .W64) == some (.lit 0) && w612.S1.reg .r9 == some (.load 0 104 8) &&
    w612.S1.reg .r10 == some (.load 0 96 8) && w612.S1.reg .rsp == some (.ptr 0 32) &&
    kps w612.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym w612.S1.mem 0 448 8 == .load 1 32 8 &&
    writesWithin w612.S1 [(0, 448, 456)] && w612.S1.regions == [5920, 72]) = true := by
  decide +kernel

/-- The vector moved to frame 1696: the walks' words 1728, 1736, 1744. -/
def movOk (S : SState) : Bool :=
  loadSym S.mem 0 1728 8 == .load 0 224 8 && loadSym S.mem 0 1736 8 == .load 0 232 8 &&
    loadSym S.mem 0 1744 8 == .load 0 240 8 && S.reg .r14 == some (.ptr 0 1728) && S.regions == [5920]

theorem w835_ok : (w835.S0.reg .rsp == some (.ptr 0 32) && kps w835.S0 [.rdi, .rbx, .rbp, .r12, .r13, .r15] &&
    movOk w835.S0 && writesWithin w835.S0 [(0, 1728, 1752)] &&
    w835.S1.reg .rsp == some (.ptr 0 24) && w835.S1.reg .rdi == some (.load 0 88 8) &&
    kps w835.S1 [.rbx, .rbp, .r12, .r13, .r15] && movOk w835.S1 &&
    writesWithin w835.S1 [(0, 24, 32), (0, 1728, 1752)]) = true := by
  decide +kernel

theorem w845_ok : (w845.S0.reg .rsp == some (.ptr 0 32) && w845.S0.reg .rdi == some (.load 0 56 8) &&
    kps w845.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w845.S0.mem == [] && w845.S0.regions == [5920]) = true := by
  decide +kernel

theorem w846_ok : (w846.S0.reg .rsp == some (.ptr 0 32) && w846.S0.reg .rbx == some (.load 0 368 8) &&
    w846.S0.reg .r13 == some (.load 0 344 8) && kps w846.S0 [.rbp, .r14, .r15] && w846.S0.mem == [] &&
    w846.S0.regions == [5920] &&
    w846.S1.reg .rsp == some (.ptr 0 24) && w846.S1.reg .rbx == some (.load 0 368 8) &&
    w846.S1.reg .r13 == some (.load 0 344 8) && kps w846.S1 [.rdi, .rbp, .r14, .r15] &&
    writesWithin w846.S1 [(0, 24, 32)] && w846.S1.regions == [5920]) = true := by
  decide +kernel

/-- `nq / len`, its `min` with the patterns' count (frame 512). -/
def qS : Sym := .bin .udiv .W64 (.load 0 120 8) (.load 0 112 8)
def pnS : Sym := .ite (SBool.cmp .ult .W64 qS (.load 1 40 8)) qS (.load 1 40 8)

theorem w622_ok : (w622.S0.reg .r8 == some (.reg .rbx) && w622.S0.reg .rsp == some (.ptr 0 32) &&
    kps w622.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w622.S0.regions == [5920, 72] &&
    loadSym w622.S0.mem 0 448 8 == .load 1 32 8 && loadSym w622.S0.mem 0 544 8 == pnS &&
    writesWithin w622.S0 [(0, 448, 456), (0, 544, 552)] &&
    w622.S1.reg .rax == some (.lit 0) && w622.S1.reg .r8 == some (.reg .rbx) &&
    w622.S1.reg .r9 == some (.load 0 104 8) && w622.S1.reg .r10 == some (.load 0 96 8) &&
    w622.S1.reg .rsp == some (.ptr 0 32) && kps w622.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    w622.S1.regions == [5920, 72] && loadSym w622.S1.mem 0 448 8 == .load 1 32 8 &&
    loadSym w622.S1.mem 0 544 8 == pnS && loadSym w622.S1.mem 0 256 8 == .load 0 232 8 &&
    loadSym w622.S1.mem 0 160 8 == .load 0 240 8 &&
    writesWithin w622.S1 [(0, 160, 168), (0, 256, 264), (0, 448, 456), (0, 544, 552)]) = true := by
  decide +kernel

/-- `min(rings.len(), frame 32)`. -/
def rcS : Sym := .ite (SBool.cmp .ult .W64 (.load 1 64 8) (.load 0 64 8)) (.load 1 64 8) (.load 0 64 8)

theorem w702_ok : (w702.S0.reg .rcx == some rcS && w702.S0.reg .rdi == some (.load 0 56 8) &&
    w702.S0.reg .rsp == some (.ptr 0 32) && w702.S0.reg .r13 == some (.ptr 0 4800) &&
    kps w702.S0 [.rbx, .rbp, .r12, .r14, .r15] && w702.S0.mem == [] && w702.S0.regions == [5920, 72] &&
    w702.S1.reg .rax == some (.lit 0) && w702.S1.reg .rcx == some rcS && w702.S1.reg .rdi == some (.load 0 56 8) &&
    w702.S1.reg .rsp == some (.ptr 0 32) && w702.S1.reg .r13 == some (.ptr 0 4800) &&
    kps w702.S1 [.rbx, .rbp, .r12, .r15] && w702.S1.regions == [5920, 72] &&
    loadSym w702.S1.mem 0 64 8 == rcS && loadSym w702.S1.mem 0 160 8 == .load 1 56 8 &&
    loadSym w702.S1.mem 0 256 8 == .load 0 240 8 &&
    loadSym w702.S1.mem 0 288 8 == .bin .add .W64 (.load 0 232 8) (.bin .shl .W64 (.load 0 240 8) (.lit 4)) &&
    loadSym w702.S1.mem 0 448 8 == .load 0 232 8 &&
    writesWithin w702.S1 [(0, 64, 72), (0, 160, 168), (0, 256, 264), (0, 288, 296), (0, 448, 456)]) = true := by
  decide +kernel

/-- A pattern without claims: the next pattern (633) or the claims' end (702). -/
def nxOk (S : SState) : Bool :=
  S.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) && S.reg .rsp == some (.ptr 0 32) &&
    kps S [.rbp, .r8, .r9, .r10, .r12, .r13, .r14, .r15] && loadSym S.mem 0 288 8 == .reg .rax &&
    writesWithin S [(0, 288, 296)] && S.regions == [5920, 24]

theorem w633_ok : (nxOk w633.S0 && w633.S1.reg .rsp == some (.ptr 0 32) &&
    w633.S1.reg .rbx == some (.bin .shl .W64 (.load 1 16 8) (.lit 3)) && w633.S1.reg .r13 == some (.load 1 8 8) &&
    w633.S1.reg .r14 == some (.lit 0) && kps w633.S1 [.rbp, .r8, .r9, .r10, .r12, .r15] &&
    loadSym w633.S1.mem 0 288 8 == .reg .rax &&
    loadSym w633.S1.mem 0 128 8 == .bin .add .W64 (.load 0 88 8)
      (.bin .shl .W64 (.bin .mul .W64 (.reg .rax) (.load 0 112 8)) (.lit 4)) &&
    writesWithin w633.S1 [(0, 128, 136), (0, 288, 296)] && w633.S1.regions == [5920, 24]) = true := by
  decide +kernel

end

end X86.Pilot.NC35FinWalks
