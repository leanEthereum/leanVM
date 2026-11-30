module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove
public import X86.Code.F.New_call_12
public import X86.Code.F.New_call_14
public import X86.Code.F.New_call_23
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 330 to 413

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksD

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w330` from directive 330, `movq %rax, %rcx`. -/
def S330 : SState := (init [832] [(.rbx, .ptr 0 352), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w353` from directive 353, `cmpq $0, 64(%rsp)`. -/
def S353 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w366` from directive 366, `.LConstraints_prove_76:`; regions 1 at `.reg .rcx`. -/
def S366 : SState := ((init [832, 48] [(.r8, .ptr 0 400), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rcx) 1 0
/-- Walk `w406` from directive 406, `.LConstraints_prove_79:`; regions 1 at `.reg .r12`. -/
def S406 : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r12) 1 0
/-- Walk `w413` from directive 413, `.LConstraints_prove_81:`; regions 1 at `.reg .r12`. -/
def S413 : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r12) 1 0

sym_walk w330 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 330
    S330
sym_walk w353 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 353
    S353
sym_walk w366 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 366
    S366
sym_walk w406 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 406
    S406
sym_walk w413 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 413
    S413

theorem w330_ok : (keeps w330.S0 [.rax, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w330.S0.reg .rbx == some (.ptr 0 352) && w330.S0.reg .rcx == some (.reg .rax) &&
    w330.S0.reg .rsp == some (.ptr 0 32) && loadSym w330.S0.mem 0 88 8 == .reg .r15 &&
    writesWithin w330.S0 [(0, 88, 96)] && w330.S0.regions == [832] &&
    keeps w330.S1 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w330.S1.reg .rax == some (.ptr 0 528) &&
    w330.S1.reg .rbx == some (.reg .rax) && w330.S1.reg .rcx == some (.reg .rax) &&
    w330.S1.reg .rdx == some (.ptr 0 352) &&
w330.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_14.sym)) &&
    w330.S1.reg .rdi == some (.reg .r15) &&
    w330.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w330.S1.mem 0 24 8 == .retAddr && loadSym w330.S1.mem 0 384 8 == .reg .rax &&
    loadSym w330.S1.mem 0 376 8 == .ptr 0 528 && loadSym w330.S1.mem 0 368 8 == .ptr 0 760 &&
    loadSym w330.S1.mem 0 360 8 == .ptr 0 752 && loadSym w330.S1.mem 0 352 8 == .ptr 0 87 &&
    loadSym w330.S1.mem 0 88 8 == .reg .r15 && writesWithin w330.S1 [(0, 24, 32), (0, 88, 96), (0, 352, 392)] &&
    w330.S1.regions == [832]) = true := by
  decide +kernel

theorem w353_ok : (keeps w353.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w353.S0.reg .rbx == some (.lit 0) && w353.S0.reg .rdx == some (.lit 0) && w353.S0.reg .rsi == some (.lit 0) &&
    w353.S0.reg .rdi == some (.reg .rbx) && w353.S0.reg .rsp == some (.ptr 0 32) &&
    w353.S0.reg .r13 == some (.lit 0) && w353.S0.reg .r14 == some (.lit 0) && w353.S0.reg .r15 == some (.lit 0) &&
    w353.S0.mem == [] && w353.S0.regions == [832] && keeps w353.S1 [.rbp, .r9, .r10, .r11, .r12] &&
    w353.S1.reg .rax == some (.bin .add .W64 (.reg .rbx) (.load 0 120 8)) && w353.S1.reg .rbx == some (.lit 0) &&
    w353.S1.reg .rcx == some (.reg .rbx) && w353.S1.reg .rdx == some (.lit 0) && w353.S1.reg .rsi == some (.lit 0) &&
    w353.S1.reg .rdi == some (.reg .rbx) && w353.S1.reg .rsp == some (.ptr 0 32) &&
    w353.S1.reg .r8 == some (.ptr 0 400) && w353.S1.reg .r13 == some (.lit 0) && w353.S1.reg .r14 == some (.lit 0) &&
    w353.S1.reg .r15 == some (.lit 0) && w353.S1.mem == [] && w353.S1.regions == [832]) = true := by
  decide +kernel

theorem w366_ok : (keeps w366.S0 [.rax, .rdi, .rbp, .r10, .r11, .r12] &&
    w366.S0.reg .rbx == some (.bin .xor .W64 (.load 1 8 8) (.reg .rbx)) &&
    w366.S0.reg .rcx == some (.bin .add .W64 (.lit 48) (.reg .rcx)) &&
    w366.S0.reg .rdx == some (.bin .xor .W64 (.load 1 40 8) (.reg .rdx)) &&
    w366.S0.reg .rsi == some (.bin .xor .W64 (.load 1 32 8) (.reg .rsi)) && w366.S0.reg .rsp == some (.ptr 0 32) &&
    w366.S0.reg .r8 == some (.ptr 0 400) && w366.S0.reg .r9 == some (.bin .xor .W64 (.load 1 40 8) (.reg .rdx)) &&
    w366.S0.reg .r13 == some (.bin .xor .W64 (.load 1 24 8) (.reg .r13)) &&
    w366.S0.reg .r14 == some (.bin .xor .W64 (.load 1 0 8) (.reg .r14)) &&
    w366.S0.reg .r15 == some (.bin .xor .W64 (.load 1 16 8) (.reg .r15)) &&
    loadSym w366.S0.mem 0 592 8 == .bin .xor .W64 (.load 1 40 8) (.reg .rdx) &&
    loadSym w366.S0.mem 0 584 8 == .bin .xor .W64 (.load 1 32 8) (.reg .rsi) &&
    loadSym w366.S0.mem 0 576 8 == .bin .xor .W64 (.load 1 24 8) (.reg .r13) &&
    loadSym w366.S0.mem 0 568 8 == .bin .xor .W64 (.load 1 16 8) (.reg .r15) &&
    loadSym w366.S0.mem 0 560 8 == .bin .xor .W64 (.load 1 8 8) (.reg .rbx) &&
    loadSym w366.S0.mem 0 552 8 == .bin .xor .W64 (.load 1 0 8) (.reg .r14) &&
    loadSym w366.S0.mem 0 392 8 == .reg .rdx && loadSym w366.S0.mem 0 384 8 == .reg .rsi &&
    loadSym w366.S0.mem 0 376 8 == .reg .r13 && loadSym w366.S0.mem 0 368 8 == .reg .r15 &&
    loadSym w366.S0.mem 0 360 8 == .reg .rbx && loadSym w366.S0.mem 0 352 8 == .reg .r14 &&
    loadSym w366.S0.mem 0 424 8 == .load 1 24 8 && loadSym w366.S0.mem 0 416 8 == .load 1 16 8 &&
    loadSym w366.S0.mem 0 408 8 == .load 1 8 8 && loadSym w366.S0.mem 0 400 8 == .load 1 0 8 &&
    loadSym w366.S0.mem 0 440 8 == .load 1 40 8 && loadSym w366.S0.mem 0 432 8 == .load 1 32 8 &&
    writesWithin w366.S0 [(0, 352, 448), (0, 552, 600)] && w366.S0.regions == [832, 48]) = true := by
  decide +kernel

theorem w406_ok0 : (keeps w406.S0 [.rax, .rbp, .r11, .r13, .r15] &&
    w406.S0.reg .rbx == some (.bin .xor .W64 (.reg .rbx) (.load 0 136 8)) &&
    w406.S0.reg .rcx == some (.bin .xor .W64 (.reg .rbx) (.reg .r13)) &&
    w406.S0.reg .rdx == some (.bin .xor .W64 (.reg .r14) (.reg .r15)) && w406.S0.reg .rsi == some (.load 0 168 8) &&
    w406.S0.reg .rdi == some (.load 0 176 8) && w406.S0.reg .rsp == some (.ptr 0 24) &&
    w406.S0.reg .r8 == some (.bin .xor .W64 (.reg .rbx) (.load 0 136 8)) && w406.S0.reg .r9 == some (.load 1 56 8) &&
    w406.S0.reg .r10 == some (.load 0 136 8) && w406.S0.reg .r12 == some (.load 1 64 8) &&
    w406.S0.reg .r14 == some (.load 1 56 8) && loadSym w406.S0.mem 0 24 8 == .retAddr &&
    loadSym w406.S0.mem 0 88 8 == .load 1 56 8 &&
    loadSym w406.S0.mem 0 112 8 == .bin .xor .W64 (.reg .r14) (.load 0 144 8) &&
    loadSym w406.S0.mem 0 184 8 == .reg .rdx && loadSym w406.S0.mem 0 672 8 == .reg .rsi &&
    writesWithin w406.S0 [(0, 24, 32), (0, 88, 96), (0, 112, 120), (0, 184, 192), (0, 672, 680)] &&
    w406.S0.regions == [832, 72]) = true := by
  decide +kernel

theorem w406_ok1 : (keeps w406.S1 [.rbp, .r11] && w406.S1.reg .rax == some (.load 0 64 8) &&
    w406.S1.reg .rbx == some (.load 0 192 8) &&
    w406.S1.reg .rcx == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.bin .xor .W64 (.reg .rbx) (.load 0
      136 8)) (.bin .xor .W64 (.reg .r13) (.load 0 136 8))) &&
    w406.S1.reg .rdx == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.bin .xor .W64 (.reg .r14) (.load 0
      144 8)) (.bin .xor .W64 (.reg .r15) (.load 0 144 8))) && w406.S1.reg .rsi == some (.load 1 64 8) &&
    w406.S1.reg .rdi == some (.load 1 56 8) && w406.S1.reg .rsp == some (.ptr 0 24) &&
    w406.S1.reg .r8 == some (.bin .xor .W64 (.reg .rbx) (.load 0 136 8)) && w406.S1.reg .r9 == some (.load 1 56 8) &&
    w406.S1.reg .r10 == some (.load 0 136 8) && w406.S1.reg .r12 == some (.load 1 56 8) &&
    w406.S1.reg .r13 == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.bin .xor .W64 (.reg .rbx) (.load 0
      136 8)) (.bin .xor .W64 (.reg .r13) (.load 0 136 8))) && w406.S1.reg .r14 == some (.load 0 48 8) &&
    w406.S1.reg .r15 == some (.load 1 64 8) && loadSym w406.S1.mem 0 24 8 == .retAddr &&
    loadSym w406.S1.mem 0 72 8 == .load 0 72 8 && loadSym w406.S1.mem 0 64 8 == .load 0 64 8 &&
    loadSym w406.S1.mem 0 184 8 == .reg .rdx && loadSym w406.S1.mem 0 672 8 == .reg .rsi &&
    writesWithin w406.S1 [(0, 24, 32), (0, 64, 80), (0, 184, 192), (0, 672, 680)] &&
    w406.S1.regions == [832, 72]) = true := by
  decide +kernel

theorem w406_ok2 : (csOk w406.S2 && keeps w406.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w406.S2.reg .rsp == some (.ptr 0 24) && loadSym w406.S2.mem 0 24 8 == .retAddr &&
    loadSym w406.S2.mem 0 184 8 == .reg .rdx && loadSym w406.S2.mem 0 672 8 == .reg .rsi &&
    writesWithin w406.S2 [(0, 24, 32), (0, 184, 192), (0, 672, 680)] && w406.S2.regions == [832, 72]) = true := by
  decide +kernel

theorem w413_ok : (keeps w413.S0 [.rax, .rbp, .r11, .r13, .r15] &&
    w413.S0.reg .rbx == some (.bin .xor .W64 (.reg .rbx) (.load 0 136 8)) &&
    w413.S0.reg .rcx == some (.bin .xor .W64 (.reg .rbx) (.reg .r13)) &&
    w413.S0.reg .rdx == some (.bin .xor .W64 (.reg .r14) (.reg .r15)) && w413.S0.reg .rsi == some (.load 0 168 8) &&
    w413.S0.reg .rdi == some (.load 0 176 8) && w413.S0.reg .rsp == some (.ptr 0 24) &&
    w413.S0.reg .r8 == some (.bin .xor .W64 (.reg .rbx) (.load 0 136 8)) && w413.S0.reg .r9 == some (.load 1 56 8) &&
    w413.S0.reg .r10 == some (.load 0 136 8) && w413.S0.reg .r12 == some (.load 1 64 8) &&
    w413.S0.reg .r14 == some (.load 1 56 8) && loadSym w413.S0.mem 0 24 8 == .retAddr &&
    loadSym w413.S0.mem 0 88 8 == .load 1 56 8 &&
    loadSym w413.S0.mem 0 112 8 == .bin .xor .W64 (.reg .r14) (.load 0 144 8) &&
    writesWithin w413.S0 [(0, 24, 32), (0, 88, 96), (0, 112, 120)] && w413.S0.regions == [832, 72] &&
    keeps w413.S1 [.rbp, .r11] && w413.S1.reg .rax == some (.load 0 64 8) &&
    w413.S1.reg .rbx == some (.load 0 192 8) &&
w413.S1.reg .rcx == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.bin .xor .W64 (.reg .rbx) (.load 0
      136 8)) (.bin .xor .W64 (.reg .r13) (.load 0 136 8))) &&
w413.S1.reg .rdx == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.bin .xor .W64 (.reg .r14) (.load 0
      144 8)) (.bin .xor .W64 (.reg .r15) (.load 0 144 8))) && w413.S1.reg .rsi == some (.load 1 64 8) &&
    w413.S1.reg .rdi == some (.load 1 56 8) && w413.S1.reg .rsp == some (.ptr 0 24) &&
    w413.S1.reg .r8 == some (.bin .xor .W64 (.reg .rbx) (.load 0 136 8)) && w413.S1.reg .r9 == some (.load 1 56 8) &&
    w413.S1.reg .r10 == some (.load 0 136 8) && w413.S1.reg .r12 == some (.load 1 56 8) &&
w413.S1.reg .r13 == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.bin .xor .W64 (.reg .rbx) (.load 0
      136 8)) (.bin .xor .W64 (.reg .r13) (.load 0 136 8))) && w413.S1.reg .r14 == some (.load 0 48 8) &&
    w413.S1.reg .r15 == some (.load 1 64 8) && loadSym w413.S1.mem 0 24 8 == .retAddr &&
    loadSym w413.S1.mem 0 72 8 == .load 0 72 8 && loadSym w413.S1.mem 0 64 8 == .load 0 64 8 &&
    writesWithin w413.S1 [(0, 24, 32), (0, 64, 80)] && w413.S1.regions == [832, 72]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksD
