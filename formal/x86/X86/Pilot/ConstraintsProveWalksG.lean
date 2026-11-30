module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Constraints_prove
public import X86.Code.F.New_call_12
public import X86.Code.F.New_call_14
public import X86.Code.F.New_call_23
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 702 to 834

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksG

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w702` from directive 702, `testq %r15, %r15`; regions 1 at `.reg .r13`, 2 at `.load 1 24 8`. -/
def S702 : SState := (((init [832, 72, 48] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0).withAlias
    (.load 1 24 8) 2 0
/-- Walk `w718` from directive 718, `cmpq $0, (%r13)`; regions 1 at `.reg .r13`. -/
def S718 : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0
/-- Walk `w722` from directive 722, `.LConstraints_prove_58:`; regions 1 at `.reg .r13`. -/
def S722 : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0
/-- Walk `w735` from directive 735, `movq %rax, 56(%r13)`; regions 1 at `.reg .r13`, 2 at `.load 0 648 8`. -/
def S735 : SState := (((init [832, 72, 48] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0).withAlias
    (.load 0 648 8) 2 0
/-- Walk `w766` from directive 766, `.LConstraints_prove_15:`; regions 1 at `.bin .add .W64 (.reg .r13) (.reg
.r15)`. -/
def S766 : SState := ((init [832, 56] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.reg .r13) (.reg
    .r15)) 1 0
/-- Walk `w775` from directive 775, `movq 328(%rsp), %r12`. -/
def S775 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w781` from directive 781, `shlq $4, %r13`. -/
def S781 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w787` from directive 787, `cmpq $0, 320(%rsp)`; regions 1 at `.load 0 648 8`. -/
def S787 : SState := ((init [832, 48] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 648 8) 1 0
/-- Walk `w791` from directive 791, `.LConstraints_prove_18:`; regions 1 at `.load 0 648 8`. -/
def S791 : SState := ((init [832, 48] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 648 8) 1 0
/-- Walk `w812` from directive 812, `.LConstraints_prove_21:`. -/
def S812 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w819` from directive 819, `.LConstraints_prove_23:`; regions 1 at `.bin .add .W64 (.reg .r13) (.reg
.r14)`. -/
def S819 : SState := ((init [832, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.reg .r13) (.reg
    .r14)) 1 0
/-- Walk `w824` from directive 824, `.LConstraints_prove_25:`. -/
def S824 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w833` from directive 833, `.LConstraints_prove_28:`. -/
def S833 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w834` from directive 834, `leaq -40(%rbp), %rsp`. -/
def S834 : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk w702 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 702
    S702
sym_walk w718 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 718
    S718
sym_walk w722 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 722
    S722
sym_walk w735 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 735
    S735
sym_walk w766 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 766
    S766
sym_walk w775 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 775
    S775
sym_walk w781 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 781
    S781
sym_walk w787 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 787
    S787
sym_walk w791 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 791
    S791
sym_walk w812 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 812
    S812
sym_walk w819 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 819
    S819
sym_walk w824 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 824
    S824
sym_walk w833 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 833
    S833
sym_walk w834 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 834
    S834

theorem w702_ok0 : (keeps w702.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w702.S0.reg .rcx == some (.load 0 56 8) && w702.S0.reg .rdx == some (.load 0 96 8) &&
    w702.S0.reg .rsi == some (.load 1 64 8) && w702.S0.reg .rdi == some (.load 1 56 8) &&
    w702.S0.reg .rsp == some (.ptr 0 24) && w702.S0.reg .r14 == some (.bin .add .W64 (.reg .r13) (.lit 72)) &&
    w702.S0.reg .r15 == some (.load 0 224 8) && loadSym w702.S0.mem 0 24 8 == .retAddr &&
    writesWithin w702.S0 [(0, 24, 32)] && w702.S0.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w702_ok1 : (keeps w702.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w702.S1.reg .rax == some (.load 2 40 8) && w702.S1.reg .rcx == some (.lit 8) &&
    w702.S1.reg .rdx == some (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) &&
    w702.S1.reg .rsi == some (.reg .r13) && w702.S1.reg .rdi == some (.ptr 0 352) &&
    w702.S1.reg .rsp == some (.ptr 0 24) && w702.S1.reg .r15 == some (.load 0 224 8) &&
    loadSym w702.S1.mem 0 24 8 == .retAddr && writesWithin w702.S1 [(0, 24, 32)] &&
    w702.S1.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w702_ok2 : (keeps w702.S2 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w702.S2.reg .rcx == some (.load 0 56 8) && w702.S2.reg .rdx == some (.load 0 96 8) &&
    w702.S2.reg .rsi == some (.load 1 64 8) && w702.S2.reg .rdi == some (.load 1 56 8) &&
    w702.S2.reg .rsp == some (.ptr 0 24) && w702.S2.reg .r14 == some (.bin .add .W64 (.reg .r13) (.lit 72)) &&
    w702.S2.reg .r15 == some (.load 0 224 8) && loadSym w702.S2.mem 0 24 8 == .retAddr &&
    loadSym w702.S2.mem 1 16 8 == .reg .r14 && writesWithin w702.S2 [(0, 24, 32), (1, 16, 24)] &&
    w702.S2.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w702_ok3 : (keeps w702.S3 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w702.S3.reg .rax == some (.load 2 40 8) && w702.S3.reg .rcx == some (.lit 8) &&
    w702.S3.reg .rdx == some (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) &&
    w702.S3.reg .rsi == some (.reg .r13) && w702.S3.reg .rdi == some (.ptr 0 352) &&
    w702.S3.reg .rsp == some (.ptr 0 24) && w702.S3.reg .r15 == some (.load 0 224 8) &&
    loadSym w702.S3.mem 0 24 8 == .retAddr && loadSym w702.S3.mem 1 16 8 == .reg .r14 &&
    writesWithin w702.S3 [(0, 24, 32), (1, 16, 24)] && w702.S3.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w718_ok : (keeps w718.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w718.S0.reg .rax == some (.load 0 368 8) && w718.S0.reg .rcx == some (.load 0 56 8) &&
    w718.S0.reg .rdx == some (.load 0 96 8) && w718.S0.reg .rsi == some (.load 1 64 8) &&
    w718.S0.reg .rdi == some (.load 1 56 8) && w718.S0.reg .rsp == some (.ptr 0 24) &&
    w718.S0.reg .r14 == some (.bin .add .W64 (.reg .r13) (.lit 72)) && loadSym w718.S0.mem 0 24 8 == .retAddr &&
    loadSym w718.S0.mem 1 8 8 == .load 0 360 8 && loadSym w718.S0.mem 1 0 8 == .load 0 352 8 &&
    loadSym w718.S0.mem 1 16 8 == .load 0 368 8 && writesWithin w718.S0 [(0, 24, 32), (1, 0, 24)] &&
    w718.S0.regions == [832, 72] && csOk w718.S1 && keeps w718.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w718.S1.reg .rdi == some (.load 1 8 8) && w718.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w718.S1.mem 0 24 8 == .retAddr && writesWithin w718.S1 [(0, 24, 32)] &&
    w718.S1.regions == [832, 72]) = true := by
  decide +kernel

theorem w722_ok : (keeps w722.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w722.S0.reg .rax == some (.load 0 368 8) && w722.S0.reg .rcx == some (.load 0 56 8) &&
    w722.S0.reg .rdx == some (.load 0 96 8) && w722.S0.reg .rsi == some (.load 1 64 8) &&
    w722.S0.reg .rdi == some (.load 1 56 8) && w722.S0.reg .rsp == some (.ptr 0 24) &&
    w722.S0.reg .r14 == some (.bin .add .W64 (.reg .r13) (.lit 72)) && loadSym w722.S0.mem 0 24 8 == .retAddr &&
    loadSym w722.S0.mem 1 8 8 == .load 0 360 8 && loadSym w722.S0.mem 1 0 8 == .load 0 352 8 &&
    loadSym w722.S0.mem 1 16 8 == .load 0 368 8 && writesWithin w722.S0 [(0, 24, 32), (1, 0, 24)] &&
    w722.S0.regions == [832, 72]) = true := by
  decide +kernel

theorem w735_ok0 : (keeps w735.S0 [.rax, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w735.S0.reg .rbx == some (.bin .add .W64 (.lit 18446744073709551544) (.reg .rbx)) &&
    w735.S0.reg .rcx == some (.reg .r12) && w735.S0.reg .rdx == some (.load 0 48 8) &&
    w735.S0.reg .rsp == some (.ptr 0 32) && w735.S0.reg .r13 == some (.reg .r14) &&
    loadSym w735.S0.mem 1 64 8 == .reg .rdx && loadSym w735.S0.mem 1 56 8 == .reg .rax &&
    writesWithin w735.S0 [(1, 56, 72)] && w735.S0.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w735_ok1 : (keeps w735.S1 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r14, .r15] &&
    w735.S1.reg .rax == some (.load 0 128 8) && w735.S1.reg .rbx == some (.load 0 192 8) &&
    w735.S1.reg .rcx == some (.reg .r12) && w735.S1.reg .rdx == some (.load 0 48 8) &&
    w735.S1.reg .rsp == some (.ptr 0 32) && w735.S1.reg .r11 == some (.load 0 160 8) &&
    w735.S1.reg .r13 == some (.load 0 216 8) && loadSym w735.S1.mem 1 64 8 == .reg .rdx &&
    loadSym w735.S1.mem 1 56 8 == .reg .rax && writesWithin w735.S1 [(1, 56, 72)] &&
    w735.S1.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w735_ok2 : (keeps w735.S2 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r14] && w735.S2.reg .rax == some (.lit 8) &&
    w735.S2.reg .rbx == some (.load 0 192 8) && w735.S2.reg .rcx == some (.load 0 648 8) &&
    w735.S2.reg .rdx == some (.load 0 48 8) && w735.S2.reg .rsp == some (.ptr 0 32) &&
    w735.S2.reg .r11 == some (.load 0 160 8) && w735.S2.reg .r13 == some (.load 0 216 8) &&
    w735.S2.reg .r15 == some (.load 0 640 8) && loadSym w735.S2.mem 2 32 8 == .lit 8 &&
    loadSym w735.S2.mem 2 24 8 == .lit 0 && loadSym w735.S2.mem 2 40 8 == .lit 0 &&
    loadSym w735.S2.mem 2 8 8 == .load 0 624 8 && loadSym w735.S2.mem 2 0 8 == .load 0 616 8 &&
    loadSym w735.S2.mem 2 16 8 == .load 0 632 8 && loadSym w735.S2.mem 0 248 8 == .lit 0 &&
    loadSym w735.S2.mem 0 240 8 == .lit 8 && loadSym w735.S2.mem 0 232 8 == .lit 0 &&
    loadSym w735.S2.mem 1 64 8 == .reg .rdx && loadSym w735.S2.mem 1 56 8 == .reg .rax &&
    writesWithin w735.S2 [(0, 232, 256), (1, 56, 72), (2, 0, 48)] && w735.S2.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w735_ok3 : (keeps w735.S3 [.rsi, .rbp, .r8, .r9, .r10, .r12, .r14] && w735.S3.reg .rax == some (.lit 8) &&
    w735.S3.reg .rbx == some (.load 0 192 8) && w735.S3.reg .rcx == some (.load 0 648 8) &&
    w735.S3.reg .rdx == some (.load 0 48 8) && w735.S3.reg .rdi == some (.load 0 216 8) &&
    w735.S3.reg .rsp == some (.ptr 0 24) && w735.S3.reg .r11 == some (.load 0 160 8) &&
    w735.S3.reg .r13 == some (.load 0 216 8) && w735.S3.reg .r15 == some (.load 0 640 8) &&
    loadSym w735.S3.mem 0 24 8 == .retAddr && loadSym w735.S3.mem 2 32 8 == .lit 8 &&
    loadSym w735.S3.mem 2 24 8 == .lit 0 && loadSym w735.S3.mem 2 40 8 == .lit 0 &&
    loadSym w735.S3.mem 2 8 8 == .load 0 624 8 && loadSym w735.S3.mem 2 0 8 == .load 0 616 8 &&
    loadSym w735.S3.mem 2 16 8 == .load 0 632 8 && loadSym w735.S3.mem 0 248 8 == .lit 0 &&
    loadSym w735.S3.mem 0 240 8 == .lit 8 && loadSym w735.S3.mem 0 232 8 == .lit 0 &&
    loadSym w735.S3.mem 1 64 8 == .reg .rdx && loadSym w735.S3.mem 1 56 8 == .reg .rax &&
    writesWithin w735.S3 [(0, 24, 32), (0, 232, 256), (1, 56, 72), (2, 0, 48)] &&
    w735.S3.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w735_ok4 : (keeps w735.S4 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r12] &&
    w735.S4.reg .rax == some (.bin .mul .W64 (.load 0 640 8) (.lit 8)) &&
    w735.S4.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.load 0 640 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 0 640 8) (.lit 8)) (.lit 8))) && w735.S4.reg .rcx == some (.load 0 648 8) &&
    w735.S4.reg .rdx == some (.load 0 48 8) && w735.S4.reg .rsp == some (.ptr 0 32) &&
    w735.S4.reg .r11 == some (.load 0 160 8) && w735.S4.reg .r13 == some (.load 0 216 8) &&
    w735.S4.reg .r14 == some (.lit 0) && w735.S4.reg .r15 == some (.load 0 640 8) &&
    loadSym w735.S4.mem 2 32 8 == .lit 8 && loadSym w735.S4.mem 2 24 8 == .lit 0 &&
    loadSym w735.S4.mem 2 40 8 == .lit 0 && loadSym w735.S4.mem 2 8 8 == .load 0 624 8 &&
    loadSym w735.S4.mem 2 0 8 == .load 0 616 8 && loadSym w735.S4.mem 2 16 8 == .load 0 632 8 &&
    loadSym w735.S4.mem 0 248 8 == .lit 0 && loadSym w735.S4.mem 0 240 8 == .lit 8 &&
    loadSym w735.S4.mem 0 232 8 == .lit 0 && loadSym w735.S4.mem 1 64 8 == .reg .rdx &&
    loadSym w735.S4.mem 1 56 8 == .reg .rax && writesWithin w735.S4 [(0, 232, 256), (1, 56, 72), (2, 0, 48)] &&
    w735.S4.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w735_ok5 : (keeps w735.S5 [.rsi, .rbp, .r8, .r9, .r10, .r12, .r14, .r15] && w735.S5.reg .rax == some (.lit 8) &&
    w735.S5.reg .rbx == some (.load 0 192 8) && w735.S5.reg .rcx == some (.load 0 648 8) &&
    w735.S5.reg .rdx == some (.load 0 48 8) && w735.S5.reg .rdi == some (.load 0 512 8) &&
    w735.S5.reg .rsp == some (.ptr 0 24) && w735.S5.reg .r11 == some (.load 0 160 8) &&
    w735.S5.reg .r13 == some (.load 0 216 8) && loadSym w735.S5.mem 0 24 8 == .retAddr &&
    loadSym w735.S5.mem 2 32 8 == .lit 8 && loadSym w735.S5.mem 2 24 8 == .lit 0 &&
    loadSym w735.S5.mem 2 40 8 == .lit 0 && loadSym w735.S5.mem 2 8 8 == .load 0 624 8 &&
    loadSym w735.S5.mem 2 0 8 == .load 0 616 8 && loadSym w735.S5.mem 2 16 8 == .load 0 632 8 &&
    loadSym w735.S5.mem 0 248 8 == .lit 0 && loadSym w735.S5.mem 0 240 8 == .lit 8 &&
    loadSym w735.S5.mem 0 232 8 == .lit 0 && loadSym w735.S5.mem 1 64 8 == .reg .rdx &&
    loadSym w735.S5.mem 1 56 8 == .reg .rax &&
    writesWithin w735.S5 [(0, 24, 32), (0, 232, 256), (1, 56, 72), (2, 0, 48)] &&
    w735.S5.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w735_ok6 : (keeps w735.S6 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r12] && w735.S6.reg .rax == some (.lit 0) &&
    w735.S6.reg .rbx == some (.load 0 624 8) && w735.S6.reg .rcx == some (.load 0 104 8) &&
    w735.S6.reg .rdx == some (.load 0 48 8) && w735.S6.reg .rsp == some (.ptr 0 32) &&
    w735.S6.reg .r11 == some (.load 0 160 8) && w735.S6.reg .r13 == some (.load 0 216 8) &&
    w735.S6.reg .r14 == some (.load 0 632 8) && w735.S6.reg .r15 == some (.lit 0) &&
    loadSym w735.S6.mem 0 248 8 == .lit 0 && loadSym w735.S6.mem 0 240 8 == .lit 8 &&
    loadSym w735.S6.mem 0 232 8 == .lit 0 && loadSym w735.S6.mem 1 64 8 == .reg .rdx &&
    loadSym w735.S6.mem 1 56 8 == .reg .rax && writesWithin w735.S6 [(0, 232, 256), (1, 56, 72)] &&
    w735.S6.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w766_ok : (csOk w766.S0 && keeps w766.S0 [.rax, .rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w766.S0.reg .rdx == some (.load 1 48 8) && w766.S0.reg .rsp == some (.ptr 0 32) && w766.S0.mem == [] &&
    w766.S0.regions == [832, 56] && csOk w766.S1 && keeps w766.S1 [.rax, .r9, .r10, .r11] &&
    w766.S1.reg .rcx == some (.load 1 32 8) && w766.S1.reg .rdx == some (.load 1 48 8) &&
    w766.S1.reg .rsi == some (.reg .rbx) && w766.S1.reg .rdi == some (.ptr 0 352) &&
    w766.S1.reg .rsp == some (.ptr 0 24) && w766.S1.reg .r8 == some (.load 1 40 8) &&
    loadSym w766.S1.mem 0 24 8 == .retAddr && writesWithin w766.S1 [(0, 24, 32)] &&
    w766.S1.regions == [832, 56]) = true := by
  decide +kernel

theorem w775_ok : (keeps w775.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w775.S0.reg .rdx == some (.load 0 368 8) && w775.S0.reg .rsi == some (.load 0 360 8) &&
    w775.S0.reg .rdi == some (.load 0 344 8) && w775.S0.reg .rsp == some (.ptr 0 24) &&
    w775.S0.reg .r12 == some (.load 0 360 8) && w775.S0.reg .r13 == some (.load 0 368 8) &&
    loadSym w775.S0.mem 0 24 8 == .retAddr && writesWithin w775.S0 [(0, 24, 32)] &&
    w775.S0.regions == [832]) = true := by
  decide +kernel

theorem w781_ok : (keeps w781.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w781.S0.reg .rdx == some (.bin .add .W64 (.reg .r12) (.bin .shl .W64 (.reg .r13) (.lit 4))) &&
    w781.S0.reg .rsi == some (.reg .r12) && w781.S0.reg .rdi == some (.ptr 0 232) &&
    w781.S0.reg .rsp == some (.ptr 0 24) &&
    w781.S0.reg .r13 == some (.bin .add .W64 (.reg .r12) (.bin .shl .W64 (.reg .r13) (.lit 4))) &&
    loadSym w781.S0.mem 0 24 8 == .retAddr && writesWithin w781.S0 [(0, 24, 32)] &&
    w781.S0.regions == [832]) = true := by
  decide +kernel

theorem w787_ok0 : (keeps w787.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w787.S0.reg .rsp == some (.ptr 0 32) && w787.S0.reg .r13 == some (.load 0 216 8) &&
    w787.S0.reg .r15 == some (.bin .add .W64 (.lit 72) (.reg .r15)) && w787.S0.mem == [] &&
    w787.S0.regions == [832, 48]) = true := by
  decide +kernel

theorem w787_ok1 : (keeps w787.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w787.S1.reg .rax == some (.load 0 240 8) && w787.S1.reg .rcx == some (.load 0 648 8) &&
    w787.S1.reg .rsp == some (.ptr 0 32) && w787.S1.reg .r13 == some (.load 0 216 8) &&
    w787.S1.reg .r15 == some (.load 0 640 8) && loadSym w787.S1.mem 1 32 8 == .load 0 240 8 &&
    loadSym w787.S1.mem 1 24 8 == .load 0 232 8 && loadSym w787.S1.mem 1 40 8 == .load 0 248 8 &&
    loadSym w787.S1.mem 1 8 8 == .load 0 624 8 && loadSym w787.S1.mem 1 0 8 == .load 0 616 8 &&
    loadSym w787.S1.mem 1 16 8 == .load 0 632 8 && writesWithin w787.S1 [(1, 0, 48)] &&
    w787.S1.regions == [832, 48]) = true := by
  decide +kernel

theorem w787_ok2 : (keeps w787.S2 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w787.S2.reg .rax == some (.load 0 240 8) && w787.S2.reg .rcx == some (.load 0 648 8) &&
    w787.S2.reg .rdi == some (.load 0 216 8) && w787.S2.reg .rsp == some (.ptr 0 24) &&
    w787.S2.reg .r13 == some (.load 0 216 8) && w787.S2.reg .r15 == some (.load 0 640 8) &&
    loadSym w787.S2.mem 0 24 8 == .retAddr && loadSym w787.S2.mem 1 32 8 == .load 0 240 8 &&
    loadSym w787.S2.mem 1 24 8 == .load 0 232 8 && loadSym w787.S2.mem 1 40 8 == .load 0 248 8 &&
    loadSym w787.S2.mem 1 8 8 == .load 0 624 8 && loadSym w787.S2.mem 1 0 8 == .load 0 616 8 &&
    loadSym w787.S2.mem 1 16 8 == .load 0 632 8 && writesWithin w787.S2 [(0, 24, 32), (1, 0, 48)] &&
    w787.S2.regions == [832, 48]) = true := by
  decide +kernel

theorem w787_ok3 : (keeps w787.S3 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w787.S3.reg .rax == some (.bin .mul .W64 (.load 0 640 8) (.lit 8)) &&
    w787.S3.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.load 0 640 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 0 640 8) (.lit 8)) (.lit 8))) && w787.S3.reg .rcx == some (.load 0 648 8) &&
    w787.S3.reg .rsp == some (.ptr 0 32) && w787.S3.reg .r13 == some (.load 0 216 8) &&
    w787.S3.reg .r14 == some (.lit 0) && w787.S3.reg .r15 == some (.load 0 640 8) &&
    loadSym w787.S3.mem 1 32 8 == .load 0 240 8 && loadSym w787.S3.mem 1 24 8 == .load 0 232 8 &&
    loadSym w787.S3.mem 1 40 8 == .load 0 248 8 && loadSym w787.S3.mem 1 8 8 == .load 0 624 8 &&
    loadSym w787.S3.mem 1 0 8 == .load 0 616 8 && loadSym w787.S3.mem 1 16 8 == .load 0 632 8 &&
    writesWithin w787.S3 [(1, 0, 48)] && w787.S3.regions == [832, 48]) = true := by
  decide +kernel

theorem w787_ok4 : (keeps w787.S4 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w787.S4.reg .rax == some (.load 0 240 8) && w787.S4.reg .rcx == some (.load 0 648 8) &&
    w787.S4.reg .rdi == some (.load 0 512 8) && w787.S4.reg .rsp == some (.ptr 0 24) &&
    w787.S4.reg .r13 == some (.load 0 216 8) && w787.S4.reg .r15 == some (.bin .add .W64 (.lit 72) (.reg .r15)) &&
    loadSym w787.S4.mem 0 24 8 == .retAddr && loadSym w787.S4.mem 1 32 8 == .load 0 240 8 &&
    loadSym w787.S4.mem 1 24 8 == .load 0 232 8 && loadSym w787.S4.mem 1 40 8 == .load 0 248 8 &&
    loadSym w787.S4.mem 1 8 8 == .load 0 624 8 && loadSym w787.S4.mem 1 0 8 == .load 0 616 8 &&
    loadSym w787.S4.mem 1 16 8 == .load 0 632 8 && writesWithin w787.S4 [(0, 24, 32), (1, 0, 48)] &&
    w787.S4.regions == [832, 48]) = true := by
  decide +kernel

theorem w787_ok5 : (csOk w787.S5 && keeps w787.S5 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w787.S5.reg .rdi == some (.reg .r12) && w787.S5.reg .rsp == some (.ptr 0 24) &&
    loadSym w787.S5.mem 0 24 8 == .retAddr && writesWithin w787.S5 [(0, 24, 32)] &&
    w787.S5.regions == [832, 48]) = true := by
  decide +kernel

theorem w791_ok0 : (keeps w791.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w791.S0.reg .rsp == some (.ptr 0 32) && w791.S0.reg .r13 == some (.load 0 216 8) &&
    w791.S0.reg .r15 == some (.bin .add .W64 (.lit 72) (.reg .r15)) && w791.S0.mem == [] &&
    w791.S0.regions == [832, 48]) = true := by
  decide +kernel

theorem w791_ok1 : (keeps w791.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w791.S1.reg .rax == some (.load 0 240 8) && w791.S1.reg .rcx == some (.load 0 648 8) &&
    w791.S1.reg .rsp == some (.ptr 0 32) && w791.S1.reg .r13 == some (.load 0 216 8) &&
    w791.S1.reg .r15 == some (.load 0 640 8) && loadSym w791.S1.mem 1 32 8 == .load 0 240 8 &&
    loadSym w791.S1.mem 1 24 8 == .load 0 232 8 && loadSym w791.S1.mem 1 40 8 == .load 0 248 8 &&
    loadSym w791.S1.mem 1 8 8 == .load 0 624 8 && loadSym w791.S1.mem 1 0 8 == .load 0 616 8 &&
    loadSym w791.S1.mem 1 16 8 == .load 0 632 8 && writesWithin w791.S1 [(1, 0, 48)] &&
    w791.S1.regions == [832, 48]) = true := by
  decide +kernel

theorem w791_ok2 : (keeps w791.S2 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w791.S2.reg .rax == some (.load 0 240 8) && w791.S2.reg .rcx == some (.load 0 648 8) &&
    w791.S2.reg .rdi == some (.load 0 216 8) && w791.S2.reg .rsp == some (.ptr 0 24) &&
    w791.S2.reg .r13 == some (.load 0 216 8) && w791.S2.reg .r15 == some (.load 0 640 8) &&
    loadSym w791.S2.mem 0 24 8 == .retAddr && loadSym w791.S2.mem 1 32 8 == .load 0 240 8 &&
    loadSym w791.S2.mem 1 24 8 == .load 0 232 8 && loadSym w791.S2.mem 1 40 8 == .load 0 248 8 &&
    loadSym w791.S2.mem 1 8 8 == .load 0 624 8 && loadSym w791.S2.mem 1 0 8 == .load 0 616 8 &&
    loadSym w791.S2.mem 1 16 8 == .load 0 632 8 && writesWithin w791.S2 [(0, 24, 32), (1, 0, 48)] &&
    w791.S2.regions == [832, 48]) = true := by
  decide +kernel

theorem w791_ok3 : (keeps w791.S3 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w791.S3.reg .rax == some (.bin .mul .W64 (.load 0 640 8) (.lit 8)) &&
    w791.S3.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.load 0 640 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 0 640 8) (.lit 8)) (.lit 8))) && w791.S3.reg .rcx == some (.load 0 648 8) &&
    w791.S3.reg .rsp == some (.ptr 0 32) && w791.S3.reg .r13 == some (.load 0 216 8) &&
    w791.S3.reg .r14 == some (.lit 0) && w791.S3.reg .r15 == some (.load 0 640 8) &&
    loadSym w791.S3.mem 1 32 8 == .load 0 240 8 && loadSym w791.S3.mem 1 24 8 == .load 0 232 8 &&
    loadSym w791.S3.mem 1 40 8 == .load 0 248 8 && loadSym w791.S3.mem 1 8 8 == .load 0 624 8 &&
    loadSym w791.S3.mem 1 0 8 == .load 0 616 8 && loadSym w791.S3.mem 1 16 8 == .load 0 632 8 &&
    writesWithin w791.S3 [(1, 0, 48)] && w791.S3.regions == [832, 48]) = true := by
  decide +kernel

theorem w791_ok4 : (keeps w791.S4 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w791.S4.reg .rax == some (.load 0 240 8) && w791.S4.reg .rcx == some (.load 0 648 8) &&
    w791.S4.reg .rdi == some (.load 0 512 8) && w791.S4.reg .rsp == some (.ptr 0 24) &&
    w791.S4.reg .r13 == some (.load 0 216 8) && w791.S4.reg .r15 == some (.bin .add .W64 (.lit 72) (.reg .r15)) &&
    loadSym w791.S4.mem 0 24 8 == .retAddr && loadSym w791.S4.mem 1 32 8 == .load 0 240 8 &&
    loadSym w791.S4.mem 1 24 8 == .load 0 232 8 && loadSym w791.S4.mem 1 40 8 == .load 0 248 8 &&
    loadSym w791.S4.mem 1 8 8 == .load 0 624 8 && loadSym w791.S4.mem 1 0 8 == .load 0 616 8 &&
    loadSym w791.S4.mem 1 16 8 == .load 0 632 8 && writesWithin w791.S4 [(0, 24, 32), (1, 0, 48)] &&
    w791.S4.regions == [832, 48]) = true := by
  decide +kernel

theorem w812_ok : (
    keeps w812.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w812.S0.reg .rsp == some (.ptr 0 32) && w812.S0.reg .r15 == some (.load 0 640 8) && w812.S0.mem == [] &&
    w812.S0.regions == [832] &&
    keeps w812.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w812.S1.reg .rdi == some (.reg .r13) && w812.S1.reg .rsp == some (.ptr 0 24) &&
    w812.S1.reg .r15 == some (.load 0 640 8) && loadSym w812.S1.mem 0 24 8 == .retAddr &&
    writesWithin w812.S1 [(0, 24, 32)] && w812.S1.regions == [832] &&
    keeps w812.S2 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w812.S2.reg .rax == some (.bin .mul .W64 (.load 0 640 8) (.lit 8)) &&
w812.S2.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.load 0 640 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 0 640 8) (.lit 8)) (.lit 8))) && w812.S2.reg .rsp == some (.ptr 0 32) &&
    w812.S2.reg .r14 == some (.lit 0) && w812.S2.reg .r15 == some (.load 0 640 8) && w812.S2.mem == [] &&
    w812.S2.regions == [832]) = true := by
  decide +kernel

theorem w819_ok0 : (keeps w819.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w819.S0.reg .rsp == some (.ptr 0 32) && w819.S0.reg .r14 == some (.bin .add .W64 (.lit 72) (.reg .r14)) &&
    w819.S0.mem == [] && w819.S0.regions == [832, 16]) = true := by
  decide +kernel

theorem w819_ok1 : (keeps w819.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w819.S1.reg .rsp == some (.ptr 0 32) && w819.S1.reg .r14 == some (.bin .add .W64 (.lit 72) (.reg .r14)) &&
    w819.S1.mem == [] && w819.S1.regions == [832, 16]) = true := by
  decide +kernel

theorem w819_ok2 : (keeps w819.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w819.S2.reg .rdi == some (.reg .r13) && w819.S2.reg .rsp == some (.ptr 0 24) &&
    w819.S2.reg .r14 == some (.bin .add .W64 (.lit 72) (.reg .r14)) && loadSym w819.S2.mem 0 24 8 == .retAddr &&
    writesWithin w819.S2 [(0, 24, 32)] && w819.S2.regions == [832, 16]) = true := by
  decide +kernel

theorem w819_ok3 : (csOk w819.S3 && keeps w819.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w819.S3.reg .rdi == some (.load 1 8 8) && w819.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w819.S3.mem 0 24 8 == .retAddr && writesWithin w819.S3 [(0, 24, 32)] &&
    w819.S3.regions == [832, 16]) = true := by
  decide +kernel

theorem w824_ok : (
    keeps w824.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w824.S0.reg .rsp == some (.ptr 0 32) && w824.S0.reg .r14 == some (.bin .add .W64 (.lit 72) (.reg .r14)) &&
    w824.S0.mem == [] && w824.S0.regions == [832] &&
    keeps w824.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w824.S1.reg .rsp == some (.ptr 0 32) && w824.S1.reg .r14 == some (.bin .add .W64 (.lit 72) (.reg .r14)) &&
    w824.S1.mem == [] && w824.S1.regions == [832] &&
    keeps w824.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w824.S2.reg .rdi == some (.reg .r13) && w824.S2.reg .rsp == some (.ptr 0 24) &&
    w824.S2.reg .r14 == some (.bin .add .W64 (.lit 72) (.reg .r14)) && loadSym w824.S2.mem 0 24 8 == .retAddr &&
    writesWithin w824.S2 [(0, 24, 32)] && w824.S2.regions == [832]) = true := by
  decide +kernel

theorem w833_ok : (csOk w833.S0 && keeps w833.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w833.S0.reg .rsp == some (.ptr 0 32) && w833.S0.mem == [] && w833.S0.regions == [832]) = true := by
  decide +kernel

theorem w834_ok : (keeps w834.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w834.S0.reg .rbx == some (.load 0 0 8) && w834.S0.reg .rbp == some (.load 0 40 8) &&
    w834.S0.reg .rsp == some (.ptr 0 56) && w834.S0.reg .r12 == some (.load 0 8 8) &&
    w834.S0.reg .r13 == some (.load 0 16 8) && w834.S0.reg .r14 == some (.load 0 24 8) &&
    w834.S0.reg .r15 == some (.load 0 32 8) && w834.S0.mem == [] && w834.S0.regions == [56]) = true := by
  decide +kernel

theorem w834_pops : popsOk w834.S0 0 [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)] = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksG
