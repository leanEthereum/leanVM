module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove
public import X86.Code.F.New_call_12
public import X86.Code.F.New_call_14
public import X86.Code.F.New_call_23
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 0 to 86

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksA

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [56] [(.rsp, .ptr 0 48)]
/-- Walk `w10` from directive 10, `movq %r9, 312(%rsp)`; regions 1 at `.reg .rsi`. -/
def S10 : SState := ((init [832, 88] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rsi) 1 0
/-- Walk `w36` from directive 36, `.LConstraints_prove_5:`; regions 1 at `.reg .rcx`. -/
def S36 : SState := ((init [832, 8] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rcx) 1 0
/-- Walk `w44` from directive 44, `.LConstraints_prove_6:`. -/
def S44 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w50` from directive 50, `testq %rax, %rax`. -/
def S50 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w54` from directive 54, `.LConstraints_prove_8:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.reg
.r13) (.reg .rax)`. -/
def S54 : SState := (((init [832, 88, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r14) 1 0).withAlias
    (.bin .add .W64 (.reg .r13) (.reg .rax)) 2 0
/-- Walk `w71` from directive 71, `.LConstraints_prove_10:`. -/
def S71 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w83` from directive 83, `leaq 584(%rsp), %rdi`. -/
def S83 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w86` from directive 86, `testq %rbx, %rbx`; regions 1 at `.load 0 648 8`. -/
def S86 : SState := ((init [832, 48] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 648 8) 1 0

sym_walk w0 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 0 S0
sym_walk w10 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 10 S10
sym_walk w36 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 36 S36
sym_walk w44 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 44 S44
sym_walk w50 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 50 S50
sym_walk w54 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 54 S54
sym_walk w71 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 71 S71
sym_walk w83 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 83 S83
sym_walk w86 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 86 S86

theorem w0_ok : (keeps w0.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w0.S0.reg .rbp == some (.ptr 0 40) &&
    w0.S0.reg .rsp == some (.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 800)) &&
    loadSym w0.S0.mem 0 0 8 == .reg .rbx && loadSym w0.S0.mem 0 8 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 16 8 == .reg .r13 && loadSym w0.S0.mem 0 24 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 32 8 == .reg .r15 && loadSym w0.S0.mem 0 40 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 0, 48)] && w0.S0.regions == [56]) = true := by
  decide +kernel

theorem w10_ok : (keeps w10.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w10.S0.reg .rax == some (.lit 0) && w10.S0.reg .rbx == some (.lit 0) && w10.S0.reg .rsp == some (.ptr 0 32) &&
    w10.S0.reg .r13 == some (.lit 8) && w10.S0.reg .r15 == some (.reg .rdx) &&
    loadSym w10.S0.mem 0 648 8 == .reg .rdi && loadSym w10.S0.mem 0 312 8 == .reg .rcx &&
    loadSym w10.S0.mem 0 200 8 == .reg .r8 && loadSym w10.S0.mem 0 344 8 == .reg .r9 &&
    writesWithin w10.S0 [(0, 200, 208), (0, 312, 320), (0, 344, 352), (0, 648, 656)] &&
    w10.S0.regions == [832, 88] && keeps w10.S1 [.rbx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
w10.S1.reg .rax == some (.bin .mul .W64 (.lit 3353953467947191203) (.bin .shr .W64 (.bin .add .W64 (.lit
      18446744073709551528) (.bin .mul .W64 (.reg .rdx) (.lit 88))) (.lit 3))) &&
    w10.S1.reg .rcx == some (.bin .add .W64 (.reg .rsi) (.lit 168)) && w10.S1.reg .rsi == some (.load 1 80 8) &&
    w10.S1.reg .rsp == some (.ptr 0 32) && w10.S1.reg .r12 == some (.load 1 80 8) &&
    w10.S1.reg .r14 == some (.reg .rsi) && w10.S1.reg .r15 == some (.reg .rdx) &&
    loadSym w10.S1.mem 0 648 8 == .reg .rdi && loadSym w10.S1.mem 0 312 8 == .reg .rcx &&
    loadSym w10.S1.mem 0 200 8 == .reg .r8 && loadSym w10.S1.mem 0 344 8 == .reg .r9 &&
    writesWithin w10.S1 [(0, 200, 208), (0, 312, 320), (0, 344, 352), (0, 648, 656)] &&
    w10.S1.regions == [832, 88] && keeps w10.S2 [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w10.S2.reg .rsi == some (.load 1 80 8) && w10.S2.reg .rsp == some (.ptr 0 32) &&
    w10.S2.reg .r12 == some (.load 1 80 8) && w10.S2.reg .r14 == some (.reg .rsi) &&
    w10.S2.reg .r15 == some (.reg .rdx) && loadSym w10.S2.mem 0 648 8 == .reg .rdi &&
    loadSym w10.S2.mem 0 312 8 == .reg .rcx && loadSym w10.S2.mem 0 200 8 == .reg .r8 &&
    loadSym w10.S2.mem 0 344 8 == .reg .r9 &&
    writesWithin w10.S2 [(0, 200, 208), (0, 312, 320), (0, 344, 352), (0, 648, 656)] &&
    w10.S2.regions == [832, 88]) = true := by
  decide +kernel

theorem w36_ok : (keeps w36.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w36.S0.reg .rax == some (.bin .sub .W64 (.reg .rax) (.lit 1)) &&
    w36.S0.reg .rcx == some (.bin .add .W64 (.lit 88) (.reg .rcx)) && w36.S0.reg .rdx == some (.reg .r12) &&
    w36.S0.reg .rsp == some (.ptr 0 32) &&
w36.S0.reg .r12 == some (.ite (.and (.not (.cmp .ult .W64 (.reg .r12) (.load 1 0 8))) (.not (.cmp .eq .W64 (.reg .r12)
      (.load 1 0 8)))) (.reg .r12) (.load 1 0 8)) && w36.S0.mem == [] && w36.S0.regions == [832, 8]) = true := by
  decide +kernel

theorem w44_ok : (keeps w44.S0 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w44.S0.reg .rax == some (.bin .mul .W64 (.reg .r15) (.lit 8)) &&
w44.S0.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.reg
      .r15) (.lit 8)) (.lit 8))) && w44.S0.reg .rsi == some (.lit 8) &&
w44.S0.reg .rdi == some (.bin .add .W64 (.bin .mul .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.reg
      .r15) (.lit 8)) (.lit 8))) && w44.S0.reg .rsp == some (.ptr 0 24) && loadSym w44.S0.mem 0 24 8 == .retAddr &&
    writesWithin w44.S0 [(0, 24, 32)] && w44.S0.regions == [832]) = true := by
  decide +kernel

theorem w50_ok : (csOk w50.S0 && keeps w50.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w50.S0.reg .rsp == some (.ptr 0 32) && w50.S0.mem == [] && w50.S0.regions == [832] &&
    keeps w50.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w50.S1.reg .rax == some (.lit 0) && w50.S1.reg .rsp == some (.ptr 0 32) && w50.S1.reg .r13 == some (.reg .rax) &&
    w50.S1.mem == [] && w50.S1.regions == [832]) = true := by
  decide +kernel

theorem w54_ok : (keeps w54.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w54.S0.reg .rax == some (.bin .add .W64 (.lit 72) (.reg .rax)) && w54.S0.reg .rcx == some (.load 1 80 8) &&
    w54.S0.reg .rdx == some (.load 1 64 8) && w54.S0.reg .rsi == some (.load 1 72 8) &&
    w54.S0.reg .rsp == some (.ptr 0 32) && w54.S0.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w54.S0.mem 2 64 8 == .lit 0 && loadSym w54.S0.mem 2 56 8 == .lit 1 &&
    loadSym w54.S0.mem 2 48 8 == .load 1 80 8 && loadSym w54.S0.mem 2 40 8 == .load 1 72 8 &&
    loadSym w54.S0.mem 2 32 8 == .load 1 64 8 && loadSym w54.S0.mem 2 24 8 == .reg .r14 &&
    loadSym w54.S0.mem 2 0 8 == .lit 18446744073709551615 && writesWithin w54.S0 [(2, 0, 8), (2, 24, 72)] &&
    w54.S0.regions == [832, 88, 72] && keeps w54.S1 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w54.S1.reg .rax == some (.reg .r15) && w54.S1.reg .rbx == some (.reg .r12) &&
    w54.S1.reg .rcx == some (.load 1 80 8) && w54.S1.reg .rdx == some (.load 1 64 8) &&
    w54.S1.reg .rsi == some (.load 1 72 8) && w54.S1.reg .rsp == some (.ptr 0 32) &&
    w54.S1.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) && loadSym w54.S1.mem 2 64 8 == .lit 0 &&
    loadSym w54.S1.mem 2 56 8 == .lit 1 && loadSym w54.S1.mem 2 48 8 == .load 1 80 8 &&
    loadSym w54.S1.mem 2 40 8 == .load 1 72 8 && loadSym w54.S1.mem 2 32 8 == .load 1 64 8 &&
    loadSym w54.S1.mem 2 24 8 == .reg .r14 && loadSym w54.S1.mem 2 0 8 == .lit 18446744073709551615 &&
    writesWithin w54.S1 [(2, 0, 8), (2, 24, 72)] && w54.S1.regions == [832, 88, 72]) = true := by
  decide +kernel

theorem w71_ok : (csOk w71.S0 && keeps w71.S0 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w71.S0.reg .rax == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
w71.S0.reg .rdx == some (.ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 1))) (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit
      0)) && w71.S0.reg .rsp == some (.ptr 0 32) && loadSym w71.S0.mem 0 104 8 == .reg .rax &&
    writesWithin w71.S0 [(0, 104, 112)] && w71.S0.regions == [832] && csOk w71.S1 &&
    keeps w71.S1 [.rcx, .r8, .r9, .r10, .r11] && w71.S1.reg .rax == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
w71.S1.reg .rdx == some (.ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 1))) (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit
      0)) && w71.S1.reg .rsi == some (.load 0 312 8) && w71.S1.reg .rdi == some (.ptr 0 504) &&
    w71.S1.reg .rsp == some (.ptr 0 24) && loadSym w71.S1.mem 0 24 8 == .retAddr &&
    loadSym w71.S1.mem 0 640 8 == .reg .r15 && loadSym w71.S1.mem 0 104 8 == .reg .rax &&
    writesWithin w71.S1 [(0, 24, 32), (0, 104, 112), (0, 640, 648)] && w71.S1.regions == [832]) = true := by
  decide +kernel

theorem w83_ok : (csOk w83.S0 && keeps w83.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w83.S0.reg .rsi == some (.reg .rbx) && w83.S0.reg .rdi == some (.ptr 0 616) &&
    w83.S0.reg .rsp == some (.ptr 0 24) && loadSym w83.S0.mem 0 24 8 == .retAddr &&
    writesWithin w83.S0 [(0, 24, 32)] && w83.S0.regions == [832]) = true := by
  decide +kernel

theorem w86_ok0 : (keeps w86.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w86.S0.reg .rax == some (.lit 8) && w86.S0.reg .rcx == some (.load 0 648 8) &&
    w86.S0.reg .rsp == some (.ptr 0 32) && w86.S0.reg .r15 == some (.load 0 640 8) &&
    loadSym w86.S0.mem 1 32 8 == .lit 8 && loadSym w86.S0.mem 1 24 8 == .lit 0 && loadSym w86.S0.mem 1 40 8 == .lit 0 &&
    loadSym w86.S0.mem 1 8 8 == .load 0 624 8 && loadSym w86.S0.mem 1 0 8 == .load 0 616 8 &&
    loadSym w86.S0.mem 1 16 8 == .load 0 632 8 && loadSym w86.S0.mem 0 248 8 == .lit 0 &&
    loadSym w86.S0.mem 0 240 8 == .lit 8 && loadSym w86.S0.mem 0 232 8 == .lit 0 &&
    loadSym w86.S0.mem 0 208 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64 (.bin .mul
      .W64 (.load 0 104 8) (.lit 8)) (.lit 8)) && loadSym w86.S0.mem 0 216 8 == .reg .r13 &&
    writesWithin w86.S0 [(0, 208, 224), (0, 232, 256), (1, 0, 48)] && w86.S0.regions == [832, 48]) = true := by
  decide +kernel

theorem w86_ok1 : (keeps w86.S1 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w86.S1.reg .rax == some (.lit 8) && w86.S1.reg .rcx == some (.load 0 648 8) &&
    w86.S1.reg .rdi == some (.reg .r13) && w86.S1.reg .rsp == some (.ptr 0 24) &&
    w86.S1.reg .r15 == some (.load 0 640 8) && loadSym w86.S1.mem 0 24 8 == .retAddr &&
    loadSym w86.S1.mem 1 32 8 == .lit 8 && loadSym w86.S1.mem 1 24 8 == .lit 0 && loadSym w86.S1.mem 1 40 8 == .lit 0 &&
    loadSym w86.S1.mem 1 8 8 == .load 0 624 8 && loadSym w86.S1.mem 1 0 8 == .load 0 616 8 &&
    loadSym w86.S1.mem 1 16 8 == .load 0 632 8 && loadSym w86.S1.mem 0 248 8 == .lit 0 &&
    loadSym w86.S1.mem 0 240 8 == .lit 8 && loadSym w86.S1.mem 0 232 8 == .lit 0 &&
    loadSym w86.S1.mem 0 208 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64 (.bin .mul
      .W64 (.load 0 104 8) (.lit 8)) (.lit 8)) && loadSym w86.S1.mem 0 216 8 == .reg .r13 &&
    writesWithin w86.S1 [(0, 24, 32), (0, 208, 224), (0, 232, 256), (1, 0, 48)] &&
    w86.S1.regions == [832, 48]) = true := by
  decide +kernel

theorem w86_ok2 : (keeps w86.S2 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w86.S2.reg .rax == some (.bin .mul .W64 (.load 0 640 8) (.lit 8)) &&
    w86.S2.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.load 0 640 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 0 640 8) (.lit 8)) (.lit 8))) && w86.S2.reg .rcx == some (.load 0 648 8) &&
    w86.S2.reg .rsp == some (.ptr 0 32) && w86.S2.reg .r14 == some (.lit 0) &&
    w86.S2.reg .r15 == some (.load 0 640 8) && loadSym w86.S2.mem 1 32 8 == .lit 8 &&
    loadSym w86.S2.mem 1 24 8 == .lit 0 && loadSym w86.S2.mem 1 40 8 == .lit 0 &&
    loadSym w86.S2.mem 1 8 8 == .load 0 624 8 && loadSym w86.S2.mem 1 0 8 == .load 0 616 8 &&
    loadSym w86.S2.mem 1 16 8 == .load 0 632 8 && loadSym w86.S2.mem 0 248 8 == .lit 0 &&
    loadSym w86.S2.mem 0 240 8 == .lit 8 && loadSym w86.S2.mem 0 232 8 == .lit 0 &&
    loadSym w86.S2.mem 0 208 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64 (.bin .mul
      .W64 (.load 0 104 8) (.lit 8)) (.lit 8)) && loadSym w86.S2.mem 0 216 8 == .reg .r13 &&
    writesWithin w86.S2 [(0, 208, 224), (0, 232, 256), (1, 0, 48)] && w86.S2.regions == [832, 48]) = true := by
  decide +kernel

theorem w86_ok3 : (csOk w86.S3 && keeps w86.S3 [.rdx, .rsi, .r8, .r9, .r10, .r11] && w86.S3.reg .rax == some (.lit 8) &&
    w86.S3.reg .rcx == some (.load 0 648 8) && w86.S3.reg .rdi == some (.load 0 512 8) &&
    w86.S3.reg .rsp == some (.ptr 0 24) && loadSym w86.S3.mem 0 24 8 == .retAddr &&
    loadSym w86.S3.mem 1 32 8 == .lit 8 && loadSym w86.S3.mem 1 24 8 == .lit 0 && loadSym w86.S3.mem 1 40 8 == .lit 0 &&
    loadSym w86.S3.mem 1 8 8 == .load 0 624 8 && loadSym w86.S3.mem 1 0 8 == .load 0 616 8 &&
    loadSym w86.S3.mem 1 16 8 == .load 0 632 8 && loadSym w86.S3.mem 0 248 8 == .lit 0 &&
    loadSym w86.S3.mem 0 240 8 == .lit 8 && loadSym w86.S3.mem 0 232 8 == .lit 0 &&
    loadSym w86.S3.mem 0 208 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64 (.bin .mul
      .W64 (.load 0 104 8) (.lit 8)) (.lit 8)) && loadSym w86.S3.mem 0 216 8 == .reg .r13 &&
    writesWithin w86.S3 [(0, 24, 32), (0, 208, 224), (0, 232, 256), (1, 0, 48)] &&
    w86.S3.regions == [832, 48]) = true := by
  decide +kernel

theorem w86_ok4 : (keeps w86.S4 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w86.S4.reg .rax == some (.lit 0) && w86.S4.reg .rbx == some (.load 0 624 8) &&
    w86.S4.reg .rcx == some (.load 0 104 8) && w86.S4.reg .rsp == some (.ptr 0 32) &&
    w86.S4.reg .r14 == some (.load 0 632 8) && w86.S4.reg .r15 == some (.lit 0) &&
    loadSym w86.S4.mem 0 248 8 == .lit 0 && loadSym w86.S4.mem 0 240 8 == .lit 8 &&
    loadSym w86.S4.mem 0 232 8 == .lit 0 &&
    loadSym w86.S4.mem 0 208 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64 (.bin .mul
      .W64 (.load 0 104 8) (.lit 8)) (.lit 8)) && loadSym w86.S4.mem 0 216 8 == .reg .r13 &&
    writesWithin w86.S4 [(0, 208, 224), (0, 232, 256)] && w86.S4.regions == [832, 48]) = true := by
  decide +kernel

theorem w86_ok5 : (keeps w86.S5 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r13, .r14] &&
    w86.S5.reg .rax == some (.lit 0) &&
    w86.S5.reg .rbx == some (.bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64
      (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.lit 8))) (.reg .r13)) && w86.S5.reg .rsp == some (.ptr 0 32) &&
    w86.S5.reg .r11 == some (.lit 0) && w86.S5.reg .r15 == some (.reg .rbx) &&
    loadSym w86.S5.mem 0 192 8 == .bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul
      .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.lit 8))) (.reg .r13) && loadSym w86.S5.mem 0 64 8 == .lit 0 &&
    loadSym w86.S5.mem 0 72 8 == .lit 0 &&
    loadSym w86.S5.mem 0 208 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64 (.bin .mul
      .W64 (.load 0 104 8) (.lit 8)) (.lit 8)) &&
    loadSym w86.S5.mem 0 656 8 == .bin .add .W64 (.reg .rbx) (.lit 18446744073709551615) &&
    loadSym w86.S5.mem 0 216 8 == .reg .r13 &&
    writesWithin w86.S5 [(0, 64, 80), (0, 192, 200), (0, 208, 224), (0, 656, 664)] &&
    w86.S5.regions == [832, 48]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksA
