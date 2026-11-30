module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove
public import X86.Code.F.New_call_12
public import X86.Code.F.New_call_14
public import X86.Code.F.New_call_23
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 208 to 251

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksC

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w208` from directive 208, `testl %eax, %eax`. -/
def S208 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w236` from directive 236, `movq %rbx, 216(%rsp)`; regions 1 at `.reg .r12`, 2 at `.reg .r15`. -/
def S236 : SState := (((init [832, 24, 64] [(.r14, .ptr 0 352), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg
    .r12) 1 0).withAlias (.reg .r15) 2 0
/-- Walk `w245` from directive 245, `cmpq $0, 112(%rsp)`; regions 1 at `.reg .r12`, 2 at `.reg .r15`. -/
def S245 : SState := (((init [832, 24, 64] [(.r14, .ptr 0 352), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg
    .r12) 1 0).withAlias (.reg .r15) 2 0
/-- Walk `w251` from directive 251, `jmp .LConstraints_prove_68`; regions 1 at `.reg .r12`, 2 at `.reg .r15`. -/
def S251 : SState := (((init [832, 24, 64] [(.r14, .ptr 0 352), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg
    .r12) 1 0).withAlias (.reg .r15) 2 0

sym_walk w208 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 208
    S208
sym_walk w236 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 236
    S236
sym_walk w245 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 245
    S245
sym_walk w251 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 251
    S251

theorem w208_ok : (csOk w208.S0 && keeps w208.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w208.S0.reg .rsp == some (.ptr 0 32) && w208.S0.mem == [] && w208.S0.regions == [832] && csOk w208.S1 &&
    keeps w208.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w208.S1.reg .rax == some (.reg .rbx) &&
    w208.S1.reg .rcx == some (.load 0 352 8) && w208.S1.reg .rsp == some (.ptr 0 32) && w208.S1.mem == [] &&
    w208.S1.regions == [832] && keeps w208.S2 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w208.S2.reg .rax == some (.ptr 0 528) && w208.S2.reg .rcx == some (.load 0 352 8) &&
    w208.S2.reg .rdx == some (.ptr 0 352) &&
w208.S2.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_23.sym)) &&
    w208.S2.reg .rdi == some (.reg .rbx) &&
    w208.S2.reg .rsp == some (.ptr 0 24) &&
    w208.S2.reg .r14 == some (.ptr 0 352) && loadSym w208.S2.mem 0 24 8 == .retAddr &&
    loadSym w208.S2.mem 0 392 8 == .load 0 352 8 && loadSym w208.S2.mem 0 136 8 == .load 0 352 8 &&
    loadSym w208.S2.mem 0 384 8 == .reg .r15 && loadSym w208.S2.mem 0 376 8 == .ptr 0 528 &&
    loadSym w208.S2.mem 0 368 8 == .reg .r14 && loadSym w208.S2.mem 0 360 8 == .reg .r13 &&
    loadSym w208.S2.mem 0 352 8 == .ptr 0 552 && loadSym w208.S2.mem 0 240 8 == .load 0 352 8 &&
    loadSym w208.S2.mem 0 232 8 == .reg .rbx && loadSym w208.S2.mem 0 144 8 == .reg .rbx &&
    writesWithin w208.S2 [(0, 24, 32), (0, 136, 152), (0, 232, 248), (0, 352, 400)] &&
    w208.S2.regions == [832]) = true := by
  decide +kernel

theorem w236_ok0 : (keeps w236.S0 [.rsi, .rdi, .rbp, .r11, .r12, .r15] &&
    w236.S0.reg .rax == some (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) (.load
      0 320 8)) && w236.S0.reg .rbx == some (.bin .or .W64 (.load 0 168 8) (.load 0 176 8)) &&
    w236.S0.reg .rcx == some (.bin .sub .W64 (.reg .rbx) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8)
      (.lit 2)) (.lit 1)) (.load 0 320 8))) && w236.S0.reg .rsp == some (.ptr 0 32) &&
    w236.S0.reg .r8 == some (.load 0 320 8) && w236.S0.reg .r9 == some (.load 0 88 8) &&
    w236.S0.reg .r10 == some (.load 0 184 8) && w236.S0.reg .r13 == some (.load 0 176 8) &&
    w236.S0.reg .r14 == some (.ptr 0 352) && loadSym w236.S0.mem 0 728 8 == .load 0 152 8 &&
    loadSym w236.S0.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1) &&
    loadSym w236.S0.mem 0 680 8 == .bin .or .W64 (.load 0 168 8) (.load 0 176 8) &&
    loadSym w236.S0.mem 0 136 8 == .load 2 56 8 && loadSym w236.S0.mem 0 144 8 == .load 2 48 8 &&
    loadSym w236.S0.mem 1 8 8 == .load 0 240 8 && loadSym w236.S0.mem 1 0 8 == .load 0 232 8 &&
    loadSym w236.S0.mem 1 16 8 == .reg .rbx && loadSym w236.S0.mem 0 360 8 == .load 0 240 8 &&
    loadSym w236.S0.mem 0 352 8 == .load 0 232 8 && loadSym w236.S0.mem 0 368 8 == .reg .rbx &&
    loadSym w236.S0.mem 0 248 8 == .reg .rbx &&
    writesWithin w236.S0 [(0, 84, 86), (0, 136, 152), (0, 248, 256), (0, 352, 376), (0, 680, 688), (0, 720, 736), (1,
      0, 24)] && w236.S0.regions == [832, 24, 64]) = true := by
  decide +kernel

theorem w236_ok1 : (keeps w236.S1 [.rbp, .r11, .r12] && w236.S1.reg .rax == some (.ptr 0 528) &&
    w236.S1.reg .rbx == some (.lit 8) && w236.S1.reg .rcx == some (.lit 8) && w236.S1.reg .rdx == some (.ptr 0 352) &&
    w236.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_14.sym)) &&
    w236.S1.reg .rdi == some (.load 0 696 8) && w236.S1.reg .rsp == some (.ptr 0 24) &&
    w236.S1.reg .r8 == some (.load 0 320 8) && w236.S1.reg .r9 == some (.load 0 88 8) &&
    w236.S1.reg .r10 == some (.load 0 184 8) && w236.S1.reg .r13 == some (.load 0 176 8) &&
    w236.S1.reg .r14 == some (.ptr 0 352) && w236.S1.reg .r15 == some (.load 0 696 8) &&
    loadSym w236.S1.mem 0 24 8 == .retAddr && loadSym w236.S1.mem 0 384 8 == .lit 8 &&
    loadSym w236.S1.mem 0 376 8 == .ptr 0 528 && loadSym w236.S1.mem 0 368 8 == .ptr 0 760 &&
    loadSym w236.S1.mem 0 360 8 == .ptr 0 752 && loadSym w236.S1.mem 0 352 8 == .ptr 0 87 &&
    loadSym w236.S1.mem 0 88 8 == .lit 0 && loadSym w236.S1.mem 0 760 8 == .load 0 696 8 &&
    loadSym w236.S1.mem 0 752 8 == .load 0 96 8 && loadSym w236.S1.mem 0 544 8 == .ptr 0 232 &&
    loadSym w236.S1.mem 0 536 8 == .ptr 0 736 && loadSym w236.S1.mem 0 528 8 == .ptr 0 744 &&
    loadSym w236.S1.mem 0 744 8 == .load 0 704 8 && loadSym w236.S1.mem 0 736 8 == .load 0 320 8 &&
    loadSym w236.S1.mem 0 296 8 == .ptr 0 84 && loadSym w236.S1.mem 0 288 8 == .ptr 0 728 &&
    loadSym w236.S1.mem 0 280 8 == .load 0 184 8 && loadSym w236.S1.mem 0 272 8 == .load 0 88 8 &&
    loadSym w236.S1.mem 0 264 8 == .bin .sub .W64 (.reg .rbx) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2
      40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) &&
    loadSym w236.S1.mem 0 256 8 == .bin .add .W64 (.load 0 240 8) (.bin .shl .W64 (.bin .mul .W64 (.bin .add .W64 (.bin
      .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) (.lit 7)) &&
    loadSym w236.S1.mem 0 248 8 == .bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1))
      (.load 0 320 8) && loadSym w236.S1.mem 0 240 8 == .load 0 240 8 && loadSym w236.S1.mem 0 232 8 == .ptr 0 720 &&
    loadSym w236.S1.mem 0 728 8 == .load 0 152 8 &&
    loadSym w236.S1.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1) &&
    loadSym w236.S1.mem 0 680 8 == .bin .or .W64 (.load 0 168 8) (.load 0 176 8) &&
    loadSym w236.S1.mem 0 136 8 == .load 2 56 8 && loadSym w236.S1.mem 0 144 8 == .load 2 48 8 &&
    loadSym w236.S1.mem 1 8 8 == .load 0 240 8 && loadSym w236.S1.mem 1 0 8 == .load 0 232 8 &&
    loadSym w236.S1.mem 1 16 8 == .reg .rbx &&
    writesWithin w236.S1 [(0, 24, 32), (0, 84, 86), (0, 88, 96), (0, 136, 152), (0, 232, 304), (0, 352, 392), (0, 528,
      552), (0, 680, 688), (0, 720, 768), (1, 0, 24)] && w236.S1.regions == [832, 24, 64]) = true := by
  decide +kernel

theorem w236_ok2 : (keeps w236.S2 [.rbp, .r11, .r12] && w236.S2.reg .rax == some (.load 0 96 8) &&
    w236.S2.reg .rbx == some (.ptr 0 352) &&
    w236.S2.reg .rcx == some (.bin .sub .W64 (.reg .rbx) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8)
      (.lit 2)) (.lit 1)) (.load 0 320 8))) && w236.S2.reg .rdx == some (.load 0 240 8) &&
    w236.S2.reg .rsi == some (.lit 8) && w236.S2.reg .rdi == some (.load 0 120 8) &&
    w236.S2.reg .rsp == some (.ptr 0 24) && w236.S2.reg .r8 == some (.load 0 320 8) &&
    w236.S2.reg .r9 == some (.load 0 88 8) && w236.S2.reg .r10 == some (.load 0 184 8) &&
    w236.S2.reg .r13 == some (.load 0 176 8) && w236.S2.reg .r14 == some (.ptr 0 352) &&
    w236.S2.reg .r15 == some (.load 0 696 8) && loadSym w236.S2.mem 0 24 8 == .retAddr &&
    loadSym w236.S2.mem 0 760 8 == .load 0 696 8 && loadSym w236.S2.mem 0 752 8 == .load 0 96 8 &&
    loadSym w236.S2.mem 0 544 8 == .ptr 0 232 && loadSym w236.S2.mem 0 536 8 == .ptr 0 736 &&
    loadSym w236.S2.mem 0 528 8 == .ptr 0 744 && loadSym w236.S2.mem 0 744 8 == .load 0 704 8 &&
    loadSym w236.S2.mem 0 736 8 == .load 0 320 8 && loadSym w236.S2.mem 0 296 8 == .ptr 0 84 &&
    loadSym w236.S2.mem 0 288 8 == .ptr 0 728 && loadSym w236.S2.mem 0 280 8 == .load 0 184 8 &&
    loadSym w236.S2.mem 0 272 8 == .load 0 88 8 &&
    loadSym w236.S2.mem 0 264 8 == .bin .sub .W64 (.reg .rbx) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2
      40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) &&
    loadSym w236.S2.mem 0 256 8 == .bin .add .W64 (.load 0 240 8) (.bin .shl .W64 (.bin .mul .W64 (.bin .add .W64 (.bin
      .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) (.lit 7)) &&
    loadSym w236.S2.mem 0 248 8 == .bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1))
      (.load 0 320 8) && loadSym w236.S2.mem 0 240 8 == .load 0 240 8 && loadSym w236.S2.mem 0 232 8 == .ptr 0 720 &&
    loadSym w236.S2.mem 0 728 8 == .load 0 152 8 &&
    loadSym w236.S2.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1) &&
    loadSym w236.S2.mem 0 680 8 == .bin .or .W64 (.load 0 168 8) (.load 0 176 8) &&
    loadSym w236.S2.mem 0 136 8 == .load 2 56 8 && loadSym w236.S2.mem 0 144 8 == .load 2 48 8 &&
    loadSym w236.S2.mem 1 8 8 == .load 0 240 8 && loadSym w236.S2.mem 1 0 8 == .load 0 232 8 &&
    loadSym w236.S2.mem 1 16 8 == .reg .rbx && loadSym w236.S2.mem 0 360 8 == .load 0 240 8 &&
    loadSym w236.S2.mem 0 352 8 == .load 0 232 8 && loadSym w236.S2.mem 0 368 8 == .reg .rbx &&
    writesWithin w236.S2 [(0, 24, 32), (0, 84, 86), (0, 136, 152), (0, 232, 304), (0, 352, 376), (0, 528, 552), (0,
      680, 688), (0, 720, 768), (1, 0, 24)] && w236.S2.regions == [832, 24, 64]) = true := by
  decide +kernel

theorem w236_ok3 : (keeps w236.S3 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w236.S3.reg .rax == some (.load 2 40 8) && w236.S3.reg .rcx == some (.load 0 304 8) &&
    w236.S3.reg .rdx == some (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) &&
    w236.S3.reg .rsi == some (.ptr 0 232) && w236.S3.reg .rdi == some (.ptr 0 352) &&
    w236.S3.reg .rsp == some (.ptr 0 24) && w236.S3.reg .r14 == some (.ptr 0 352) &&
    loadSym w236.S3.mem 0 24 8 == .retAddr && loadSym w236.S3.mem 0 248 8 == .reg .rbx &&
    writesWithin w236.S3 [(0, 24, 32), (0, 248, 256)] && w236.S3.regions == [832, 24, 64]) = true := by
  decide +kernel

theorem w245_ok0 : (keeps w245.S0 [.rsi, .rdi, .rbp, .r11, .r12, .r15] &&
    w245.S0.reg .rax == some (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) (.load
      0 320 8)) && w245.S0.reg .rbx == some (.bin .or .W64 (.load 0 168 8) (.load 0 176 8)) &&
    w245.S0.reg .rcx == some (.bin .sub .W64 (.load 0 368 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2
      40 8) (.lit 2)) (.lit 1)) (.load 0 320 8))) && w245.S0.reg .rsp == some (.ptr 0 32) &&
    w245.S0.reg .r8 == some (.load 0 320 8) && w245.S0.reg .r9 == some (.load 0 88 8) &&
    w245.S0.reg .r10 == some (.load 0 184 8) && w245.S0.reg .r13 == some (.load 0 176 8) &&
    w245.S0.reg .r14 == some (.ptr 0 352) && loadSym w245.S0.mem 0 728 8 == .load 0 152 8 &&
    loadSym w245.S0.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1) &&
    loadSym w245.S0.mem 0 680 8 == .bin .or .W64 (.load 0 168 8) (.load 0 176 8) &&
    loadSym w245.S0.mem 0 136 8 == .load 2 56 8 && loadSym w245.S0.mem 0 144 8 == .load 2 48 8 &&
    loadSym w245.S0.mem 1 8 8 == .load 0 360 8 && loadSym w245.S0.mem 1 0 8 == .load 0 352 8 &&
    loadSym w245.S0.mem 1 16 8 == .load 0 368 8 &&
    writesWithin w245.S0 [(0, 84, 86), (0, 136, 152), (0, 680, 688), (0, 720, 736), (1, 0, 24)] &&
    w245.S0.regions == [832, 24, 64]) = true := by
  decide +kernel

theorem w245_ok1 : (keeps w245.S1 [.rbp, .r11, .r12] && w245.S1.reg .rax == some (.ptr 0 528) &&
    w245.S1.reg .rbx == some (.lit 8) && w245.S1.reg .rcx == some (.lit 8) && w245.S1.reg .rdx == some (.ptr 0 352) &&
    w245.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_14.sym)) &&
    w245.S1.reg .rdi == some (.load 0 696 8) && w245.S1.reg .rsp == some (.ptr 0 24) &&
    w245.S1.reg .r8 == some (.load 0 320 8) && w245.S1.reg .r9 == some (.load 0 88 8) &&
    w245.S1.reg .r10 == some (.load 0 184 8) && w245.S1.reg .r13 == some (.load 0 176 8) &&
    w245.S1.reg .r14 == some (.ptr 0 352) && w245.S1.reg .r15 == some (.load 0 696 8) &&
    loadSym w245.S1.mem 0 24 8 == .retAddr && loadSym w245.S1.mem 0 384 8 == .lit 8 &&
    loadSym w245.S1.mem 0 376 8 == .ptr 0 528 && loadSym w245.S1.mem 0 368 8 == .ptr 0 760 &&
    loadSym w245.S1.mem 0 360 8 == .ptr 0 752 && loadSym w245.S1.mem 0 352 8 == .ptr 0 87 &&
    loadSym w245.S1.mem 0 88 8 == .lit 0 && loadSym w245.S1.mem 0 760 8 == .load 0 696 8 &&
    loadSym w245.S1.mem 0 752 8 == .load 0 96 8 && loadSym w245.S1.mem 0 544 8 == .ptr 0 232 &&
    loadSym w245.S1.mem 0 536 8 == .ptr 0 736 && loadSym w245.S1.mem 0 528 8 == .ptr 0 744 &&
    loadSym w245.S1.mem 0 744 8 == .load 0 704 8 && loadSym w245.S1.mem 0 736 8 == .load 0 320 8 &&
    loadSym w245.S1.mem 0 296 8 == .ptr 0 84 && loadSym w245.S1.mem 0 288 8 == .ptr 0 728 &&
    loadSym w245.S1.mem 0 280 8 == .load 0 184 8 && loadSym w245.S1.mem 0 272 8 == .load 0 88 8 &&
    loadSym w245.S1.mem 0 264 8 == .bin .sub .W64 (.load 0 368 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64
      (.load 2 40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) &&
    loadSym w245.S1.mem 0 256 8 == .bin .add .W64 (.load 0 360 8) (.bin .shl .W64 (.bin .mul .W64 (.bin .add .W64 (.bin
      .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) (.lit 7)) &&
    loadSym w245.S1.mem 0 248 8 == .bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1))
      (.load 0 320 8) && loadSym w245.S1.mem 0 240 8 == .load 0 360 8 && loadSym w245.S1.mem 0 232 8 == .ptr 0 720 &&
    loadSym w245.S1.mem 0 728 8 == .load 0 152 8 &&
    loadSym w245.S1.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1) &&
    loadSym w245.S1.mem 0 680 8 == .bin .or .W64 (.load 0 168 8) (.load 0 176 8) &&
    loadSym w245.S1.mem 0 136 8 == .load 2 56 8 && loadSym w245.S1.mem 0 144 8 == .load 2 48 8 &&
    loadSym w245.S1.mem 1 8 8 == .load 0 360 8 && loadSym w245.S1.mem 1 0 8 == .load 0 352 8 &&
    loadSym w245.S1.mem 1 16 8 == .load 0 368 8 &&
    writesWithin w245.S1 [(0, 24, 32), (0, 84, 86), (0, 88, 96), (0, 136, 152), (0, 232, 304), (0, 352, 392), (0, 528,
      552), (0, 680, 688), (0, 720, 768), (1, 0, 24)] && w245.S1.regions == [832, 24, 64]) = true := by
  decide +kernel

theorem w245_ok2 : (keeps w245.S2 [.rbp, .r11, .r12] && w245.S2.reg .rax == some (.load 0 96 8) &&
    w245.S2.reg .rbx == some (.ptr 0 352) &&
    w245.S2.reg .rcx == some (.bin .sub .W64 (.load 0 368 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2
      40 8) (.lit 2)) (.lit 1)) (.load 0 320 8))) && w245.S2.reg .rdx == some (.load 0 360 8) &&
    w245.S2.reg .rsi == some (.lit 8) && w245.S2.reg .rdi == some (.load 0 120 8) &&
    w245.S2.reg .rsp == some (.ptr 0 24) && w245.S2.reg .r8 == some (.load 0 320 8) &&
    w245.S2.reg .r9 == some (.load 0 88 8) && w245.S2.reg .r10 == some (.load 0 184 8) &&
    w245.S2.reg .r13 == some (.load 0 176 8) && w245.S2.reg .r14 == some (.ptr 0 352) &&
    w245.S2.reg .r15 == some (.load 0 696 8) && loadSym w245.S2.mem 0 24 8 == .retAddr &&
    loadSym w245.S2.mem 0 760 8 == .load 0 696 8 && loadSym w245.S2.mem 0 752 8 == .load 0 96 8 &&
    loadSym w245.S2.mem 0 544 8 == .ptr 0 232 && loadSym w245.S2.mem 0 536 8 == .ptr 0 736 &&
    loadSym w245.S2.mem 0 528 8 == .ptr 0 744 && loadSym w245.S2.mem 0 744 8 == .load 0 704 8 &&
    loadSym w245.S2.mem 0 736 8 == .load 0 320 8 && loadSym w245.S2.mem 0 296 8 == .ptr 0 84 &&
    loadSym w245.S2.mem 0 288 8 == .ptr 0 728 && loadSym w245.S2.mem 0 280 8 == .load 0 184 8 &&
    loadSym w245.S2.mem 0 272 8 == .load 0 88 8 &&
    loadSym w245.S2.mem 0 264 8 == .bin .sub .W64 (.load 0 368 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64
      (.load 2 40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) &&
    loadSym w245.S2.mem 0 256 8 == .bin .add .W64 (.load 0 360 8) (.bin .shl .W64 (.bin .mul .W64 (.bin .add .W64 (.bin
      .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) (.lit 7)) &&
    loadSym w245.S2.mem 0 248 8 == .bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1))
      (.load 0 320 8) && loadSym w245.S2.mem 0 240 8 == .load 0 360 8 && loadSym w245.S2.mem 0 232 8 == .ptr 0 720 &&
    loadSym w245.S2.mem 0 728 8 == .load 0 152 8 &&
    loadSym w245.S2.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1) &&
    loadSym w245.S2.mem 0 680 8 == .bin .or .W64 (.load 0 168 8) (.load 0 176 8) &&
    loadSym w245.S2.mem 0 136 8 == .load 2 56 8 && loadSym w245.S2.mem 0 144 8 == .load 2 48 8 &&
    loadSym w245.S2.mem 1 8 8 == .load 0 360 8 && loadSym w245.S2.mem 1 0 8 == .load 0 352 8 &&
    loadSym w245.S2.mem 1 16 8 == .load 0 368 8 &&
    writesWithin w245.S2 [(0, 24, 32), (0, 84, 86), (0, 136, 152), (0, 232, 304), (0, 528, 552), (0, 680, 688), (0,
      720, 768), (1, 0, 24)] && w245.S2.regions == [832, 24, 64]) = true := by
  decide +kernel

theorem w245_ok3 : (keeps w245.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w245.S3.reg .rbx == some (.load 0 168 8) && w245.S3.reg .rdi == some (.load 0 136 8) &&
    w245.S3.reg .rsp == some (.ptr 0 24) && w245.S3.reg .r13 == some (.load 0 176 8) &&
    w245.S3.reg .r14 == some (.ptr 0 352) && loadSym w245.S3.mem 0 24 8 == .retAddr &&
    writesWithin w245.S3 [(0, 24, 32)] && w245.S3.regions == [832, 24, 64]) = true := by
  decide +kernel

theorem w251_ok0 : (keeps w251.S0 [.rsi, .rdi, .rbp, .r11, .r12, .r13, .r15] &&
    w251.S0.reg .rax == some (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) (.load
      0 320 8)) && w251.S0.reg .rbx == some (.bin .or .W64 (.reg .rbx) (.reg .r13)) &&
    w251.S0.reg .rcx == some (.bin .sub .W64 (.load 0 368 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2
      40 8) (.lit 2)) (.lit 1)) (.load 0 320 8))) && w251.S0.reg .rsp == some (.ptr 0 32) &&
    w251.S0.reg .r8 == some (.load 0 320 8) && w251.S0.reg .r9 == some (.load 0 88 8) &&
    w251.S0.reg .r10 == some (.load 0 184 8) && w251.S0.reg .r14 == some (.ptr 0 352) &&
    loadSym w251.S0.mem 0 728 8 == .load 0 152 8 &&
    loadSym w251.S0.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1) &&
    loadSym w251.S0.mem 0 680 8 == .bin .or .W64 (.reg .rbx) (.reg .r13) &&
    loadSym w251.S0.mem 0 136 8 == .load 2 56 8 && loadSym w251.S0.mem 0 144 8 == .load 2 48 8 &&
    loadSym w251.S0.mem 1 8 8 == .load 0 360 8 && loadSym w251.S0.mem 1 0 8 == .load 0 352 8 &&
    loadSym w251.S0.mem 1 16 8 == .load 0 368 8 &&
    writesWithin w251.S0 [(0, 84, 86), (0, 136, 152), (0, 680, 688), (0, 720, 736), (1, 0, 24)] &&
    w251.S0.regions == [832, 24, 64]) = true := by
  decide +kernel

theorem w251_ok1 : (keeps w251.S1 [.rbp, .r11, .r12, .r13] && w251.S1.reg .rax == some (.ptr 0 528) &&
    w251.S1.reg .rbx == some (.lit 8) && w251.S1.reg .rcx == some (.lit 8) && w251.S1.reg .rdx == some (.ptr 0 352) &&
    w251.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_14.sym)) &&
    w251.S1.reg .rdi == some (.load 0 696 8) && w251.S1.reg .rsp == some (.ptr 0 24) &&
    w251.S1.reg .r8 == some (.load 0 320 8) && w251.S1.reg .r9 == some (.load 0 88 8) &&
    w251.S1.reg .r10 == some (.load 0 184 8) && w251.S1.reg .r14 == some (.ptr 0 352) &&
    w251.S1.reg .r15 == some (.load 0 696 8) && loadSym w251.S1.mem 0 24 8 == .retAddr &&
    loadSym w251.S1.mem 0 384 8 == .lit 8 && loadSym w251.S1.mem 0 376 8 == .ptr 0 528 &&
    loadSym w251.S1.mem 0 368 8 == .ptr 0 760 && loadSym w251.S1.mem 0 360 8 == .ptr 0 752 &&
    loadSym w251.S1.mem 0 352 8 == .ptr 0 87 && loadSym w251.S1.mem 0 88 8 == .lit 0 &&
    loadSym w251.S1.mem 0 760 8 == .load 0 696 8 && loadSym w251.S1.mem 0 752 8 == .load 0 96 8 &&
    loadSym w251.S1.mem 0 544 8 == .ptr 0 232 && loadSym w251.S1.mem 0 536 8 == .ptr 0 736 &&
    loadSym w251.S1.mem 0 528 8 == .ptr 0 744 && loadSym w251.S1.mem 0 744 8 == .load 0 704 8 &&
    loadSym w251.S1.mem 0 736 8 == .load 0 320 8 && loadSym w251.S1.mem 0 296 8 == .ptr 0 84 &&
    loadSym w251.S1.mem 0 288 8 == .ptr 0 728 && loadSym w251.S1.mem 0 280 8 == .load 0 184 8 &&
    loadSym w251.S1.mem 0 272 8 == .load 0 88 8 &&
    loadSym w251.S1.mem 0 264 8 == .bin .sub .W64 (.load 0 368 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64
      (.load 2 40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) &&
    loadSym w251.S1.mem 0 256 8 == .bin .add .W64 (.load 0 360 8) (.bin .shl .W64 (.bin .mul .W64 (.bin .add .W64 (.bin
      .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) (.lit 7)) &&
    loadSym w251.S1.mem 0 248 8 == .bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1))
      (.load 0 320 8) && loadSym w251.S1.mem 0 240 8 == .load 0 360 8 && loadSym w251.S1.mem 0 232 8 == .ptr 0 720 &&
    loadSym w251.S1.mem 0 728 8 == .load 0 152 8 &&
    loadSym w251.S1.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1) &&
    loadSym w251.S1.mem 0 680 8 == .bin .or .W64 (.reg .rbx) (.reg .r13) &&
    loadSym w251.S1.mem 0 136 8 == .load 2 56 8 && loadSym w251.S1.mem 0 144 8 == .load 2 48 8 &&
    loadSym w251.S1.mem 1 8 8 == .load 0 360 8 && loadSym w251.S1.mem 1 0 8 == .load 0 352 8 &&
    loadSym w251.S1.mem 1 16 8 == .load 0 368 8 &&
    writesWithin w251.S1 [(0, 24, 32), (0, 84, 86), (0, 88, 96), (0, 136, 152), (0, 232, 304), (0, 352, 392), (0, 528,
      552), (0, 680, 688), (0, 720, 768), (1, 0, 24)] && w251.S1.regions == [832, 24, 64]) = true := by
  decide +kernel

theorem w251_ok2 : (keeps w251.S2 [.rbp, .r11, .r12, .r13] && w251.S2.reg .rax == some (.load 0 96 8) &&
    w251.S2.reg .rbx == some (.ptr 0 352) &&
    w251.S2.reg .rcx == some (.bin .sub .W64 (.load 0 368 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2
      40 8) (.lit 2)) (.lit 1)) (.load 0 320 8))) && w251.S2.reg .rdx == some (.load 0 360 8) &&
    w251.S2.reg .rsi == some (.lit 8) && w251.S2.reg .rdi == some (.load 0 120 8) &&
    w251.S2.reg .rsp == some (.ptr 0 24) && w251.S2.reg .r8 == some (.load 0 320 8) &&
    w251.S2.reg .r9 == some (.load 0 88 8) && w251.S2.reg .r10 == some (.load 0 184 8) &&
    w251.S2.reg .r14 == some (.ptr 0 352) && w251.S2.reg .r15 == some (.load 0 696 8) &&
    loadSym w251.S2.mem 0 24 8 == .retAddr && loadSym w251.S2.mem 0 760 8 == .load 0 696 8 &&
    loadSym w251.S2.mem 0 752 8 == .load 0 96 8 && loadSym w251.S2.mem 0 544 8 == .ptr 0 232 &&
    loadSym w251.S2.mem 0 536 8 == .ptr 0 736 && loadSym w251.S2.mem 0 528 8 == .ptr 0 744 &&
    loadSym w251.S2.mem 0 744 8 == .load 0 704 8 && loadSym w251.S2.mem 0 736 8 == .load 0 320 8 &&
    loadSym w251.S2.mem 0 296 8 == .ptr 0 84 && loadSym w251.S2.mem 0 288 8 == .ptr 0 728 &&
    loadSym w251.S2.mem 0 280 8 == .load 0 184 8 && loadSym w251.S2.mem 0 272 8 == .load 0 88 8 &&
    loadSym w251.S2.mem 0 264 8 == .bin .sub .W64 (.load 0 368 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64
      (.load 2 40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) &&
    loadSym w251.S2.mem 0 256 8 == .bin .add .W64 (.load 0 360 8) (.bin .shl .W64 (.bin .mul .W64 (.bin .add .W64 (.bin
      .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) (.load 0 320 8)) (.lit 7)) &&
    loadSym w251.S2.mem 0 248 8 == .bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1))
      (.load 0 320 8) && loadSym w251.S2.mem 0 240 8 == .load 0 360 8 && loadSym w251.S2.mem 0 232 8 == .ptr 0 720 &&
    loadSym w251.S2.mem 0 728 8 == .load 0 152 8 &&
    loadSym w251.S2.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1) &&
    loadSym w251.S2.mem 0 680 8 == .bin .or .W64 (.reg .rbx) (.reg .r13) &&
    loadSym w251.S2.mem 0 136 8 == .load 2 56 8 && loadSym w251.S2.mem 0 144 8 == .load 2 48 8 &&
    loadSym w251.S2.mem 1 8 8 == .load 0 360 8 && loadSym w251.S2.mem 1 0 8 == .load 0 352 8 &&
    loadSym w251.S2.mem 1 16 8 == .load 0 368 8 &&
    writesWithin w251.S2 [(0, 24, 32), (0, 84, 86), (0, 136, 152), (0, 232, 304), (0, 528, 552), (0, 680, 688), (0,
      720, 768), (1, 0, 24)] && w251.S2.regions == [832, 24, 64]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksC
