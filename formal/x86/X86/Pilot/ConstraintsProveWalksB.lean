module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove
public import X86.Code.F.New_call_12
public import X86.Code.F.New_call_14
public import X86.Code.F.New_call_23
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 102 to 159

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksB

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w102` from directive 102, `.LConstraints_prove_30:`. -/
def S102 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w156` from directive 156, `.LConstraints_prove_31:`. -/
def S156 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w159` from directive 159, `.LConstraints_prove_32:`; regions 1 at `.reg .r13`, 2 at `.load 0 56 8`, 3 at
`.load 1 24 8`. -/
def S159 : SState := ((((init [832, 56, 16, 64] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1
    0).withAlias (.load 0 56 8) 2 0).withAlias (.load 1 24 8) 3 0

sym_walk w102 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 102
    S102
sym_walk w156 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 156
    S156
sym_walk w159 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 159
    S159

theorem w102_ok : (keeps w102.S0 [.rbx, .rbp, .r9, .r10, .r11, .r12, .r13] && w102.S0.reg .rax == some (.lit 0) &&
    w102.S0.reg .rsi == some (.lit 1) &&
w102.S0.reg .rdi == some (.ite (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.reg .r15) (.lit 1)))
      (.lit 63)) (.lit 3)) (.lit 1) (.lit 8)) && w102.S0.reg .rsp == some (.ptr 0 32) &&
    w102.S0.reg .r14 == some (.lit 0) && w102.S0.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) &&
    loadSym w102.S0.mem 0 160 8 == .reg .r11 && loadSym w102.S0.mem 0 224 8 == .bin .sub .W64 (.reg .r15) (.lit 1) &&
    loadSym w102.S0.mem 0 328 8 == .lit 0 && loadSym w102.S0.mem 0 48 8 == .lit 0 &&
loadSym w102.S0.mem 0 152 8 == .ite (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.reg .r15) (.lit
      1))) (.lit 63)) (.lit 3)) (.lit 1) (.lit 8) &&
loadSym w102.S0.mem 0 304 8 == .bin .shl .W64 (.lit 2) (.bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.reg .r15)
      (.lit 1))) (.lit 63)) &&
loadSym w102.S0.mem 0 56 8 == .bin .add .W64 (.bin .shl .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 4)) (.load 0
      312 8) && loadSym w102.S0.mem 0 712 8 == .bin .shl .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 4) &&
    loadSym w102.S0.mem 0 128 8 == .reg .rax &&
writesWithin w102.S0 [(0, 48, 64), (0, 96, 104), (0, 120, 136), (0, 152, 168), (0, 224, 232), (0, 304, 312), (0, 328,
      336), (0, 664, 672), (0, 696, 720)] && w102.S0.regions == [832]) = true := by
  decide +kernel

theorem w156_ok : (csOk w156.S0 && keeps w156.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w156.S0.reg .rsp == some (.ptr 0 32) && loadSym w156.S0.mem 0 768 8 == .reg .r14 &&
    loadSym w156.S0.mem 0 336 8 == .reg .rax && writesWithin w156.S0 [(0, 336, 344), (0, 768, 776)] &&
    w156.S0.regions == [832]) = true := by
  decide +kernel

theorem w159_ok0 : (csOk w159.S0 && keeps w159.S0 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w159.S0.reg .rax == some (.bin .shr .W64 (.load 0 520 8) (.lit 1)) && w159.S0.reg .rcx == some (.load 0 520 8) &&
    w159.S0.reg .rsp == some (.ptr 0 32) && w159.S0.mem == [] && w159.S0.regions == [832, 56, 16, 64]) = true := by
  decide +kernel

theorem w159_ok1 : (csOk w159.S1 && keeps w159.S1 [.r9, .r10, .r11] &&
    w159.S1.reg .rax == some (.bin .shr .W64 (.load 0 520 8) (.lit 1)) && w159.S1.reg .rcx == some (.load 0 520 8) &&
    w159.S1.reg .rsi == some (.bin .add .W64 (.lit 8) (.load 0 512 8)) &&
    w159.S1.reg .rdi == some (.bin .add .W64 (.lit 8) (.bin .add .W64 (.load 0 512 8) (.bin .shl .W64 (.bin .shr .W64
      (.load 0 520 8) (.lit 1)) (.lit 4)))) && w159.S1.reg .rsp == some (.ptr 0 32) &&
    w159.S1.reg .r8 == some (.lit 0) && w159.S1.mem == [] && w159.S1.regions == [832, 56, 16, 64]) = true := by
  decide +kernel

theorem w159_ok2 : (keeps w159.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w159.S2.reg .rsp == some (.ptr 0 32) && w159.S2.reg .r12 == some (.reg .r13) &&
    w159.S2.reg .r13 == some (.bin .add .W64 (.lit 72) (.reg .r13)) && w159.S2.mem == [] &&
    w159.S2.regions == [832, 56, 16, 64]) = true := by
  decide +kernel

theorem w159_ok3 : (keeps w159.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w159.S3.reg .rsp == some (.ptr 0 32) && w159.S3.reg .r12 == some (.reg .r13) &&
    w159.S3.reg .r13 == some (.bin .add .W64 (.lit 72) (.reg .r13)) && w159.S3.mem == [] &&
    w159.S3.regions == [832, 56, 16, 64]) = true := by
  decide +kernel

theorem w159_ok4 : (keeps w159.S4 [.rsi, .rdi, .rbp, .r8, .r11, .r14] &&
    w159.S4.reg .rax == some (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1)) (.reg
      .r8)) && w159.S4.reg .rbx == some (.bin .or .W64 (.load 2 8 8) (.load 2 0 8)) &&
    w159.S4.reg .rcx == some (.bin .sub .W64 (.load 1 16 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 3 40
      8) (.lit 2)) (.lit 1)) (.reg .r8))) && w159.S4.reg .rsp == some (.ptr 0 32) &&
    w159.S4.reg .r9 == some (.load 0 512 8) && w159.S4.reg .r10 == some (.load 0 520 8) &&
    w159.S4.reg .r12 == some (.reg .r13) && w159.S4.reg .r13 == some (.load 2 0 8) &&
    w159.S4.reg .r15 == some (.load 1 24 8) && loadSym w159.S4.mem 0 728 8 == .load 0 152 8 &&
    loadSym w159.S4.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1) &&
    loadSym w159.S4.mem 0 680 8 == .bin .or .W64 (.load 2 8 8) (.load 2 0 8) &&
    loadSym w159.S4.mem 0 136 8 == .load 3 56 8 && loadSym w159.S4.mem 0 144 8 == .load 3 48 8 &&
    loadSym w159.S4.mem 0 112 8 == .load 1 0 8 && loadSym w159.S4.mem 0 168 8 == .load 2 8 8 &&
    loadSym w159.S4.mem 0 176 8 == .load 2 0 8 && loadSym w159.S4.mem 0 320 8 == .reg .r8 &&
    loadSym w159.S4.mem 0 688 8 == .bin .add .W64 (.lit 72) (.reg .r13) &&
    writesWithin w159.S4 [(0, 84, 86), (0, 112, 120), (0, 136, 152), (0, 168, 184), (0, 320, 328), (0, 680, 696), (0,
      720, 736)] && w159.S4.regions == [832, 56, 16, 64]) = true := by
  decide +kernel

theorem w159_ok5 : (keeps w159.S5 [.rbp, .r8, .r11, .r14] && w159.S5.reg .rax == some (.ptr 0 528) &&
    w159.S5.reg .rbx == some (.lit 8) && w159.S5.reg .rcx == some (.lit 8) && w159.S5.reg .rdx == some (.ptr 0 352) &&
    w159.S5.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_14.sym)) &&
    w159.S5.reg .rdi == some (.load 0 696 8) && w159.S5.reg .rsp == some (.ptr 0 24) &&
    w159.S5.reg .r9 == some (.load 0 512 8) && w159.S5.reg .r10 == some (.load 0 520 8) &&
    w159.S5.reg .r12 == some (.reg .r13) && w159.S5.reg .r13 == some (.load 2 0 8) &&
    w159.S5.reg .r15 == some (.load 0 696 8) && loadSym w159.S5.mem 0 24 8 == .retAddr &&
    loadSym w159.S5.mem 0 384 8 == .lit 8 && loadSym w159.S5.mem 0 376 8 == .ptr 0 528 &&
    loadSym w159.S5.mem 0 368 8 == .ptr 0 760 && loadSym w159.S5.mem 0 360 8 == .ptr 0 752 &&
    loadSym w159.S5.mem 0 352 8 == .ptr 0 87 && loadSym w159.S5.mem 0 88 8 == .lit 0 &&
    loadSym w159.S5.mem 0 760 8 == .load 0 696 8 && loadSym w159.S5.mem 0 752 8 == .load 0 96 8 &&
    loadSym w159.S5.mem 0 544 8 == .ptr 0 232 && loadSym w159.S5.mem 0 536 8 == .ptr 0 736 &&
    loadSym w159.S5.mem 0 528 8 == .ptr 0 744 && loadSym w159.S5.mem 0 744 8 == .load 0 704 8 &&
    loadSym w159.S5.mem 0 736 8 == .reg .r8 && loadSym w159.S5.mem 0 296 8 == .ptr 0 84 &&
    loadSym w159.S5.mem 0 288 8 == .ptr 0 728 && loadSym w159.S5.mem 0 280 8 == .load 0 520 8 &&
    loadSym w159.S5.mem 0 272 8 == .load 0 512 8 &&
    loadSym w159.S5.mem 0 264 8 == .bin .sub .W64 (.load 1 16 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load
      3 40 8) (.lit 2)) (.lit 1)) (.reg .r8)) &&
    loadSym w159.S5.mem 0 256 8 == .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .mul .W64 (.bin .add .W64 (.bin
      .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1)) (.reg .r8)) (.lit 7)) &&
    loadSym w159.S5.mem 0 248 8 == .bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1))
      (.reg .r8) && loadSym w159.S5.mem 0 240 8 == .load 1 8 8 && loadSym w159.S5.mem 0 232 8 == .ptr 0 720 &&
    loadSym w159.S5.mem 0 728 8 == .load 0 152 8 &&
    loadSym w159.S5.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1) &&
    loadSym w159.S5.mem 0 680 8 == .bin .or .W64 (.load 2 8 8) (.load 2 0 8) &&
    loadSym w159.S5.mem 0 136 8 == .load 3 56 8 && loadSym w159.S5.mem 0 144 8 == .load 3 48 8 &&
    loadSym w159.S5.mem 0 112 8 == .load 1 0 8 && loadSym w159.S5.mem 0 168 8 == .load 2 8 8 &&
    loadSym w159.S5.mem 0 176 8 == .load 2 0 8 && loadSym w159.S5.mem 0 320 8 == .reg .r8 &&
    loadSym w159.S5.mem 0 688 8 == .bin .add .W64 (.lit 72) (.reg .r13) &&
    writesWithin w159.S5 [(0, 24, 32), (0, 84, 86), (0, 88, 96), (0, 112, 120), (0, 136, 152), (0, 168, 184), (0, 232,
      304), (0, 320, 328), (0, 352, 392), (0, 528, 552), (0, 680, 696), (0, 720, 768)] &&
    w159.S5.regions == [832, 56, 16, 64]) = true := by
  decide +kernel

theorem w159_ok6 : (keeps w159.S6 [.rbp, .r8, .r11, .r14] && w159.S6.reg .rax == some (.load 0 96 8) &&
    w159.S6.reg .rbx == some (.ptr 0 352) &&
    w159.S6.reg .rcx == some (.bin .sub .W64 (.load 1 16 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 3 40
      8) (.lit 2)) (.lit 1)) (.reg .r8))) && w159.S6.reg .rdx == some (.load 1 8 8) &&
    w159.S6.reg .rsi == some (.lit 8) && w159.S6.reg .rdi == some (.load 0 120 8) &&
    w159.S6.reg .rsp == some (.ptr 0 24) && w159.S6.reg .r9 == some (.load 0 512 8) &&
    w159.S6.reg .r10 == some (.load 0 520 8) && w159.S6.reg .r12 == some (.reg .r13) &&
    w159.S6.reg .r13 == some (.load 2 0 8) && w159.S6.reg .r15 == some (.load 0 696 8) &&
    loadSym w159.S6.mem 0 24 8 == .retAddr && loadSym w159.S6.mem 0 760 8 == .load 0 696 8 &&
    loadSym w159.S6.mem 0 752 8 == .load 0 96 8 && loadSym w159.S6.mem 0 544 8 == .ptr 0 232 &&
    loadSym w159.S6.mem 0 536 8 == .ptr 0 736 && loadSym w159.S6.mem 0 528 8 == .ptr 0 744 &&
    loadSym w159.S6.mem 0 744 8 == .load 0 704 8 && loadSym w159.S6.mem 0 736 8 == .reg .r8 &&
    loadSym w159.S6.mem 0 296 8 == .ptr 0 84 && loadSym w159.S6.mem 0 288 8 == .ptr 0 728 &&
    loadSym w159.S6.mem 0 280 8 == .load 0 520 8 && loadSym w159.S6.mem 0 272 8 == .load 0 512 8 &&
    loadSym w159.S6.mem 0 264 8 == .bin .sub .W64 (.load 1 16 8) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load
      3 40 8) (.lit 2)) (.lit 1)) (.reg .r8)) &&
    loadSym w159.S6.mem 0 256 8 == .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .mul .W64 (.bin .add .W64 (.bin
      .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1)) (.reg .r8)) (.lit 7)) &&
    loadSym w159.S6.mem 0 248 8 == .bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1))
      (.reg .r8) && loadSym w159.S6.mem 0 240 8 == .load 1 8 8 && loadSym w159.S6.mem 0 232 8 == .ptr 0 720 &&
    loadSym w159.S6.mem 0 728 8 == .load 0 152 8 &&
    loadSym w159.S6.mem 0 720 8 == .bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1) &&
    loadSym w159.S6.mem 0 680 8 == .bin .or .W64 (.load 2 8 8) (.load 2 0 8) &&
    loadSym w159.S6.mem 0 136 8 == .load 3 56 8 && loadSym w159.S6.mem 0 144 8 == .load 3 48 8 &&
    loadSym w159.S6.mem 0 112 8 == .load 1 0 8 && loadSym w159.S6.mem 0 168 8 == .load 2 8 8 &&
    loadSym w159.S6.mem 0 176 8 == .load 2 0 8 && loadSym w159.S6.mem 0 320 8 == .reg .r8 &&
    loadSym w159.S6.mem 0 688 8 == .bin .add .W64 (.lit 72) (.reg .r13) &&
    writesWithin w159.S6 [(0, 24, 32), (0, 84, 86), (0, 112, 120), (0, 136, 152), (0, 168, 184), (0, 232, 304), (0,
      320, 328), (0, 528, 552), (0, 680, 696), (0, 720, 768)] && w159.S6.regions == [832, 56, 16, 64]) = true := by
  decide +kernel

theorem w159_ok7 : (keeps w159.S7 [.rsi, .rdi, .rbp, .r8, .r11] &&
    w159.S7.reg .rbx == some (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1)) (.load
      0 664 8)) &&
    w159.S7.reg .rdx == some (.bin .shl .W64 (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2))
      (.lit 1)) (.load 0 664 8)) (.lit 7)) && w159.S7.reg .rsp == some (.ptr 0 32) &&
    w159.S7.reg .r9 == some (.load 0 512 8) && w159.S7.reg .r10 == some (.load 0 520 8) &&
    w159.S7.reg .r12 == some (.reg .r13) && w159.S7.reg .r13 == some (.load 1 32 8) &&
    w159.S7.reg .r14 == some (.load 1 40 8) && w159.S7.reg .r15 == some (.load 1 24 8) &&
    loadSym w159.S7.mem 0 552 8 == .bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1) &&
    loadSym w159.S7.mem 0 528 8 == .load 0 304 8 && loadSym w159.S7.mem 0 112 8 == .load 1 0 8 &&
    loadSym w159.S7.mem 0 168 8 == .load 2 8 8 && loadSym w159.S7.mem 0 176 8 == .load 2 0 8 &&
    loadSym w159.S7.mem 0 320 8 == .reg .r8 && loadSym w159.S7.mem 0 688 8 == .bin .add .W64 (.lit 72) (.reg .r13) &&
    writesWithin w159.S7 [(0, 112, 120), (0, 168, 184), (0, 320, 328), (0, 528, 536), (0, 552, 560), (0, 688, 696)] &&
    w159.S7.regions == [832, 56, 16, 64]) = true := by
  decide +kernel

theorem w159_ok8 : (keeps w159.S8 [.rbp, .r8, .r11] && w159.S8.reg .rax == some (.ptr 0 528) &&
    w159.S8.reg .rbx == some (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1)) (.load
      0 664 8)) && w159.S8.reg .rcx == some (.lit 32) && w159.S8.reg .rdx == some (.ptr 0 352) &&
    w159.S8.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_23.sym)) &&
    w159.S8.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1)) (.load
      0 664 8)) && w159.S8.reg .rsp == some (.ptr 0 24) && w159.S8.reg .r9 == some (.load 0 512 8) &&
    w159.S8.reg .r10 == some (.load 0 520 8) && w159.S8.reg .r12 == some (.reg .r13) &&
    w159.S8.reg .r13 == some (.load 1 32 8) && w159.S8.reg .r14 == some (.ptr 0 352) &&
    w159.S8.reg .r15 == some (.load 1 24 8) && loadSym w159.S8.mem 0 24 8 == .retAddr &&
    loadSym w159.S8.mem 0 392 8 == .lit 32 && loadSym w159.S8.mem 0 136 8 == .lit 32 &&
    loadSym w159.S8.mem 0 384 8 == .load 1 24 8 && loadSym w159.S8.mem 0 376 8 == .ptr 0 528 &&
    loadSym w159.S8.mem 0 368 8 == .load 1 40 8 && loadSym w159.S8.mem 0 360 8 == .load 1 32 8 &&
    loadSym w159.S8.mem 0 352 8 == .ptr 0 552 && loadSym w159.S8.mem 0 240 8 == .lit 32 &&
    loadSym w159.S8.mem 0 232 8 == .lit 0 && loadSym w159.S8.mem 0 144 8 == .lit 0 &&
    loadSym w159.S8.mem 0 184 8 == .load 0 520 8 && loadSym w159.S8.mem 0 88 8 == .load 0 512 8 &&
    loadSym w159.S8.mem 0 552 8 == .bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1) &&
    loadSym w159.S8.mem 0 528 8 == .load 0 304 8 && loadSym w159.S8.mem 0 112 8 == .load 1 0 8 &&
    loadSym w159.S8.mem 0 168 8 == .load 2 8 8 && loadSym w159.S8.mem 0 176 8 == .load 2 0 8 &&
    loadSym w159.S8.mem 0 320 8 == .reg .r8 && loadSym w159.S8.mem 0 688 8 == .bin .add .W64 (.lit 72) (.reg .r13) &&
    writesWithin w159.S8 [(0, 24, 32), (0, 88, 96), (0, 112, 120), (0, 136, 152), (0, 168, 192), (0, 232, 248), (0,
      320, 328), (0, 352, 400), (0, 528, 536), (0, 552, 560), (0, 688, 696)] &&
    w159.S8.regions == [832, 56, 16, 64]) = true := by
  decide +kernel

theorem w159_ok9 : (keeps w159.S9 [.rbp, .r8, .r11] &&
    w159.S9.reg .rbx == some (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1)) (.load
      0 664 8)) &&
    w159.S9.reg .rdx == some (.bin .shl .W64 (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2))
      (.lit 1)) (.load 0 664 8)) (.lit 7)) && w159.S9.reg .rsi == some (.lit 32) &&
    w159.S9.reg .rdi == some (.ptr 0 352) && w159.S9.reg .rsp == some (.ptr 0 24) &&
    w159.S9.reg .r9 == some (.load 0 512 8) && w159.S9.reg .r10 == some (.load 0 520 8) &&
    w159.S9.reg .r12 == some (.reg .r13) && w159.S9.reg .r13 == some (.load 1 32 8) &&
    w159.S9.reg .r14 == some (.load 1 40 8) && w159.S9.reg .r15 == some (.load 1 24 8) &&
    loadSym w159.S9.mem 0 24 8 == .retAddr && loadSym w159.S9.mem 0 352 8 == .lit 0 &&
    loadSym w159.S9.mem 0 184 8 == .load 0 520 8 && loadSym w159.S9.mem 0 88 8 == .load 0 512 8 &&
    loadSym w159.S9.mem 0 552 8 == .bin .add .W64 (.bin .mul .W64 (.load 3 40 8) (.lit 2)) (.lit 1) &&
    loadSym w159.S9.mem 0 528 8 == .load 0 304 8 && loadSym w159.S9.mem 0 112 8 == .load 1 0 8 &&
    loadSym w159.S9.mem 0 168 8 == .load 2 8 8 && loadSym w159.S9.mem 0 176 8 == .load 2 0 8 &&
    loadSym w159.S9.mem 0 320 8 == .reg .r8 && loadSym w159.S9.mem 0 688 8 == .bin .add .W64 (.lit 72) (.reg .r13) &&
    writesWithin w159.S9 [(0, 24, 32), (0, 88, 96), (0, 112, 120), (0, 168, 192), (0, 320, 328), (0, 352, 360), (0,
      528, 536), (0, 552, 560), (0, 688, 696)] && w159.S9.regions == [832, 56, 16, 64]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksB
