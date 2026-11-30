module

public import X86.Pilot.WhirCommitWalks
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walks of the top layers' runs
-/

namespace X86.Pilot.WhirCommitWalks

open X86.Sym X86.Code.F.Whir_commit_words

@[expose] public section

/-- Walk `w611` from directive 611, `xorl %r14d, %r14d`. -/
def S611 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w626` from directive 626, `.LWhir_commit_words_43:`. -/
def S626 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w636` from directive 636, `movq %rbx, %r8`. -/
def S636 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w657` from directive 657, `.LWhir_commit_words_50:`; regions 1 at `.reg .r10` -16. -/
def S657 : SState := ((init [1168, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r10) 1 16
/-- Walk `w678` from directive 678, `.LWhir_commit_words_58:`. -/
def S678 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w686` from directive 686, `.LWhir_commit_words_60:`; regions 1 at `.bin .add .W64 (.reg .rax) (.reg
.r12)`, 2 at `.bin .add .W64 (.reg .r8) (.reg .r13)` -8. -/
def S686 : SState := (((init [1168, 24, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rax)
    (.reg .r12)) 1 0).withAlias (.bin .add .W64 (.reg .r8) (.reg .r13)) 2 8
/-- Walk `w706` from directive 706, `movq %r14, %rax`; regions 1 at `.bin .add .W64 (.load 0 40 8) (.reg .r13)`
-8. -/
def S706 : SState := ((init [1168, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 40 8)
    (.reg .r13)) 1 8
/-- Walk `w730` from directive 730, `movq %rbx, %r8`. -/
def S730 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w611 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    611 S611
sym_walk w626 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    626 S626
sym_walk w636 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    636 S636
sym_walk w657 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    657 S657
sym_walk w678 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    678 S678
sym_walk w686 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    686 S686
sym_walk w706 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    706 S706
sym_walk w730 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    730 S730

theorem w611_ok : (keeps w611.S0 [.rax, .rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w611.S0.reg .rcx == some (.lit 384307168202282325) &&
    w611.S0.reg .rdx == some (.bin .mul .W64 (.reg .rsi) (.lit 8)) &&
    w611.S0.reg .rdi == some (.bin .sub .W64 (.reg .rsi) (.reg .rdx)) && w611.S0.reg .rsp == some (.ptr 0 16) &&
    w611.S0.reg .r14 == some (.lit 0) && loadSym w611.S0.mem 0 168 8 == .reg .rax &&
    loadSym w611.S0.mem 0 96 8 == .reg .r15 && loadSym w611.S0.mem 0 232 8 == .bin .mul .W64 (.reg .rcx) (.lit 8) &&
    loadSym w611.S0.mem 0 248 8 == .bin .mul .W64 (.reg .rsi) (.lit 8) && loadSym w611.S0.mem 0 256 8 == .reg .rsi &&
loadSym w611.S0.mem 0 272 8 == .bin .add .W64 (.bin .mul .W64 (.reg .rax) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.reg .rax) (.lit 8)) (.lit 2)) && loadSym w611.S0.mem 0 264 8 == .bin .sub .W64 (.reg .rsi) (.reg .rdx) &&
    writesWithin w611.S0 [(0, 96, 104), (0, 168, 176), (0, 232, 240), (0, 248, 280)] &&
    w611.S0.regions == [1168]) = true := by
  decide +kernel

theorem w626_ok : (
    keeps w626.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w626.S0.reg .rsp == some (.ptr 0 16) && w626.S0.reg .r13 == some (.load 0 280 8) && w626.S0.mem == [] &&
    w626.S0.regions == [1168] && keeps w626.S1 [.rbx, .rbp, .r8, .r11, .r12, .r14, .r15] &&
    w626.S1.reg .rax == some (.lit 8) && w626.S1.reg .rcx == some (.load 0 96 8) &&
    w626.S1.reg .rdx == some (.load 0 264 8) && w626.S1.reg .rsi == some (.load 0 64 8) &&
    w626.S1.reg .rdi == some (.load 0 232 8) && w626.S1.reg .rsp == some (.ptr 0 16) &&
    w626.S1.reg .r9 == some (.lit 0) && w626.S1.reg .r10 == some (.lit 24) &&
    w626.S1.reg .r13 == some (.load 0 280 8) && loadSym w626.S1.mem 0 240 8 == .lit 0 &&
    writesWithin w626.S1 [(0, 240, 248)] && w626.S1.regions == [1168] &&
    keeps w626.S2 [.rbx, .rsi, .rbp, .r8, .r10, .r11, .r12, .r14, .r15] &&
    w626.S2.reg .rax == some (.load 0 168 8) && w626.S2.reg .rcx == some (.lit 384307168202282325) &&
    w626.S2.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    w626.S2.reg .rdi == some (.load 0 272 8) && w626.S2.reg .rsp == some (.ptr 0 16) &&
    w626.S2.reg .r9 == some (.lit 0) && w626.S2.reg .r13 == some (.load 0 192 8) &&
    loadSym w626.S2.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w626.S2.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w626.S2.mem 0 104 8 == .reg .rbp && loadSym w626.S2.mem 0 56 8 == .reg .r15 &&
    loadSym w626.S2.mem 0 112 8 == .reg .r12 && loadSym w626.S2.mem 0 80 8 == .lit 0 &&
    loadSym w626.S2.mem 0 240 8 == .lit 0 &&
    writesWithin w626.S2 [(0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (0, 240, 248)] &&
    w626.S2.regions == [1168] && keeps w626.S3 [.rbp, .r10, .r11, .r12, .r15] &&
    w626.S3.reg .rax == some (.bin .shl .W64 (.lit 1) (.load 0 184 8)) && w626.S3.reg .rbx == some (.load 0 32 8) &&
    w626.S3.reg .rcx == some (.ptr 0 336) && w626.S3.reg .rdx == some (.ptr 0 352) &&
w626.S3.reg .rsi == some (.un .trunc .W32 (.label t26L)) &&
w626.S3.reg .rdi == some (.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184 8))
      (.reg .r14)) (.lit 1)) (.load 0 184 8)) && w626.S3.reg .rsp == some (.ptr 0 8) &&
    w626.S3.reg .r8 == some (.load 0 40 8) && w626.S3.reg .r9 == some (.lit 0) &&
    w626.S3.reg .r13 == some (.load 0 192 8) && w626.S3.reg .r14 == some (.load 0 40 8) &&
    loadSym w626.S3.mem 0 8 8 == .retAddr &&
loadSym w626.S3.mem 0 400 8 == .bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184
      8)) (.reg .r14)) (.lit 1)) (.load 0 184 8) && loadSym w626.S3.mem 0 392 8 == .reg .r14 &&
    loadSym w626.S3.mem 0 384 8 == .bin .shl .W64 (.lit 1) (.load 0 184 8) &&
    loadSym w626.S3.mem 0 376 8 == .load 0 40 8 && loadSym w626.S3.mem 0 368 8 == .ptr 0 336 &&
    loadSym w626.S3.mem 0 360 8 == .ptr 0 328 && loadSym w626.S3.mem 0 352 8 == .ptr 0 128 &&
    loadSym w626.S3.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w626.S3.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w626.S3.mem 0 104 8 == .reg .rbp && loadSym w626.S3.mem 0 56 8 == .reg .r15 &&
    loadSym w626.S3.mem 0 112 8 == .reg .r12 && loadSym w626.S3.mem 0 80 8 == .lit 0 &&
    loadSym w626.S3.mem 0 240 8 == .lit 0 &&
writesWithin w626.S3 [(0, 8, 16), (0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (0, 240, 248), (0, 352, 408)]
      && w626.S3.regions == [1168] && keeps w626.S4 [.rbp, .r8, .r10, .r11, .r12, .r14, .r15] &&
    w626.S4.reg .rax == some (.lit 8) && w626.S4.reg .rbx == some (.lit 0) && w626.S4.reg .rcx == some (.lit 0) &&
    w626.S4.reg .rdx == some (.lit 0) && w626.S4.reg .rsi == some (.lit 0) &&
    w626.S4.reg .rdi == some (.load 0 272 8) && w626.S4.reg .rsp == some (.ptr 0 16) &&
    w626.S4.reg .r9 == some (.lit 0) && w626.S4.reg .r13 == some (.load 0 280 8) &&
    loadSym w626.S4.mem 0 104 8 == .reg .rbp && loadSym w626.S4.mem 0 56 8 == .reg .r15 &&
    loadSym w626.S4.mem 0 112 8 == .reg .r12 && loadSym w626.S4.mem 0 80 8 == .lit 0 &&
    loadSym w626.S4.mem 0 240 8 == .lit 0 &&
    writesWithin w626.S4 [(0, 56, 64), (0, 80, 88), (0, 104, 120), (0, 240, 248)] && w626.S4.regions == [1168] &&
    keeps w626.S5 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w626.S5.reg .rbx == some (.reg .r8) && w626.S5.reg .rsi == some (.lit 8) &&
    w626.S5.reg .rdi == some (.load 0 272 8) && w626.S5.reg .rsp == some (.ptr 0 8) &&
    w626.S5.reg .r13 == some (.load 0 280 8) && loadSym w626.S5.mem 0 8 8 == .retAddr &&
    writesWithin w626.S5 [(0, 8, 16)] && w626.S5.regions == [1168]) = true := by
  decide +kernel

theorem w636_ok : (csOk w636.S0 && keeps w636.S0 [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11] &&
    w636.S0.reg .rcx == some (.load 0 168 8) && w636.S0.reg .rsp == some (.ptr 0 16) &&
    w636.S0.reg .r8 == some (.reg .rbx) && w636.S0.mem == [] && w636.S0.regions == [1168] && csOk w636.S1 &&
    keeps w636.S1 [.rax, .r11] && w636.S1.reg .rcx == some (.load 0 96 8) &&
    w636.S1.reg .rdx == some (.load 0 264 8) && w636.S1.reg .rsi == some (.load 0 64 8) &&
    w636.S1.reg .rdi == some (.load 0 232 8) && w636.S1.reg .rsp == some (.ptr 0 16) &&
    w636.S1.reg .r8 == some (.reg .rbx) && w636.S1.reg .r9 == some (.lit 0) &&
    w636.S1.reg .r10 == some (.bin .add .W64 (.reg .rax) (.lit 16)) &&
    loadSym w636.S1.mem 0 240 8 == .load 0 168 8 && writesWithin w636.S1 [(0, 240, 248)] &&
    w636.S1.regions == [1168] && keeps w636.S2 [.rbx, .rsi, .rdi, .rbp, .r10, .r11, .r12, .r14, .r15] &&
    w636.S2.reg .rax == some (.load 0 168 8) && w636.S2.reg .rcx == some (.lit 384307168202282325) &&
    w636.S2.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    w636.S2.reg .rsp == some (.ptr 0 16) && w636.S2.reg .r8 == some (.reg .rbx) &&
    w636.S2.reg .r9 == some (.lit 0) && w636.S2.reg .r13 == some (.load 0 192 8) &&
    loadSym w636.S2.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w636.S2.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w636.S2.mem 0 104 8 == .reg .rbp && loadSym w636.S2.mem 0 56 8 == .reg .r15 &&
    loadSym w636.S2.mem 0 112 8 == .reg .r12 && loadSym w636.S2.mem 0 80 8 == .lit 0 &&
    loadSym w636.S2.mem 0 240 8 == .load 0 168 8 &&
    writesWithin w636.S2 [(0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (0, 240, 248)] &&
    w636.S2.regions == [1168] && keeps w636.S3 [.rbp, .r10, .r11, .r12, .r15] &&
    w636.S3.reg .rax == some (.bin .shl .W64 (.lit 1) (.load 0 184 8)) && w636.S3.reg .rbx == some (.load 0 32 8) &&
    w636.S3.reg .rcx == some (.ptr 0 336) && w636.S3.reg .rdx == some (.ptr 0 352) &&
w636.S3.reg .rsi == some (.un .trunc .W32 (.label t26L)) &&
w636.S3.reg .rdi == some (.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184 8))
      (.reg .r14)) (.lit 1)) (.load 0 184 8)) && w636.S3.reg .rsp == some (.ptr 0 8) &&
    w636.S3.reg .r8 == some (.load 0 40 8) && w636.S3.reg .r9 == some (.lit 0) &&
    w636.S3.reg .r13 == some (.load 0 192 8) && w636.S3.reg .r14 == some (.load 0 40 8) &&
    loadSym w636.S3.mem 0 8 8 == .retAddr &&
loadSym w636.S3.mem 0 400 8 == .bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184
      8)) (.reg .r14)) (.lit 1)) (.load 0 184 8) && loadSym w636.S3.mem 0 392 8 == .reg .r14 &&
    loadSym w636.S3.mem 0 384 8 == .bin .shl .W64 (.lit 1) (.load 0 184 8) &&
    loadSym w636.S3.mem 0 376 8 == .load 0 40 8 && loadSym w636.S3.mem 0 368 8 == .ptr 0 336 &&
    loadSym w636.S3.mem 0 360 8 == .ptr 0 328 && loadSym w636.S3.mem 0 352 8 == .ptr 0 128 &&
    loadSym w636.S3.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w636.S3.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w636.S3.mem 0 104 8 == .reg .rbp && loadSym w636.S3.mem 0 56 8 == .reg .r15 &&
    loadSym w636.S3.mem 0 112 8 == .reg .r12 && loadSym w636.S3.mem 0 80 8 == .lit 0 &&
    loadSym w636.S3.mem 0 240 8 == .load 0 168 8 &&
writesWithin w636.S3 [(0, 8, 16), (0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (0, 240, 248), (0, 352, 408)]
      && w636.S3.regions == [1168] && csOk w636.S4 && keeps w636.S4 [.rax, .rsi, .r10, .r11] &&
    w636.S4.reg .rcx == some (.load 0 168 8) && w636.S4.reg .rdx == some (.load 0 264 8) &&
    w636.S4.reg .rdi == some (.reg .rax) && w636.S4.reg .rsp == some (.ptr 0 8) &&
    w636.S4.reg .r8 == some (.reg .rbx) && w636.S4.reg .r9 == some (.lit 0) &&
    loadSym w636.S4.mem 0 8 8 == .retAddr && loadSym w636.S4.mem 0 104 8 == .reg .rbp &&
    loadSym w636.S4.mem 0 56 8 == .reg .r15 && loadSym w636.S4.mem 0 112 8 == .reg .r12 &&
    loadSym w636.S4.mem 0 80 8 == .lit 0 && loadSym w636.S4.mem 0 240 8 == .load 0 168 8 &&
    writesWithin w636.S4 [(0, 8, 16), (0, 56, 64), (0, 80, 88), (0, 104, 120), (0, 240, 248)] &&
    w636.S4.regions == [1168] && keeps w636.S5 [.rax, .rdi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w636.S5.reg .rbx == some (.lit 0) && w636.S5.reg .rcx == some (.lit 0) && w636.S5.reg .rdx == some (.lit 0) &&
    w636.S5.reg .rsi == some (.lit 0) && w636.S5.reg .rsp == some (.ptr 0 16) &&
    w636.S5.reg .r8 == some (.reg .rbx) && w636.S5.reg .r9 == some (.lit 0) &&
    loadSym w636.S5.mem 0 104 8 == .reg .rbp && loadSym w636.S5.mem 0 56 8 == .reg .r15 &&
    loadSym w636.S5.mem 0 112 8 == .reg .r12 && loadSym w636.S5.mem 0 80 8 == .lit 0 &&
    loadSym w636.S5.mem 0 240 8 == .load 0 168 8 &&
    writesWithin w636.S5 [(0, 56, 64), (0, 80, 88), (0, 104, 120), (0, 240, 248)] &&
    w636.S5.regions == [1168]) = true := by
  decide +kernel

theorem w657_ok : (csOk w657.S0 && keeps w657.S0 [.rax, .rsi, .rdi, .r8, .r11] &&
    w657.S0.reg .rcx == some (.bin .add .W64 (.reg .rdi) (.reg .rcx)) &&
    w657.S0.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.reg .rsi)) && w657.S0.reg .rsp == some (.ptr 0 16) &&
    w657.S0.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    w657.S0.reg .r10 == some (.bin .add .W64 (.lit 24) (.reg .r10)) && loadSym w657.S0.mem 1 16 8 == .reg .r13 &&
    loadSym w657.S0.mem 1 8 8 == .reg .rsi && loadSym w657.S0.mem 1 0 8 == .reg .rcx &&
    writesWithin w657.S0 [(1, 0, 24)] && w657.S0.regions == [1168, 24] &&
    keeps w657.S1 [.rbx, .rsi, .rdi, .rbp, .r8, .r11, .r12, .r14, .r15] &&
    w657.S1.reg .rax == some (.load 0 168 8) && w657.S1.reg .rcx == some (.lit 384307168202282325) &&
    w657.S1.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    w657.S1.reg .rsp == some (.ptr 0 16) && w657.S1.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    w657.S1.reg .r10 == some (.bin .add .W64 (.lit 24) (.reg .r10)) && w657.S1.reg .r13 == some (.load 0 192 8) &&
    loadSym w657.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w657.S1.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w657.S1.mem 0 104 8 == .reg .rbp && loadSym w657.S1.mem 0 56 8 == .reg .r15 &&
    loadSym w657.S1.mem 0 112 8 == .reg .r12 && loadSym w657.S1.mem 0 80 8 == .bin .add .W64 (.reg .r9) (.lit 1) &&
    loadSym w657.S1.mem 1 16 8 == .reg .r13 && loadSym w657.S1.mem 1 8 8 == .reg .rsi &&
    loadSym w657.S1.mem 1 0 8 == .reg .rcx &&
    writesWithin w657.S1 [(0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (1, 0, 24)] &&
    w657.S1.regions == [1168, 24] && keeps w657.S2 [.rbp, .r11, .r12, .r15] &&
    w657.S2.reg .rax == some (.bin .shl .W64 (.lit 1) (.load 0 184 8)) && w657.S2.reg .rbx == some (.load 0 32 8) &&
    w657.S2.reg .rcx == some (.ptr 0 336) && w657.S2.reg .rdx == some (.ptr 0 352) &&
w657.S2.reg .rsi == some (.un .trunc .W32 (.label t26L)) &&
w657.S2.reg .rdi == some (.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184 8))
      (.reg .r14)) (.lit 1)) (.load 0 184 8)) && w657.S2.reg .rsp == some (.ptr 0 8) &&
    w657.S2.reg .r8 == some (.load 0 40 8) && w657.S2.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    w657.S2.reg .r10 == some (.bin .add .W64 (.lit 24) (.reg .r10)) && w657.S2.reg .r13 == some (.load 0 192 8) &&
    w657.S2.reg .r14 == some (.load 0 40 8) && loadSym w657.S2.mem 0 8 8 == .retAddr &&
loadSym w657.S2.mem 0 400 8 == .bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184
      8)) (.reg .r14)) (.lit 1)) (.load 0 184 8) && loadSym w657.S2.mem 0 392 8 == .reg .r14 &&
    loadSym w657.S2.mem 0 384 8 == .bin .shl .W64 (.lit 1) (.load 0 184 8) &&
    loadSym w657.S2.mem 0 376 8 == .load 0 40 8 && loadSym w657.S2.mem 0 368 8 == .ptr 0 336 &&
    loadSym w657.S2.mem 0 360 8 == .ptr 0 328 && loadSym w657.S2.mem 0 352 8 == .ptr 0 128 &&
    loadSym w657.S2.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w657.S2.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w657.S2.mem 0 104 8 == .reg .rbp && loadSym w657.S2.mem 0 56 8 == .reg .r15 &&
    loadSym w657.S2.mem 0 112 8 == .reg .r12 && loadSym w657.S2.mem 0 80 8 == .bin .add .W64 (.reg .r9) (.lit 1) &&
    loadSym w657.S2.mem 1 16 8 == .reg .r13 && loadSym w657.S2.mem 1 8 8 == .reg .rsi &&
    loadSym w657.S2.mem 1 0 8 == .reg .rcx &&
writesWithin w657.S2 [(0, 8, 16), (0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (0, 352, 408), (1, 0, 24)] &&
    w657.S2.regions == [1168, 24] && keeps w657.S3 [.rax, .rsi, .rbp, .r8, .r11, .r12, .r13, .r14, .r15] &&
    w657.S3.reg .rbx == some (.reg .r8) && w657.S3.reg .rcx == some (.bin .add .W64 (.reg .rdi) (.reg .rcx)) &&
    w657.S3.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.reg .rsi)) && w657.S3.reg .rdi == some (.reg .rax) &&
    w657.S3.reg .rsp == some (.ptr 0 8) && w657.S3.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    w657.S3.reg .r10 == some (.bin .add .W64 (.lit 24) (.reg .r10)) && loadSym w657.S3.mem 0 8 8 == .retAddr &&
    loadSym w657.S3.mem 0 104 8 == .reg .rbp && loadSym w657.S3.mem 0 56 8 == .reg .r15 &&
    loadSym w657.S3.mem 0 112 8 == .reg .r12 && loadSym w657.S3.mem 0 80 8 == .bin .add .W64 (.reg .r9) (.lit 1) &&
    loadSym w657.S3.mem 1 16 8 == .reg .r13 && loadSym w657.S3.mem 1 8 8 == .reg .rsi &&
    loadSym w657.S3.mem 1 0 8 == .reg .rcx &&
    writesWithin w657.S3 [(0, 8, 16), (0, 56, 64), (0, 80, 88), (0, 104, 120), (1, 0, 24)] &&
    w657.S3.regions == [1168, 24] && keeps w657.S4 [.rax, .rdi, .rbp, .r8, .r11, .r12, .r13, .r14, .r15] &&
w657.S4.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.reg .r9) (.lit 1)) (.lit 8)) (.bin .mul
      .W64 (.bin .mul .W64 (.bin .add .W64 (.reg .r9) (.lit 1)) (.lit 8)) (.lit 2))) &&
    w657.S4.reg .rcx == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    w657.S4.reg .rdx == some (.bin .mul .W64 (.bin .add .W64 (.reg .r9) (.lit 1)) (.lit 8)) &&
    w657.S4.reg .rsi == some (.lit 0) && w657.S4.reg .rsp == some (.ptr 0 16) &&
    w657.S4.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    w657.S4.reg .r10 == some (.bin .add .W64 (.lit 24) (.reg .r10)) && loadSym w657.S4.mem 0 104 8 == .reg .rbp &&
    loadSym w657.S4.mem 0 56 8 == .reg .r15 && loadSym w657.S4.mem 0 112 8 == .reg .r12 &&
    loadSym w657.S4.mem 0 80 8 == .bin .add .W64 (.reg .r9) (.lit 1) && loadSym w657.S4.mem 1 16 8 == .reg .r13 &&
    loadSym w657.S4.mem 1 8 8 == .reg .rsi && loadSym w657.S4.mem 1 0 8 == .reg .rcx &&
    writesWithin w657.S4 [(0, 56, 64), (0, 80, 88), (0, 104, 120), (1, 0, 24)] &&
    w657.S4.regions == [1168, 24]) = true := by
  decide +kernel

theorem w678_ok : (csOk w678.S0 && keeps w678.S0 [.rax, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w678.S0.reg .rcx == some (.load 0 80 8) && w678.S0.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    w678.S0.reg .rsp == some (.ptr 0 16) && loadSym w678.S0.mem 0 120 8 == .reg .rsi &&
    writesWithin w678.S0 [(0, 120, 128)] && w678.S0.regions == [1168] &&
    keeps w678.S1 [.rbx, .rdi, .r8, .r9, .r10, .r11, .r14] && w678.S1.reg .rax == some (.load 0 168 8) &&
    w678.S1.reg .rcx == some (.lit 384307168202282325) &&
    w678.S1.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    w678.S1.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) && w678.S1.reg .rbp == some (.load 0 104 8) &&
    w678.S1.reg .rsp == some (.ptr 0 16) && w678.S1.reg .r12 == some (.load 0 112 8) &&
    w678.S1.reg .r13 == some (.load 0 192 8) && w678.S1.reg .r15 == some (.load 0 56 8) &&
    loadSym w678.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w678.S1.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w678.S1.mem 0 120 8 == .reg .rsi && writesWithin w678.S1 [(0, 96, 104), (0, 120, 128), (0, 176, 184)] &&
    w678.S1.regions == [1168] && keeps w678.S2 [.r9, .r10, .r11] &&
    w678.S2.reg .rax == some (.bin .shl .W64 (.lit 1) (.load 0 184 8)) && w678.S2.reg .rbx == some (.load 0 32 8) &&
    w678.S2.reg .rcx == some (.ptr 0 336) && w678.S2.reg .rdx == some (.ptr 0 352) &&
w678.S2.reg .rsi == some (.un .trunc .W32 (.label t26L)) &&
w678.S2.reg .rdi == some (.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184 8))
      (.reg .r14)) (.lit 1)) (.load 0 184 8)) && w678.S2.reg .rbp == some (.load 0 104 8) &&
    w678.S2.reg .rsp == some (.ptr 0 8) && w678.S2.reg .r8 == some (.load 0 40 8) &&
    w678.S2.reg .r12 == some (.load 0 112 8) && w678.S2.reg .r13 == some (.load 0 192 8) &&
    w678.S2.reg .r14 == some (.load 0 40 8) && w678.S2.reg .r15 == some (.load 0 56 8) &&
    loadSym w678.S2.mem 0 8 8 == .retAddr &&
loadSym w678.S2.mem 0 400 8 == .bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184
      8)) (.reg .r14)) (.lit 1)) (.load 0 184 8) && loadSym w678.S2.mem 0 392 8 == .reg .r14 &&
    loadSym w678.S2.mem 0 384 8 == .bin .shl .W64 (.lit 1) (.load 0 184 8) &&
    loadSym w678.S2.mem 0 376 8 == .load 0 40 8 && loadSym w678.S2.mem 0 368 8 == .ptr 0 336 &&
    loadSym w678.S2.mem 0 360 8 == .ptr 0 328 && loadSym w678.S2.mem 0 352 8 == .ptr 0 128 &&
    loadSym w678.S2.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w678.S2.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w678.S2.mem 0 120 8 == .reg .rsi &&
    writesWithin w678.S2 [(0, 8, 16), (0, 96, 104), (0, 120, 128), (0, 176, 184), (0, 352, 408)] &&
    w678.S2.regions == [1168] && keeps w678.S3 [.rax, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w678.S3.reg .rbx == some (.reg .r8) && w678.S3.reg .rcx == some (.load 0 80 8) &&
    w678.S3.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) && w678.S3.reg .rdi == some (.reg .rax) &&
    w678.S3.reg .rsp == some (.ptr 0 8) && loadSym w678.S3.mem 0 8 8 == .retAddr &&
    loadSym w678.S3.mem 0 120 8 == .reg .rsi && writesWithin w678.S3 [(0, 8, 16), (0, 120, 128)] &&
    w678.S3.regions == [1168] &&
    keeps w678.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w678.S4.reg .rsp == some (.ptr 0 16) && w678.S4.reg .r12 == some (.lit 0) &&
    w678.S4.reg .r13 == some (.bin .or .W64 (.bin .shl .W64 (.reg .r14) (.lit 4)) (.lit 8)) &&
    loadSym w678.S4.mem 0 120 8 == .reg .rsi && writesWithin w678.S4 [(0, 120, 128)] &&
    w678.S4.regions == [1168]) = true := by
  decide +kernel

theorem w686_ok : (csOk w686.S0 && keeps w686.S0 [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w686.S0.reg .rsi == some (.load 1 8 8) && w686.S0.reg .rsp == some (.ptr 0 16) && w686.S0.mem == [] &&
    w686.S0.regions == [1168, 24, 16] &&
    keeps w686.S1 [.rax, .rbx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
w686.S1.reg .rcx == some (.bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16
      8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8))) &&
w686.S1.reg .rsi == some (.bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8
      8) (.load 1 16 8))) &&
    w686.S1.reg .rbp == some (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8)) &&
    w686.S1.reg .rsp == some (.ptr 0 16) && w686.S1.reg .r15 == some (.load 1 0 8) &&
loadSym w686.S1.mem 1 8 8 == .bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1
      8 8) (.load 1 16 8)) &&
loadSym w686.S1.mem 1 0 8 == .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1
      16 8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8)) && writesWithin w686.S1 [(1, 0, 16)] &&
    w686.S1.regions == [1168, 24, 16] && keeps w686.S2 [.rax, .rbx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
w686.S2.reg .rcx == some (.bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16
      8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8))) &&
w686.S2.reg .rsi == some (.bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8
      8) (.load 1 16 8))) &&
    w686.S2.reg .rbp == some (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8)) &&
    w686.S2.reg .rsp == some (.ptr 0 16) && w686.S2.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w686.S2.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    w686.S2.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w686.S2.reg .r15 == some (.load 1 0 8) &&
    loadSym w686.S2.mem 0 48 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym w686.S2.mem 2 8 8 == .ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8) &&
    loadSym w686.S2.mem 2 0 8 == .load 1 0 8 &&
loadSym w686.S2.mem 1 8 8 == .bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1
      8 8) (.load 1 16 8)) &&
loadSym w686.S2.mem 1 0 8 == .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1
      16 8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8)) && writesWithin w686.S2 [(0, 48, 56), (1, 0, 16), (2, 0, 16)] &&
    w686.S2.regions == [1168, 24, 16] && keeps w686.S3 [.rax, .rbx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w686.S3.reg .rcx == some (.load 0 80 8) && w686.S3.reg .rsi == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) &&
    w686.S3.reg .rbp == some (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8)) &&
    w686.S3.reg .rsp == some (.ptr 0 16) && w686.S3.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w686.S3.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    w686.S3.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w686.S3.reg .r15 == some (.load 1 0 8) &&
    loadSym w686.S3.mem 0 48 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym w686.S3.mem 2 8 8 == .ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8) &&
    loadSym w686.S3.mem 2 0 8 == .load 1 0 8 &&
loadSym w686.S3.mem 1 8 8 == .bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1
      8 8) (.load 1 16 8)) &&
loadSym w686.S3.mem 1 0 8 == .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1
      16 8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8)) && writesWithin w686.S3 [(0, 48, 56), (1, 0, 16), (2, 0, 16)] &&
    w686.S3.regions == [1168, 24, 16] && keeps w686.S4 [.rbx, .rdi, .r8, .r9, .r10, .r11] &&
    w686.S4.reg .rax == some (.load 0 168 8) && w686.S4.reg .rcx == some (.lit 384307168202282325) &&
    w686.S4.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    w686.S4.reg .rsi == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) && w686.S4.reg .rbp == some (.load 0 104 8) &&
    w686.S4.reg .rsp == some (.ptr 0 16) && w686.S4.reg .r12 == some (.load 0 112 8) &&
    w686.S4.reg .r13 == some (.load 0 192 8) && w686.S4.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w686.S4.reg .r15 == some (.load 0 56 8) &&
    loadSym w686.S4.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w686.S4.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w686.S4.mem 0 48 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym w686.S4.mem 2 8 8 == .ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8) &&
    loadSym w686.S4.mem 2 0 8 == .load 1 0 8 &&
loadSym w686.S4.mem 1 8 8 == .bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1
      8 8) (.load 1 16 8)) &&
loadSym w686.S4.mem 1 0 8 == .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1
      16 8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8)) &&
    writesWithin w686.S4 [(0, 48, 56), (0, 96, 104), (0, 176, 184), (1, 0, 16), (2, 0, 16)] &&
    w686.S4.regions == [1168, 24, 16] && keeps w686.S5 [.r9, .r10, .r11] &&
    w686.S5.reg .rax == some (.bin .shl .W64 (.lit 1) (.load 0 184 8)) && w686.S5.reg .rbx == some (.load 0 32 8) &&
    w686.S5.reg .rcx == some (.ptr 0 336) && w686.S5.reg .rdx == some (.ptr 0 352) &&
w686.S5.reg .rsi == some (.un .trunc .W32 (.label t26L)) &&
w686.S5.reg .rdi == some (.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184 8))
      (.bin .add .W64 (.reg .r14) (.lit 1))) (.lit 1)) (.load 0 184 8)) &&
    w686.S5.reg .rbp == some (.load 0 104 8) && w686.S5.reg .rsp == some (.ptr 0 8) &&
    w686.S5.reg .r8 == some (.load 0 40 8) && w686.S5.reg .r12 == some (.load 0 112 8) &&
    w686.S5.reg .r13 == some (.load 0 192 8) && w686.S5.reg .r14 == some (.load 0 40 8) &&
    w686.S5.reg .r15 == some (.load 0 56 8) && loadSym w686.S5.mem 0 8 8 == .retAddr &&
loadSym w686.S5.mem 0 400 8 == .bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184
      8)) (.bin .add .W64 (.reg .r14) (.lit 1))) (.lit 1)) (.load 0 184 8) &&
    loadSym w686.S5.mem 0 392 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym w686.S5.mem 0 384 8 == .bin .shl .W64 (.lit 1) (.load 0 184 8) &&
    loadSym w686.S5.mem 0 376 8 == .load 0 40 8 && loadSym w686.S5.mem 0 368 8 == .ptr 0 336 &&
    loadSym w686.S5.mem 0 360 8 == .ptr 0 328 && loadSym w686.S5.mem 0 352 8 == .ptr 0 128 &&
    loadSym w686.S5.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w686.S5.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w686.S5.mem 0 48 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym w686.S5.mem 2 8 8 == .ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8) &&
    loadSym w686.S5.mem 2 0 8 == .load 1 0 8 &&
loadSym w686.S5.mem 1 8 8 == .bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1
      8 8) (.load 1 16 8)) &&
loadSym w686.S5.mem 1 0 8 == .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1
      16 8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8)) &&
writesWithin w686.S5 [(0, 8, 16), (0, 48, 56), (0, 96, 104), (0, 176, 184), (0, 352, 408), (1, 0, 16), (2, 0, 16)] &&
    w686.S5.regions == [1168, 24, 16] && keeps w686.S6 [.rax, .rdx, .r8, .r9, .r10, .r11] &&
    w686.S6.reg .rbx == some (.reg .r8) && w686.S6.reg .rcx == some (.load 0 80 8) &&
    w686.S6.reg .rsi == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) && w686.S6.reg .rdi == some (.reg .rax) &&
    w686.S6.reg .rbp == some (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8)) &&
    w686.S6.reg .rsp == some (.ptr 0 8) && w686.S6.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w686.S6.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    w686.S6.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w686.S6.reg .r15 == some (.load 1 0 8) &&
    loadSym w686.S6.mem 0 8 8 == .retAddr && loadSym w686.S6.mem 0 48 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym w686.S6.mem 2 8 8 == .ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8) &&
    loadSym w686.S6.mem 2 0 8 == .load 1 0 8 &&
loadSym w686.S6.mem 1 8 8 == .bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1
      8 8) (.load 1 16 8)) &&
loadSym w686.S6.mem 1 0 8 == .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1
      16 8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8)) &&
    writesWithin w686.S6 [(0, 8, 16), (0, 48, 56), (1, 0, 16), (2, 0, 16)] && w686.S6.regions == [1168, 24, 16] &&
    keeps w686.S7 [.rax, .rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13] &&
w686.S7.reg .rcx == some (.bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16
      8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8))) &&
w686.S7.reg .rsi == some (.bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8
      8) (.load 1 16 8))) && w686.S7.reg .rdi == some (.ptr 0 32) &&
    w686.S7.reg .rbp == some (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8)) &&
    w686.S7.reg .rsp == some (.ptr 0 8) && w686.S7.reg .r14 == some (.reg .rax) &&
    w686.S7.reg .r15 == some (.load 1 0 8) && loadSym w686.S7.mem 0 8 8 == .retAddr &&
    loadSym w686.S7.mem 0 24 8 == .reg .r14 &&
loadSym w686.S7.mem 1 8 8 == .bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1
      8 8) (.load 1 16 8)) &&
loadSym w686.S7.mem 1 0 8 == .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1
      16 8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8)) && writesWithin w686.S7 [(0, 8, 16), (0, 24, 32), (1, 0, 16)] &&
    w686.S7.regions == [1168, 24, 16]) = true := by
  decide +kernel

theorem w706_ok : (keeps w706.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r9, .r10, .r11, .r15] &&
    w706.S0.reg .rax == some (.reg .r14) && w706.S0.reg .rsp == some (.ptr 0 16) &&
    w706.S0.reg .r8 == some (.load 0 40 8) && w706.S0.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w706.S0.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    w706.S0.reg .r14 == some (.bin .add .W64 (.load 0 24 8) (.lit 1)) &&
    loadSym w706.S0.mem 0 48 8 == .bin .add .W64 (.load 0 24 8) (.lit 1) && loadSym w706.S0.mem 1 8 8 == .reg .rbp &&
    loadSym w706.S0.mem 1 0 8 == .reg .r15 && writesWithin w706.S0 [(0, 48, 56), (1, 0, 16)] &&
    w706.S0.regions == [1168, 16] && keeps w706.S1 [.rbx, .rdx, .rdi, .rbp, .r9, .r10, .r11, .r15] &&
    w706.S1.reg .rax == some (.reg .r14) && w706.S1.reg .rcx == some (.load 0 80 8) &&
    w706.S1.reg .rsi == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) && w706.S1.reg .rsp == some (.ptr 0 16) &&
    w706.S1.reg .r8 == some (.load 0 40 8) && w706.S1.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w706.S1.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    w706.S1.reg .r14 == some (.bin .add .W64 (.load 0 24 8) (.lit 1)) &&
    loadSym w706.S1.mem 0 48 8 == .bin .add .W64 (.load 0 24 8) (.lit 1) && loadSym w706.S1.mem 1 8 8 == .reg .rbp &&
    loadSym w706.S1.mem 1 0 8 == .reg .r15 && writesWithin w706.S1 [(0, 48, 56), (1, 0, 16)] &&
    w706.S1.regions == [1168, 16] && keeps w706.S2 [.rbx, .rdi, .r9, .r10, .r11] &&
    w706.S2.reg .rax == some (.load 0 168 8) && w706.S2.reg .rcx == some (.lit 384307168202282325) &&
    w706.S2.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    w706.S2.reg .rsi == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) && w706.S2.reg .rbp == some (.load 0 104 8) &&
    w706.S2.reg .rsp == some (.ptr 0 16) && w706.S2.reg .r8 == some (.load 0 40 8) &&
    w706.S2.reg .r12 == some (.load 0 112 8) && w706.S2.reg .r13 == some (.load 0 192 8) &&
    w706.S2.reg .r14 == some (.bin .add .W64 (.load 0 24 8) (.lit 1)) && w706.S2.reg .r15 == some (.load 0 56 8) &&
    loadSym w706.S2.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w706.S2.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w706.S2.mem 0 48 8 == .bin .add .W64 (.load 0 24 8) (.lit 1) && loadSym w706.S2.mem 1 8 8 == .reg .rbp &&
    loadSym w706.S2.mem 1 0 8 == .reg .r15 &&
    writesWithin w706.S2 [(0, 48, 56), (0, 96, 104), (0, 176, 184), (1, 0, 16)] && w706.S2.regions == [1168, 16] &&
    keeps w706.S3 [.r9, .r10, .r11] && w706.S3.reg .rax == some (.bin .shl .W64 (.lit 1) (.load 0 184 8)) &&
    w706.S3.reg .rbx == some (.load 0 32 8) && w706.S3.reg .rcx == some (.ptr 0 336) &&
    w706.S3.reg .rdx == some (.ptr 0 352) &&
w706.S3.reg .rsi == some (.un .trunc .W32 (.label t26L)) &&
w706.S3.reg .rdi == some (.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184 8))
      (.bin .add .W64 (.load 0 24 8) (.lit 1))) (.lit 1)) (.load 0 184 8)) &&
    w706.S3.reg .rbp == some (.load 0 104 8) && w706.S3.reg .rsp == some (.ptr 0 8) &&
    w706.S3.reg .r8 == some (.load 0 40 8) && w706.S3.reg .r12 == some (.load 0 112 8) &&
    w706.S3.reg .r13 == some (.load 0 192 8) && w706.S3.reg .r14 == some (.load 0 40 8) &&
    w706.S3.reg .r15 == some (.load 0 56 8) && loadSym w706.S3.mem 0 8 8 == .retAddr &&
loadSym w706.S3.mem 0 400 8 == .bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184
      8)) (.bin .add .W64 (.load 0 24 8) (.lit 1))) (.lit 1)) (.load 0 184 8) &&
    loadSym w706.S3.mem 0 392 8 == .bin .add .W64 (.load 0 24 8) (.lit 1) &&
    loadSym w706.S3.mem 0 384 8 == .bin .shl .W64 (.lit 1) (.load 0 184 8) &&
    loadSym w706.S3.mem 0 376 8 == .load 0 40 8 && loadSym w706.S3.mem 0 368 8 == .ptr 0 336 &&
    loadSym w706.S3.mem 0 360 8 == .ptr 0 328 && loadSym w706.S3.mem 0 352 8 == .ptr 0 128 &&
    loadSym w706.S3.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w706.S3.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym w706.S3.mem 0 48 8 == .bin .add .W64 (.load 0 24 8) (.lit 1) && loadSym w706.S3.mem 1 8 8 == .reg .rbp &&
    loadSym w706.S3.mem 1 0 8 == .reg .r15 &&
    writesWithin w706.S3 [(0, 8, 16), (0, 48, 56), (0, 96, 104), (0, 176, 184), (0, 352, 408), (1, 0, 16)] &&
    w706.S3.regions == [1168, 16] && keeps w706.S4 [.rdx, .rbp, .r9, .r10, .r11, .r15] &&
    w706.S4.reg .rax == some (.reg .r14) && w706.S4.reg .rbx == some (.load 0 40 8) &&
    w706.S4.reg .rcx == some (.load 0 80 8) && w706.S4.reg .rsi == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) &&
    w706.S4.reg .rdi == some (.reg .r14) && w706.S4.reg .rsp == some (.ptr 0 8) &&
    w706.S4.reg .r8 == some (.load 0 40 8) && w706.S4.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w706.S4.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    w706.S4.reg .r14 == some (.bin .add .W64 (.load 0 24 8) (.lit 1)) && loadSym w706.S4.mem 0 8 8 == .retAddr &&
    loadSym w706.S4.mem 0 48 8 == .bin .add .W64 (.load 0 24 8) (.lit 1) && loadSym w706.S4.mem 1 8 8 == .reg .rbp &&
    loadSym w706.S4.mem 1 0 8 == .reg .r15 && writesWithin w706.S4 [(0, 8, 16), (0, 48, 56), (1, 0, 16)] &&
    w706.S4.regions == [1168, 16]) = true := by
  decide +kernel

theorem w730_ok : (keeps w730.S0 [.rbx, .rsi, .rdi, .r9, .r10, .r11, .r14] &&
    w730.S0.reg .rax == some (.load 0 168 8) && w730.S0.reg .rcx == some (.lit 384307168202282325) &&
    w730.S0.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    w730.S0.reg .rbp == some (.load 0 104 8) && w730.S0.reg .rsp == some (.ptr 0 16) &&
    w730.S0.reg .r8 == some (.reg .rbx) && w730.S0.reg .r12 == some (.load 0 112 8) &&
    w730.S0.reg .r13 == some (.load 0 192 8) && w730.S0.reg .r15 == some (.load 0 56 8) &&
    loadSym w730.S0.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w730.S0.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    writesWithin w730.S0 [(0, 96, 104), (0, 176, 184)] && w730.S0.regions == [1168] &&
    keeps w730.S1 [.r9, .r10, .r11] && w730.S1.reg .rax == some (.bin .shl .W64 (.lit 1) (.load 0 184 8)) &&
    w730.S1.reg .rbx == some (.load 0 32 8) && w730.S1.reg .rcx == some (.ptr 0 336) &&
    w730.S1.reg .rdx == some (.ptr 0 352) &&
w730.S1.reg .rsi == some (.un .trunc .W32 (.label t26L)) &&
w730.S1.reg .rdi == some (.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184 8))
      (.reg .r14)) (.lit 1)) (.load 0 184 8)) && w730.S1.reg .rbp == some (.load 0 104 8) &&
    w730.S1.reg .rsp == some (.ptr 0 8) && w730.S1.reg .r8 == some (.load 0 40 8) &&
    w730.S1.reg .r12 == some (.load 0 112 8) && w730.S1.reg .r13 == some (.load 0 192 8) &&
    w730.S1.reg .r14 == some (.load 0 40 8) && w730.S1.reg .r15 == some (.load 0 56 8) &&
    loadSym w730.S1.mem 0 8 8 == .retAddr &&
loadSym w730.S1.mem 0 400 8 == .bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184
      8)) (.reg .r14)) (.lit 1)) (.load 0 184 8) && loadSym w730.S1.mem 0 392 8 == .reg .r14 &&
    loadSym w730.S1.mem 0 384 8 == .bin .shl .W64 (.lit 1) (.load 0 184 8) &&
    loadSym w730.S1.mem 0 376 8 == .load 0 40 8 && loadSym w730.S1.mem 0 368 8 == .ptr 0 336 &&
    loadSym w730.S1.mem 0 360 8 == .ptr 0 328 && loadSym w730.S1.mem 0 352 8 == .ptr 0 128 &&
    loadSym w730.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym w730.S1.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    writesWithin w730.S1 [(0, 8, 16), (0, 96, 104), (0, 176, 184), (0, 352, 408)] &&
    w730.S1.regions == [1168]) = true := by
  decide +kernel

end

end X86.Pilot.WhirCommitWalks
