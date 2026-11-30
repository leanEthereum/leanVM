module

public import X86.Pilot.WhirCommitWalks
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walks from the encode's division to the top layers' free
-/

namespace X86.Pilot.WhirCommitWalks

open X86.Sym X86.Code.F.Whir_commit_words

@[expose] public section

/-- Walk `w207` from directive 207, `movq %rax, 296(%rsp)`. -/
def S207 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w256` from directive 256, `movq %rax, %r15`. -/
def S256 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w272` from directive 272, `shlq $12, %rbp`. -/
def S272 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w282` from directive 282, `xorl %edx, %edx`. -/
def S282 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w308` from directive 308, `.LWhir_commit_words_30:`. -/
def S308 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w352` from directive 352, `movq %rax, %rbx`. -/
def S352 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w368` from directive 368, `movq %rax, %r8`. -/
def S368 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w386` from directive 386, `xorl %r14d, %r14d`. -/
def S386 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w413` from directive 413, `testq %rbx, %rbx`. -/
def S413 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w417` from directive 417, `.LWhir_commit_words_56:`. -/
def S417 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w207 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    207 S207
sym_walk w256 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    256 S256
sym_walk w272 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    272 S272
sym_walk w282 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    282 S282
sym_walk w308 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    308 S308
sym_walk w352 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    352 S352
sym_walk w368 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    368 S368
sym_walk w386 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    386 S386
sym_walk w413 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    413 S413
sym_walk w417 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    417 S417

theorem w207_ok : (csOk w207.S0 && keeps w207.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w207.S0.reg .rcx == some (.bin .mul .W64 (.reg .rax) (.reg .rsi)) && w207.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w207.S0.mem 0 312 8 == .reg .rax && writesWithin w207.S0 [(0, 312, 320)] && w207.S0.regions == [1168] &&
    csOk w207.S1 && keeps w207.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w207.S1.reg .rax == some (.un .popcnt .W64 (.reg .rax)) &&
    w207.S1.reg .rcx == some (.bin .mul .W64 (.reg .rax) (.reg .rsi)) && w207.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym w207.S1.mem 0 312 8 == .reg .rax && writesWithin w207.S1 [(0, 312, 320)] && w207.S1.regions == [1168] &&
    keeps w207.S2 [.r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w207.S2.reg .rbx == some (.bin .shl .W64 (.reg .r8) (.load 0 1152 8)) && w207.S2.reg .rdx == some (.ptr 0 856) &&
    w207.S2.reg .rsi == some (.ptr 0 312) && w207.S2.reg .rsp == some (.ptr 0 16) &&
    w207.S2.reg .r14 == some (.lit 9223372036854775800) && loadSym w207.S2.mem 0 392 8 == .ptr 0 344 &&
    loadSym w207.S2.mem 0 384 8 == .ptr 0 312 && loadSym w207.S2.mem 0 376 8 == .reg .r8 &&
    loadSym w207.S2.mem 0 368 8 == .load 0 72 8 && loadSym w207.S2.mem 0 360 8 == .ptr 0 856 &&
    loadSym w207.S2.mem 0 352 8 == .ptr 0 216 && loadSym w207.S2.mem 0 872 8 == .ptr 0 312 &&
    loadSym w207.S2.mem 0 864 8 == .ptr 0 216 && loadSym w207.S2.mem 0 856 8 == .ptr 0 23 &&
loadSym w207.S2.mem 0 344 8 == .ite (.cmp .eq .W8 (.bin .and .W8 (.reg .rdi) (.reg .rdi)) (.lit 0)) (.reg .rsi) (.lit
      1) && loadSym w207.S2.mem 0 312 8 == .reg .rax &&
    writesWithin w207.S2 [(0, 312, 320), (0, 344, 400), (0, 856, 880)] && w207.S2.regions == [1168] &&
    keeps w207.S3 [.r8, .r9, .r10, .r11, .r13] && w207.S3.reg .rax == some (.ptr 0 352) &&
    w207.S3.reg .rbx == some (.bin .shl .W64 (.reg .r8) (.load 0 1152 8)) && w207.S3.reg .rdx == some (.ptr 0 32) &&
    w207.S3.reg .rsi == some (.un .trunc .W32 (.label t30L)) && w207.S3.reg .rsp == some (.ptr 0 8) &&
    w207.S3.reg .r12 == some (.lit 0) &&
    w207.S3.reg .r14 == some (.lit 9223372036854775800) && w207.S3.reg .r15 == some (.lit 8) &&
    loadSym w207.S3.mem 0 8 8 == .retAddr && loadSym w207.S3.mem 0 40 8 == .lit 8 &&
    loadSym w207.S3.mem 0 32 8 == .ptr 0 352 && loadSym w207.S3.mem 0 392 8 == .ptr 0 344 &&
    loadSym w207.S3.mem 0 384 8 == .ptr 0 312 && loadSym w207.S3.mem 0 376 8 == .reg .r8 &&
    loadSym w207.S3.mem 0 368 8 == .load 0 72 8 && loadSym w207.S3.mem 0 360 8 == .ptr 0 856 &&
    loadSym w207.S3.mem 0 352 8 == .ptr 0 216 && loadSym w207.S3.mem 0 872 8 == .ptr 0 312 &&
    loadSym w207.S3.mem 0 864 8 == .ptr 0 216 && loadSym w207.S3.mem 0 856 8 == .ptr 0 23 &&
loadSym w207.S3.mem 0 344 8 == .ite (.cmp .eq .W8 (.bin .and .W8 (.reg .rdi) (.reg .rdi)) (.lit 0)) (.reg .rsi) (.lit
      1) && loadSym w207.S3.mem 0 312 8 == .reg .rax &&
    writesWithin w207.S3 [(0, 8, 16), (0, 32, 48), (0, 312, 320), (0, 344, 400), (0, 856, 880)] &&
    w207.S3.regions == [1168] && keeps w207.S4 [.r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w207.S4.reg .rbx == some (.bin .shl .W64 (.reg .r8) (.load 0 1152 8)) && w207.S4.reg .rdx == some (.ptr 0 856) &&
    w207.S4.reg .rsi == some (.lit 8) && w207.S4.reg .rsp == some (.ptr 0 8) &&
    w207.S4.reg .r14 == some (.lit 9223372036854775800) && loadSym w207.S4.mem 0 8 8 == .retAddr &&
    loadSym w207.S4.mem 0 392 8 == .ptr 0 344 && loadSym w207.S4.mem 0 384 8 == .ptr 0 312 &&
    loadSym w207.S4.mem 0 376 8 == .reg .r8 && loadSym w207.S4.mem 0 368 8 == .load 0 72 8 &&
    loadSym w207.S4.mem 0 360 8 == .ptr 0 856 && loadSym w207.S4.mem 0 352 8 == .ptr 0 216 &&
    loadSym w207.S4.mem 0 872 8 == .ptr 0 312 && loadSym w207.S4.mem 0 864 8 == .ptr 0 216 &&
    loadSym w207.S4.mem 0 856 8 == .ptr 0 23 &&
loadSym w207.S4.mem 0 344 8 == .ite (.cmp .eq .W8 (.bin .and .W8 (.reg .rdi) (.reg .rdi)) (.lit 0)) (.reg .rsi) (.lit
      1) && loadSym w207.S4.mem 0 312 8 == .reg .rax &&
    writesWithin w207.S4 [(0, 8, 16), (0, 312, 320), (0, 344, 400), (0, 856, 880)] &&
    w207.S4.regions == [1168]) = true := by
  decide +kernel

theorem w256_ok : (keeps w256.S0 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w256.S0.reg .rax == some (.ptr 0 352) && w256.S0.reg .rdx == some (.ptr 0 32) &&
    w256.S0.reg .rsi == some (.un .trunc .W32 (.label t30L)) && w256.S0.reg .rdi == some (.reg .rbp) &&
    w256.S0.reg .rsp == some (.ptr 0 8) &&
    w256.S0.reg .r12 == some (.reg .rbp) && w256.S0.reg .r15 == some (.reg .rax) &&
    loadSym w256.S0.mem 0 8 8 == .retAddr && loadSym w256.S0.mem 0 40 8 == .reg .rax &&
    loadSym w256.S0.mem 0 32 8 == .ptr 0 352 && writesWithin w256.S0 [(0, 8, 16), (0, 32, 48)] &&
    w256.S0.regions == [1168] &&
    keeps w256.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w256.S1.reg .rsp == some (.ptr 0 16) && w256.S1.reg .r12 == some (.reg .rbp) &&
    w256.S1.reg .r15 == some (.reg .rax) && w256.S1.mem == [] && w256.S1.regions == [1168]) = true := by
  decide +kernel

theorem w272_ok : (keeps w272.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w272.S0.reg .rcx == some (.load 0 216 8) &&
w272.S0.reg .rbp == some (.ite (.cmp .ult .W64 (.reg .rbx) (.bin .shl .W64 (.reg .rbp) (.lit 12))) (.reg .rbx) (.bin
      .shl .W64 (.reg .rbp) (.lit 12))) && w272.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w272.S0.mem 0 320 8 == .load 0 216 8 && writesWithin w272.S0 [(0, 320, 328)] &&
    w272.S0.regions == [1168] && keeps w272.S1 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w272.S1.reg .rax == some (.ite (.cmp .ult .W64 (.reg .rbx) (.bin .shl .W64 (.reg .rbp) (.lit 12))) (.reg .rbx) (.bin
      .shl .W64 (.reg .rbp) (.lit 12))) && w272.S1.reg .rcx == some (.load 0 216 8) &&
    w272.S1.reg .rdx == some (.lit 0) &&
w272.S1.reg .rbp == some (.ite (.cmp .ult .W64 (.reg .rbx) (.bin .shl .W64 (.reg .rbp) (.lit 12))) (.reg .rbx) (.bin
      .shl .W64 (.reg .rbp) (.lit 12))) && w272.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym w272.S1.mem 0 320 8 == .load 0 216 8 && writesWithin w272.S1 [(0, 320, 328)] &&
    w272.S1.regions == [1168]) = true := by
  decide +kernel

theorem w282_ok : (keeps w282.S0 [.rax, .rbx, .rcx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w282.S0.reg .rdx == some (.load 0 24 8) && w282.S0.reg .rsi == some (.load 0 1152 8) &&
    w282.S0.reg .rsp == some (.ptr 0 16) && w282.S0.reg .r13 == some (.load 0 192 8) && w282.S0.mem == [] &&
    w282.S0.regions == [1168] && keeps w282.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w282.S1.reg .rdx == some (.load 0 24 8) && w282.S1.reg .rsi == some (.load 0 1152 8) &&
    w282.S1.reg .rdi == some (.un .tzcnt .W64 (.reg .rax)) && w282.S1.reg .rsp == some (.ptr 0 16) &&
    w282.S1.reg .r13 == some (.load 0 192 8) && w282.S1.mem == [] && w282.S1.regions == [1168] &&
    keeps w282.S2 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w282.S2.reg .rdx == some (.load 0 24 8) && w282.S2.reg .rsi == some (.load 0 1152 8) &&
    w282.S2.reg .rdi == some (.un .tzcnt .W64 (.reg .rax)) && w282.S2.reg .rsp == some (.ptr 0 16) &&
    w282.S2.reg .r13 == some (.load 0 192 8) && w282.S2.mem == [] && w282.S2.regions == [1168] &&
    keeps w282.S3 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w282.S3.reg .rax == some (.bin .shl .W64 (.reg .rcx) (.load 0 80 8)) &&
    w282.S3.reg .rdx == some (.load 0 24 8) && w282.S3.reg .rsi == some (.load 0 1152 8) &&
    w282.S3.reg .rdi == some (.un .tzcnt .W64 (.reg .rax)) && w282.S3.reg .rsp == some (.ptr 0 16) &&
    w282.S3.reg .r13 == some (.load 0 192 8) && w282.S3.mem == [] && w282.S3.regions == [1168] &&
    keeps w282.S4 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w282.S4.reg .rax == some (.load 0 1152 8) && w282.S4.reg .rdx == some (.load 0 24 8) &&
    w282.S4.reg .rsi == some (.load 0 1152 8) && w282.S4.reg .rdi == some (.un .tzcnt .W64 (.reg .rax)) &&
    w282.S4.reg .rsp == some (.ptr 0 16) && w282.S4.reg .r13 == some (.load 0 192 8) && w282.S4.mem == [] &&
    w282.S4.regions == [1168] && keeps w282.S5 [.rbx, .rcx, .rbp, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w282.S5.reg .rax == some (.bin .shl .W64 (.reg .rcx) (.load 0 80 8)) &&
    w282.S5.reg .rdx == some (.load 0 24 8) && w282.S5.reg .rsi == some (.load 0 1152 8) &&
w282.S5.reg .rdi == some (.bin .and .W32 (.bin .sub .W32 (.un .tzcnt .W64 (.reg .rax)) (.load 0 1152 8)) (.lit 63)) &&
    w282.S5.reg .rsp == some (.ptr 0 16) &&
w282.S5.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.un .tzcnt .W64 (.reg .rax))
      (.load 0 1152 8)) (.lit 63))) && w282.S5.reg .r13 == some (.load 0 192 8) &&
    loadSym w282.S5.mem 0 56 8 == .reg .r15 && loadSym w282.S5.mem 0 112 8 == .reg .r12 &&
    loadSym w282.S5.mem 0 224 8 == .load 0 1152 8 &&
    writesWithin w282.S5 [(0, 56, 64), (0, 112, 120), (0, 224, 232)] && w282.S5.regions == [1168] &&
    keeps w282.S6 [.rbx, .rbp, .r9, .r10, .r11, .r12, .r15] && w282.S6.reg .rax == some (.reg .rbp) &&
w282.S6.reg .rcx == some (.bin .and .W64 (.bin .sub .W64 (.lit 18158513697557839872) (.bin .shl .W64 (.lit 1) (.bin
      .and .W32 (.bin .sub .W32 (.un .tzcnt .W64 (.reg .rax)) (.load 0 1152 8)) (.lit 63)))) (.load 0 200 8)) &&
    w282.S6.reg .rdx == some (.lit 0) && w282.S6.reg .rsi == some (.reg .r14) &&
w282.S6.reg .rdi == some (.bin .and .W32 (.bin .sub .W32 (.un .tzcnt .W64 (.reg .rax)) (.load 0 1152 8)) (.lit 63)) &&
    w282.S6.reg .rsp == some (.ptr 0 16) &&
w282.S6.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.un .tzcnt .W64 (.reg .rax))
      (.load 0 1152 8)) (.lit 63))) && w282.S6.reg .r13 == some (.load 0 192 8) &&
w282.S6.reg .r14 == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.bin .sub .W32 (.un .tzcnt .W64 (.reg .rax)) (.load
      0 1152 8)) (.lit 63))) && loadSym w282.S6.mem 0 56 8 == .reg .r15 &&
    loadSym w282.S6.mem 0 112 8 == .reg .r12 && loadSym w282.S6.mem 0 224 8 == .load 0 1152 8 &&
    writesWithin w282.S6 [(0, 56, 64), (0, 112, 120), (0, 224, 232)] && w282.S6.regions == [1168]) = true := by
  decide +kernel

theorem w308_ok : (csOk w308.S0 && keeps w308.S0 [.rax, .rcx, .rsi, .r9, .r10, .r11] &&
    w308.S0.reg .rdx == some (.reg .rdi) &&
    w308.S0.reg .rdi == some (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit 63)) &&
    w308.S0.reg .rsp == some (.ptr 0 16) &&
w308.S0.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit
      63))) && loadSym w308.S0.mem 0 56 8 == .reg .r15 && loadSym w308.S0.mem 0 112 8 == .reg .r12 &&
    loadSym w308.S0.mem 0 328 8 == .reg .rsi && loadSym w308.S0.mem 0 224 8 == .reg .rdi &&
    writesWithin w308.S0 [(0, 56, 64), (0, 112, 120), (0, 224, 232), (0, 328, 336)] && w308.S0.regions == [1168] &&
    keeps w308.S1 [.rbx, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] && w308.S1.reg .rax == some (.reg .rbp) &&
w308.S1.reg .rcx == some (.bin .and .W64 (.bin .sub .W64 (.lit 18158513697557839872) (.bin .shl .W64 (.lit 1) (.bin
      .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit 63)))) (.load 0 200 8)) &&
    w308.S1.reg .rdx == some (.lit 0) && w308.S1.reg .rsi == some (.reg .r14) &&
    w308.S1.reg .rdi == some (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit 63)) &&
    w308.S1.reg .rsp == some (.ptr 0 16) &&
w308.S1.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit
      63))) &&
w308.S1.reg .r14 == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit 63)))
      && loadSym w308.S1.mem 0 56 8 == .reg .r15 && loadSym w308.S1.mem 0 112 8 == .reg .r12 &&
    loadSym w308.S1.mem 0 328 8 == .reg .rsi && loadSym w308.S1.mem 0 224 8 == .reg .rdi &&
    writesWithin w308.S1 [(0, 56, 64), (0, 112, 120), (0, 224, 232), (0, 328, 336)] && w308.S1.regions == [1168] &&
    csOk w308.S2 && keeps w308.S2 [.r9, .r10, .r11] &&
    w308.S2.reg .rdx == some (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rsi)) (.lit 63)) &&
    w308.S2.reg .rdi == some (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit 63)) &&
    w308.S2.reg .rsp == some (.ptr 0 16) &&
w308.S2.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit
      63))) && loadSym w308.S2.mem 0 184 8 == .bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rsi)) (.lit 63) &&
    loadSym w308.S2.mem 0 72 8 == .bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit 63) &&
    loadSym w308.S2.mem 0 328 8 == .reg .rsi && loadSym w308.S2.mem 0 224 8 == .reg .rdi &&
    writesWithin w308.S2 [(0, 72, 80), (0, 184, 192), (0, 224, 232), (0, 280, 288), (0, 328, 344)] &&
    w308.S2.regions == [1168] && csOk w308.S3 && keeps w308.S3 [.r9, .r10, .r11] &&
    w308.S3.reg .rax == some (.reg .rbp) && w308.S3.reg .rdx == some (.lit 0) &&
    w308.S3.reg .rdi == some (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit 63)) &&
    w308.S3.reg .rsp == some (.ptr 0 16) &&
w308.S3.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit
      63))) &&
loadSym w308.S3.mem 0 64 8 == .bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi))
      (.lit 63)) &&
    loadSym w308.S3.mem 0 184 8 == .bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rsi)) (.lit 63) &&
    loadSym w308.S3.mem 0 72 8 == .bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.reg .rdi)) (.lit 63) &&
    loadSym w308.S3.mem 0 328 8 == .reg .rsi && loadSym w308.S3.mem 0 224 8 == .reg .rdi &&
    writesWithin w308.S3 [(0, 64, 80), (0, 184, 192), (0, 224, 232), (0, 280, 288), (0, 328, 344)] &&
    w308.S3.regions == [1168] && csOk w308.S4 && keeps w308.S4 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w308.S4.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    w308.S4.reg .rdx == some (.bin .add .W64 (.reg .rax) (.lit 1)) && w308.S4.reg .rsp == some (.ptr 0 16) &&
    w308.S4.mem == [] && w308.S4.regions == [1168] && csOk w308.S5 && keeps w308.S5 [.rcx, .rsi, .r9, .r10, .r11] &&
    w308.S5.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    w308.S5.reg .rdx == some (.bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 1)) &&
w308.S5.reg .rdi == some (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit
      1)) (.lit 1))) (.lit 63)) && w308.S5.reg .rsp == some (.ptr 0 16) &&
w308.S5.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64 (.bin
      .add .W64 (.reg .rax) (.lit 1)) (.lit 1))) (.lit 63))) && loadSym w308.S5.mem 0 56 8 == .reg .r15 &&
    loadSym w308.S5.mem 0 112 8 == .reg .r12 && loadSym w308.S5.mem 0 328 8 == .reg .rsi &&
    loadSym w308.S5.mem 0 224 8 == .bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 1) &&
    writesWithin w308.S5 [(0, 56, 64), (0, 112, 120), (0, 224, 232), (0, 328, 336)] && w308.S5.regions == [1168] &&
    keeps w308.S6 [.rbx, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] && w308.S6.reg .rax == some (.reg .rbp) &&
    w308.S6.reg .rdx == some (.lit 0) && w308.S6.reg .rsi == some (.reg .r14) &&
w308.S6.reg .rdi == some (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit
      1)) (.lit 1))) (.lit 63)) && w308.S6.reg .rsp == some (.ptr 0 16) &&
w308.S6.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64 (.bin
      .add .W64 (.reg .rax) (.lit 1)) (.lit 1))) (.lit 63))) &&
w308.S6.reg .r14 == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64 (.bin
      .add .W64 (.reg .rax) (.lit 1)) (.lit 1))) (.lit 63))) && loadSym w308.S6.mem 0 56 8 == .reg .r15 &&
    loadSym w308.S6.mem 0 112 8 == .reg .r12 && loadSym w308.S6.mem 0 328 8 == .reg .rsi &&
    loadSym w308.S6.mem 0 224 8 == .bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 1) &&
    writesWithin w308.S6 [(0, 56, 64), (0, 112, 120), (0, 224, 232), (0, 328, 336)] && w308.S6.regions == [1168] &&
    csOk w308.S7 && keeps w308.S7 [.r9, .r10, .r11] &&
w308.S7.reg .rdx == some (.bin .and .W32 (.bin .sub .W32 (.bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit
      1)) (.reg .rsi)) (.lit 63)) &&
w308.S7.reg .rdi == some (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit
      1)) (.lit 1))) (.lit 63)) && w308.S7.reg .rsp == some (.ptr 0 16) &&
w308.S7.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64 (.bin
      .add .W64 (.reg .rax) (.lit 1)) (.lit 1))) (.lit 63))) &&
loadSym w308.S7.mem 0 184 8 == .bin .and .W32 (.bin .sub .W32 (.bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit 1))
      (.lit 1)) (.reg .rsi)) (.lit 63) &&
loadSym w308.S7.mem 0 72 8 == .bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64 (.bin .add .W64 (.reg .rax)
      (.lit 1)) (.lit 1))) (.lit 63) && loadSym w308.S7.mem 0 328 8 == .reg .rsi &&
    loadSym w308.S7.mem 0 224 8 == .bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 1) &&
    writesWithin w308.S7 [(0, 72, 80), (0, 184, 192), (0, 224, 232), (0, 280, 288), (0, 328, 344)] &&
    w308.S7.regions == [1168] && csOk w308.S8 && keeps w308.S8 [.r9, .r10, .r11] &&
    w308.S8.reg .rax == some (.reg .rbp) && w308.S8.reg .rdx == some (.lit 0) &&
w308.S8.reg .rdi == some (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit
      1)) (.lit 1))) (.lit 63)) && w308.S8.reg .rsp == some (.ptr 0 16) &&
w308.S8.reg .r8 == some (.bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64 (.bin
      .add .W64 (.reg .rax) (.lit 1)) (.lit 1))) (.lit 63))) &&
loadSym w308.S8.mem 0 64 8 == .bin .shl .W64 (.reg .rcx) (.bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64
      (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 1))) (.lit 63)) &&
loadSym w308.S8.mem 0 184 8 == .bin .and .W32 (.bin .sub .W32 (.bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit 1))
      (.lit 1)) (.reg .rsi)) (.lit 63) &&
loadSym w308.S8.mem 0 72 8 == .bin .and .W32 (.bin .sub .W32 (.reg .rdi) (.bin .sub .W64 (.bin .add .W64 (.reg .rax)
      (.lit 1)) (.lit 1))) (.lit 63) && loadSym w308.S8.mem 0 328 8 == .reg .rsi &&
    loadSym w308.S8.mem 0 224 8 == .bin .sub .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 1) &&
    writesWithin w308.S8 [(0, 64, 80), (0, 184, 192), (0, 224, 232), (0, 280, 288), (0, 328, 344)] &&
    w308.S8.regions == [1168]) = true := by
  decide +kernel

theorem w352_ok : (keeps w352.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w352.S0.reg .rbx == some (.bin .mul .W64 (.reg .rax) (.reg .rsi)) &&
    w352.S0.reg .rdi == some (.bin .shl .W64 (.bin .mul .W64 (.reg .rax) (.reg .rsi)) (.lit 4)) &&
    w352.S0.reg .rsp == some (.ptr 0 16) && loadSym w352.S0.mem 0 88 8 == .reg .rsi &&
    writesWithin w352.S0 [(0, 88, 96)] && w352.S0.regions == [1168] &&
    keeps w352.S1 [.rdx, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w352.S1.reg .rax == some (.load 0 184 8) && w352.S1.reg .rbx == some (.lit 0) &&
    w352.S1.reg .rsi == some (.bin .shl .W64 (.load 0 64 8) (.load 0 184 8)) &&
    w352.S1.reg .rdi == some (.bin .shl .W64 (.bin .mul .W64 (.reg .rax) (.reg .rsi)) (.lit 4)) &&
    w352.S1.reg .rsp == some (.ptr 0 16) && w352.S1.reg .r8 == some (.lit 8) &&
    loadSym w352.S1.mem 0 48 8 == .lit 0 && loadSym w352.S1.mem 0 40 8 == .lit 8 &&
    loadSym w352.S1.mem 0 32 8 == .lit 0 && loadSym w352.S1.mem 0 88 8 == .reg .rsi &&
    writesWithin w352.S1 [(0, 32, 56), (0, 88, 96)] && w352.S1.regions == [1168] &&
    keeps w352.S2 [.rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w352.S2.reg .rax == some (.reg .rbp) &&
    w352.S2.reg .rbx == some (.lit 0) && w352.S2.reg .rdx == some (.lit 0) &&
    w352.S2.reg .rsi == some (.bin .shl .W64 (.load 0 64 8) (.load 0 184 8)) &&
    w352.S2.reg .rdi == some (.bin .shl .W64 (.bin .mul .W64 (.reg .rax) (.reg .rsi)) (.lit 4)) &&
    w352.S2.reg .rsp == some (.ptr 0 16) && w352.S2.reg .r8 == some (.lit 8) &&
    loadSym w352.S2.mem 0 48 8 == .lit 0 && loadSym w352.S2.mem 0 40 8 == .lit 8 &&
    loadSym w352.S2.mem 0 32 8 == .lit 0 && loadSym w352.S2.mem 0 88 8 == .reg .rsi &&
    writesWithin w352.S2 [(0, 32, 56), (0, 88, 96)] && w352.S2.regions == [1168] &&
    keeps w352.S3 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w352.S3.reg .rbx == some (.bin .mul .W64 (.reg .rax) (.reg .rsi)) && w352.S3.reg .rsi == some (.lit 8) &&
    w352.S3.reg .rdi == some (.bin .shl .W64 (.bin .mul .W64 (.reg .rax) (.reg .rsi)) (.lit 4)) &&
    w352.S3.reg .rsp == some (.ptr 0 8) && loadSym w352.S3.mem 0 8 8 == .retAddr &&
    loadSym w352.S3.mem 0 88 8 == .reg .rsi && writesWithin w352.S3 [(0, 8, 16), (0, 88, 96)] &&
    w352.S3.regions == [1168]) = true := by
  decide +kernel

theorem w368_ok : (csOk w368.S0 && keeps w368.S0 [.rcx, .rdx, .rdi, .r9, .r10, .r11] &&
    w368.S0.reg .rax == some (.load 0 184 8) &&
    w368.S0.reg .rsi == some (.bin .shl .W64 (.load 0 64 8) (.load 0 184 8)) &&
    w368.S0.reg .rsp == some (.ptr 0 16) && w368.S0.reg .r8 == some (.reg .rax) &&
    loadSym w368.S0.mem 0 48 8 == .lit 0 && loadSym w368.S0.mem 0 40 8 == .reg .rax &&
    loadSym w368.S0.mem 0 32 8 == .reg .rbx && writesWithin w368.S0 [(0, 32, 56)] && w368.S0.regions == [1168] &&
    csOk w368.S1 && keeps w368.S1 [.rcx, .rdi, .r9, .r10, .r11] && w368.S1.reg .rax == some (.reg .rbp) &&
    w368.S1.reg .rdx == some (.lit 0) && w368.S1.reg .rsi == some (.bin .shl .W64 (.load 0 64 8) (.load 0 184 8)) &&
    w368.S1.reg .rsp == some (.ptr 0 16) && w368.S1.reg .r8 == some (.reg .rax) &&
    loadSym w368.S1.mem 0 48 8 == .lit 0 && loadSym w368.S1.mem 0 40 8 == .reg .rax &&
    loadSym w368.S1.mem 0 32 8 == .reg .rbx && writesWithin w368.S1 [(0, 32, 56)] && w368.S1.regions == [1168] &&
    csOk w368.S2 && keeps w368.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r9, .r10, .r11] &&
    w368.S2.reg .rsp == some (.ptr 0 16) && w368.S2.reg .r8 == some (.reg .rax) && w368.S2.mem == [] &&
    w368.S2.regions == [1168]) = true := by
  decide +kernel

theorem w386_ok : (keeps w386.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w386.S0.reg .rax == some (.reg .rsi) && w386.S0.reg .rcx == some (.load 0 64 8) &&
    w386.S0.reg .rdx == some (.lit 0) && w386.S0.reg .rsp == some (.ptr 0 16) && w386.S0.reg .r14 == some (.lit 0) &&
    loadSym w386.S0.mem 0 176 8 == .bin .sub .W64 (.reg .rbp) (.reg .rdx) && writesWithin w386.S0 [(0, 176, 184)] &&
    w386.S0.regions == [1168] && keeps w386.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w386.S1.reg .rax == some (.bin .shl .W64 (.lit 1) (.load 0 184 8)) && w386.S1.reg .rcx == some (.ptr 0 336) &&
    w386.S1.reg .rdx == some (.ptr 0 352) &&
w386.S1.reg .rsi == some (.un .trunc .W32 (.label t26L)) &&
w386.S1.reg .rdi == some (.bin .shr .W64 (.bin .sub .W64 (.bin .shl .W64 (.lit 1) (.load 0 184 8)) (.lit 1)) (.load 0
      184 8)) && w386.S1.reg .rsp == some (.ptr 0 8) && w386.S1.reg .r14 == some (.reg .r8) &&
    loadSym w386.S1.mem 0 8 8 == .retAddr &&
loadSym w386.S1.mem 0 400 8 == .bin .shr .W64 (.bin .sub .W64 (.bin .shl .W64 (.lit 1) (.load 0 184 8)) (.lit 1))
      (.load 0 184 8) && loadSym w386.S1.mem 0 392 8 == .lit 0 &&
    loadSym w386.S1.mem 0 384 8 == .bin .shl .W64 (.lit 1) (.load 0 184 8) &&
    loadSym w386.S1.mem 0 376 8 == .reg .r8 && loadSym w386.S1.mem 0 368 8 == .ptr 0 336 &&
    loadSym w386.S1.mem 0 360 8 == .ptr 0 328 && loadSym w386.S1.mem 0 352 8 == .ptr 0 128 &&
    loadSym w386.S1.mem 0 176 8 == .bin .sub .W64 (.reg .rbp) (.reg .rdx) &&
    writesWithin w386.S1 [(0, 8, 16), (0, 176, 184), (0, 352, 408)] && w386.S1.regions == [1168]) = true := by
  decide +kernel

theorem w413_ok : (keeps w413.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w413.S0.reg .rdi == some (.load 0 72 8) && w413.S0.reg .rsp == some (.ptr 0 16) &&
    w413.S0.reg .r8 == some (.load 0 64 8) && w413.S0.reg .r14 == some (.lit 9223372036854775800) &&
    loadSym w413.S0.mem 0 56 8 == .reg .r15 && loadSym w413.S0.mem 0 112 8 == .reg .r12 &&
    writesWithin w413.S0 [(0, 56, 64), (0, 112, 120)] && w413.S0.regions == [1168] &&
    keeps w413.S1 [.rbx, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] && w413.S1.reg .rax == some (.reg .rbp) &&
w413.S1.reg .rcx == some (.bin .and .W64 (.bin .sub .W64 (.lit 18158513697557839872) (.bin .shl .W64 (.lit 1) (.load 0
      72 8))) (.load 0 200 8)) && w413.S1.reg .rdx == some (.lit 0) &&
    w413.S1.reg .rsi == some (.lit 9223372036854775800) && w413.S1.reg .rdi == some (.load 0 72 8) &&
    w413.S1.reg .rsp == some (.ptr 0 16) && w413.S1.reg .r8 == some (.load 0 64 8) &&
    w413.S1.reg .r14 == some (.bin .shl .W64 (.lit 1) (.load 0 72 8)) && loadSym w413.S1.mem 0 56 8 == .reg .r15 &&
    loadSym w413.S1.mem 0 112 8 == .reg .r12 && writesWithin w413.S1 [(0, 56, 64), (0, 112, 120)] &&
    w413.S1.regions == [1168] && csOk w413.S2 && keeps w413.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w413.S2.reg .rdi == some (.reg .r14) && w413.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym w413.S2.mem 0 8 8 == .retAddr && writesWithin w413.S2 [(0, 8, 16)] &&
    w413.S2.regions == [1168]) = true := by
  decide +kernel

theorem w417_ok : (keeps w417.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w417.S0.reg .rdi == some (.load 0 72 8) && w417.S0.reg .rsp == some (.ptr 0 16) &&
    w417.S0.reg .r8 == some (.load 0 64 8) && w417.S0.reg .r14 == some (.lit 9223372036854775800) &&
    loadSym w417.S0.mem 0 56 8 == .reg .r15 && loadSym w417.S0.mem 0 112 8 == .reg .r12 &&
    writesWithin w417.S0 [(0, 56, 64), (0, 112, 120)] && w417.S0.regions == [1168] &&
    keeps w417.S1 [.rbx, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] && w417.S1.reg .rax == some (.reg .rbp) &&
w417.S1.reg .rcx == some (.bin .and .W64 (.bin .sub .W64 (.lit 18158513697557839872) (.bin .shl .W64 (.lit 1) (.load 0
      72 8))) (.load 0 200 8)) && w417.S1.reg .rdx == some (.lit 0) &&
    w417.S1.reg .rsi == some (.lit 9223372036854775800) && w417.S1.reg .rdi == some (.load 0 72 8) &&
    w417.S1.reg .rsp == some (.ptr 0 16) && w417.S1.reg .r8 == some (.load 0 64 8) &&
    w417.S1.reg .r14 == some (.bin .shl .W64 (.lit 1) (.load 0 72 8)) && loadSym w417.S1.mem 0 56 8 == .reg .r15 &&
    loadSym w417.S1.mem 0 112 8 == .reg .r12 && writesWithin w417.S1 [(0, 56, 64), (0, 112, 120)] &&
    w417.S1.regions == [1168]) = true := by
  decide +kernel

end

end X86.Pilot.WhirCommitWalks
