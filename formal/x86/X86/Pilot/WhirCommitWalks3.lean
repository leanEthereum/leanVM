module

public import X86.Pilot.WhirCommitWalks
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walks from the blocks' division to the Merkle tree
-/

namespace X86.Pilot.WhirCommitWalks

open X86.Sym X86.Code.F.Whir_commit_words

@[expose] public section

/-- Walk `w435` from directive 435, `movq %rdi, 56(%rsp)`. -/
def S435 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w456` from directive 456, `movq %rax, %rbx`. -/
def S456 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w474` from directive 474, `.LWhir_commit_words_77:`; regions 1 at `.reg .rax` -24. -/
def S474 : SState := ((init [1168, 32] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 24
/-- Walk `w507` from directive 507, `cmpq $0, 8(%rsp)`. -/
def S507 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w511` from directive 511, `.LWhir_commit_words_80:`. -/
def S511 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w516` from directive 516, `.LWhir_commit_words_82:`. -/
def S516 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w521` from directive 521, `testq %rax, %rax`; regions 1 at `.reg .rax`. -/
def S521 : SState := ((init [1168, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 0
/-- Walk `w538` from directive 538, `.LWhir_commit_words_84:`; regions 1 at `.reg .rax` -8, 2 at `.load 0 296 8`. -/
def S538 : SState := (((init [1168, 16, 64] [(.r12, .ptr 0 128), (.r13, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.reg .rax) 1 8).withAlias (.load 0 296 8) 2 0
/-- Walk `w549` from directive 549, `movq 120(%rsp), %rax`. -/
def S549 : SState := (init [1168] [(.r12, .ptr 0 128), (.r13, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w564` from directive 564, `cmpq 16(%rsp), %rbp`; regions 1 at `.bin .add .W64 (.lit 24) (.bin .add .W64
(.reg .r15) (.reg .r14))` -24, 2 at `.load 0 296 8`. -/
def S564 : SState := (((init [1168, 32, 64] [(.r12, .ptr 0 128), (.r13, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.lit 24) (.bin .add .W64 (.reg .r15) (.reg .r14))) 1 24).withAlias (.load 0 296 8) 2
    0
/-- Walk `w568` from directive 568, `movq 24(%rsp), %r15`; regions 1 at `.bin .add .W64 (.lit 24) (.bin .add .W64
(.load 0 40 8) (.reg .r14))` -24, 2 at `.load 0 296 8`. -/
def S568 : SState := (((init [1168, 32, 64] [(.r12, .ptr 0 128), (.r13, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.lit 24) (.bin .add .W64 (.load 0 40 8) (.reg .r14))) 1 24).withAlias (.load 0 296
    8) 2 0

sym_walk w435 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    435 S435
sym_walk w456 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    456 S456
sym_walk w474 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    474 S474
sym_walk w507 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    507 S507
sym_walk w511 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    511 S511
sym_walk w516 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    516 S516
sym_walk w521 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    521 S521
sym_walk w538 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    538 S538
sym_walk w549 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    549 S549
sym_walk w564 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    564 S564
sym_walk w568 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    568 S568

theorem w435_ok : (keeps w435.S0 [.rbp, .r8, .r9, .r10, .r11, .r13, .r14] && w435.S0.reg .rax == some (.ptr 0 304) &&
    w435.S0.reg .rbx == some (.lit 8) && w435.S0.reg .rdx == some (.ptr 0 352) &&
    w435.S0.reg .rsi == some (.un .trunc .W32 (.label t27L)) && w435.S0.reg .rdi == some (.lit 0) &&
    w435.S0.reg .rsp == some (.ptr 0 8) &&
    w435.S0.reg .r12 == some (.reg .r8) &&
w435.S0.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.reg .rax) (.bin
      .shr .W64 (.reg .rcx) (.reg .rdi))) && loadSym w435.S0.mem 0 8 8 == .retAddr &&
    loadSym w435.S0.mem 0 416 8 == .lit 0 && loadSym w435.S0.mem 0 408 8 == .lit 0 &&
    loadSym w435.S0.mem 0 400 8 == .lit 1 && loadSym w435.S0.mem 0 392 8 == .lit 8 &&
    loadSym w435.S0.mem 0 384 8 == .label ".Lanon.1857986d5c33f104646d32d847f0371c.5" &&
    loadSym w435.S0.mem 0 376 8 == .ptr 0 304 && loadSym w435.S0.mem 0 368 8 == .ptr 0 224 &&
    loadSym w435.S0.mem 0 360 8 == .ptr 0 320 && loadSym w435.S0.mem 0 352 8 == .ptr 0 128 &&
    loadSym w435.S0.mem 0 24 8 == .lit 0 && loadSym w435.S0.mem 0 72 8 == .reg .rdi &&
    writesWithin w435.S0 [(0, 8, 16), (0, 24, 32), (0, 72, 80), (0, 352, 424)] && w435.S0.regions == [1168] &&
    keeps w435.S1 [.rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] && w435.S1.reg .rax == some (.lit 32) &&
    w435.S1.reg .rbx == some (.lit 8) && w435.S1.reg .rcx == some (.bin .mul .W64 (.reg .r8) (.lit 8)) &&
    w435.S1.reg .rdx == some (.load 0 56 8) && w435.S1.reg .rdi == some (.lit 0) &&
    w435.S1.reg .rsp == some (.ptr 0 16) && w435.S1.reg .r12 == some (.reg .rdi) &&
w435.S1.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.reg .rax) (.bin
      .shr .W64 (.reg .rcx) (.reg .rdi))) && loadSym w435.S1.mem 0 24 8 == .lit 0 &&
    loadSym w435.S1.mem 0 72 8 == .reg .rdi && writesWithin w435.S1 [(0, 24, 32), (0, 72, 80)] &&
    w435.S1.regions == [1168] && keeps w435.S2 [.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w435.S2.reg .rsi == some (.lit 8) &&
w435.S2.reg .rdi == some (.bin .shl .W64 (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi)))
      (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.lit 5)) && w435.S2.reg .rsp == some (.ptr 0 8) &&
    w435.S2.reg .r12 == some (.reg .r8) &&
w435.S2.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.reg .rax) (.bin
      .shr .W64 (.reg .rcx) (.reg .rdi))) && loadSym w435.S2.mem 0 8 8 == .retAddr &&
    loadSym w435.S2.mem 0 72 8 == .reg .rdi && writesWithin w435.S2 [(0, 8, 16), (0, 72, 80)] &&
    w435.S2.regions == [1168] && keeps w435.S3 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
w435.S3.reg .rdi == some (.bin .shl .W64 (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi)))
      (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.lit 5)) && w435.S3.reg .rsp == some (.ptr 0 16) &&
w435.S3.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.reg .rax) (.bin
      .shr .W64 (.reg .rcx) (.reg .rdi))) && loadSym w435.S3.mem 0 72 8 == .reg .rdi &&
    writesWithin w435.S3 [(0, 72, 80)] && w435.S3.regions == [1168]) = true := by
  decide +kernel

theorem w456_ok : (keeps w456.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w456.S0.reg .rax == some (.reg .r15) && w456.S0.reg .rbx == some (.reg .rax) &&
    w456.S0.reg .rsp == some (.ptr 0 16) && w456.S0.mem == [] && w456.S0.regions == [1168] &&
    keeps w456.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w456.S1.reg .rax == some (.ptr 0 304) && w456.S1.reg .rbx == some (.reg .rax) &&
    w456.S1.reg .rdx == some (.ptr 0 352) &&
    w456.S1.reg .rsi == some (.un .trunc .W32 (.label t27L)) && w456.S1.reg .rdi == some (.lit 0) &&
    w456.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w456.S1.mem 0 8 8 == .retAddr && loadSym w456.S1.mem 0 416 8 == .lit 0 &&
    loadSym w456.S1.mem 0 408 8 == .lit 0 && loadSym w456.S1.mem 0 400 8 == .lit 1 &&
    loadSym w456.S1.mem 0 392 8 == .reg .rax &&
    loadSym w456.S1.mem 0 384 8 == .label ".Lanon.1857986d5c33f104646d32d847f0371c.5" &&
    loadSym w456.S1.mem 0 376 8 == .ptr 0 304 && loadSym w456.S1.mem 0 368 8 == .ptr 0 224 &&
    loadSym w456.S1.mem 0 360 8 == .ptr 0 320 && loadSym w456.S1.mem 0 352 8 == .ptr 0 128 &&
    loadSym w456.S1.mem 0 24 8 == .reg .r15 && writesWithin w456.S1 [(0, 8, 16), (0, 24, 32), (0, 352, 424)] &&
    w456.S1.regions == [1168] && keeps w456.S2 [.rsi, .rbp, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w456.S2.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 24)) && w456.S2.reg .rbx == some (.reg .rax) &&
    w456.S2.reg .rcx == some (.bin .mul .W64 (.reg .r12) (.lit 8)) && w456.S2.reg .rdx == some (.load 0 56 8) &&
    w456.S2.reg .rdi == some (.lit 0) && w456.S2.reg .rsp == some (.ptr 0 16) &&
    w456.S2.reg .r8 == some (.reg .r12) && w456.S2.reg .r12 == some (.load 0 72 8) &&
    loadSym w456.S2.mem 0 24 8 == .reg .r15 && writesWithin w456.S2 [(0, 24, 32)] &&
    w456.S2.regions == [1168]) = true := by
  decide +kernel

theorem w474_ok : (csOk w474.S0 && keeps w474.S0 [.rcx, .r8, .r9, .r10, .r11] &&
    w474.S0.reg .rax == some (.bin .add .W64 (.lit 32) (.reg .rax)) &&
    w474.S0.reg .rdx == some (.bin .add .W64 (.reg .rcx) (.reg .rdx)) &&
w474.S0.reg .rsi == some (.bin .add .W64 (.reg .r13) (.bin .shl .W64 (.bin .shl .W64 (.reg .rdi) (.reg .r12)) (.lit
      5))) && w474.S0.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) &&
    w474.S0.reg .rsp == some (.ptr 0 16) && loadSym w474.S0.mem 1 24 8 == .reg .r14 &&
loadSym w474.S0.mem 1 16 8 == .bin .add .W64 (.reg .r13) (.bin .shl .W64 (.bin .shl .W64 (.reg .rdi) (.reg .r12))
      (.lit 5)) && loadSym w474.S0.mem 1 8 8 == .reg .r8 && loadSym w474.S0.mem 1 0 8 == .reg .rdx &&
    writesWithin w474.S0 [(1, 0, 32)] && w474.S0.regions == [1168, 32] && csOk w474.S1 &&
    keeps w474.S1 [.rcx, .r8, .r9, .r10, .r11] && w474.S1.reg .rax == some (.ptr 0 304) &&
    w474.S1.reg .rdx == some (.ptr 0 352) &&
    w474.S1.reg .rsi == some (.un .trunc .W32 (.label t27L)) &&
    w474.S1.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w474.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w474.S1.mem 0 8 8 == .retAddr && loadSym w474.S1.mem 0 416 8 == .bin .add .W64 (.reg .rdi) (.lit 1) &&
    loadSym w474.S1.mem 0 408 8 == .bin .add .W64 (.reg .rdi) (.lit 1) && loadSym w474.S1.mem 0 400 8 == .lit 1 &&
    loadSym w474.S1.mem 0 392 8 == .reg .rbx &&
    loadSym w474.S1.mem 0 384 8 == .label ".Lanon.1857986d5c33f104646d32d847f0371c.5" &&
    loadSym w474.S1.mem 0 376 8 == .ptr 0 304 && loadSym w474.S1.mem 0 368 8 == .ptr 0 224 &&
    loadSym w474.S1.mem 0 360 8 == .ptr 0 320 && loadSym w474.S1.mem 0 352 8 == .ptr 0 128 &&
    loadSym w474.S1.mem 1 24 8 == .reg .r14 &&
loadSym w474.S1.mem 1 16 8 == .bin .add .W64 (.reg .r13) (.bin .shl .W64 (.bin .shl .W64 (.reg .rdi) (.reg .r12))
      (.lit 5)) && loadSym w474.S1.mem 1 8 8 == .reg .r8 && loadSym w474.S1.mem 1 0 8 == .reg .rdx &&
    writesWithin w474.S1 [(0, 8, 16), (0, 352, 424), (1, 0, 32)] && w474.S1.regions == [1168, 32]) = true := by
  decide +kernel

theorem w507_ok : (keeps w507.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w507.S0.reg .rdi == some (.lit 24) && w507.S0.reg .rsp == some (.ptr 0 8) &&
    w507.S0.reg .r14 == some (.lit 24) && loadSym w507.S0.mem 0 8 8 == .retAddr &&
    loadSym w507.S0.mem 0 104 8 == .reg .rbp && writesWithin w507.S0 [(0, 8, 16), (0, 104, 112)] &&
    w507.S0.regions == [1168] && csOk w507.S1 && keeps w507.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w507.S1.reg .rdi == some (.load 0 136 8) && w507.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w507.S1.mem 0 8 8 == .retAddr && writesWithin w507.S1 [(0, 8, 16)] && w507.S1.regions == [1168] &&
    csOk w507.S2 && keeps w507.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w507.S2.reg .rdi == some (.reg .rbx) && w507.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym w507.S2.mem 0 8 8 == .retAddr && writesWithin w507.S2 [(0, 8, 16)] &&
    w507.S2.regions == [1168]) = true := by
  decide +kernel

theorem w511_ok : (keeps w511.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w511.S0.reg .rdi == some (.lit 24) && w511.S0.reg .rsp == some (.ptr 0 8) &&
    w511.S0.reg .r14 == some (.lit 24) && loadSym w511.S0.mem 0 8 8 == .retAddr &&
    loadSym w511.S0.mem 0 104 8 == .reg .rbp && writesWithin w511.S0 [(0, 8, 16), (0, 104, 112)] &&
    w511.S0.regions == [1168] && csOk w511.S1 && keeps w511.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w511.S1.reg .rdi == some (.load 0 136 8) && w511.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w511.S1.mem 0 8 8 == .retAddr && writesWithin w511.S1 [(0, 8, 16)] &&
    w511.S1.regions == [1168]) = true := by
  decide +kernel

theorem w516_ok : (keeps w516.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w516.S0.reg .rdi == some (.lit 24) && w516.S0.reg .rsp == some (.ptr 0 8) &&
    w516.S0.reg .r14 == some (.lit 24) && loadSym w516.S0.mem 0 8 8 == .retAddr &&
    loadSym w516.S0.mem 0 104 8 == .reg .rbp && writesWithin w516.S0 [(0, 8, 16), (0, 104, 112)] &&
    w516.S0.regions == [1168]) = true := by
  decide +kernel

theorem w521_ok : (csOk w521.S0 && keeps w521.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w521.S0.reg .rsp == some (.ptr 0 16) && w521.S0.mem == [] && w521.S0.regions == [1168, 24] &&
    keeps w521.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14] &&
    w521.S1.reg .rax == some (.bin .add .W64 (.lit 24) (.reg .rax)) && w521.S1.reg .rbx == some (.reg .rax) &&
    w521.S1.reg .rbp == some (.lit 1) && w521.S1.reg .rsp == some (.ptr 0 16) &&
    w521.S1.reg .r12 == some (.ptr 0 128) && w521.S1.reg .r13 == some (.ptr 0 352) &&
    w521.S1.reg .r15 == some (.reg .rax) && loadSym w521.S1.mem 0 48 8 == .lit 1 &&
    loadSym w521.S1.mem 0 40 8 == .reg .rax && loadSym w521.S1.mem 0 32 8 == .lit 1 &&
    loadSym w521.S1.mem 1 16 8 == .load 0 200 8 && loadSym w521.S1.mem 1 8 8 == .reg .r13 &&
    loadSym w521.S1.mem 1 0 8 == .load 0 200 8 && writesWithin w521.S1 [(0, 32, 56), (1, 0, 24)] &&
    w521.S1.regions == [1168, 24]) = true := by
  decide +kernel

theorem w538_ok : (keeps w538.S0 [.rsi, .rdi, .r8, .r9, .r10, .r11] && w538.S0.reg .rax == some (.load 0 288 8) &&
    w538.S0.reg .rbx == some (.load 0 1096 8) && w538.S0.reg .rcx == some (.load 0 296 8) &&
    w538.S0.reg .rdx == some (.bin .shl .W64 (.load 0 112 8) (.lit 12)) &&
    w538.S0.reg .rbp == some (.load 0 1136 8) && w538.S0.reg .rsp == some (.ptr 0 1152) &&
    w538.S0.reg .r12 == some (.load 0 1104 8) && w538.S0.reg .r13 == some (.load 0 1112 8) &&
    w538.S0.reg .r14 == some (.load 0 1120 8) && w538.S0.reg .r15 == some (.load 0 1128 8) &&
    loadSym w538.S0.mem 2 56 8 == .load 0 288 8 && loadSym w538.S0.mem 2 48 8 == .load 0 208 8 &&
    loadSym w538.S0.mem 2 16 8 == .load 0 104 8 && loadSym w538.S0.mem 2 8 8 == .load 0 56 8 &&
    loadSym w538.S0.mem 2 0 8 == .bin .shl .W64 (.load 0 112 8) (.lit 12) &&
    loadSym w538.S0.mem 2 32 8 == .load 0 40 8 && loadSym w538.S0.mem 2 24 8 == .load 0 32 8 &&
    loadSym w538.S0.mem 2 40 8 == .load 0 48 8 && writesWithin w538.S0 [(2, 0, 64)] &&
    w538.S0.regions == [1168, 16, 64] && keeps w538.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w538.S1.reg .rdx == some (.bin .shr .W64 (.load 1 0 8) (.lit 1)) && w538.S1.reg .rsi == some (.ptr 0 352) &&
    w538.S1.reg .rdi == some (.ptr 0 128) && w538.S1.reg .rsp == some (.ptr 0 8) &&
    w538.S1.reg .r12 == some (.ptr 0 128) && w538.S1.reg .r13 == some (.ptr 0 352) &&
    loadSym w538.S1.mem 0 8 8 == .retAddr && loadSym w538.S1.mem 0 376 8 == .lit 0 &&
    loadSym w538.S1.mem 0 368 8 == .lit 0 && loadSym w538.S1.mem 0 360 8 == .lit 0 &&
    loadSym w538.S1.mem 0 352 8 == .lit 0 && writesWithin w538.S1 [(0, 8, 16), (0, 352, 384)] &&
    w538.S1.regions == [1168, 16, 64]) = true := by
  decide +kernel

theorem w549_ok : (keeps w549.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w549.S0.reg .rax == some (.load 0 136 8) &&
    w549.S0.reg .rcx == some (.bin .and .W32 (.un .trunc .W32 (.load 0 144 8)) (.lit 1023)) &&
    w549.S0.reg .rdx == some (.ptr 0 352) &&
    w549.S0.reg .rsi == some (.un .trunc .W32 (.label t24L)) && w549.S0.reg .rsp == some (.ptr 0 8) &&
    w549.S0.reg .r12 == some (.ptr 0 128) &&
    w549.S0.reg .r13 == some (.ptr 0 352) && loadSym w549.S0.mem 0 8 8 == .retAddr &&
    loadSym w549.S0.mem 0 376 8 == .load 0 144 8 && loadSym w549.S0.mem 0 368 8 == .lit 1024 &&
    loadSym w549.S0.mem 0 360 8 == .load 0 136 8 && loadSym w549.S0.mem 0 352 8 == .reg .rbx &&
    writesWithin w549.S0 [(0, 8, 16), (0, 352, 392)] && w549.S0.regions == [1168]) = true := by
  decide +kernel

theorem w564_ok : (keeps w564.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r15] &&
    w564.S0.reg .rax == some (.bin .add .W64 (.lit 24) (.bin .add .W64 (.reg .r15) (.reg .r14))) &&
    w564.S0.reg .rbx == some (.bin .add .W64 (.reg .r15) (.reg .r14)) && w564.S0.reg .rcx == some (.load 0 144 8) &&
    w564.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w564.S0.reg .rsp == some (.ptr 0 16) &&
    w564.S0.reg .r12 == some (.ptr 0 128) && w564.S0.reg .r13 == some (.ptr 0 352) &&
    w564.S0.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    loadSym w564.S0.mem 0 48 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w564.S0.mem 1 8 8 == .load 0 136 8 && loadSym w564.S0.mem 1 0 8 == .load 0 128 8 &&
    loadSym w564.S0.mem 1 16 8 == .load 0 144 8 && writesWithin w564.S0 [(0, 48, 56), (1, 0, 24)] &&
    w564.S0.regions == [1168, 32, 64] && keeps w564.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w564.S1.reg .rax == some (.load 0 288 8) && w564.S1.reg .rbx == some (.load 0 1096 8) &&
    w564.S1.reg .rcx == some (.load 0 296 8) &&
    w564.S1.reg .rdx == some (.bin .shl .W64 (.load 0 112 8) (.lit 12)) &&
    w564.S1.reg .rbp == some (.load 0 1136 8) && w564.S1.reg .rsp == some (.ptr 0 1152) &&
    w564.S1.reg .r12 == some (.load 0 1104 8) && w564.S1.reg .r13 == some (.load 0 1112 8) &&
    w564.S1.reg .r14 == some (.load 0 1120 8) && w564.S1.reg .r15 == some (.load 0 1128 8) &&
    loadSym w564.S1.mem 2 56 8 == .load 0 288 8 && loadSym w564.S1.mem 2 48 8 == .load 0 208 8 &&
    loadSym w564.S1.mem 2 16 8 == .load 0 104 8 && loadSym w564.S1.mem 2 8 8 == .load 0 56 8 &&
    loadSym w564.S1.mem 2 0 8 == .bin .shl .W64 (.load 0 112 8) (.lit 12) &&
    loadSym w564.S1.mem 2 32 8 == .load 0 40 8 && loadSym w564.S1.mem 2 24 8 == .load 0 32 8 &&
    loadSym w564.S1.mem 2 40 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w564.S1.mem 0 48 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w564.S1.mem 1 8 8 == .load 0 136 8 && loadSym w564.S1.mem 1 0 8 == .load 0 128 8 &&
    loadSym w564.S1.mem 1 16 8 == .load 0 144 8 && writesWithin w564.S1 [(0, 48, 56), (1, 0, 24), (2, 0, 64)] &&
    w564.S1.regions == [1168, 32, 64] &&
    keeps w564.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w564.S2.reg .rdi == some (.ptr 0 32) && w564.S2.reg .rsp == some (.ptr 0 8) &&
    w564.S2.reg .r12 == some (.ptr 0 128) && w564.S2.reg .r13 == some (.ptr 0 352) &&
    loadSym w564.S2.mem 0 8 8 == .retAddr && writesWithin w564.S2 [(0, 8, 16)] &&
    w564.S2.regions == [1168, 32, 64]) = true := by
  decide +kernel

theorem w568_ok : (keeps w568.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w568.S0.reg .rax == some (.bin .add .W64 (.lit 24) (.bin .add .W64 (.load 0 40 8) (.reg .r14))) &&
    w568.S0.reg .rbx == some (.bin .add .W64 (.load 0 40 8) (.reg .r14)) &&
    w568.S0.reg .rcx == some (.load 0 144 8) && w568.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) &&
    w568.S0.reg .rsp == some (.ptr 0 16) && w568.S0.reg .r12 == some (.ptr 0 128) &&
    w568.S0.reg .r13 == some (.ptr 0 352) && w568.S0.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    w568.S0.reg .r15 == some (.load 0 40 8) && loadSym w568.S0.mem 0 48 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w568.S0.mem 1 8 8 == .load 0 136 8 && loadSym w568.S0.mem 1 0 8 == .load 0 128 8 &&
    loadSym w568.S0.mem 1 16 8 == .load 0 144 8 && writesWithin w568.S0 [(0, 48, 56), (1, 0, 24)] &&
    w568.S0.regions == [1168, 32, 64] && keeps w568.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w568.S1.reg .rax == some (.load 0 288 8) && w568.S1.reg .rbx == some (.load 0 1096 8) &&
    w568.S1.reg .rcx == some (.load 0 296 8) &&
    w568.S1.reg .rdx == some (.bin .shl .W64 (.load 0 112 8) (.lit 12)) &&
    w568.S1.reg .rbp == some (.load 0 1136 8) && w568.S1.reg .rsp == some (.ptr 0 1152) &&
    w568.S1.reg .r12 == some (.load 0 1104 8) && w568.S1.reg .r13 == some (.load 0 1112 8) &&
    w568.S1.reg .r14 == some (.load 0 1120 8) && w568.S1.reg .r15 == some (.load 0 1128 8) &&
    loadSym w568.S1.mem 2 56 8 == .load 0 288 8 && loadSym w568.S1.mem 2 48 8 == .load 0 208 8 &&
    loadSym w568.S1.mem 2 16 8 == .load 0 104 8 && loadSym w568.S1.mem 2 8 8 == .load 0 56 8 &&
    loadSym w568.S1.mem 2 0 8 == .bin .shl .W64 (.load 0 112 8) (.lit 12) &&
    loadSym w568.S1.mem 2 32 8 == .load 0 40 8 && loadSym w568.S1.mem 2 24 8 == .load 0 32 8 &&
    loadSym w568.S1.mem 2 40 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w568.S1.mem 0 48 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w568.S1.mem 1 8 8 == .load 0 136 8 && loadSym w568.S1.mem 1 0 8 == .load 0 128 8 &&
    loadSym w568.S1.mem 1 16 8 == .load 0 144 8 && writesWithin w568.S1 [(0, 48, 56), (1, 0, 24), (2, 0, 64)] &&
    w568.S1.regions == [1168, 32, 64]) = true := by
  decide +kernel

end

end X86.Pilot.WhirCommitWalks
