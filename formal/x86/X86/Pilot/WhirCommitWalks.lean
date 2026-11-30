module

public import X86.Spec.Kit
public import X86.Code.F.Whir_commit_words
public import X86.Code.F.New_call_34
public import X86.Code.F.New_call_30
public import X86.Code.F.New_call_26
public import X86.Code.F.New_call_27
public import X86.Code.F.New_call_24
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walks from the entry to the twiddles' last turn

Drafted by `scripts/walkgen.py Whir_commit_words` with region 0 grown by the two stack arguments above the
return address: 1168 bytes from 16 below the body's RSP (offset 16), the return address at 1144,
`log_inv_rate` at 1152, `lane_major` at 1160. Walk `wI` starts at directive `I`; the cuts are the loop
heads and the divisions. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.WhirCommitWalks

open X86.Sym X86.Code.F.Whir_commit_words

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The pool tasks: `filled`, `written`, `top_layers`, `transform`, `from_leaves`. -/
def t34L : Label := X86.Code.F.New_call_34.sym
def t30L : Label := X86.Code.F.New_call_30.sym
def t26L : Label := X86.Code.F.New_call_26.sym
def t27L : Label := X86.Code.F.New_call_27.sym
def t24L : Label := X86.Code.F.New_call_24.sym

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := (init [1168] [(.rsp, .ptr 0 1144)]).withAlign 0 4
/-- Walk `w36` from directive 36, `.LWhir_commit_words_3:`. -/
def S36 : SState := (init [1168] [(.rbx, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w40` from directive 40, `decq %r12`. -/
def S40 : SState := (init [1168] [(.rbx, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w50` from directive 50, `imulq $-136, %r13, %rax`. -/
def S50 : SState := (init [1168] [(.r12, .ptr 0 352), (.rbx, .ptr 0 880), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w70` from directive 70, `testq %rax, %rax`. -/
def S70 : SState := (init [1168] [(.r12, .ptr 0 352), (.rbx, .ptr 0 880), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w81` from directive 81, `movq %rbx, 288(%rsp)`. -/
def S81 : SState := (init [1168] [(.r12, .ptr 0 352), (.rbx, .ptr 0 880), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w96` from directive 96, `leaq 336(%rsp), %rdi`. -/
def S96 : SState := (init [1168] [(.r12, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w101` from directive 101, `movl $1, %eax`. -/
def S101 : SState := (init [1168] [(.r12, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w102` from directive 102, `.LWhir_commit_words_8:`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.bin .mul
.W64 (.reg .rbx) (.lit 8))`. -/
def S102 : SState := ((init [1168, 344] [(.r12, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.ptr 0 16) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 1 0
/-- Walk `w120` from directive 120, `.LWhir_commit_words_13:`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.bin .mul
.W64 (.reg .r13) (.lit 8))`. -/
def S120 : SState := ((init [1168, 344] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.ptr 0 16)
    (.bin .mul .W64 (.reg .r13) (.lit 8))) 1 0
/-- Walk `w125` from directive 125, `movq 8(%rsp), %r10`. -/
def S125 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w138` from directive 138, `.LWhir_commit_words_16:`; regions 1 at `.bin .add .W64 (.reg .r12) (.bin .mul
.W64 (.reg .rax) (.lit 8))`, 2 at `.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax) (.lit 8))`. -/
def S138 : SState := (((init [1168, 8, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r12)
    (.bin .mul .W64 (.reg .rax) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax)
    (.lit 8))) 2 0

sym_walk w0 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 0
    S0
sym_walk w36 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 36
    S36
sym_walk w40 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 40
    S40
sym_walk w50 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 50
    S50
sym_walk w70 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 70
    S70
sym_walk w81 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 81
    S81
sym_walk w96 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 96
    S96
sym_walk w101 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    101 S101
sym_walk w102 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    102 S102
sym_walk w120 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    120 S120
sym_walk w125 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    125 S125
sym_walk w138 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    138 S138

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rax == some (.bin .add .W64 (.reg .rcx) (.lit 18446744073709551615)) &&
    w0.S0.reg .rsp == some (.ptr 0 16) && loadSym w0.S0.mem 0 296 8 == .reg .rdi &&
    loadSym w0.S0.mem 0 72 8 == .reg .rsi && loadSym w0.S0.mem 0 88 8 == .reg .rdx &&
    loadSym w0.S0.mem 0 1096 8 == .reg .rbx && loadSym w0.S0.mem 0 1104 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 1112 8 == .reg .r13 && loadSym w0.S0.mem 0 1120 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 1128 8 == .reg .r15 && loadSym w0.S0.mem 0 1136 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 72, 80), (0, 88, 96), (0, 296, 304), (0, 1096, 1144)] && w0.S0.regions == [1168] &&
    keeps w0.S1 [.rcx, .r8, .r9, .r10, .r11] && w0.S1.reg .rax == some (.lit 17361641481138401521) &&
    w0.S1.reg .rbx == some (.ptr 0 880) && w0.S1.reg .rdx == some (.lit 200) &&
    w0.S1.reg .rsi == some (.ptr 0 352) && w0.S1.reg .rdi == some (.ptr 0 880) &&
    w0.S1.reg .rbp == some (.reg .r8) && w0.S1.reg .rsp == some (.ptr 0 8) && w0.S1.reg .r12 == some (.ptr 0 352) &&
w0.S1.reg .r13 == some (.bin .shr .W64 (.bin .mulhi .W64 (.lit 17361641481138401521) (.bin .sub .W64 (.bin .mul .W64
      (.reg .r8) (.lit 8)) (.bin .mul .W64 (.reg .rcx) (.lit 8)))) (.lit 7)) &&
    w0.S1.reg .r14 == some (.bin .mul .W64 (.reg .rcx) (.lit 8)) &&
    w0.S1.reg .r15 == some (.bin .mul .W64 (.reg .r8) (.lit 8)) && loadSym w0.S1.mem 0 8 8 == .retAddr &&
    loadSym w0.S1.mem 0 544 8 == .lit 0 && loadSym w0.S1.mem 0 376 8 == .lit 0 &&
    loadSym w0.S1.mem 0 368 8 == .lit 0 && loadSym w0.S1.mem 0 360 8 == .lit 0 &&
    loadSym w0.S1.mem 0 352 8 == .lit 0 && loadSym w0.S1.mem 0 408 8 == .lit 0 &&
    loadSym w0.S1.mem 0 400 8 == .lit 0 && loadSym w0.S1.mem 0 392 8 == .lit 0 &&
    loadSym w0.S1.mem 0 384 8 == .lit 0 && loadSym w0.S1.mem 0 440 8 == .lit 0 &&
    loadSym w0.S1.mem 0 432 8 == .lit 0 && loadSym w0.S1.mem 0 424 8 == .lit 0 &&
    loadSym w0.S1.mem 0 416 8 == .lit 0 && loadSym w0.S1.mem 0 472 8 == .lit 0 &&
    loadSym w0.S1.mem 0 464 8 == .lit 0 && loadSym w0.S1.mem 0 456 8 == .lit 0 &&
    loadSym w0.S1.mem 0 448 8 == .lit 0 && loadSym w0.S1.mem 0 504 8 == .lit 0 &&
    loadSym w0.S1.mem 0 496 8 == .lit 0 && loadSym w0.S1.mem 0 488 8 == .lit 0 &&
    loadSym w0.S1.mem 0 480 8 == .lit 0 && loadSym w0.S1.mem 0 536 8 == .lit 0 &&
    loadSym w0.S1.mem 0 528 8 == .lit 0 && loadSym w0.S1.mem 0 520 8 == .lit 0 &&
    loadSym w0.S1.mem 0 512 8 == .lit 0 && loadSym w0.S1.mem 0 208 8 == .reg .rcx &&
    loadSym w0.S1.mem 0 24 8 == .reg .r9 && loadSym w0.S1.mem 0 296 8 == .reg .rdi &&
    loadSym w0.S1.mem 0 72 8 == .reg .rsi && loadSym w0.S1.mem 0 88 8 == .reg .rdx &&
    loadSym w0.S1.mem 0 1096 8 == .reg .rbx && loadSym w0.S1.mem 0 1104 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 1112 8 == .reg .r13 && loadSym w0.S1.mem 0 1120 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 1128 8 == .reg .r15 && loadSym w0.S1.mem 0 1136 8 == .reg .rbp &&
writesWithin w0.S1 [(0, 8, 16), (0, 24, 32), (0, 72, 80), (0, 88, 96), (0, 208, 216), (0, 296, 304), (0, 352, 552),
      (0, 1096, 1144)] && w0.S1.regions == [1168] && keeps w0.S2 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S2.reg .rax == some (.lit 17361641481138401521) && w0.S2.reg .rbx == some (.ptr 0 352) &&
w0.S2.reg .rdx == some (.bin .sub .W64 (.bin .mul .W64 (.reg .r8) (.lit 8)) (.bin .mul .W64 (.reg .rcx) (.lit 8))) &&
    w0.S2.reg .rbp == some (.reg .r8) && w0.S2.reg .rsp == some (.ptr 0 16) &&
w0.S2.reg .r12 == some (.bin .shr .W64 (.bin .mulhi .W64 (.lit 17361641481138401521) (.bin .sub .W64 (.bin .mul .W64
      (.reg .r8) (.lit 8)) (.bin .mul .W64 (.reg .rcx) (.lit 8)))) (.lit 7)) &&
w0.S2.reg .r13 == some (.bin .shr .W64 (.bin .mulhi .W64 (.lit 17361641481138401521) (.bin .sub .W64 (.bin .mul .W64
      (.reg .r8) (.lit 8)) (.bin .mul .W64 (.reg .rcx) (.lit 8)))) (.lit 7)) &&
    w0.S2.reg .r14 == some (.bin .mul .W64 (.reg .rcx) (.lit 8)) &&
    w0.S2.reg .r15 == some (.bin .mul .W64 (.reg .r8) (.lit 8)) && loadSym w0.S2.mem 0 544 8 == .lit 0 &&
    loadSym w0.S2.mem 0 376 8 == .lit 0 && loadSym w0.S2.mem 0 368 8 == .lit 0 &&
    loadSym w0.S2.mem 0 360 8 == .lit 0 && loadSym w0.S2.mem 0 352 8 == .lit 0 &&
    loadSym w0.S2.mem 0 408 8 == .lit 0 && loadSym w0.S2.mem 0 400 8 == .lit 0 &&
    loadSym w0.S2.mem 0 392 8 == .lit 0 && loadSym w0.S2.mem 0 384 8 == .lit 0 &&
    loadSym w0.S2.mem 0 440 8 == .lit 0 && loadSym w0.S2.mem 0 432 8 == .lit 0 &&
    loadSym w0.S2.mem 0 424 8 == .lit 0 && loadSym w0.S2.mem 0 416 8 == .lit 0 &&
    loadSym w0.S2.mem 0 472 8 == .lit 0 && loadSym w0.S2.mem 0 464 8 == .lit 0 &&
    loadSym w0.S2.mem 0 456 8 == .lit 0 && loadSym w0.S2.mem 0 448 8 == .lit 0 &&
    loadSym w0.S2.mem 0 504 8 == .lit 0 && loadSym w0.S2.mem 0 496 8 == .lit 0 &&
    loadSym w0.S2.mem 0 488 8 == .lit 0 && loadSym w0.S2.mem 0 480 8 == .lit 0 &&
    loadSym w0.S2.mem 0 536 8 == .lit 0 && loadSym w0.S2.mem 0 528 8 == .lit 0 &&
    loadSym w0.S2.mem 0 520 8 == .lit 0 && loadSym w0.S2.mem 0 512 8 == .lit 0 &&
    loadSym w0.S2.mem 0 208 8 == .reg .rcx && loadSym w0.S2.mem 0 24 8 == .reg .r9 &&
    loadSym w0.S2.mem 0 296 8 == .reg .rdi && loadSym w0.S2.mem 0 72 8 == .reg .rsi &&
    loadSym w0.S2.mem 0 88 8 == .reg .rdx && loadSym w0.S2.mem 0 1096 8 == .reg .rbx &&
    loadSym w0.S2.mem 0 1104 8 == .reg .r12 && loadSym w0.S2.mem 0 1112 8 == .reg .r13 &&
    loadSym w0.S2.mem 0 1120 8 == .reg .r14 && loadSym w0.S2.mem 0 1128 8 == .reg .r15 &&
    loadSym w0.S2.mem 0 1136 8 == .reg .rbp &&
writesWithin w0.S2 [(0, 24, 32), (0, 72, 80), (0, 88, 96), (0, 208, 216), (0, 296, 304), (0, 352, 552), (0, 1096,
      1144)] && w0.S2.regions == [1168]) = true := by
  decide +kernel

theorem w36_ok : (keeps w36.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w36.S0.reg .rbx == some (.ptr 0 352) && w36.S0.reg .rdi == some (.ptr 0 352) &&
    w36.S0.reg .rsp == some (.ptr 0 8) && loadSym w36.S0.mem 0 8 8 == .retAddr && writesWithin w36.S0 [(0, 8, 16)] &&
    w36.S0.regions == [1168]) = true := by
  decide +kernel

theorem w40_ok : (keeps w40.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w40.S0.reg .rbx == some (.ptr 0 352) && w40.S0.reg .rsp == some (.ptr 0 16) &&
    w40.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) && w40.S0.mem == [] && w40.S0.regions == [1168] &&
    keeps w40.S1 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w40.S1.reg .rbx == some (.ptr 0 880) && w40.S1.reg .rdx == some (.lit 200) &&
    w40.S1.reg .rsi == some (.ptr 0 352) && w40.S1.reg .rdi == some (.ptr 0 880) &&
    w40.S1.reg .rsp == some (.ptr 0 8) && w40.S1.reg .r12 == some (.ptr 0 352) &&
    loadSym w40.S1.mem 0 8 8 == .retAddr && writesWithin w40.S1 [(0, 8, 16)] &&
    w40.S1.regions == [1168]) = true := by
  decide +kernel

theorem w50_ok : (keeps w50.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
w50.S0.reg .rax == some (.bin .merge .W8 (.lit 32) (.ite (.not (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.load
      0 24 8)) (.lit 63)) (.lit 59))) (.lit 1) (.lit 0))) && w50.S0.reg .rbx == some (.ptr 0 880) &&
    w50.S0.reg .rdi == some (.bin .shl .W64 (.lit 32) (.bin .and .W32 (.un .trunc .W32 (.load 0 24 8)) (.lit 63))) &&
    w50.S0.reg .rsp == some (.ptr 0 16) && w50.S0.reg .r12 == some (.ptr 0 352) &&
    w50.S0.reg .r15 == some (.bin .and .W32 (.un .trunc .W32 (.load 0 24 8)) (.lit 63)) &&
    loadSym w50.S0.mem 0 376 8 == .lit 0 && loadSym w50.S0.mem 0 368 8 == .lit 0 &&
    loadSym w50.S0.mem 0 360 8 == .lit 0 && loadSym w50.S0.mem 0 352 8 == .lit 0 &&
loadSym w50.S0.mem 0 1088 8 == .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r13) (.lit 18446744073709551480)) &&
    loadSym w50.S0.mem 0 1080 8 == .reg .r14 && writesWithin w50.S0 [(0, 352, 384), (0, 1080, 1096)] &&
    w50.S0.regions == [1168] && keeps w50.S1 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
w50.S1.reg .rax == some (.bin .merge .W8 (.lit 32) (.ite (.not (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.load
      0 24 8)) (.lit 63)) (.lit 59))) (.lit 1) (.lit 0))) && w50.S1.reg .rbx == some (.ptr 0 880) &&
    w50.S1.reg .rsi == some (.lit 1) &&
    w50.S1.reg .rdi == some (.bin .shl .W64 (.lit 32) (.bin .and .W32 (.un .trunc .W32 (.load 0 24 8)) (.lit 63))) &&
    w50.S1.reg .rsp == some (.ptr 0 8) && w50.S1.reg .r12 == some (.ptr 0 352) &&
    w50.S1.reg .r15 == some (.bin .and .W32 (.un .trunc .W32 (.load 0 24 8)) (.lit 63)) &&
    loadSym w50.S1.mem 0 8 8 == .retAddr && loadSym w50.S1.mem 0 376 8 == .lit 0 &&
    loadSym w50.S1.mem 0 368 8 == .lit 0 && loadSym w50.S1.mem 0 360 8 == .lit 0 &&
    loadSym w50.S1.mem 0 352 8 == .lit 0 &&
loadSym w50.S1.mem 0 1088 8 == .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r13) (.lit 18446744073709551480)) &&
    loadSym w50.S1.mem 0 1080 8 == .reg .r14 && writesWithin w50.S1 [(0, 8, 16), (0, 352, 384), (0, 1080, 1096)] &&
    w50.S1.regions == [1168]) = true := by
  decide +kernel

theorem w70_ok : (keeps w70.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w70.S0.reg .rbx == some (.ptr 0 880) && w70.S0.reg .rsp == some (.ptr 0 16) &&
    w70.S0.reg .r12 == some (.ptr 0 352) && w70.S0.mem == [] && w70.S0.regions == [1168] &&
    keeps w70.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w70.S1.reg .rax == some (.lit 1) &&
    w70.S1.reg .rbx == some (.ptr 0 880) && w70.S1.reg .rdx == some (.ptr 0 128) &&
    w70.S1.reg .rsi == some (.un .trunc .W32 (.label t34L)) &&
    w70.S1.reg .rdi == some (.bin .shl .W64 (.lit 1) (.reg .r15)) && w70.S1.reg .rsp == some (.ptr 0 8) &&
    w70.S1.reg .r12 == some (.ptr 0 352) && w70.S1.reg .r14 == some (.reg .rax) &&
    loadSym w70.S1.mem 0 8 8 == .retAddr && loadSym w70.S1.mem 0 200 8 == .bin .shl .W64 (.lit 1) (.reg .r15) &&
    loadSym w70.S1.mem 0 136 8 == .reg .rax && loadSym w70.S1.mem 0 128 8 == .ptr 0 352 &&
    writesWithin w70.S1 [(0, 8, 16), (0, 128, 144), (0, 200, 208)] && w70.S1.regions == [1168]) = true := by
  decide +kernel

theorem w81_ok : (keeps w81.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w81.S0.reg .rax == some (.load 0 24 8) && w81.S0.reg .rbx == some (.ptr 0 880) &&
    w81.S0.reg .rsp == some (.ptr 0 16) && w81.S0.reg .r12 == some (.ptr 0 352) &&
    loadSym w81.S0.mem 0 304 8 == .ptr 0 880 && writesWithin w81.S0 [(0, 304, 312)] && w81.S0.regions == [1168] &&
    keeps w81.S1 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w81.S1.reg .rax == some (.load 0 24 8) && w81.S1.reg .rbx == some (.lit 0) &&
w81.S1.reg .rsi == some (.bin .shr .W64 (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 0 24 8) (.lit 1)) (.lit 0) (.bin
      .sub .W64 (.load 0 24 8) (.lit 1))) (.load 0 24 8)) (.lit 1)) && w81.S1.reg .rdi == some (.ptr 0 32) &&
    w81.S1.reg .rsp == some (.ptr 0 8) && w81.S1.reg .r12 == some (.ptr 0 352) &&
    loadSym w81.S1.mem 0 8 8 == .retAddr && loadSym w81.S1.mem 0 288 8 == .reg .rbp &&
    loadSym w81.S1.mem 0 192 8 == .reg .r14 && loadSym w81.S1.mem 0 80 8 == .reg .r15 &&
    loadSym w81.S1.mem 0 304 8 == .ptr 0 880 &&
    writesWithin w81.S1 [(0, 8, 16), (0, 80, 88), (0, 192, 200), (0, 288, 296), (0, 304, 312)] &&
    w81.S1.regions == [1168]) = true := by
  decide +kernel

theorem w96_ok : (keeps w96.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w96.S0.reg .rdx == some (.lit 504) && w96.S0.reg .rsi == some (.lit 0) && w96.S0.reg .rdi == some (.ptr 0 352) &&
    w96.S0.reg .rsp == some (.ptr 0 8) && w96.S0.reg .r12 == some (.ptr 0 352) &&
    w96.S0.reg .r14 == some (.lit 504) && loadSym w96.S0.mem 0 8 8 == .retAddr && writesWithin w96.S0 [(0, 8, 16)] &&
    w96.S0.regions == [1168]) = true := by
  decide +kernel

theorem w101_ok : (keeps w101.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w101.S0.reg .rax == some (.lit 1) && w101.S0.reg .rsp == some (.ptr 0 16) &&
    w101.S0.reg .r12 == some (.ptr 0 352) && w101.S0.mem == [] && w101.S0.regions == [1168]) = true := by
  decide +kernel

theorem w102_ok : (keeps w102.S0 [.rax, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w102.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w102.S0.reg .rcx == some (.bin .shl .W64 (.reg .rax) (.reg .rbx)) && w102.S0.reg .rsp == some (.ptr 0 16) &&
    w102.S0.reg .r12 == some (.ptr 0 352) &&
    w102.S0.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .r14)) &&
    loadSym w102.S0.mem 1 336 8 == .bin .shl .W64 (.reg .rax) (.reg .rbx) && writesWithin w102.S0 [(1, 336, 344)] &&
    w102.S0.regions == [1168, 344] && keeps w102.S1 [.rbp, .r9, .r11, .r13, .r15] &&
    w102.S1.reg .rax == some (.load 0 88 8) && w102.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w102.S1.reg .rcx == some (.bin .shl .W64 (.reg .rax) (.reg .rbx)) && w102.S1.reg .rdx == some (.lit 0) &&
    w102.S1.reg .rsi == some (.load 0 208 8) &&
    w102.S1.reg .rdi == some (.bin .merge .W8 (.reg .rdi) (.un .trunc .W8 (.load 0 1160 1))) &&
    w102.S1.reg .rsp == some (.ptr 0 16) && w102.S1.reg .r8 == some (.load 0 88 8) &&
    w102.S1.reg .r10 == some (.load 0 24 8) && w102.S1.reg .r12 == some (.ptr 0 352) &&
    w102.S1.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .r14)) &&
loadSym w102.S1.mem 0 23 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 (.reg .rdi) (.un .trunc .W8
      (.load 0 1160 1)))) && loadSym w102.S1.mem 0 216 8 == .load 0 208 8 &&
    loadSym w102.S1.mem 0 152 8 == .load 0 24 8 && loadSym w102.S1.mem 0 136 8 == .load 0 40 8 &&
    loadSym w102.S1.mem 0 128 8 == .load 0 32 8 && loadSym w102.S1.mem 0 144 8 == .load 0 48 8 &&
    loadSym w102.S1.mem 1 336 8 == .bin .shl .W64 (.reg .rax) (.reg .rbx) &&
    writesWithin w102.S1 [(0, 23, 24), (0, 128, 160), (0, 216, 224), (1, 336, 344)] &&
    w102.S1.regions == [1168, 344] && keeps w102.S2 [.rdx, .rsi, .rdi, .r8, .r9, .r11] &&
    w102.S2.reg .rax == some (.load 0 48 8) && w102.S2.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w102.S2.reg .rcx == some (.bin .shl .W64 (.reg .rax) (.reg .rbx)) &&
    w102.S2.reg .rbp == some (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551614)) &&
    w102.S2.reg .rsp == some (.ptr 0 16) && w102.S2.reg .r10 == some (.load 0 24 8) &&
    w102.S2.reg .r12 == some (.ptr 0 360) && w102.S2.reg .r13 == some (.lit 0) &&
    w102.S2.reg .r14 == some (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551615)) &&
    w102.S2.reg .r15 == some (.lit 0) && loadSym w102.S2.mem 0 120 8 == .load 0 48 8 &&
    loadSym w102.S2.mem 0 56 8 == .load 0 40 8 &&
    loadSym w102.S2.mem 1 336 8 == .bin .shl .W64 (.reg .rax) (.reg .rbx) &&
    writesWithin w102.S2 [(0, 56, 64), (0, 120, 128), (1, 336, 344)] && w102.S2.regions == [1168, 344]) = true := by
  decide +kernel

theorem w120_ok : (keeps w120.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w120.S0.reg .rbx == some (.load 1 336 8) && w120.S0.reg .rdi == some (.load 1 336 8) &&
    w120.S0.reg .rsp == some (.ptr 0 8) && w120.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    loadSym w120.S0.mem 0 8 8 == .retAddr && writesWithin w120.S0 [(0, 8, 16)] &&
    w120.S0.regions == [1168, 344]) = true := by
  decide +kernel

theorem w125_ok : (keeps w125.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r11, .r13, .r15] &&
    w125.S0.reg .rbp == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) && w125.S0.reg .rsp == some (.ptr 0 16) &&
    w125.S0.reg .r10 == some (.load 0 24 8) && w125.S0.reg .r12 == some (.bin .add .W64 (.lit 8) (.reg .r12)) &&
    w125.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && w125.S0.mem == [] &&
    w125.S0.regions == [1168] && keeps w125.S1 [.rbx, .rcx, .r9, .r11, .r13, .r15] &&
    w125.S1.reg .rax == some (.load 0 88 8) && w125.S1.reg .rdx == some (.lit 0) &&
    w125.S1.reg .rsi == some (.load 0 208 8) &&
    w125.S1.reg .rdi == some (.bin .merge .W8 (.reg .rdi) (.un .trunc .W8 (.load 0 1160 1))) &&
    w125.S1.reg .rbp == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) && w125.S1.reg .rsp == some (.ptr 0 16) &&
    w125.S1.reg .r8 == some (.load 0 88 8) && w125.S1.reg .r10 == some (.load 0 24 8) &&
    w125.S1.reg .r12 == some (.bin .add .W64 (.lit 8) (.reg .r12)) &&
    w125.S1.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) &&
loadSym w125.S1.mem 0 23 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 (.reg .rdi) (.un .trunc .W8
      (.load 0 1160 1)))) && loadSym w125.S1.mem 0 216 8 == .load 0 208 8 &&
    loadSym w125.S1.mem 0 152 8 == .load 0 24 8 && loadSym w125.S1.mem 0 136 8 == .load 0 40 8 &&
    loadSym w125.S1.mem 0 128 8 == .load 0 32 8 && loadSym w125.S1.mem 0 144 8 == .load 0 48 8 &&
    writesWithin w125.S1 [(0, 23, 24), (0, 128, 160), (0, 216, 224)] && w125.S1.regions == [1168] && csOk w125.S2 &&
    keeps w125.S2 [.rax, .rsi, .rdi, .r8, .r9, .r11] &&
    w125.S2.reg .rcx == some (.bin .sub .W64 (.load 0 120 8) (.reg .r15)) &&
w125.S2.reg .rdx == some (.ite (.not (.cmp .ult .W64 (.load 0 120 8) (.reg .r15))) (.bin .sub .W64 (.load 0 120 8)
      (.reg .r15)) (.lit 0)) && w125.S2.reg .rsp == some (.ptr 0 16) && w125.S2.reg .r10 == some (.load 0 24 8) &&
    w125.S2.mem == [] && w125.S2.regions == [1168] && csOk w125.S3 && keeps w125.S3 [.rsi, .rdi, .r8, .r9, .r11] &&
    w125.S3.reg .rax == some (.lit 0) &&
    w125.S3.reg .rcx == some (.bin .add .W64 (.load 0 56 8) (.bin .mul .W64 (.reg .r15) (.lit 8))) &&
w125.S3.reg .rdx == some (.ite (.not (.cmp .ult .W64 (.load 0 120 8) (.reg .r15))) (.bin .sub .W64 (.load 0 120 8)
      (.reg .r15)) (.lit 0)) && w125.S3.reg .rsp == some (.ptr 0 16) && w125.S3.reg .r10 == some (.load 0 24 8) &&
    w125.S3.mem == [] && w125.S3.regions == [1168]) = true := by
  decide +kernel

theorem w138_ok : (csOk w138.S0 && keeps w138.S0 [.rcx, .r10, .r11] &&
    w138.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) && w138.S0.reg .rsp == some (.ptr 0 16) &&
    writesWithin w138.S0 [(1, 0, 8), (2, 0, 8)] && w138.S0.regions == [1168, 8, 8] &&
    keeps w138.S1 [.rbx, .rcx, .r10, .r11, .r13] && w138.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    w138.S1.reg .rbp == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) && w138.S1.reg .rsp == some (.ptr 0 16) &&
    w138.S1.reg .r12 == some (.bin .add .W64 (.lit 8) (.reg .r12)) &&
    w138.S1.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) &&
    w138.S1.reg .r15 == some (.bin .add .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.reg .r15)) &&
    writesWithin w138.S1 [(1, 0, 8), (2, 0, 8)] && w138.S1.regions == [1168, 8, 8] &&
    keeps w138.S2 [.rbx, .rcx, .r10, .r11, .r13] && w138.S2.reg .rax == some (.load 0 88 8) &&
    w138.S2.reg .rdx == some (.lit 0) && w138.S2.reg .rsi == some (.load 0 208 8) &&
    w138.S2.reg .rbp == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) && w138.S2.reg .rsp == some (.ptr 0 16) &&
    w138.S2.reg .r8 == some (.load 0 88 8) && w138.S2.reg .r12 == some (.bin .add .W64 (.lit 8) (.reg .r12)) &&
    w138.S2.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) &&
    w138.S2.reg .r15 == some (.bin .add .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.reg .r15)) &&
    loadSym w138.S2.mem 0 216 8 == .load 0 208 8 && loadSym w138.S2.mem 0 152 8 == .reg .r10 &&
    loadSym w138.S2.mem 0 136 8 == .load 0 40 8 && loadSym w138.S2.mem 0 128 8 == .load 0 32 8 &&
    loadSym w138.S2.mem 0 144 8 == .load 0 48 8 &&
    writesWithin w138.S2 [(0, 23, 24), (0, 128, 160), (0, 216, 224), (1, 0, 8), (2, 0, 8)] &&
    w138.S2.regions == [1168, 8, 8]) = true := by
  decide +kernel

/-! ## Compact facts of the entry's and the keccak loop's walks -/

/-- `zb` as the walks compute it: `(8 leaf_words - 8 row_words) / 136` by a magic multiplication. -/
def zbS : Sym := .bin .shr .W64 (.bin .mulhi .W64 (.lit 17361641481138401521) (.bin .sub .W64 (.bin .mul .W64
  (.reg .r8) (.lit 8)) (.bin .mul .W64 (.reg .rcx) (.lit 8)))) (.lit 7)

/-- The entry's stores (region offsets): the zeroed state, the arguments, the saves; the return address kept. -/
def entryMem (S : SState) : Bool :=
  (List.range 25).all (fun l => loadSym S.mem 0 (352 + 8 * l) 8 == .lit 0) &&
    ([(24, Reg64.r9), (72, .rsi), (88, .rdx), (208, .rcx), (296, .rdi), (1096, .rbx), (1104, .r12), (1112, .r13),
      (1120, .r14), (1128, .r15), (1136, .rbp)] : List (Nat × Reg64)).all
      (fun p => loadSym S.mem 0 p.1 8 == .reg p.2) &&
    loadSym S.mem 0 1144 8 == .load 0 1144 8 && S.regions == [1168]

theorem w0_e1 : (entryMem w0.S1 && writesWithin w0.S1 [(0, 8, 16), (0, 24, 32), (0, 72, 80), (0, 88, 96),
    (0, 208, 216), (0, 296, 304), (0, 352, 552), (0, 1096, 1144)] && w0.S1.reg .rbx == some (.ptr 0 880) &&
    w0.S1.reg .rdx == some (.lit 200) && w0.S1.reg .rsi == some (.ptr 0 352) && w0.S1.reg .rdi == some (.ptr 0 880) &&
    w0.S1.reg .rbp == some (.reg .r8) && w0.S1.reg .rsp == some (.ptr 0 8) && w0.S1.reg .r12 == some (.ptr 0 352) &&
    w0.S1.reg .r13 == some zbS && w0.S1.reg .r14 == some (.bin .mul .W64 (.reg .rcx) (.lit 8)) &&
    w0.S1.reg .r15 == some (.bin .mul .W64 (.reg .r8) (.lit 8)) && loadSym w0.S1.mem 0 8 8 == .retAddr) = true := by
  decide +kernel

theorem w0_e2 : (entryMem w0.S2 && writesWithin w0.S2 [(0, 24, 32), (0, 72, 80), (0, 88, 96), (0, 208, 216),
    (0, 296, 304), (0, 352, 552), (0, 1096, 1144)] && w0.S2.reg .rbx == some (.ptr 0 352) &&
    w0.S2.reg .rbp == some (.reg .r8) && w0.S2.reg .rsp == some (.ptr 0 16) && w0.S2.reg .r12 == some zbS &&
    w0.S2.reg .r13 == some zbS && w0.S2.reg .r14 == some (.bin .mul .W64 (.reg .rcx) (.lit 8)) &&
    w0.S2.reg .r15 == some (.bin .mul .W64 (.reg .r8) (.lit 8))) = true := by
  decide +kernel

end

end X86.Pilot.WhirCommitWalks
