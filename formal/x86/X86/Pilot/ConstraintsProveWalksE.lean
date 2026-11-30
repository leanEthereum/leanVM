module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove
public import X86.Code.F.New_call_12
public import X86.Code.F.New_call_14
public import X86.Code.F.New_call_23
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 444 to 591

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksE

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w444` from directive 444, `movq %rdx, %rcx`. -/
def S444 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w451` from directive 451, `movq %rbx, %r8`. -/
def S451 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w477` from directive 477, `xorq %rax, %r14`. -/
def S477 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w486` from directive 486, `xorq %rax, 296(%rsp)`. -/
def S486 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w512` from directive 512, `.LConstraints_prove_41:`; regions 1 at `.bin .add .W64 (.reg .rdi) (.reg
.r8)` -8, 2 at `.bin .add .W64 (.reg .rsi) (.reg .r8)` -8. -/
def S512 : SState := (((init [832, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.reg .rdi)
    (.reg .r8)) 1 8).withAlias (.bin .add .W64 (.reg .rsi) (.reg .r8)) 2 8
/-- Walk `w520` from directive 520, `.LConstraints_prove_42:`; regions 1 at `.load 0 56 8`. -/
def S520 : SState := ((init [832, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 56 8) 1 0
/-- Walk `w545` from directive 545, `movq %rax, %rcx`. -/
def S545 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w558` from directive 558, `movq %rdx, %rcx`. -/
def S558 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w564` from directive 564, `movq %r12, %rbx`. -/
def S564 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w580` from directive 580, `movq %rax, 88(%rsp)`. -/
def S580 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w591` from directive 591, `xorq %r13, %rax`. -/
def S591 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w444 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 444
    S444
sym_walk w451 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 451
    S451
sym_walk w477 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 477
    S477
sym_walk w486 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 486
    S486
sym_walk w512 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 512
    S512
sym_walk w520 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 520
    S520
sym_walk w545 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 545
    S545
sym_walk w558 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 558
    S558
sym_walk w564 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 564
    S564
sym_walk w580 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 580
    S580
sym_walk w591 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 591
    S591

theorem w444_ok : (csOk w444.S0 && keeps w444.S0 [.r8, .r9, .r10, .r11] &&
    w444.S0.reg .rax == some (.bin .xor .W64 (.reg .rax) (.load 0 112 8)) &&
    w444.S0.reg .rcx == some (.bin .xor .W64 (.reg .rdx) (.reg .rbx)) &&
    w444.S0.reg .rdx == some (.bin .xor .W64 (.reg .rax) (.load 0 112 8)) && w444.S0.reg .rsi == some (.reg .r12) &&
    w444.S0.reg .rdi == some (.reg .r14) && w444.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w444.S0.mem 0 24 8 == .retAddr && writesWithin w444.S0 [(0, 24, 32)] &&
    w444.S0.regions == [832]) = true := by
  decide +kernel

theorem w451_ok : (keeps w451.S0 [.rbp, .r9, .r11] &&
    w451.S0.reg .rax == some (.bin .xor .W64 (.load 0 64 8) (.reg .rdx)) &&
    w451.S0.reg .rbx == some (.load 0 192 8) &&
w451.S0.reg .rcx == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.reg .rbx) (.bin .xor .W64 (.reg .r13)
      (.load 0 136 8))) &&
w451.S0.reg .rdx == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.load 0 112 8) (.bin .xor .W64 (.reg
      .r15) (.load 0 144 8))) && w451.S0.reg .rsi == some (.reg .r12) && w451.S0.reg .rdi == some (.load 0 88 8) &&
    w451.S0.reg .rsp == some (.ptr 0 24) && w451.S0.reg .r8 == some (.reg .rbx) &&
    w451.S0.reg .r10 == some (.load 0 136 8) && w451.S0.reg .r12 == some (.load 0 88 8) &&
w451.S0.reg .r13 == some (.ite (.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))) (.reg .rbx) (.bin .xor .W64 (.reg .r13)
      (.load 0 136 8))) && w451.S0.reg .r14 == some (.load 0 48 8) && w451.S0.reg .r15 == some (.reg .r12) &&
    loadSym w451.S0.mem 0 24 8 == .retAddr &&
    loadSym w451.S0.mem 0 72 8 == .bin .xor .W64 (.load 0 72 8) (.reg .rax) &&
    loadSym w451.S0.mem 0 64 8 == .bin .xor .W64 (.load 0 64 8) (.reg .rdx) &&
    writesWithin w451.S0 [(0, 24, 32), (0, 64, 80)] && w451.S0.regions == [832]) = true := by
  decide +kernel

theorem w477_ok : (keeps w477.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w477.S0.reg .rcx == some (.load 0 184 8) && w477.S0.reg .rdx == some (.load 0 672 8) &&
    w477.S0.reg .rsi == some (.reg .r15) && w477.S0.reg .rdi == some (.reg .r12) &&
    w477.S0.reg .rsp == some (.ptr 0 24) && w477.S0.reg .r14 == some (.bin .xor .W64 (.load 0 768 8) (.reg .rdx)) &&
    loadSym w477.S0.mem 0 24 8 == .retAddr && loadSym w477.S0.mem 0 48 8 == .bin .xor .W64 (.reg .r14) (.reg .rax) &&
    writesWithin w477.S0 [(0, 24, 32), (0, 48, 56)] && w477.S0.regions == [832]) = true := by
  decide +kernel

theorem w486_ok : (keeps w486.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r9, .r10, .r12, .r14] &&
    w486.S0.reg .rax == some (.bin .xor .W64 (.load 0 336 8) (.reg .rdx)) && w486.S0.reg .rsp == some (.ptr 0 32) &&
    w486.S0.reg .r8 == some (.load 0 320 8) && w486.S0.reg .r11 == some (.load 0 160 8) &&
    w486.S0.reg .r13 == some (.load 0 688 8) && w486.S0.reg .r15 == some (.load 0 224 8) &&
    loadSym w486.S0.mem 0 328 8 == .bin .xor .W64 (.load 0 328 8) (.reg .rax) &&
    writesWithin w486.S0 [(0, 328, 336)] && w486.S0.regions == [832]) = true := by
  decide +kernel

theorem w512_ok : (csOk w512.S0 && keeps w512.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r11] &&
    w512.S0.reg .rsp == some (.ptr 0 32) && w512.S0.reg .r8 == some (.bin .add .W64 (.lit 16) (.reg .r8)) &&
    w512.S0.reg .r9 == some (.load 1 0 8) && w512.S0.reg .r10 == some (.load 1 8 8) &&
    loadSym w512.S0.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.load 1 8 8) &&
    loadSym w512.S0.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.load 1 0 8) && writesWithin w512.S0 [(2, 0, 16)] &&
    w512.S0.regions == [832, 16, 16]) = true := by
  decide +kernel

theorem w520_ok0 : (csOk w520.S0 && keeps w520.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w520.S0.reg .rax == some (.load 0 656 8) && w520.S0.reg .rsp == some (.ptr 0 32) && w520.S0.mem == [] &&
    w520.S0.regions == [832, 16]) = true := by
  decide +kernel

theorem w520_ok1 : (keeps w520.S1 [.rbp, .r8, .r9, .r10, .r11, .r15] &&
    w520.S1.reg .rax == some (.bin .or .W64 (.load 1 8 8) (.load 1 0 8)) &&
    w520.S1.reg .rbx == some (.bin .xor .W64 (.load 0 64 8) (.reg .r11)) &&
    w520.S1.reg .rcx == some (.bin .xor .W64 (.load 0 64 8) (.reg .r11)) &&
    w520.S1.reg .rdx == some (.bin .xor .W64 (.load 0 72 8) (.load 0 128 8)) &&
    w520.S1.reg .rsi == some (.load 1 8 8) && w520.S1.reg .rdi == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) &&
    w520.S1.reg .rsp == some (.ptr 0 24) && w520.S1.reg .r12 == some (.load 1 8 8) &&
    w520.S1.reg .r13 == some (.bin .xor .W64 (.load 0 72 8) (.load 0 128 8)) &&
    w520.S1.reg .r14 == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) && loadSym w520.S1.mem 0 24 8 == .retAddr &&
    loadSym w520.S1.mem 0 56 8 == .load 1 8 8 && writesWithin w520.S1 [(0, 24, 32), (0, 56, 64)] &&
    w520.S1.regions == [832, 16]) = true := by
  decide +kernel

theorem w520_ok2 : (keeps w520.S2 [.rbp, .r8, .r9, .r10, .r11, .r13] &&
    w520.S2.reg .rax == some (.bin .or .W64 (.load 1 8 8) (.load 1 0 8)) && w520.S2.reg .rbx == some (.load 1 0 8) &&
    w520.S2.reg .rcx == some (.load 0 768 8) && w520.S2.reg .rdx == some (.load 0 48 8) &&
    w520.S2.reg .rsi == some (.load 1 8 8) && w520.S2.reg .rdi == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) &&
    w520.S2.reg .rsp == some (.ptr 0 24) && w520.S2.reg .r12 == some (.load 0 768 8) &&
    w520.S2.reg .r14 == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) && w520.S2.reg .r15 == some (.reg .r11) &&
    loadSym w520.S2.mem 0 24 8 == .retAddr && loadSym w520.S2.mem 0 48 8 == .load 0 48 8 &&
    loadSym w520.S2.mem 0 56 8 == .load 1 8 8 && writesWithin w520.S2 [(0, 24, 32), (0, 48, 64)] &&
    w520.S2.regions == [832, 16]) = true := by
  decide +kernel

theorem w520_ok3 : (csOk w520.S3 && keeps w520.S3 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w520.S3.reg .rax == some (.load 0 656 8) && w520.S3.reg .rsp == some (.ptr 0 32) &&
    loadSym w520.S3.mem 0 520 8 == .reg .rax && writesWithin w520.S3 [(0, 520, 528)] &&
    w520.S3.regions == [832, 16]) = true := by
  decide +kernel

theorem w520_ok4 : (keeps w520.S4 [.rbp, .r8, .r9, .r10, .r11, .r15] &&
    w520.S4.reg .rax == some (.bin .or .W64 (.load 1 8 8) (.load 1 0 8)) &&
    w520.S4.reg .rbx == some (.bin .xor .W64 (.load 0 64 8) (.reg .r11)) &&
    w520.S4.reg .rcx == some (.bin .xor .W64 (.load 0 64 8) (.reg .r11)) &&
    w520.S4.reg .rdx == some (.bin .xor .W64 (.load 0 72 8) (.load 0 128 8)) &&
    w520.S4.reg .rsi == some (.load 1 8 8) && w520.S4.reg .rdi == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) &&
    w520.S4.reg .rsp == some (.ptr 0 24) && w520.S4.reg .r12 == some (.load 1 8 8) &&
    w520.S4.reg .r13 == some (.bin .xor .W64 (.load 0 72 8) (.load 0 128 8)) &&
    w520.S4.reg .r14 == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) && loadSym w520.S4.mem 0 24 8 == .retAddr &&
    loadSym w520.S4.mem 0 56 8 == .load 1 8 8 && loadSym w520.S4.mem 0 520 8 == .reg .rax &&
    writesWithin w520.S4 [(0, 24, 32), (0, 56, 64), (0, 520, 528)] && w520.S4.regions == [832, 16]) = true := by
  decide +kernel

theorem w520_ok5 : (keeps w520.S5 [.rbp, .r8, .r9, .r10, .r11, .r13] &&
    w520.S5.reg .rax == some (.bin .or .W64 (.load 1 8 8) (.load 1 0 8)) && w520.S5.reg .rbx == some (.load 1 0 8) &&
    w520.S5.reg .rcx == some (.load 0 768 8) && w520.S5.reg .rdx == some (.load 0 48 8) &&
    w520.S5.reg .rsi == some (.load 1 8 8) && w520.S5.reg .rdi == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) &&
    w520.S5.reg .rsp == some (.ptr 0 24) && w520.S5.reg .r12 == some (.load 0 768 8) &&
    w520.S5.reg .r14 == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) && w520.S5.reg .r15 == some (.reg .r11) &&
    loadSym w520.S5.mem 0 24 8 == .retAddr && loadSym w520.S5.mem 0 48 8 == .load 0 48 8 &&
    loadSym w520.S5.mem 0 56 8 == .load 1 8 8 && loadSym w520.S5.mem 0 520 8 == .reg .rax &&
    writesWithin w520.S5 [(0, 24, 32), (0, 48, 64), (0, 520, 528)] && w520.S5.regions == [832, 16]) = true := by
  decide +kernel

theorem w545_ok : (keeps w545.S0 [.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w545.S0.reg .rax == some (.load 0 64 8) && w545.S0.reg .rcx == some (.reg .rax) &&
    w545.S0.reg .rsi == some (.load 0 56 8) && w545.S0.reg .rdi == some (.reg .rbx) &&
    w545.S0.reg .rsp == some (.ptr 0 24) &&
    w545.S0.reg .r13 == some (.bin .xor .W64 (.bin .xor .W64 (.load 0 128 8) (.load 0 72 8)) (.reg .rax)) &&
    w545.S0.reg .r15 == some (.bin .xor .W64 (.bin .xor .W64 (.reg .r15) (.load 0 64 8)) (.reg .rdx)) &&
    loadSym w545.S0.mem 0 24 8 == .retAddr && loadSym w545.S0.mem 0 152 8 == .reg .rdx &&
    loadSym w545.S0.mem 0 120 8 == .reg .rax && writesWithin w545.S0 [(0, 24, 32), (0, 120, 128), (0, 152, 160)] &&
    w545.S0.regions == [832]) = true := by
  decide +kernel

theorem w558_ok : (keeps w558.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w558.S0.reg .rcx == some (.reg .rdx) && w558.S0.reg .rdx == some (.reg .rax) &&
    w558.S0.reg .rsi == some (.reg .r15) && w558.S0.reg .rdi == some (.reg .r13) &&
    w558.S0.reg .rsp == some (.ptr 0 24) && w558.S0.reg .r15 == some (.load 0 224 8) &&
    loadSym w558.S0.mem 0 24 8 == .retAddr && writesWithin w558.S0 [(0, 24, 32)] &&
    w558.S0.regions == [832]) = true := by
  decide +kernel

theorem w564_ok : (keeps w564.S0 [.rax, .rbp, .r8, .r9, .r10, .r11, .r15] && w564.S0.reg .rbx == some (.reg .r12) &&
    w564.S0.reg .rcx == some (.load 0 336 8) && w564.S0.reg .rdx == some (.load 0 328 8) &&
    w564.S0.reg .rsi == some (.load 0 56 8) && w564.S0.reg .rdi == some (.reg .r14) &&
    w564.S0.reg .rsp == some (.ptr 0 24) && w564.S0.reg .r12 == some (.load 0 336 8) &&
    w564.S0.reg .r13 == some (.load 0 48 8) && w564.S0.reg .r14 == some (.load 0 328 8) &&
    loadSym w564.S0.mem 0 24 8 == .retAddr && loadSym w564.S0.mem 0 96 8 == .reg .r14 &&
    loadSym w564.S0.mem 0 48 8 == .reg .rax && loadSym w564.S0.mem 0 768 8 == .reg .rdx &&
    writesWithin w564.S0 [(0, 24, 32), (0, 48, 56), (0, 96, 104), (0, 768, 776)] &&
    w564.S0.regions == [832]) = true := by
  decide +kernel

theorem w580_ok : (keeps w580.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w580.S0.reg .rcx == some (.load 0 336 8) && w580.S0.reg .rdx == some (.load 0 328 8) &&
    w580.S0.reg .rsi == some (.reg .r12) && w580.S0.reg .rdi == some (.reg .r14) &&
    w580.S0.reg .rsp == some (.ptr 0 24) && w580.S0.reg .r12 == some (.load 0 336 8) &&
    w580.S0.reg .r14 == some (.load 0 328 8) && loadSym w580.S0.mem 0 24 8 == .retAddr &&
    loadSym w580.S0.mem 0 96 8 == .reg .r14 && loadSym w580.S0.mem 0 152 8 == .reg .rdx &&
    loadSym w580.S0.mem 0 120 8 == .reg .rax &&
    writesWithin w580.S0 [(0, 24, 32), (0, 96, 104), (0, 120, 128), (0, 152, 160)] &&
    w580.S0.regions == [832]) = true := by
  decide +kernel

theorem w591_ok : (keeps w591.S0 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
w591.S0.reg .rax == some (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.reg .rax) (.reg .r13)) (.load 0 48 8))
      (.load 0 128 8)) && w591.S0.reg .rbx == some (.load 0 344 8) && w591.S0.reg .rcx == some (.lit 0) &&
    w591.S0.reg .rdx == some (.lit 4) && w591.S0.reg .rsi == some (.ptr 0 552) &&
    w591.S0.reg .rdi == some (.load 0 344 8) && w591.S0.reg .rsp == some (.ptr 0 24) &&
    w591.S0.reg .r14 == some (.ptr 0 552) && loadSym w591.S0.mem 0 24 8 == .retAddr &&
    loadSym w591.S0.mem 0 608 8 == .reg .r12 && loadSym w591.S0.mem 0 600 8 == .reg .r14 &&
loadSym w591.S0.mem 0 592 8 == .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.reg .rdx) (.reg .rbx)) (.load 0 768
      8)) (.reg .r12) &&
loadSym w591.S0.mem 0 584 8 == .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.reg .rax) (.reg .r13)) (.load 0 48 8))
      (.reg .r14) &&
loadSym w591.S0.mem 0 576 8 == .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.reg .rdx) (.reg .rbx)) (.load 0 768
      8)) (.load 0 160 8) &&
loadSym w591.S0.mem 0 568 8 == .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.reg .rax) (.reg .r13)) (.load 0 48 8))
      (.load 0 128 8) && loadSym w591.S0.mem 0 560 8 == .load 0 152 8 &&
    loadSym w591.S0.mem 0 552 8 == .load 0 120 8 && writesWithin w591.S0 [(0, 24, 32), (0, 552, 616)] &&
    w591.S0.regions == [832]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksE
