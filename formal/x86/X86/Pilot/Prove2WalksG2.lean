module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public import X86.Code.F.New_call_7
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 952 to 1084

From `scripts/walkgen.py Prove_2` (its walks starting at 952 to 1084, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksG2

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The pool task `run_blocks` (`Witness::from_committed`), the dispatch's `call`. -/
def rbL : Label := X86.Code.F.New_call_7.sym

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w952` from directive 952, `cmpq $4, 1024(%rsp)`; regions 1 at `.load 0 1032 8`. -/
def S952 : SState := ((init [2464, 80] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 1032 8) 1 0
/-- Walk `w978` from directive 978, `movq %r12, %rbp`. -/
def S978 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w994` from directive 994, `.LProve_2_133:`. -/
def S994 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w1047` from directive 1047, `movq %rax, %r15`. -/
def S1047 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w1067` from directive 1067, `movq 48(%rsp), %rax`. -/
def S1067 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 208)]).withAlign 0 4

sym_walk w952 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 952 S952

sym_walk w978 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 978 S978

sym_walk w994 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 994 S994

sym_walk w1047 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1047 S1047

sym_walk w1067 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1067 S1067

theorem w952_ok0 : (csOk w952.S0 && keeps w952.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w952.S0.reg
    .rsp == some (.ptr 0 16) && w952.S0.mem == [] && w952.S0.regions == [2464, 80]) = true := by
  decide +kernel

theorem w952_ok1 : (keeps w952.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15]
    && w952.S1.reg .rsp == some (.ptr 0 16) && w952.S1.reg .r12 == some (.load 0 1104 8) && w952.S1.mem == [] &&
    w952.S1.regions == [2464, 80]) = true := by
  decide +kernel

theorem w952_ok2 : (keeps w952.S2 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r15] && w952.S2.reg .rax == some (.lit 8)
    && w952.S2.reg .rbx == some (.bin .shl .W64 (.load 0 1104 8) (.lit 4)) && w952.S2.reg .rbp == some (.lit 0) &&
    w952.S2.reg .rsp == some (.ptr 0 16) && w952.S2.reg .r12 == some (.load 0 1104 8) && w952.S2.reg .r13 == some
    (.load 1 72 8) && w952.S2.reg .r14 == some (.load 1 64 8) && loadSym w952.S2.mem 0 32 8 == .lit 8 && writesWithin
    w952.S2 [(0, 32, 40)] && w952.S2.regions == [2464, 80]) = true := by
  decide +kernel

theorem w952_ok3 : (keeps w952.S3 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r15] && w952.S3.reg .rax == some (.bin
    .sub .W64 (.load 0 920 8) (.load 1 72 8)) && w952.S3.reg .rbx == some (.bin .shl .W64 (.load 0 1104 8) (.lit 4))
    && w952.S3.reg .rbp == some (.lit 0) && w952.S3.reg .rsp == some (.ptr 0 16) && w952.S3.reg .r12 == some (.load 0
    1104 8) && w952.S3.reg .r13 == some (.load 1 72 8) && w952.S3.reg .r14 == some (.load 1 64 8) && loadSym
    w952.S3.mem 0 32 8 == .lit 8 && writesWithin w952.S3 [(0, 32, 40)] && w952.S3.regions == [2464, 80]) = true := by
  decide +kernel

theorem w952_ok4_0 : (keeps w952.S4 [.rdi, .r8, .r9, .r10, .r11, .r15] && w952.S4.reg .rax == some (.bin .sub .W64
    (.load 0 920 8) (.load 1 72 8)) && w952.S4.reg .rbx == some (.bin .shl .W64 (.load 0 1104 8) (.lit 4)) &&
    w952.S4.reg .rdx == some (.lit 1) && w952.S4.reg .rsi == some (.bin .shl .W64 (.lit 1) (.load 1 64 8)) &&
    w952.S4.reg .rbp == some (.lit 0) && w952.S4.reg .rsp == some (.ptr 0 16) && w952.S4.reg .r12 == some (.load 0
    1104 8) && w952.S4.reg .r13 == some (.load 1 72 8) && w952.S4.reg .r14 == some (.load 1 64 8) && loadSym
    w952.S4.mem 0 32 8 == .lit 8 && writesWithin w952.S4 [(0, 32, 40)]) = true := by
  decide +kernel

theorem w952_ok4_1 : (w952.S4.regions == [2464, 80]) = true := by
  decide +kernel

theorem w952_ok5_0 : (keeps w952.S5 [.r8, .r9, .r10, .r11, .r15] && w952.S5.reg .rax == some (.bin .shl .W64 (.lit 1)
    (.load 0 1160 8)) && w952.S5.reg .rbx == some (.bin .shl .W64 (.load 0 1104 8) (.lit 4)) && w952.S5.reg .rcx ==
    some (.load 0 1184 8) && w952.S5.reg .rdx == some (.lit 1) && w952.S5.reg .rsi == some (.bin .shl .W64 (.lit 1)
    (.load 1 64 8)) && w952.S5.reg .rdi == some (.load 0 1160 8) && w952.S5.reg .rbp == some (.lit 0) && w952.S5.reg
    .rsp == some (.ptr 0 16) && w952.S5.reg .r12 == some (.load 0 1104 8) && w952.S5.reg .r13 == some (.load 1 72 8)
    && w952.S5.reg .r14 == some (.load 1 64 8)) = true := by
  decide +kernel

theorem w952_ok5_1 : (loadSym w952.S5.mem 0 32 8 == .lit 8 && writesWithin w952.S5 [(0, 32, 40)] && w952.S5.regions ==
    [2464, 80]) = true := by
  decide +kernel

theorem w952_ok6_0 : (keeps w952.S6 [.r8, .r9, .r10, .r11, .r15] && w952.S6.reg .rax == some (.bin .shl .W64 (.lit 1)
    (.load 0 1160 8)) && w952.S6.reg .rbx == some (.bin .shl .W64 (.load 0 1104 8) (.lit 4)) && w952.S6.reg .rcx ==
    some (.load 0 1184 8) && w952.S6.reg .rdx == some (.bin .shl .W64 (.lit 25) (.load 0 1160 8)) && w952.S6.reg .rsi
    == some (.bin .shl .W64 (.lit 1) (.load 1 64 8)) && w952.S6.reg .rdi == some (.load 0 1160 8) && w952.S6.reg .rbp
    == some (.lit 0) && w952.S6.reg .rsp == some (.ptr 0 16) && w952.S6.reg .r12 == some (.load 0 1104 8) &&
    w952.S6.reg .r13 == some (.load 1 72 8) && w952.S6.reg .r14 == some (.load 1 64 8)) = true := by
  decide +kernel

theorem w952_ok6_1 : (loadSym w952.S6.mem 0 32 8 == .lit 8 && writesWithin w952.S6 [(0, 32, 40)] && w952.S6.regions ==
    [2464, 80]) = true := by
  decide +kernel

theorem w952_ok7_0 : (keeps w952.S7 [.r9, .r10, .r11] && w952.S7.reg .rax == some (.ptr 0 448) && w952.S7.reg .rcx ==
    some (.load 0 1184 8) && w952.S7.reg .rdx == some (.ptr 0 208) && w952.S7.reg .rsi == some (.un .trunc .W32
    (.label rbL)) && w952.S7.reg .rdi == some (.lit 0) && w952.S7.reg .rbp == some (.ptr 0 208) && w952.S7.reg .rsp ==
    some (.ptr 0 8) && w952.S7.reg .r8 == some (.ptr 0 1168) && w952.S7.reg .r12 == some (.load 0 1104 8) &&
    w952.S7.reg .r13 == some (.bin .shr .W64 (.load 0 1184 8) (.lit 9)) && w952.S7.reg .r15 == some (.lit 8)) = true
    := by
  decide +kernel

theorem w952_ok7_1 : (loadSym w952.S7.mem 0 8 8 == .retAddr && loadSym w952.S7.mem 0 232 8 == .lit 8 && loadSym
    w952.S7.mem 0 224 8 == .ptr 0 448 && loadSym w952.S7.mem 0 216 8 == .ptr 0 112 && loadSym w952.S7.mem 0 208 8 ==
    .ptr 0 312 && loadSym w952.S7.mem 0 40 8 == .lit 0 && loadSym w952.S7.mem 0 96 8 == .bin .add .W64 (.bin .merge
    .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.load 0 1184 8) (.lit 511)) (.lit 0))) (.lit 1) (.lit
    0))) (.bin .shr .W64 (.load 0 1184 8) (.lit 9)) && loadSym w952.S7.mem 0 88 8 == .bin .merge .W8 (.lit 0) (.ite
    (.not (.cmp .eq .W32 (.bin .and .W32 (.load 0 1184 8) (.lit 511)) (.lit 0))) (.lit 1) (.lit 0)) && loadSym
    w952.S7.mem 0 448 1 == .lit 1 && loadSym w952.S7.mem 0 136 8 == .load 0 1184 8 && loadSym w952.S7.mem 0 320 8 ==
    .load 0 1176 8 && loadSym w952.S7.mem 0 312 8 == .load 0 1168 8) = true := by
  decide +kernel

theorem w952_ok7_2 : (loadSym w952.S7.mem 0 304 8 == .load 0 1160 8 && loadSym w952.S7.mem 0 64 8 == .load 0 1160 8 &&
    loadSym w952.S7.mem 0 128 8 == .bin .shl .W64 (.lit 1) (.load 0 1160 8) && loadSym w952.S7.mem 0 120 8 == .bin
    .shl .W64 (.lit 1) (.load 1 64 8) && loadSym w952.S7.mem 0 48 8 == .bin .shl .W64 (.lit 1) (.load 1 64 8) &&
    loadSym w952.S7.mem 0 112 8 == .bin .add .W64 (.load 0 912 8) (.bin .mul .W64 (.load 1 72 8) (.lit 8)) && loadSym
    w952.S7.mem 0 72 8 == .bin .add .W64 (.load 0 912 8) (.bin .mul .W64 (.load 1 72 8) (.lit 8)) && loadSym
    w952.S7.mem 0 56 8 == .load 1 72 8 && loadSym w952.S7.mem 0 80 8 == .reg .r15 && loadSym w952.S7.mem 0 32 8 ==
    .lit 8 && writesWithin w952.S7 [(0, 8, 16), (0, 32, 104), (0, 112, 144), (0, 208, 240), (0, 304, 328), (0, 448,
    449)] && w952.S7.regions == [2464, 80]) = true := by
  decide +kernel

theorem w952_ok8_0 : (keeps w952.S8 [.r9, .r10, .r11, .r15] && w952.S8.reg .rcx == some (.load 0 1184 8) &&
    w952.S8.reg .rdx == some (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.load 0 1184 8)
    (.lit 511)) (.lit 0))) (.lit 1) (.lit 0))) && w952.S8.reg .rsi == some (.bin .shl .W64 (.lit 1) (.load 1 64 8)) &&
    w952.S8.reg .rbp == some (.lit 0) && w952.S8.reg .rsp == some (.ptr 0 8) && w952.S8.reg .r8 == some (.ptr 0 1168)
    && w952.S8.reg .r12 == some (.load 0 1104 8) && w952.S8.reg .r13 == some (.bin .shr .W64 (.load 0 1184 8) (.lit
    9)) && loadSym w952.S8.mem 0 8 8 == .retAddr && loadSym w952.S8.mem 0 40 8 == .lit 0 && loadSym w952.S8.mem 0 96 8
    == .bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.load 0 1184 8) (.lit
    511)) (.lit 0))) (.lit 1) (.lit 0))) (.bin .shr .W64 (.load 0 1184 8) (.lit 9))) = true := by
  decide +kernel

theorem w952_ok8_1 : (loadSym w952.S8.mem 0 88 8 == .bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 (.bin .and
    .W32 (.load 0 1184 8) (.lit 511)) (.lit 0))) (.lit 1) (.lit 0)) && loadSym w952.S8.mem 0 448 1 == .lit 1 &&
    loadSym w952.S8.mem 0 136 8 == .load 0 1184 8 && loadSym w952.S8.mem 0 320 8 == .load 0 1176 8 && loadSym
    w952.S8.mem 0 312 8 == .load 0 1168 8 && loadSym w952.S8.mem 0 304 8 == .load 0 1160 8 && loadSym w952.S8.mem 0 64
    8 == .load 0 1160 8 && loadSym w952.S8.mem 0 128 8 == .bin .shl .W64 (.lit 1) (.load 0 1160 8) && loadSym
    w952.S8.mem 0 120 8 == .bin .shl .W64 (.lit 1) (.load 1 64 8) && loadSym w952.S8.mem 0 48 8 == .bin .shl .W64
    (.lit 1) (.load 1 64 8) && loadSym w952.S8.mem 0 112 8 == .bin .add .W64 (.load 0 912 8) (.bin .mul .W64 (.load 1
    72 8) (.lit 8)) && loadSym w952.S8.mem 0 72 8 == .bin .add .W64 (.load 0 912 8) (.bin .mul .W64 (.load 1 72 8)
    (.lit 8))) = true := by
  decide +kernel

theorem w952_ok8_2 : (loadSym w952.S8.mem 0 56 8 == .load 1 72 8 && loadSym w952.S8.mem 0 80 8 == .reg .r15 && loadSym
    w952.S8.mem 0 32 8 == .lit 8 && writesWithin w952.S8 [(0, 8, 16), (0, 32, 104), (0, 112, 144), (0, 304, 328), (0,
    448, 449)] && w952.S8.regions == [2464, 80]) = true := by
  decide +kernel

theorem w952_ok9_0 : (keeps w952.S9 [.r8, .r9, .r10, .r11, .r15] && w952.S9.reg .rax == some (.lit 8) && w952.S9.reg
    .rbx == some (.bin .shl .W64 (.load 0 1104 8) (.lit 4)) && w952.S9.reg .rdx == some (.bin .shl .W64 (.load 0 1104
    8) (.lit 4)) && w952.S9.reg .rsi == some (.reg .r15) && w952.S9.reg .rdi == some (.lit 8) && w952.S9.reg .rbp ==
    some (.lit 0) && w952.S9.reg .rsp == some (.ptr 0 8) && w952.S9.reg .r12 == some (.load 0 1104 8) && w952.S9.reg
    .r13 == some (.load 1 72 8) && w952.S9.reg .r14 == some (.load 1 64 8) && loadSym w952.S9.mem 0 8 8 == .retAddr) =
    true := by
  decide +kernel

theorem w952_ok9_1 : (loadSym w952.S9.mem 0 32 8 == .lit 8 && writesWithin w952.S9 [(0, 8, 16), (0, 32, 40)] &&
    w952.S9.regions == [2464, 80]) = true := by
  decide +kernel

theorem w952_ok10 : (keeps w952.S10 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r15] && w952.S10.reg .rax == some (.load 0
    1032 8) && w952.S10.reg .rbx == some (.bin .shl .W64 (.load 0 1104 8) (.lit 4)) && w952.S10.reg .rsi == some (.lit
    8) && w952.S10.reg .rdi == some (.bin .shl .W64 (.load 0 1104 8) (.lit 4)) && w952.S10.reg .rsp == some (.ptr 0 8)
    && w952.S10.reg .r12 == some (.load 0 1104 8) && w952.S10.reg .r13 == some (.load 1 72 8) && w952.S10.reg .r14 ==
    some (.load 1 64 8) && loadSym w952.S10.mem 0 8 8 == .retAddr && writesWithin w952.S10 [(0, 8, 16)] &&
    w952.S10.regions == [2464, 80]) = true := by
  decide +kernel

theorem w952_ok11 : (keeps w952.S11 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w952.S11.reg
    .rax == some (.bin .merge .W8 (.bin .shr .W64 (.load 0 1104 8) (.lit 60)) (.ite (.not (.cmp .eq .W64 (.bin .shr
    .W64 (.load 0 1104 8) (.lit 60)) (.lit 0))) (.lit 1) (.lit 0))) && w952.S11.reg .rbx == some (.bin .shl .W64
    (.load 0 1104 8) (.lit 4)) && w952.S11.reg .rsp == some (.ptr 0 16) && w952.S11.reg .r12 == some (.load 0 1104 8)
    && w952.S11.mem == [] && w952.S11.regions == [2464, 80]) = true := by
  decide +kernel

theorem w978_ok0 : (keeps w978.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w978.S0.reg .rbp == some (.reg .r12) && w978.S0.reg .rsp == some (.ptr 0 16) && loadSym w978.S0.mem 0 32 8 ==
    .reg .rax && writesWithin w978.S0 [(0, 32, 40)] && w978.S0.regions == [2464]) = true := by
  decide +kernel

theorem w978_ok1 : (keeps w978.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w978.S1.reg .rbp == some (.reg .r12) && w978.S1.reg .rsp == some (.ptr 0 16) && loadSym w978.S1.mem 0 32 8 ==
    .reg .rax && writesWithin w978.S1 [(0, 32, 40)] && w978.S1.regions == [2464]) = true := by
  decide +kernel

theorem w978_ok2 : (keeps w978.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w978.S2.reg .rax == some (.bin .sub .W64 (.load 0 920 8) (.reg .r13)) && w978.S2.reg .rbp == some (.reg .r12) &&
    w978.S2.reg .rsp == some (.ptr 0 16) && loadSym w978.S2.mem 0 32 8 == .reg .rax && writesWithin w978.S2 [(0, 32,
    40)] && w978.S2.regions == [2464]) = true := by
  decide +kernel

theorem w978_ok3 : (keeps w978.S3 [.rbx, .rcx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w978.S3.reg .rax
    == some (.bin .sub .W64 (.load 0 920 8) (.reg .r13)) && w978.S3.reg .rdx == some (.lit 1) && w978.S3.reg .rsi ==
    some (.bin .shl .W64 (.lit 1) (.reg .r14)) && w978.S3.reg .rbp == some (.reg .r12) && w978.S3.reg .rsp == some
    (.ptr 0 16) && loadSym w978.S3.mem 0 32 8 == .reg .rax && writesWithin w978.S3 [(0, 32, 40)] && w978.S3.regions ==
    [2464]) = true := by
  decide +kernel

theorem w978_ok4 : (keeps w978.S4 [.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w978.S4.reg .rax == some
    (.bin .shl .W64 (.lit 1) (.load 0 1160 8)) && w978.S4.reg .rcx == some (.load 0 1184 8) && w978.S4.reg .rdx ==
    some (.lit 1) && w978.S4.reg .rsi == some (.bin .shl .W64 (.lit 1) (.reg .r14)) && w978.S4.reg .rdi == some (.load
    0 1160 8) && w978.S4.reg .rbp == some (.reg .r12) && w978.S4.reg .rsp == some (.ptr 0 16) && loadSym w978.S4.mem 0
    32 8 == .reg .rax && writesWithin w978.S4 [(0, 32, 40)] && w978.S4.regions == [2464]) = true := by
  decide +kernel

theorem w978_ok5 : (keeps w978.S5 [.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w978.S5.reg .rax == some
    (.bin .shl .W64 (.lit 1) (.load 0 1160 8)) && w978.S5.reg .rcx == some (.load 0 1184 8) && w978.S5.reg .rdx ==
    some (.bin .shl .W64 (.lit 25) (.load 0 1160 8)) && w978.S5.reg .rsi == some (.bin .shl .W64 (.lit 1) (.reg .r14))
    && w978.S5.reg .rdi == some (.load 0 1160 8) && w978.S5.reg .rbp == some (.reg .r12) && w978.S5.reg .rsp == some
    (.ptr 0 16) && loadSym w978.S5.mem 0 32 8 == .reg .rax && writesWithin w978.S5 [(0, 32, 40)] && w978.S5.regions ==
    [2464]) = true := by
  decide +kernel

theorem w978_ok6_0 : (keeps w978.S6 [.r9, .r10, .r11, .r12] && w978.S6.reg .rax == some (.ptr 0 448) && w978.S6.reg
    .rcx == some (.load 0 1184 8) && w978.S6.reg .rdx == some (.ptr 0 208) && w978.S6.reg .rsi == some (.un .trunc
    .W32 (.label rbL)) && w978.S6.reg .rdi == some (.lit 0) && w978.S6.reg .rbp == some (.ptr 0 208) && w978.S6.reg
    .rsp == some (.ptr 0 8) && w978.S6.reg .r8 == some (.ptr 0 1168) && w978.S6.reg .r13 == some (.bin .shr .W64
    (.load 0 1184 8) (.lit 9)) && w978.S6.reg .r15 == some (.lit 8) && loadSym w978.S6.mem 0 8 8 == .retAddr) = true
    := by
  decide +kernel

theorem w978_ok6_1 : (loadSym w978.S6.mem 0 232 8 == .lit 8 && loadSym w978.S6.mem 0 224 8 == .ptr 0 448 && loadSym
    w978.S6.mem 0 216 8 == .ptr 0 112 && loadSym w978.S6.mem 0 208 8 == .ptr 0 312 && loadSym w978.S6.mem 0 40 8 ==
    .reg .r12 && loadSym w978.S6.mem 0 96 8 == .bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32
    (.bin .and .W32 (.load 0 1184 8) (.lit 511)) (.lit 0))) (.lit 1) (.lit 0))) (.bin .shr .W64 (.load 0 1184 8) (.lit
    9)) && loadSym w978.S6.mem 0 88 8 == .bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.load 0
    1184 8) (.lit 511)) (.lit 0))) (.lit 1) (.lit 0)) && loadSym w978.S6.mem 0 448 1 == .lit 1 && loadSym w978.S6.mem
    0 136 8 == .load 0 1184 8 && loadSym w978.S6.mem 0 320 8 == .load 0 1176 8 && loadSym w978.S6.mem 0 312 8 == .load
    0 1168 8 && loadSym w978.S6.mem 0 304 8 == .load 0 1160 8) = true := by
  decide +kernel

theorem w978_ok6_2 : (loadSym w978.S6.mem 0 64 8 == .load 0 1160 8 && loadSym w978.S6.mem 0 128 8 == .bin .shl .W64
    (.lit 1) (.load 0 1160 8) && loadSym w978.S6.mem 0 120 8 == .bin .shl .W64 (.lit 1) (.reg .r14) && loadSym
    w978.S6.mem 0 48 8 == .bin .shl .W64 (.lit 1) (.reg .r14) && loadSym w978.S6.mem 0 112 8 == .bin .add .W64 (.load
    0 912 8) (.bin .mul .W64 (.reg .r13) (.lit 8)) && loadSym w978.S6.mem 0 72 8 == .bin .add .W64 (.load 0 912 8)
    (.bin .mul .W64 (.reg .r13) (.lit 8)) && loadSym w978.S6.mem 0 56 8 == .reg .r13 && loadSym w978.S6.mem 0 80 8 ==
    .reg .r15 && loadSym w978.S6.mem 0 32 8 == .reg .rax && writesWithin w978.S6 [(0, 8, 16), (0, 32, 104), (0, 112,
    144), (0, 208, 240), (0, 304, 328), (0, 448, 449)] && w978.S6.regions == [2464]) = true := by
  decide +kernel

theorem w978_ok7_0 : (keeps w978.S7 [.r9, .r10, .r11, .r12, .r15] && w978.S7.reg .rcx == some (.load 0 1184 8) &&
    w978.S7.reg .rdx == some (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.load 0 1184 8)
    (.lit 511)) (.lit 0))) (.lit 1) (.lit 0))) && w978.S7.reg .rsi == some (.bin .shl .W64 (.lit 1) (.reg .r14)) &&
    w978.S7.reg .rbp == some (.reg .r12) && w978.S7.reg .rsp == some (.ptr 0 8) && w978.S7.reg .r8 == some (.ptr 0
    1168) && w978.S7.reg .r13 == some (.bin .shr .W64 (.load 0 1184 8) (.lit 9)) && loadSym w978.S7.mem 0 8 8 ==
    .retAddr && loadSym w978.S7.mem 0 40 8 == .reg .r12 && loadSym w978.S7.mem 0 96 8 == .bin .add .W64 (.bin .merge
    .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.load 0 1184 8) (.lit 511)) (.lit 0))) (.lit 1) (.lit
    0))) (.bin .shr .W64 (.load 0 1184 8) (.lit 9)) && loadSym w978.S7.mem 0 88 8 == .bin .merge .W8 (.lit 0) (.ite
    (.not (.cmp .eq .W32 (.bin .and .W32 (.load 0 1184 8) (.lit 511)) (.lit 0))) (.lit 1) (.lit 0))) = true := by
  decide +kernel

theorem w978_ok7_1 : (loadSym w978.S7.mem 0 448 1 == .lit 1 && loadSym w978.S7.mem 0 136 8 == .load 0 1184 8 &&
    loadSym w978.S7.mem 0 320 8 == .load 0 1176 8 && loadSym w978.S7.mem 0 312 8 == .load 0 1168 8 && loadSym
    w978.S7.mem 0 304 8 == .load 0 1160 8 && loadSym w978.S7.mem 0 64 8 == .load 0 1160 8 && loadSym w978.S7.mem 0 128
    8 == .bin .shl .W64 (.lit 1) (.load 0 1160 8) && loadSym w978.S7.mem 0 120 8 == .bin .shl .W64 (.lit 1) (.reg
    .r14) && loadSym w978.S7.mem 0 48 8 == .bin .shl .W64 (.lit 1) (.reg .r14) && loadSym w978.S7.mem 0 112 8 == .bin
    .add .W64 (.load 0 912 8) (.bin .mul .W64 (.reg .r13) (.lit 8)) && loadSym w978.S7.mem 0 72 8 == .bin .add .W64
    (.load 0 912 8) (.bin .mul .W64 (.reg .r13) (.lit 8)) && loadSym w978.S7.mem 0 56 8 == .reg .r13) = true := by
  decide +kernel

theorem w978_ok7_2 : (loadSym w978.S7.mem 0 80 8 == .reg .r15 && loadSym w978.S7.mem 0 32 8 == .reg .rax &&
    writesWithin w978.S7 [(0, 8, 16), (0, 32, 104), (0, 112, 144), (0, 304, 328), (0, 448, 449)] && w978.S7.regions ==
    [2464]) = true := by
  decide +kernel

theorem w978_ok8 : (keeps w978.S8 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w978.S8.reg .rdx
    == some (.reg .rbx) && w978.S8.reg .rsi == some (.reg .r15) && w978.S8.reg .rdi == some (.reg .rax) && w978.S8.reg
    .rbp == some (.reg .r12) && w978.S8.reg .rsp == some (.ptr 0 8) && loadSym w978.S8.mem 0 8 8 == .retAddr &&
    loadSym w978.S8.mem 0 32 8 == .reg .rax && writesWithin w978.S8 [(0, 8, 16), (0, 32, 40)] && w978.S8.regions ==
    [2464]) = true := by
  decide +kernel

theorem w994_ok0 : (csOk w994.S0 && keeps w994.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w994.S0.reg
    .rsp == some (.ptr 0 16) && w994.S0.mem == [] && w994.S0.regions == [2464]) = true := by
  decide +kernel

theorem w994_ok1 : (csOk w994.S1 && keeps w994.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w994.S1.reg .rax
    == some (.bin .sub .W64 (.load 0 920 8) (.reg .r13)) && w994.S1.reg .rsp == some (.ptr 0 16) && w994.S1.mem == []
    && w994.S1.regions == [2464]) = true := by
  decide +kernel

theorem w994_ok2 : (csOk w994.S2 && keeps w994.S2 [.rcx, .rdi, .r8, .r9, .r10, .r11] && w994.S2.reg .rax == some (.bin
    .sub .W64 (.load 0 920 8) (.reg .r13)) && w994.S2.reg .rdx == some (.lit 1) && w994.S2.reg .rsi == some (.bin .shl
    .W64 (.lit 1) (.reg .r14)) && w994.S2.reg .rsp == some (.ptr 0 16) && w994.S2.mem == [] && w994.S2.regions ==
    [2464]) = true := by
  decide +kernel

theorem w994_ok3 : (csOk w994.S3 && keeps w994.S3 [.r8, .r9, .r10, .r11] && w994.S3.reg .rax == some (.bin .shl .W64
    (.lit 1) (.load 0 1160 8)) && w994.S3.reg .rcx == some (.load 0 1184 8) && w994.S3.reg .rdx == some (.lit 1) &&
    w994.S3.reg .rsi == some (.bin .shl .W64 (.lit 1) (.reg .r14)) && w994.S3.reg .rdi == some (.load 0 1160 8) &&
    w994.S3.reg .rsp == some (.ptr 0 16) && w994.S3.mem == [] && w994.S3.regions == [2464]) = true := by
  decide +kernel

theorem w994_ok4 : (csOk w994.S4 && keeps w994.S4 [.r8, .r9, .r10, .r11] && w994.S4.reg .rax == some (.bin .shl .W64
    (.lit 1) (.load 0 1160 8)) && w994.S4.reg .rcx == some (.load 0 1184 8) && w994.S4.reg .rdx == some (.bin .shl
    .W64 (.lit 25) (.load 0 1160 8)) && w994.S4.reg .rsi == some (.bin .shl .W64 (.lit 1) (.reg .r14)) && w994.S4.reg
    .rdi == some (.load 0 1160 8) && w994.S4.reg .rsp == some (.ptr 0 16) && w994.S4.mem == [] && w994.S4.regions ==
    [2464]) = true := by
  decide +kernel

theorem w994_ok5_0 : (keeps w994.S5 [.r9, .r10, .r11, .r12] && w994.S5.reg .rax == some (.ptr 0 448) && w994.S5.reg
    .rcx == some (.load 0 1184 8) && w994.S5.reg .rdx == some (.ptr 0 208) && w994.S5.reg .rsi == some (.un .trunc
    .W32 (.label rbL)) && w994.S5.reg .rdi == some (.lit 0) && w994.S5.reg .rbp == some (.ptr 0 208) && w994.S5.reg
    .rsp == some (.ptr 0 8) && w994.S5.reg .r8 == some (.ptr 0 1168) && w994.S5.reg .r13 == some (.bin .shr .W64
    (.load 0 1184 8) (.lit 9)) && w994.S5.reg .r15 == some (.lit 8) && loadSym w994.S5.mem 0 8 8 == .retAddr) = true
    := by
  decide +kernel

theorem w994_ok5_1 : (loadSym w994.S5.mem 0 232 8 == .lit 8 && loadSym w994.S5.mem 0 224 8 == .ptr 0 448 && loadSym
    w994.S5.mem 0 216 8 == .ptr 0 112 && loadSym w994.S5.mem 0 208 8 == .ptr 0 312 && loadSym w994.S5.mem 0 40 8 ==
    .reg .rbp && loadSym w994.S5.mem 0 96 8 == .bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32
    (.bin .and .W32 (.load 0 1184 8) (.lit 511)) (.lit 0))) (.lit 1) (.lit 0))) (.bin .shr .W64 (.load 0 1184 8) (.lit
    9)) && loadSym w994.S5.mem 0 88 8 == .bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.load 0
    1184 8) (.lit 511)) (.lit 0))) (.lit 1) (.lit 0)) && loadSym w994.S5.mem 0 448 1 == .lit 1 && loadSym w994.S5.mem
    0 136 8 == .load 0 1184 8 && loadSym w994.S5.mem 0 320 8 == .load 0 1176 8 && loadSym w994.S5.mem 0 312 8 == .load
    0 1168 8 && loadSym w994.S5.mem 0 304 8 == .load 0 1160 8) = true := by
  decide +kernel

theorem w994_ok5_2 : (loadSym w994.S5.mem 0 64 8 == .load 0 1160 8 && loadSym w994.S5.mem 0 128 8 == .bin .shl .W64
    (.lit 1) (.load 0 1160 8) && loadSym w994.S5.mem 0 120 8 == .bin .shl .W64 (.lit 1) (.reg .r14) && loadSym
    w994.S5.mem 0 48 8 == .bin .shl .W64 (.lit 1) (.reg .r14) && loadSym w994.S5.mem 0 112 8 == .bin .add .W64 (.load
    0 912 8) (.bin .mul .W64 (.reg .r13) (.lit 8)) && loadSym w994.S5.mem 0 72 8 == .bin .add .W64 (.load 0 912 8)
    (.bin .mul .W64 (.reg .r13) (.lit 8)) && loadSym w994.S5.mem 0 56 8 == .reg .r13 && loadSym w994.S5.mem 0 80 8 ==
    .reg .r15 && writesWithin w994.S5 [(0, 8, 16), (0, 40, 104), (0, 112, 144), (0, 208, 240), (0, 304, 328), (0, 448,
    449)] && w994.S5.regions == [2464]) = true := by
  decide +kernel

theorem w994_ok6_0 : (keeps w994.S6 [.rbp, .r9, .r10, .r11, .r12, .r15] && w994.S6.reg .rcx == some (.load 0 1184 8)
    && w994.S6.reg .rdx == some (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.load 0 1184 8)
    (.lit 511)) (.lit 0))) (.lit 1) (.lit 0))) && w994.S6.reg .rsi == some (.bin .shl .W64 (.lit 1) (.reg .r14)) &&
    w994.S6.reg .rsp == some (.ptr 0 8) && w994.S6.reg .r8 == some (.ptr 0 1168) && w994.S6.reg .r13 == some (.bin
    .shr .W64 (.load 0 1184 8) (.lit 9)) && loadSym w994.S6.mem 0 8 8 == .retAddr && loadSym w994.S6.mem 0 40 8 ==
    .reg .rbp && loadSym w994.S6.mem 0 96 8 == .bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32
    (.bin .and .W32 (.load 0 1184 8) (.lit 511)) (.lit 0))) (.lit 1) (.lit 0))) (.bin .shr .W64 (.load 0 1184 8) (.lit
    9)) && loadSym w994.S6.mem 0 88 8 == .bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.load 0
    1184 8) (.lit 511)) (.lit 0))) (.lit 1) (.lit 0)) && loadSym w994.S6.mem 0 448 1 == .lit 1) = true := by
  decide +kernel

theorem w994_ok6_1 : (loadSym w994.S6.mem 0 136 8 == .load 0 1184 8 && loadSym w994.S6.mem 0 320 8 == .load 0 1176 8
    && loadSym w994.S6.mem 0 312 8 == .load 0 1168 8 && loadSym w994.S6.mem 0 304 8 == .load 0 1160 8 && loadSym
    w994.S6.mem 0 64 8 == .load 0 1160 8 && loadSym w994.S6.mem 0 128 8 == .bin .shl .W64 (.lit 1) (.load 0 1160 8) &&
    loadSym w994.S6.mem 0 120 8 == .bin .shl .W64 (.lit 1) (.reg .r14) && loadSym w994.S6.mem 0 48 8 == .bin .shl .W64
    (.lit 1) (.reg .r14) && loadSym w994.S6.mem 0 112 8 == .bin .add .W64 (.load 0 912 8) (.bin .mul .W64 (.reg .r13)
    (.lit 8)) && loadSym w994.S6.mem 0 72 8 == .bin .add .W64 (.load 0 912 8) (.bin .mul .W64 (.reg .r13) (.lit 8)) &&
    loadSym w994.S6.mem 0 56 8 == .reg .r13 && loadSym w994.S6.mem 0 80 8 == .reg .r15) = true := by
  decide +kernel

theorem w994_ok6_2 : (writesWithin w994.S6 [(0, 8, 16), (0, 40, 104), (0, 112, 144), (0, 304, 328), (0, 448, 449)] &&
    w994.S6.regions == [2464]) = true := by
  decide +kernel

theorem w1047_ok0 : (keeps w1047.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1047.S0.reg .rdi == some (.reg .r14) && w1047.S0.reg .rsp == some (.ptr 0 16) && w1047.S0.reg .r15 == some (.reg
    .rax) && w1047.S0.mem == [] && w1047.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1047_ok1_0 : (keeps w1047.S1 [.rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w1047.S1.reg .rax ==
    some (.ptr 0 448) && w1047.S1.reg .rdx == some (.ptr 0 208) && w1047.S1.reg .rsi == some (.un .trunc .W32 (.label
    rbL)) && w1047.S1.reg .rdi == some (.reg .r14) && w1047.S1.reg .rbp == some (.ptr 0 208) && w1047.S1.reg .rsp ==
    some (.ptr 0 8) && w1047.S1.reg .r15 == some (.reg .rax) && loadSym w1047.S1.mem 0 8 8 == .retAddr && loadSym
    w1047.S1.mem 0 232 8 == .reg .rax && loadSym w1047.S1.mem 0 224 8 == .ptr 0 448 && loadSym w1047.S1.mem 0 216 8 ==
    .ptr 0 112) = true := by
  decide +kernel

theorem w1047_ok1_1 : (loadSym w1047.S1.mem 0 208 8 == .ptr 0 312 && writesWithin w1047.S1 [(0, 8, 16), (0, 208, 240)]
    && w1047.S1.regions == [2464]) = true := by
  decide +kernel

theorem w1067_ok0_0 : (keeps w1067.S0 [.rbx, .r10, .r11, .r12, .r13, .r14, .r15] && w1067.S0.reg .rax == some (.load 0
    96 8) && w1067.S0.reg .rcx == some (.load 0 72 8) && w1067.S0.reg .rdx == some (.ptr 0 1552) && w1067.S0.reg .rsi
    == some (.ptr 0 208) && w1067.S0.reg .rdi == some (.ptr 0 304) && w1067.S0.reg .rbp == some (.ptr 0 208) &&
    w1067.S0.reg .rsp == some (.ptr 0 8) && w1067.S0.reg .r8 == some (.load 0 48 8) && w1067.S0.reg .r9 == some (.load
    0 32 8) && loadSym w1067.S0.mem 0 8 8 == .retAddr && loadSym w1067.S0.mem 0 16 8 == .reg .r12) = true := by
  decide +kernel

theorem w1067_ok0_1 : (loadSym w1067.S0.mem 0 256 8 == .load 0 96 8 && loadSym w1067.S0.mem 0 224 8 == .reg .r14 &&
    loadSym w1067.S0.mem 0 216 8 == .reg .r15 && loadSym w1067.S0.mem 0 208 8 == .reg .r14 && loadSym w1067.S0.mem 0
    248 8 == .load 0 1176 8 && loadSym w1067.S0.mem 0 240 8 == .load 0 1168 8 && loadSym w1067.S0.mem 0 232 8 == .load
    0 64 8 && writesWithin w1067.S0 [(0, 8, 24), (0, 208, 264)] && w1067.S0.regions == [2464]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksG2
