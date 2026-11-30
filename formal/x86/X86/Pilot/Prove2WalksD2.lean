module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 393 to 517

From `scripts/walkgen.py Prove_2` (its walks starting at 393 to 517, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksD2

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w393` from directive 393, `.LProve_2_45:`; regions 1 at `.bin .add .W64 (.reg .rax) (.reg .r13)`, 2 at
`.bin .add .W64 (.reg .rbx) (.reg .r13)`. -/
def S393 : SState := (((init [2464, 16, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rax)
    (.reg .r13)) 1 0).withAlias (.bin .add .W64 (.reg .rbx) (.reg .r13)) 2 0
/-- Walk `w457` from directive 457, `movq %r12, %r9`; regions 1 at `.bin .add .W64 (.load 0 1200 8) (.reg .r13)`. -/
def S457 : SState := ((init [2464, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 1200 8)
    (.reg .r13)) 1 0
/-- Walk `w476` from directive 476, `movq %rdx, %r15`. -/
def S476 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w492` from directive 492, `.LProve_2_62:`; regions 1 at `.reg .rax` -8. -/
def S492 : SState := ((init [2464, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 8

sym_walk w393 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 393 S393

sym_walk w457 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 457 S457

sym_walk w476 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 476 S476

sym_walk w492 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 492 S492

theorem w393_ok0 : (csOk w393.S0 && keeps w393.S0 [.rax, .rsi, .rdi, .r8, .r9, .r10, .r11] && w393.S0.reg .rcx == some
    (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551600)) (.load 0 64
    8))) && w393.S0.reg .rdx == some (.bin .sub .W64 (.load 0 32 8) (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64
    (.bin .add .W64 (.reg .r9) (.lit 18446744073709551600)) (.load 0 64 8)))) && w393.S0.reg .rsp == some (.ptr 0 16)
    && w393.S0.mem == [] && w393.S0.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok1 : (csOk w393.S1 && keeps w393.S1 [.rax, .rsi, .rdi, .r8, .r9, .r10, .r11] && w393.S1.reg .rcx == some
    (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551600)) (.load 0 64
    8))) && w393.S1.reg .rdx == some (.bin .sub .W64 (.load 0 32 8) (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64
    (.bin .add .W64 (.reg .r9) (.lit 18446744073709551600)) (.load 0 64 8)))) && w393.S1.reg .rsp == some (.ptr 0 16)
    && w393.S1.mem == [] && w393.S1.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok2_0 : (keeps w393.S2 [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r12] && w393.S2.reg .rcx == some
    (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551600)) (.load 0 64
    8))) && w393.S2.reg .rdx == some (.load 0 48 8) && w393.S2.reg .rsp == some (.ptr 0 16) && w393.S2.reg .r9 == some
    (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S2.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    w393.S2.reg .r14 == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 96 8) (.bin .shl
    .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551600)) (.load 0 64 8))) (.lit 8))) && w393.S2.reg .r15 ==
    some (.reg .rbp) && loadSym w393.S2.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) && loadSym w393.S2.mem 1 8
    8 == .reg .rbp && loadSym w393.S2.mem 1 0 8 == .bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64
    (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551600)) (.load 0 64 8))) (.lit 8))
    && writesWithin w393.S2 [(0, 1208, 1216), (1, 0, 16)]) = true := by
  decide +kernel

theorem w393_ok2_1 : (w393.S2.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok3_0 : (keeps w393.S3 [.rax, .rbx, .rsi, .rbp, .r8, .r10, .r11] && w393.S3.reg .rcx == some (.bin .add
    .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551600)) (.load 0 64 8))) &&
    w393.S3.reg .rdx == some (.load 0 48 8) && w393.S3.reg .rdi == some (.load 0 56 8) && w393.S3.reg .rsp == some
    (.ptr 0 16) && w393.S3.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S3.reg .r12 == some (.bin .shr
    .W64 (.load 0 56 8) (.lit 4)) && w393.S3.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S3.reg
    .r14 == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin
    .add .W64 (.reg .r9) (.lit 18446744073709551600)) (.load 0 64 8))) (.lit 8))) && w393.S3.reg .r15 == some (.reg
    .rbp) && loadSym w393.S3.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) && loadSym w393.S3.mem 1 8 8 == .reg
    .rbp) = true := by
  decide +kernel

theorem w393_ok3_1 : (loadSym w393.S3.mem 1 0 8 == .bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64
    (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551600)) (.load 0 64 8))) (.lit 8))
    && writesWithin w393.S3 [(0, 1208, 1216), (1, 0, 16)] && w393.S3.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok4_0 : (keeps w393.S4 [.rbx, .rsi, .rbp, .r8, .r10, .r11] && w393.S4.reg .rax == some (.load 0 56 8) &&
    w393.S4.reg .rcx == some (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit
    18446744073709551600)) (.load 0 64 8))) && w393.S4.reg .rdx == some (.lit 0) && w393.S4.reg .rdi == some (.load 0
    56 8) && w393.S4.reg .rsp == some (.ptr 0 16) && w393.S4.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    w393.S4.reg .r12 == some (.bin .shr .W64 (.load 0 56 8) (.lit 4)) && w393.S4.reg .r13 == some (.bin .add .W64
    (.lit 16) (.reg .r13)) && w393.S4.reg .r14 == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64
    (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551600)) (.load 0 64 8))) (.lit 8)))
    && w393.S4.reg .r15 == some (.reg .rbp) && loadSym w393.S4.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1)) =
    true := by
  decide +kernel

theorem w393_ok4_1 : (loadSym w393.S4.mem 1 8 8 == .reg .rbp && loadSym w393.S4.mem 1 0 8 == .bin .add .W64 (.load 0
    48 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit
    18446744073709551600)) (.load 0 64 8))) (.lit 8)) && writesWithin w393.S4 [(0, 1208, 1216), (1, 0, 16)] &&
    w393.S4.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok5 : (keeps w393.S5 [.rax, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] && w393.S5.reg .rbx == some (.reg
    .r12) && w393.S5.reg .rcx == some (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit
    18446744073709551600)) (.load 0 64 8))) && w393.S5.reg .rdx == some (.load 0 48 8) && w393.S5.reg .rdi == some
    (.ptr 0 1192) && w393.S5.reg .rsp == some (.ptr 0 8) && w393.S5.reg .r12 == some (.reg .r9) && w393.S5.reg .r14 ==
    some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64
    (.reg .r9) (.lit 18446744073709551600)) (.load 0 64 8))) (.lit 8))) && w393.S5.reg .r15 == some (.reg .rbp) &&
    loadSym w393.S5.mem 0 8 8 == .retAddr && writesWithin w393.S5 [(0, 8, 16)] && w393.S5.regions == [2464, 16, 16]) =
    true := by
  decide +kernel

theorem w393_ok6 : (csOk w393.S6 && keeps w393.S6 [.rax, .rsi, .rdi, .r8, .r9, .r10, .r11] && w393.S6.reg .rcx == some
    (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64
    8))) && w393.S6.reg .rdx == some (.bin .sub .W64 (.load 0 32 8) (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64
    (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64 8)))) && w393.S6.reg .rsp == some (.ptr 0 16)
    && w393.S6.mem == [] && w393.S6.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok7 : (csOk w393.S7 && keeps w393.S7 [.rax, .rsi, .rdi, .r8, .r9, .r10, .r11] && w393.S7.reg .rcx == some
    (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64
    8))) && w393.S7.reg .rdx == some (.bin .sub .W64 (.load 0 32 8) (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64
    (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64 8)))) && w393.S7.reg .rsp == some (.ptr 0 16)
    && w393.S7.mem == [] && w393.S7.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok8_0 : (keeps w393.S8 [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r12] && w393.S8.reg .rcx == some
    (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64
    8))) && w393.S8.reg .rdx == some (.load 0 48 8) && w393.S8.reg .rsp == some (.ptr 0 16) && w393.S8.reg .r9 == some
    (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S8.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    w393.S8.reg .r14 == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 96 8) (.bin .shl
    .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64 8))) (.lit 8))) && w393.S8.reg .r15 ==
    some (.reg .rbp) && loadSym w393.S8.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) && loadSym w393.S8.mem 1 8
    8 == .reg .rbp && loadSym w393.S8.mem 1 0 8 == .bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64
    (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64 8))) (.lit 8))
    && writesWithin w393.S8 [(0, 1208, 1216), (1, 0, 16)]) = true := by
  decide +kernel

theorem w393_ok8_1 : (w393.S8.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok9_0 : (keeps w393.S9 [.rax, .rbx, .rsi, .rbp, .r8, .r10, .r11] && w393.S9.reg .rcx == some (.bin .add
    .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64 8))) &&
    w393.S9.reg .rdx == some (.load 0 48 8) && w393.S9.reg .rdi == some (.load 0 56 8) && w393.S9.reg .rsp == some
    (.ptr 0 16) && w393.S9.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S9.reg .r12 == some (.bin .shr
    .W64 (.load 0 56 8) (.lit 4)) && w393.S9.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S9.reg
    .r14 == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin
    .add .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64 8))) (.lit 8))) && w393.S9.reg .r15 == some (.reg
    .rbp) && loadSym w393.S9.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) && loadSym w393.S9.mem 1 8 8 == .reg
    .rbp) = true := by
  decide +kernel

theorem w393_ok9_1 : (loadSym w393.S9.mem 1 0 8 == .bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64
    (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64 8))) (.lit 8))
    && writesWithin w393.S9 [(0, 1208, 1216), (1, 0, 16)] && w393.S9.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok10_0 : (keeps w393.S10 [.rbx, .rsi, .rbp, .r8, .r10, .r11] && w393.S10.reg .rax == some (.load 0 56 8)
    && w393.S10.reg .rcx == some (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit
    18446744073709551535)) (.load 0 64 8))) && w393.S10.reg .rdx == some (.lit 0) && w393.S10.reg .rdi == some (.load
    0 56 8) && w393.S10.reg .rsp == some (.ptr 0 16) && w393.S10.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1))
    && w393.S10.reg .r12 == some (.bin .shr .W64 (.load 0 56 8) (.lit 4)) && w393.S10.reg .r13 == some (.bin .add .W64
    (.lit 16) (.reg .r13)) && w393.S10.reg .r14 == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64
    (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64 8))) (.lit 8)))
    && w393.S10.reg .r15 == some (.reg .rbp) && loadSym w393.S10.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1)) =
    true := by
  decide +kernel

theorem w393_ok10_1 : (loadSym w393.S10.mem 1 8 8 == .reg .rbp && loadSym w393.S10.mem 1 0 8 == .bin .add .W64 (.load
    0 48 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit
    18446744073709551535)) (.load 0 64 8))) (.lit 8)) && writesWithin w393.S10 [(0, 1208, 1216), (1, 0, 16)] &&
    w393.S10.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok11 : (keeps w393.S11 [.rax, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] && w393.S11.reg .rbx == some (.reg
    .r12) && w393.S11.reg .rcx == some (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit
    18446744073709551535)) (.load 0 64 8))) && w393.S11.reg .rdx == some (.load 0 48 8) && w393.S11.reg .rdi == some
    (.ptr 0 1192) && w393.S11.reg .rsp == some (.ptr 0 8) && w393.S11.reg .r12 == some (.reg .r9) && w393.S11.reg .r14
    == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.bin .add
    .W64 (.reg .r9) (.lit 18446744073709551535)) (.load 0 64 8))) (.lit 8))) && w393.S11.reg .r15 == some (.reg .rbp)
    && loadSym w393.S11.mem 0 8 8 == .retAddr && writesWithin w393.S11 [(0, 8, 16)] && w393.S11.regions == [2464, 16,
    16]) = true := by
  decide +kernel

theorem w393_ok12_0 : (keeps w393.S12 [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r12] && w393.S12.reg .rcx ==
    some (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) && w393.S12.reg .rdx == some (.load 2 0 8) &&
    w393.S12.reg .rsp == some (.ptr 0 16) && w393.S12.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    w393.S12.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S12.reg .r14 == some (.lit 8) &&
    w393.S12.reg .r15 == some (.lit 0) && loadSym w393.S12.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) &&
    loadSym w393.S12.mem 1 8 8 == .lit 0 && loadSym w393.S12.mem 1 0 8 == .lit 8 && writesWithin w393.S12 [(0, 1208,
    1216), (1, 0, 16)]) = true := by
  decide +kernel

theorem w393_ok12_1 : (w393.S12.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok13_0 : (keeps w393.S13 [.rax, .rbx, .rsi, .rbp, .r8, .r10, .r11] && w393.S13.reg .rcx == some (.bin
    .add .W64 (.reg .r9) (.lit 18446744073709551535)) && w393.S13.reg .rdx == some (.load 2 0 8) && w393.S13.reg .rdi
    == some (.load 0 56 8) && w393.S13.reg .rsp == some (.ptr 0 16) && w393.S13.reg .r9 == some (.bin .add .W64 (.reg
    .r9) (.lit 1)) && w393.S13.reg .r12 == some (.bin .shr .W64 (.load 0 56 8) (.lit 4)) && w393.S13.reg .r13 == some
    (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S13.reg .r14 == some (.lit 8) && w393.S13.reg .r15 == some (.lit 0)
    && loadSym w393.S13.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) && loadSym w393.S13.mem 1 8 8 == .lit 0) =
    true := by
  decide +kernel

theorem w393_ok13_1 : (loadSym w393.S13.mem 1 0 8 == .lit 8 && writesWithin w393.S13 [(0, 1208, 1216), (1, 0, 16)] &&
    w393.S13.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok14_0 : (keeps w393.S14 [.rbx, .rsi, .rbp, .r8, .r10, .r11] && w393.S14.reg .rax == some (.load 0 56 8)
    && w393.S14.reg .rcx == some (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) && w393.S14.reg .rdx == some
    (.lit 0) && w393.S14.reg .rdi == some (.load 0 56 8) && w393.S14.reg .rsp == some (.ptr 0 16) && w393.S14.reg .r9
    == some (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S14.reg .r12 == some (.bin .shr .W64 (.load 0 56 8) (.lit 4))
    && w393.S14.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S14.reg .r14 == some (.lit 8) &&
    w393.S14.reg .r15 == some (.lit 0) && loadSym w393.S14.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1)) = true
    := by
  decide +kernel

theorem w393_ok14_1 : (loadSym w393.S14.mem 1 8 8 == .lit 0 && loadSym w393.S14.mem 1 0 8 == .lit 8 && writesWithin
    w393.S14 [(0, 1208, 1216), (1, 0, 16)] && w393.S14.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok15 : (keeps w393.S15 [.rax, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] && w393.S15.reg .rbx == some (.reg
    .r12) && w393.S15.reg .rcx == some (.bin .add .W64 (.reg .r9) (.lit 18446744073709551535)) && w393.S15.reg .rdx ==
    some (.load 2 0 8) && w393.S15.reg .rdi == some (.ptr 0 1192) && w393.S15.reg .rsp == some (.ptr 0 8) &&
    w393.S15.reg .r12 == some (.reg .r9) && w393.S15.reg .r14 == some (.lit 8) && w393.S15.reg .r15 == some (.lit 0)
    && loadSym w393.S15.mem 0 8 8 == .retAddr && writesWithin w393.S15 [(0, 8, 16)] && w393.S15.regions == [2464, 16,
    16]) = true := by
  decide +kernel

theorem w393_ok16 : (csOk w393.S16 && keeps w393.S16 [.rax, .rdi, .r8, .r9, .r10, .r11] && w393.S16.reg .rcx == some
    (.load 2 8 8) && w393.S16.reg .rdx == some (.load 2 0 8) && w393.S16.reg .rsi == some (.bin .sub .W64 (.load 0 32
    8) (.load 2 8 8)) && w393.S16.reg .rsp == some (.ptr 0 16) && w393.S16.mem == [] && w393.S16.regions == [2464, 16,
    16]) = true := by
  decide +kernel

theorem w393_ok17 : (keeps w393.S17 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w393.S17.reg .rcx ==
    some (.load 2 8 8) && w393.S17.reg .rdx == some (.load 2 0 8) && w393.S17.reg .rsi == some (.bin .sub .W64 (.load
    0 32 8) (.load 2 8 8)) && w393.S17.reg .rdi == some (.lit 1) && w393.S17.reg .rsp == some (.ptr 0 16) &&
    w393.S17.reg .r15 == some (.bin .shl .W64 (.lit 1) (.load 2 0 8)) && w393.S17.mem == [] && w393.S17.regions ==
    [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok18_0 : (keeps w393.S18 [.rax, .rbx, .rbp, .r8, .r10, .r11, .r12] && w393.S18.reg .rcx == some (.load 2
    8 8) && w393.S18.reg .rdx == some (.load 0 48 8) && w393.S18.reg .rsi == some (.bin .sub .W64 (.load 0 32 8)
    (.load 2 8 8)) && w393.S18.reg .rdi == some (.lit 1) && w393.S18.reg .rsp == some (.ptr 0 16) && w393.S18.reg .r9
    == some (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S18.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13))
    && w393.S18.reg .r14 == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.load 2 8 8) (.lit 8))) &&
    w393.S18.reg .r15 == some (.bin .shl .W64 (.lit 1) (.load 2 0 8)) && loadSym w393.S18.mem 0 1208 8 == .bin .add
    .W64 (.reg .r9) (.lit 1) && loadSym w393.S18.mem 1 8 8 == .bin .shl .W64 (.lit 1) (.load 2 0 8)) = true := by
  decide +kernel

theorem w393_ok18_1 : (loadSym w393.S18.mem 1 0 8 == .bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.load 2 8 8) (.lit
    8)) && writesWithin w393.S18 [(0, 1208, 1216), (1, 0, 16)] && w393.S18.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok19_0 : (keeps w393.S19 [.rax, .rbx, .rbp, .r8, .r10, .r11] && w393.S19.reg .rcx == some (.load 2 8 8)
    && w393.S19.reg .rdx == some (.load 0 48 8) && w393.S19.reg .rsi == some (.bin .sub .W64 (.load 0 32 8) (.load 2 8
    8)) && w393.S19.reg .rdi == some (.load 0 56 8) && w393.S19.reg .rsp == some (.ptr 0 16) && w393.S19.reg .r9 ==
    some (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S19.reg .r12 == some (.bin .shr .W64 (.load 0 56 8) (.lit 4)) &&
    w393.S19.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S19.reg .r14 == some (.bin .add .W64
    (.load 0 48 8) (.bin .mul .W64 (.load 2 8 8) (.lit 8))) && w393.S19.reg .r15 == some (.bin .shl .W64 (.lit 1)
    (.load 2 0 8)) && loadSym w393.S19.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1)) = true := by
  decide +kernel

theorem w393_ok19_1 : (loadSym w393.S19.mem 1 8 8 == .bin .shl .W64 (.lit 1) (.load 2 0 8) && loadSym w393.S19.mem 1 0
    8 == .bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.load 2 8 8) (.lit 8)) && writesWithin w393.S19 [(0, 1208,
    1216), (1, 0, 16)] && w393.S19.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok20_0 : (keeps w393.S20 [.rbx, .rbp, .r8, .r10, .r11] && w393.S20.reg .rax == some (.load 0 56 8) &&
    w393.S20.reg .rcx == some (.load 2 8 8) && w393.S20.reg .rdx == some (.lit 0) && w393.S20.reg .rsi == some (.bin
    .sub .W64 (.load 0 32 8) (.load 2 8 8)) && w393.S20.reg .rdi == some (.load 0 56 8) && w393.S20.reg .rsp == some
    (.ptr 0 16) && w393.S20.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S20.reg .r12 == some (.bin
    .shr .W64 (.load 0 56 8) (.lit 4)) && w393.S20.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    w393.S20.reg .r14 == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.load 2 8 8) (.lit 8))) && w393.S20.reg
    .r15 == some (.bin .shl .W64 (.lit 1) (.load 2 0 8))) = true := by
  decide +kernel

theorem w393_ok20_1 : (loadSym w393.S20.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) && loadSym w393.S20.mem 1 8
    8 == .bin .shl .W64 (.lit 1) (.load 2 0 8) && loadSym w393.S20.mem 1 0 8 == .bin .add .W64 (.load 0 48 8) (.bin
    .mul .W64 (.load 2 8 8) (.lit 8)) && writesWithin w393.S20 [(0, 1208, 1216), (1, 0, 16)] && w393.S20.regions ==
    [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok21_0 : (keeps w393.S21 [.rax, .rbp, .r8, .r9, .r10, .r11, .r13] && w393.S21.reg .rbx == some (.reg
    .r12) && w393.S21.reg .rcx == some (.load 2 8 8) && w393.S21.reg .rdx == some (.load 0 48 8) && w393.S21.reg .rsi
    == some (.bin .sub .W64 (.load 0 32 8) (.load 2 8 8)) && w393.S21.reg .rdi == some (.ptr 0 1192) && w393.S21.reg
    .rsp == some (.ptr 0 8) && w393.S21.reg .r12 == some (.reg .r9) && w393.S21.reg .r14 == some (.bin .add .W64
    (.load 0 48 8) (.bin .mul .W64 (.load 2 8 8) (.lit 8))) && w393.S21.reg .r15 == some (.bin .shl .W64 (.lit 1)
    (.load 2 0 8)) && loadSym w393.S21.mem 0 8 8 == .retAddr && writesWithin w393.S21 [(0, 8, 16)]) = true := by
  decide +kernel

theorem w393_ok21_1 : (w393.S21.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok22_0 : (keeps w393.S22 [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r12] && w393.S22.reg .rcx ==
    some (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) && w393.S22.reg .rdx == some (.load 2 0 8) &&
    w393.S22.reg .rsp == some (.ptr 0 16) && w393.S22.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    w393.S22.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S22.reg .r14 == some (.lit 8) &&
    w393.S22.reg .r15 == some (.lit 0) && loadSym w393.S22.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) &&
    loadSym w393.S22.mem 1 8 8 == .lit 0 && loadSym w393.S22.mem 1 0 8 == .lit 8 && writesWithin w393.S22 [(0, 1208,
    1216), (1, 0, 16)]) = true := by
  decide +kernel

theorem w393_ok22_1 : (w393.S22.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok23_0 : (keeps w393.S23 [.rax, .rbx, .rsi, .rbp, .r8, .r10, .r11] && w393.S23.reg .rcx == some (.bin
    .add .W64 (.reg .r9) (.lit 18446744073709551510)) && w393.S23.reg .rdx == some (.load 2 0 8) && w393.S23.reg .rdi
    == some (.load 0 56 8) && w393.S23.reg .rsp == some (.ptr 0 16) && w393.S23.reg .r9 == some (.bin .add .W64 (.reg
    .r9) (.lit 1)) && w393.S23.reg .r12 == some (.bin .shr .W64 (.load 0 56 8) (.lit 4)) && w393.S23.reg .r13 == some
    (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S23.reg .r14 == some (.lit 8) && w393.S23.reg .r15 == some (.lit 0)
    && loadSym w393.S23.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) && loadSym w393.S23.mem 1 8 8 == .lit 0) =
    true := by
  decide +kernel

theorem w393_ok23_1 : (loadSym w393.S23.mem 1 0 8 == .lit 8 && writesWithin w393.S23 [(0, 1208, 1216), (1, 0, 16)] &&
    w393.S23.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok24_0 : (keeps w393.S24 [.rbx, .rsi, .rbp, .r8, .r10, .r11] && w393.S24.reg .rax == some (.load 0 56 8)
    && w393.S24.reg .rcx == some (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) && w393.S24.reg .rdx == some
    (.lit 0) && w393.S24.reg .rdi == some (.load 0 56 8) && w393.S24.reg .rsp == some (.ptr 0 16) && w393.S24.reg .r9
    == some (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S24.reg .r12 == some (.bin .shr .W64 (.load 0 56 8) (.lit 4))
    && w393.S24.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S24.reg .r14 == some (.lit 8) &&
    w393.S24.reg .r15 == some (.lit 0) && loadSym w393.S24.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1)) = true
    := by
  decide +kernel

theorem w393_ok24_1 : (loadSym w393.S24.mem 1 8 8 == .lit 0 && loadSym w393.S24.mem 1 0 8 == .lit 8 && writesWithin
    w393.S24 [(0, 1208, 1216), (1, 0, 16)] && w393.S24.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok25 : (keeps w393.S25 [.rax, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] && w393.S25.reg .rbx == some (.reg
    .r12) && w393.S25.reg .rcx == some (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) && w393.S25.reg .rdx ==
    some (.load 2 0 8) && w393.S25.reg .rdi == some (.ptr 0 1192) && w393.S25.reg .rsp == some (.ptr 0 8) &&
    w393.S25.reg .r12 == some (.reg .r9) && w393.S25.reg .r14 == some (.lit 8) && w393.S25.reg .r15 == some (.lit 0)
    && loadSym w393.S25.mem 0 8 8 == .retAddr && writesWithin w393.S25 [(0, 8, 16)] && w393.S25.regions == [2464, 16,
    16]) = true := by
  decide +kernel

theorem w393_ok26 : (csOk w393.S26 && keeps w393.S26 [.rax, .rsi, .rdi, .r8, .r9, .r10, .r11] && w393.S26.reg .rcx ==
    some (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) (.load 0 64 8)) && w393.S26.reg .rdx
    == some (.bin .sub .W64 (.load 0 88 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510))
    (.load 0 64 8))) && w393.S26.reg .rsp == some (.ptr 0 16) && w393.S26.mem == [] && w393.S26.regions == [2464, 16,
    16]) = true := by
  decide +kernel

theorem w393_ok27 : (csOk w393.S27 && keeps w393.S27 [.rax, .rsi, .rdi, .r8, .r9, .r10, .r11] && w393.S27.reg .rcx ==
    some (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) (.load 0 64 8)) && w393.S27.reg .rdx
    == some (.bin .sub .W64 (.load 0 88 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510))
    (.load 0 64 8))) && w393.S27.reg .rsp == some (.ptr 0 16) && w393.S27.mem == [] && w393.S27.regions == [2464, 16,
    16]) = true := by
  decide +kernel

theorem w393_ok28_0 : (keeps w393.S28 [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r12] && w393.S28.reg .rcx ==
    some (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) (.load 0 64 8)) && w393.S28.reg .rdx
    == some (.load 0 80 8) && w393.S28.reg .rsp == some (.ptr 0 16) && w393.S28.reg .r9 == some (.bin .add .W64 (.reg
    .r9) (.lit 1)) && w393.S28.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S28.reg .r14 == some
    (.bin .add .W64 (.load 0 80 8) (.bin .mul .W64 (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit
    18446744073709551510)) (.load 0 64 8)) (.lit 8))) && w393.S28.reg .r15 == some (.reg .rbp) && loadSym w393.S28.mem
    0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) && loadSym w393.S28.mem 1 8 8 == .reg .rbp && loadSym w393.S28.mem
    1 0 8 == .bin .add .W64 (.load 0 80 8) (.bin .mul .W64 (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit
    18446744073709551510)) (.load 0 64 8)) (.lit 8)) && writesWithin w393.S28 [(0, 1208, 1216), (1, 0, 16)]) = true :=
    by
  decide +kernel

theorem w393_ok28_1 : (w393.S28.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok29_0 : (keeps w393.S29 [.rax, .rbx, .rsi, .rbp, .r8, .r10, .r11] && w393.S29.reg .rcx == some (.bin
    .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) (.load 0 64 8)) && w393.S29.reg .rdx == some
    (.load 0 80 8) && w393.S29.reg .rdi == some (.load 0 56 8) && w393.S29.reg .rsp == some (.ptr 0 16) &&
    w393.S29.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S29.reg .r12 == some (.bin .shr .W64 (.load
    0 56 8) (.lit 4)) && w393.S29.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S29.reg .r14 == some
    (.bin .add .W64 (.load 0 80 8) (.bin .mul .W64 (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit
    18446744073709551510)) (.load 0 64 8)) (.lit 8))) && w393.S29.reg .r15 == some (.reg .rbp) && loadSym w393.S29.mem
    0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) && loadSym w393.S29.mem 1 8 8 == .reg .rbp) = true := by
  decide +kernel

theorem w393_ok29_1 : (loadSym w393.S29.mem 1 0 8 == .bin .add .W64 (.load 0 80 8) (.bin .mul .W64 (.bin .shl .W64
    (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) (.load 0 64 8)) (.lit 8)) && writesWithin w393.S29 [(0,
    1208, 1216), (1, 0, 16)] && w393.S29.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok30_0 : (keeps w393.S30 [.rbx, .rsi, .rbp, .r8, .r10, .r11] && w393.S30.reg .rax == some (.load 0 56 8)
    && w393.S30.reg .rcx == some (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) (.load 0 64
    8)) && w393.S30.reg .rdx == some (.lit 0) && w393.S30.reg .rdi == some (.load 0 56 8) && w393.S30.reg .rsp == some
    (.ptr 0 16) && w393.S30.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S30.reg .r12 == some (.bin
    .shr .W64 (.load 0 56 8) (.lit 4)) && w393.S30.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    w393.S30.reg .r14 == some (.bin .add .W64 (.load 0 80 8) (.bin .mul .W64 (.bin .shl .W64 (.bin .add .W64 (.reg
    .r9) (.lit 18446744073709551510)) (.load 0 64 8)) (.lit 8))) && w393.S30.reg .r15 == some (.reg .rbp) && loadSym
    w393.S30.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1)) = true := by
  decide +kernel

theorem w393_ok30_1 : (loadSym w393.S30.mem 1 8 8 == .reg .rbp && loadSym w393.S30.mem 1 0 8 == .bin .add .W64 (.load
    0 80 8) (.bin .mul .W64 (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) (.load 0 64 8))
    (.lit 8)) && writesWithin w393.S30 [(0, 1208, 1216), (1, 0, 16)] && w393.S30.regions == [2464, 16, 16]) = true :=
    by
  decide +kernel

theorem w393_ok31 : (keeps w393.S31 [.rax, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] && w393.S31.reg .rbx == some (.reg
    .r12) && w393.S31.reg .rcx == some (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) (.load
    0 64 8)) && w393.S31.reg .rdx == some (.load 0 80 8) && w393.S31.reg .rdi == some (.ptr 0 1192) && w393.S31.reg
    .rsp == some (.ptr 0 8) && w393.S31.reg .r12 == some (.reg .r9) && w393.S31.reg .r14 == some (.bin .add .W64
    (.load 0 80 8) (.bin .mul .W64 (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551510)) (.load 0 64
    8)) (.lit 8))) && w393.S31.reg .r15 == some (.reg .rbp) && loadSym w393.S31.mem 0 8 8 == .retAddr && writesWithin
    w393.S31 [(0, 8, 16)] && w393.S31.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok32 : (keeps w393.S32 [.rax, .rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r12] && w393.S32.reg .rdx
    == some (.load 2 0 8) && w393.S32.reg .rsp == some (.ptr 0 16) && w393.S32.reg .r9 == some (.bin .add .W64 (.reg
    .r9) (.lit 1)) && w393.S32.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S32.reg .r14 == some
    (.lit 8) && w393.S32.reg .r15 == some (.lit 0) && loadSym w393.S32.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit
    1) && loadSym w393.S32.mem 1 8 8 == .lit 0 && loadSym w393.S32.mem 1 0 8 == .lit 8 && writesWithin w393.S32 [(0,
    1208, 1216), (1, 0, 16)] && w393.S32.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok33_0 : (keeps w393.S33 [.rax, .rbx, .rcx, .rsi, .rbp, .r8, .r10, .r11] && w393.S33.reg .rdx == some
    (.load 2 0 8) && w393.S33.reg .rdi == some (.load 0 56 8) && w393.S33.reg .rsp == some (.ptr 0 16) && w393.S33.reg
    .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S33.reg .r12 == some (.bin .shr .W64 (.load 0 56 8) (.lit
    4)) && w393.S33.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && w393.S33.reg .r14 == some (.lit 8) &&
    w393.S33.reg .r15 == some (.lit 0) && loadSym w393.S33.mem 0 1208 8 == .bin .add .W64 (.reg .r9) (.lit 1) &&
    loadSym w393.S33.mem 1 8 8 == .lit 0 && loadSym w393.S33.mem 1 0 8 == .lit 8) = true := by
  decide +kernel

theorem w393_ok33_1 : (writesWithin w393.S33 [(0, 1208, 1216), (1, 0, 16)] && w393.S33.regions == [2464, 16, 16]) =
    true := by
  decide +kernel

theorem w393_ok34_0 : (keeps w393.S34 [.rbx, .rcx, .rsi, .rbp, .r8, .r10, .r11] && w393.S34.reg .rax == some (.load 0
    56 8) && w393.S34.reg .rdx == some (.lit 0) && w393.S34.reg .rdi == some (.load 0 56 8) && w393.S34.reg .rsp ==
    some (.ptr 0 16) && w393.S34.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) && w393.S34.reg .r12 == some
    (.bin .shr .W64 (.load 0 56 8) (.lit 4)) && w393.S34.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    w393.S34.reg .r14 == some (.lit 8) && w393.S34.reg .r15 == some (.lit 0) && loadSym w393.S34.mem 0 1208 8 == .bin
    .add .W64 (.reg .r9) (.lit 1) && loadSym w393.S34.mem 1 8 8 == .lit 0) = true := by
  decide +kernel

theorem w393_ok34_1 : (loadSym w393.S34.mem 1 0 8 == .lit 8 && writesWithin w393.S34 [(0, 1208, 1216), (1, 0, 16)] &&
    w393.S34.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w393_ok35 : (keeps w393.S35 [.rax, .rcx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] && w393.S35.reg .rbx == some
    (.reg .r12) && w393.S35.reg .rdx == some (.load 2 0 8) && w393.S35.reg .rdi == some (.ptr 0 1192) && w393.S35.reg
    .rsp == some (.ptr 0 8) && w393.S35.reg .r12 == some (.reg .r9) && w393.S35.reg .r14 == some (.lit 8) &&
    w393.S35.reg .r15 == some (.lit 0) && loadSym w393.S35.mem 0 8 8 == .retAddr && writesWithin w393.S35 [(0, 8, 16)]
    && w393.S35.regions == [2464, 16, 16]) = true := by
  decide +kernel

theorem w457_ok0 : (keeps w457.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r14, .r15] && w457.S0.reg .rax ==
    some (.load 0 1200 8) && w457.S0.reg .rbx == some (.load 0 72 8) && w457.S0.reg .rsp == some (.ptr 0 16) &&
    w457.S0.reg .r9 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w457.S0.reg .r12 == some (.reg .rbx) &&
    w457.S0.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) && loadSym w457.S0.mem 0 1208 8 == .bin .add .W64
    (.reg .r12) (.lit 1) && loadSym w457.S0.mem 1 8 8 == .reg .r15 && loadSym w457.S0.mem 1 0 8 == .reg .r14 &&
    writesWithin w457.S0 [(0, 1208, 1216), (1, 0, 16)] && w457.S0.regions == [2464, 16]) = true := by
  decide +kernel

theorem w457_ok1_0 : (keeps w457.S1 [.rcx, .rdx, .rsi, .rbp, .r8, .r10, .r11, .r14, .r15] && w457.S1.reg .rax == some
    (.load 0 1200 8) && w457.S1.reg .rbx == some (.load 0 72 8) && w457.S1.reg .rdi == some (.load 0 56 8) &&
    w457.S1.reg .rsp == some (.ptr 0 16) && w457.S1.reg .r9 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w457.S1.reg .r12 == some (.bin .shr .W64 (.load 0 56 8) (.lit 4)) && w457.S1.reg .r13 == some (.bin .add .W64
    (.lit 16) (.reg .r13)) && loadSym w457.S1.mem 0 1208 8 == .bin .add .W64 (.reg .r12) (.lit 1) && loadSym
    w457.S1.mem 1 8 8 == .reg .r15 && loadSym w457.S1.mem 1 0 8 == .reg .r14 && writesWithin w457.S1 [(0, 1208, 1216),
    (1, 0, 16)]) = true := by
  decide +kernel

theorem w457_ok1_1 : (w457.S1.regions == [2464, 16]) = true := by
  decide +kernel

theorem w457_ok2_0 : (keeps w457.S2 [.rcx, .rsi, .rbp, .r8, .r10, .r11, .r14, .r15] && w457.S2.reg .rax == some (.load
    0 56 8) && w457.S2.reg .rbx == some (.load 0 72 8) && w457.S2.reg .rdx == some (.lit 0) && w457.S2.reg .rdi ==
    some (.load 0 56 8) && w457.S2.reg .rsp == some (.ptr 0 16) && w457.S2.reg .r9 == some (.bin .add .W64 (.reg .r12)
    (.lit 1)) && w457.S2.reg .r12 == some (.bin .shr .W64 (.load 0 56 8) (.lit 4)) && w457.S2.reg .r13 == some (.bin
    .add .W64 (.lit 16) (.reg .r13)) && loadSym w457.S2.mem 0 1208 8 == .bin .add .W64 (.reg .r12) (.lit 1) && loadSym
    w457.S2.mem 1 8 8 == .reg .r15 && loadSym w457.S2.mem 1 0 8 == .reg .r14) = true := by
  decide +kernel

theorem w457_ok2_1 : (writesWithin w457.S2 [(0, 1208, 1216), (1, 0, 16)] && w457.S2.regions == [2464, 16]) = true :=
    by
  decide +kernel

theorem w476_ok0 : (keeps w476.S0 [.rax, .rbx, .rbp, .r9, .r10, .r11, .r12, .r13, .r14] && w476.S0.reg .rcx == some
    (.lit 8) && w476.S0.reg .rdx == some (.reg .rax) && w476.S0.reg .rsi == some (.reg .r9) && w476.S0.reg .rdi ==
    some (.ptr 0 1192) && w476.S0.reg .rsp == some (.ptr 0 8) && w476.S0.reg .r8 == some (.lit 16) && w476.S0.reg .r15
    == some (.reg .rdx) && loadSym w476.S0.mem 0 8 8 == .retAddr && writesWithin w476.S0 [(0, 8, 16)] &&
    w476.S0.regions == [2464]) = true := by
  decide +kernel

theorem w476_ok1_0 : (keeps w476.S1 [.rbp, .r9, .r10, .r11, .r12, .r13, .r14] && w476.S1.reg .rax == some (.load 0
    1192 8) && w476.S1.reg .rbx == some (.ptr 0 1552) && w476.S1.reg .rcx == some (.reg .r9) && w476.S1.reg .rdx ==
    some (.load 0 1200 8) && w476.S1.reg .rsi == some (.ptr 0 528) && w476.S1.reg .rdi == some (.ptr 0 1192) &&
    w476.S1.reg .rsp == some (.ptr 0 8) && w476.S1.reg .r8 == some (.ptr 0 1552) && w476.S1.reg .r15 == some (.reg
    .rdx) && loadSym w476.S1.mem 0 8 8 == .retAddr && loadSym w476.S1.mem 0 56 8 == .reg .r9) = true := by
  decide +kernel

theorem w476_ok1_1 : (loadSym w476.S1.mem 0 160 8 == .load 0 1200 8 && loadSym w476.S1.mem 0 568 8 == .load 0 1016 8
    && loadSym w476.S1.mem 0 560 8 == .load 0 1008 8 && loadSym w476.S1.mem 0 552 8 == .load 0 992 8 && loadSym
    w476.S1.mem 0 544 8 == .load 0 984 8 && loadSym w476.S1.mem 0 536 8 == .load 0 968 8 && loadSym w476.S1.mem 0 528
    8 == .load 0 960 8 && loadSym w476.S1.mem 0 400 8 == .load 0 1192 8 && writesWithin w476.S1 [(0, 8, 16), (0, 56,
    64), (0, 160, 168), (0, 400, 408), (0, 528, 576)] && w476.S1.regions == [2464]) = true := by
  decide +kernel

theorem w476_ok2 : (keeps w476.S2 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w476.S2.reg .rax == some
    (.bin .add .W64 (.lit 8) (.bin .add .W64 (.load 0 1200 8) (.bin .shl .W64 (.reg .r9) (.lit 4)))) && w476.S2.reg
    .rcx == some (.bin .mul .W64 (.reg .r12) (.lit 8)) && w476.S2.reg .rdx == some (.load 0 1200 8) && w476.S2.reg
    .rsi == some (.load 0 40 8) && w476.S2.reg .rdi == some (.bin .sub .W64 (.reg .rdi) (.reg .rdx)) && w476.S2.reg
    .rsp == some (.ptr 0 16) && w476.S2.reg .r15 == some (.reg .rdx) && w476.S2.mem == [] && w476.S2.regions ==
    [2464]) = true := by
  decide +kernel

theorem w492_ok0 : (csOk w492.S0 && keeps w492.S0 [.rcx, .rdx, .r8, .r10, .r11] && w492.S0.reg .rax == some (.bin .add
    .W64 (.lit 16) (.reg .rax)) && w492.S0.reg .rsi == some (.bin .add .W64 (.reg .rcx) (.reg .rsi)) && w492.S0.reg
    .rdi == some (.bin .sub .W64 (.reg .rdi) (.reg .r12)) && w492.S0.reg .rsp == some (.ptr 0 16) && w492.S0.reg .r9
    == some (.bin .add .W64 (.reg .r9) (.lit 1)) && loadSym w492.S0.mem 1 8 8 == .reg .r12 && loadSym w492.S0.mem 1 0
    8 == .reg .rsi && writesWithin w492.S0 [(1, 0, 16)] && w492.S0.regions == [2464, 16]) = true := by
  decide +kernel

theorem w492_ok1_0 : (keeps w492.S1 [.rdx, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] && w492.S1.reg .rax == some
    (.load 0 1192 8) && w492.S1.reg .rbx == some (.ptr 0 1552) && w492.S1.reg .rcx == some (.bin .add .W64 (.reg .r9)
    (.lit 1)) && w492.S1.reg .rsi == some (.ptr 0 528) && w492.S1.reg .rdi == some (.ptr 0 1192) && w492.S1.reg .rsp
    == some (.ptr 0 8) && w492.S1.reg .r8 == some (.ptr 0 1552) && w492.S1.reg .r9 == some (.bin .add .W64 (.reg .r9)
    (.lit 1)) && loadSym w492.S1.mem 0 8 8 == .retAddr && loadSym w492.S1.mem 0 56 8 == .bin .add .W64 (.reg .r9)
    (.lit 1) && loadSym w492.S1.mem 0 160 8 == .reg .rdx) = true := by
  decide +kernel

theorem w492_ok1_1 : (loadSym w492.S1.mem 0 568 8 == .load 0 1016 8 && loadSym w492.S1.mem 0 560 8 == .load 0 1008 8
    && loadSym w492.S1.mem 0 552 8 == .load 0 992 8 && loadSym w492.S1.mem 0 544 8 == .load 0 984 8 && loadSym
    w492.S1.mem 0 536 8 == .load 0 968 8 && loadSym w492.S1.mem 0 528 8 == .load 0 960 8 && loadSym w492.S1.mem 0 400
    8 == .load 0 1192 8 && loadSym w492.S1.mem 1 8 8 == .reg .r12 && loadSym w492.S1.mem 1 0 8 == .reg .rsi &&
    writesWithin w492.S1 [(0, 8, 16), (0, 56, 64), (0, 160, 168), (0, 400, 408), (0, 528, 576), (1, 0, 16)] &&
    w492.S1.regions == [2464, 16]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksD2
