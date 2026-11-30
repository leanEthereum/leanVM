module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.New_call_ccde8afd
public import X86.Pilot.NC37Lanes
public meta import X86.Code.F.New_call_ccde8afd
public meta import X86.Sym

/-!
# The walks of `New_call_37`

Written by `scripts/walkgen.py New_call_37`: a draft for a pilot's walks module. Walk `wI` starts at directive `I`;
the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 384 bytes up to the
return address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.NC37Walks

open X86.Sym X86.Code.F.New_call_ccde8afd

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`. -/
def S0 : SState := ((init [384, 56] [(.rsp, .ptr 0 376)]).withAlign 0 4).withAlias (.reg .rdi) 1 0
/-- Walk `w28` from directive 28, `.LNew_call_ccde8afd_2:`; regions 1 at `.load 0 40 8`, 2 at `.bin .add .W64 (.reg
.rcx) (.bin .mul .W64 (.reg .rsi) (.lit 8))`. -/
def S28 : SState := (((init [384, 8, 8] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 40
    8) 1 0).withAlias (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rsi) (.lit 8))) 2 0
/-- Walk `w40` from directive 40, `testq %rax, %rax`. -/
def S40 : SState := (init [384] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w52` from directive 52, `.LNew_call_ccde8afd_6:`; regions 1 at `.reg .rax`, 2 at `.bin .add .W64 (.reg .rbp)
(.bin .mul .W64 (.reg .rbx) (.lit 8))`, 3 at `.load 0 32 8`. -/
def S52 : SState := ((((init [384, 16, 8, 8] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg
    .rax) 1 0).withAlias (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 2 0).withAlias (.load 0 32
    8) 3 0
/-- Walk `w125` from directive 125, `movq 216(%rsp), %rcx`; regions 1 at `.load 0 32 8`, 2 at `.load 0 40 8`. -/
def S125 : SState := (((init [384, 8, 8] [(.r12, .ptr 0 288), (.r14, .ptr 0 216), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.load 0 32 8) 1 0).withAlias (.load 0 40 8) 2 0
/-- Walk `w134` from directive 134, `jmp .LNew_call_ccde8afd_12`; regions 1 at `.load 0 32 8`, 2 at `.load 0 40 8`. -/
def S134 : SState := (((init [384, 8, 8] [(.r12, .ptr 0 288), (.r14, .ptr 0 216), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.load 0 32 8) 1 0).withAlias (.load 0 40 8) 2 0
/-- Walk `w152` from directive 152, `movq 48(%rsp), %r14`; regions 1 at `.bin .add .W64 (.load 0 176 8) (.bin .shl
.W64 (.bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.load 0 24 8) (.lit 2))) (.lit 4))`. -/
def S152 : SState := ((init [384, 48] [(.r12, .ptr 0 288), (.r14, .ptr 0 216), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.load 0 176 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.load
    0 24 8) (.lit 2))) (.lit 4))) 1 0
/-- Walk `w167` from directive 167, `testq %rax, %rax`. -/
def S167 : SState := (init [384] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w180` from directive 180, `.LNew_call_ccde8afd_19:`; regions 1 at `.reg .r14`, 2 at `.reg .r13`. -/
def S180 : SState := (((init [384, 16, 8] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg
    .r14) 1 0).withAlias (.reg .r13) 2 0
/-- Walk `w191` from directive 191, `.LNew_call_ccde8afd_21:`; regions 1 at `.reg .rax`, 2 at `.reg .rdx`. -/
def S191 : SState := ((((init [384, 8, 16] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg
    .rax) 1 0).withAlias (.reg .rdx) 2 0).withAlign 2 4
/-- Walk `w209` from directive 209, `vmovdqu 96(%rsp), %xmm0`; regions 1 at `.bin .add .W64 (.reg .rbx) (.bin .shl
.W64 (.reg .r15) (.lit 4))`, 2 at `.bin .add .W64 (.load 0 176 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 24
8) (.bin .mul .W64 (.load 0 24 8) (.lit 2))) (.lit 4))`. -/
def S209 : SState := (((init [384, 16, 48] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.reg .rbx) (.bin .shl .W64 (.reg .r15) (.lit 4))) 1 0).withAlias (.bin .add .W64 (.load 0 176 8) (.bin
    .shl .W64 (.bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.load 0 24 8) (.lit 2))) (.lit 4))) 2 0
/-- Walk `w228` from directive 228, `.LNew_call_ccde8afd_25:`; regions 1 at `.bin .add .W64 (.load 0 176 8) (.bin .shl
.W64 (.bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.load 0 24 8) (.lit 2))) (.lit 4))`. -/
def S228 : SState := ((init [384, 48] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.load 0 176 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.load 0 24 8) (.lit 2)))
    (.lit 4))) 1 0
/-- Walk `w245` from directive 245, `.LNew_call_ccde8afd_27:`; regions 1 at `.bin .add .W64 (.load 0 176 8) (.bin .shl
.W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) (.lit 4))`. -/
def S245 : SState := ((init [384, 48] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.load 0 176 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) (.lit 4)))
    1 0

sym_walk w0 := run code jumps [28, 52, 180, 191] 0 S0
sym_walk w28 := run code jumps [28, 52, 180, 191] 28 S28
sym_walk w40 := run code jumps [28, 52, 180, 191] 40 S40
sym_walk w52 := run code jumps [28, 52, 180, 191] 52 S52
sym_walk w125 := run code jumps [28, 52, 180, 191] 125 S125
sym_walk w134 := run code jumps [28, 52, 180, 191] 134 S134
sym_walk w152 := run code jumps [28, 52, 180, 191] 152 S152
sym_walk w167 := run code jumps [28, 52, 180, 191] 167 S167
sym_walk w180 := run code jumps [28, 52, 180, 191] 180 S180
sym_walk w191 := run code jumps [28, 52, 180, 191] 191 S191
sym_walk w209 := run code jumps [28, 52, 180, 191] 209 S209
sym_walk w228 := run code jumps [28, 52, 180, 191] 228 S228
sym_walk w245 := run code jumps [28, 52, 180, 191] 245 S245
sym_walk w125b := run code jumps [28, 52, 138, 180, 191] 125 S125
sym_walk w138 := run code jumps [28, 52, 180, 191] 138 S134

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rsp == some (.ptr 0 384) && loadSym w0.S0.mem 0 328 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 336 8 == .reg .r12 && loadSym w0.S0.mem 0 344 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 352 8 == .reg .r14 && loadSym w0.S0.mem 0 360 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 368 8 == .reg .rbp && writesWithin w0.S0 [(0, 328, 376)] && w0.S0.regions == [384, 56] &&
    keeps w0.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w0.S1.reg .rax == some (.load 1 40 8) &&
w0.S1.reg .rbx == some (.ite (.or (.cmp .ult .W64 (.load 1 16 8) (.reg .rsi)) (.cmp .eq .W64 (.load 1 16 8) (.reg
      .rsi))) (.reg .rsi) (.load 1 16 8)) && w0.S1.reg .rcx == some (.load 1 8 8) &&
    w0.S1.reg .rsp == some (.ptr 0 16) && w0.S1.reg .r12 == some (.ptr 0 288) &&
    loadSym w0.S1.mem 0 160 8 == .load 1 8 8 &&
loadSym w0.S1.mem 0 168 8 == .ite (.or (.cmp .ult .W64 (.load 1 16 8) (.reg .rsi)) (.cmp .eq .W64 (.load 1 16 8) (.reg
      .rsi))) (.reg .rsi) (.load 1 16 8) && loadSym w0.S1.mem 0 184 8 == .reg .rdx &&
    loadSym w0.S1.mem 0 208 8 == .load 1 40 8 && loadSym w0.S1.mem 0 136 8 == .load 1 32 8 &&
    loadSym w0.S1.mem 0 32 8 == .load 1 24 8 && loadSym w0.S1.mem 0 40 8 == .load 1 0 8 &&
    loadSym w0.S1.mem 0 176 8 == .load 1 48 8 && loadSym w0.S1.mem 0 328 8 == .reg .rbx &&
    loadSym w0.S1.mem 0 336 8 == .reg .r12 && loadSym w0.S1.mem 0 344 8 == .reg .r13 &&
    loadSym w0.S1.mem 0 352 8 == .reg .r14 && loadSym w0.S1.mem 0 360 8 == .reg .r15 &&
    loadSym w0.S1.mem 0 368 8 == .reg .rbp &&
    writesWithin w0.S1 [(0, 32, 48), (0, 136, 144), (0, 160, 192), (0, 208, 216), (0, 328, 376)] &&
    w0.S1.regions == [384, 56]) = true := by
  decide +kernel

theorem w28_ok : (keeps w28.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w28.S0.reg .rsp == some (.ptr 0 16) && w28.S0.reg .r12 == some (.ptr 0 288) && w28.S0.mem == [] &&
    w28.S0.regions == [384, 8, 8] &&
    keeps w28.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w28.S1.reg .rax == some (.load 0 40 8) && w28.S1.reg .rsp == some (.ptr 0 16) &&
    w28.S1.reg .r12 == some (.ptr 0 288) && w28.S1.reg .r15 == some (.load 1 0 8) && w28.S1.mem == [] &&
    w28.S1.regions == [384, 8, 8] && keeps w28.S2 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w28.S2.reg .rax == some (.load 0 40 8) && w28.S2.reg .rbx == some (.reg .rsi) &&
    w28.S2.reg .rsi == some (.lit 8) &&
    w28.S2.reg .rdi == some (.bin .add .W64 (.bin .mul .W64 (.load 1 0 8) (.lit 8)) (.lit 8)) &&
    w28.S2.reg .rsp == some (.ptr 0 8) && w28.S2.reg .r12 == some (.ptr 0 288) &&
    w28.S2.reg .r14 == some (.load 2 0 8) && w28.S2.reg .r15 == some (.load 1 0 8) &&
    loadSym w28.S2.mem 0 8 8 == .retAddr && writesWithin w28.S2 [(0, 8, 16)] &&
    w28.S2.regions == [384, 8, 8]) = true := by
  decide +kernel

theorem w40_ok : (keeps w40.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w40.S0.reg .rsp == some (.ptr 0 16) && w40.S0.reg .r12 == some (.ptr 0 288) && w40.S0.mem == [] &&
    w40.S0.regions == [384] && keeps w40.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w40.S1.reg .rax == some (.un .trunc .W32 (.label "_RNvNtCs7AEUeLLfiuW_10stable_pcs4xmul9CONSTANTS")) &&
    w40.S1.reg .rbx == some (.lit 0) && w40.S1.reg .rbp == some (.reg .rax) && w40.S1.reg .rsp == some (.ptr 0 16) &&
    w40.S1.reg .r12 == some (.ptr 0 288) && w40.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w40.S1.mem 0 64 8 == .lit 0 && loadSym w40.S1.mem 0 56 8 == .reg .rax &&
    loadSym w40.S1.mem 0 48 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w40.S1.mem 0 192 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym w40.S1.mem 0 24 8 == .reg .rbx &&
    writesWithin w40.S1 [(0, 24, 32), (0, 48, 72), (0, 192, 200)] && w40.S1.regions == [384]) = true := by
  decide +kernel

theorem w52_ok : (keeps w52.S0 [.rbp, .r11, .r13, .r15] &&
    w52.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w52.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w52.S0.reg .rsp == some (.ptr 0 16) &&
    w52.S0.reg .r12 == some (.ptr 0 288) && writesWithin w52.S0 [(2, 0, 8)] && w52.S0.regions == [384, 16, 8, 8] &&
    keeps w52.S1 [.rbp, .r11, .r13, .r15] && w52.S1.reg .rax == some (.load 0 32 8) &&
    w52.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w52.S1.reg .rdx == some (.load 3 0 8) &&
    w52.S1.reg .rsp == some (.ptr 0 16) && w52.S1.reg .r12 == some (.ptr 0 288) && writesWithin w52.S1 [(2, 0, 8)] &&
    w52.S1.regions == [384, 16, 8, 8] && keeps w52.S2 [.rbp, .r11, .r13] && w52.S2.reg .rax == some (.load 0 32 8) &&
    w52.S2.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w52.S2.reg .rdx == some (.load 3 0 8) &&
    w52.S2.reg .rsi == some (.reg .rbp) && w52.S2.reg .rdi == some (.ptr 0 216) &&
    w52.S2.reg .rsp == some (.ptr 0 8) && w52.S2.reg .r12 == some (.ptr 0 288) &&
    w52.S2.reg .r14 == some (.ptr 0 216) && w52.S2.reg .r15 == some (.load 0 48 8) &&
    loadSym w52.S2.mem 0 8 8 == .retAddr && writesWithin w52.S2 [(0, 8, 16), (2, 0, 8)] &&
    w52.S2.regions == [384, 16, 8, 8]) = true := by
  decide +kernel

theorem w125_ok : (keeps w125.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w125.S0.reg .rax == some (.load 1 0 8) && w125.S0.reg .rcx == some (.load 2 0 8) &&
    w125.S0.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) &&
w125.S0.reg .rsi == some (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit
      2305843009213693944)) (.load 0 232 8)) && w125.S0.reg .rsp == some (.ptr 0 16) &&
    w125.S0.reg .r12 == some (.ptr 0 288) && w125.S0.reg .r14 == some (.ptr 0 216) && w125.S0.mem == [] &&
    w125.S0.regions == [384, 8, 8] && keeps w125.S1 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w125.S1.reg .rax == some (.load 1 0 8) && w125.S1.reg .rcx == some (.load 2 0 8) &&
    w125.S1.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) &&
w125.S1.reg .rsi == some (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit
      2305843009213693944)) (.load 0 232 8)) && w125.S1.reg .rsp == some (.ptr 0 16) &&
    w125.S1.reg .r12 == some (.ptr 0 288) && w125.S1.reg .r14 == some (.ptr 0 216) && w125.S1.mem == [] &&
    w125.S1.regions == [384, 8, 8] && keeps w125.S2 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w125.S2.reg .rax == some (.load 1 0 8) && w125.S2.reg .rcx == some (.load 2 0 8) &&
    w125.S2.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) &&
    w125.S2.reg .rsi == some (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.load 1 0 8) (.lit 8))) &&
    w125.S2.reg .rdi == some (.ptr 0 48) && w125.S2.reg .rsp == some (.ptr 0 8) &&
    w125.S2.reg .r12 == some (.ptr 0 288) && w125.S2.reg .r14 == some (.ptr 0 216) &&
    loadSym w125.S2.mem 0 8 8 == .retAddr && writesWithin w125.S2 [(0, 8, 16)] && w125.S2.regions == [384, 8, 8] &&
    keeps w125.S3 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w125.S3.reg .rax == some (.load 1 0 8) &&
    w125.S3.reg .rcx == some (.load 2 0 8) &&
    w125.S3.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) &&
w125.S3.reg .rsi == some (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit
      2305843009213693944)) (.load 0 232 8)) && w125.S3.reg .rsp == some (.ptr 0 16) &&
    w125.S3.reg .r12 == some (.ptr 0 288) && w125.S3.reg .r14 == some (.ptr 0 216) &&
loadSym w125.S3.mem 0 232 8 == .bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit 2305843009213693944) &&
    writesWithin w125.S3 [(0, 232, 240)] && w125.S3.regions == [384, 8, 8] &&
    keeps w125.S4 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w125.S4.reg .rax == some (.load 1 0 8) &&
    w125.S4.reg .rcx == some (.load 2 0 8) &&
    w125.S4.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) &&
w125.S4.reg .rsi == some (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit
      2305843009213693944)) (.load 0 232 8)) && w125.S4.reg .rsp == some (.ptr 0 16) &&
    w125.S4.reg .r12 == some (.ptr 0 288) && w125.S4.reg .r14 == some (.ptr 0 216) &&
loadSym w125.S4.mem 0 232 8 == .bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit 2305843009213693944) &&
    writesWithin w125.S4 [(0, 232, 240)] && w125.S4.regions == [384, 8, 8] &&
    keeps w125.S5 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w125.S5.reg .rax == some (.load 1 0 8) &&
    w125.S5.reg .rcx == some (.load 2 0 8) &&
    w125.S5.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) &&
    w125.S5.reg .rsi == some (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.load 1 0 8) (.lit 8))) &&
    w125.S5.reg .rdi == some (.ptr 0 48) && w125.S5.reg .rsp == some (.ptr 0 8) &&
    w125.S5.reg .r12 == some (.ptr 0 288) && w125.S5.reg .r14 == some (.ptr 0 216) &&
    loadSym w125.S5.mem 0 8 8 == .retAddr &&
loadSym w125.S5.mem 0 232 8 == .bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit 2305843009213693944) &&
    writesWithin w125.S5 [(0, 8, 16), (0, 232, 240)] && w125.S5.regions == [384, 8, 8] &&
    keeps w125.S6 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w125.S6.reg .rax == some (.bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit 2305843009213693944)) &&
    w125.S6.reg .rcx == some (.load 0 232 8) && w125.S6.reg .rdx == some (.lit 2305843009213693944) &&
w125.S6.reg .rsi == some (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit
      2305843009213693944)) (.load 0 232 8)) && w125.S6.reg .rdi == some (.ptr 0 216) &&
    w125.S6.reg .rsp == some (.ptr 0 8) && w125.S6.reg .r12 == some (.ptr 0 288) &&
    w125.S6.reg .r14 == some (.ptr 0 216) && loadSym w125.S6.mem 0 8 8 == .retAddr &&
    writesWithin w125.S6 [(0, 8, 16)] && w125.S6.regions == [384, 8, 8]) = true := by
  decide +kernel

theorem w134_ok : (keeps w134.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w134.S0.reg .rax == some (.load 1 0 8) && w134.S0.reg .rcx == some (.load 2 0 8) &&
    w134.S0.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) && w134.S0.reg .rsp == some (.ptr 0 16) &&
    w134.S0.reg .r12 == some (.ptr 0 288) && w134.S0.reg .r14 == some (.ptr 0 216) && w134.S0.mem == [] &&
    w134.S0.regions == [384, 8, 8] && keeps w134.S1 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w134.S1.reg .rax == some (.load 1 0 8) && w134.S1.reg .rcx == some (.load 2 0 8) &&
    w134.S1.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) && w134.S1.reg .rsp == some (.ptr 0 16) &&
    w134.S1.reg .r12 == some (.ptr 0 288) && w134.S1.reg .r14 == some (.ptr 0 216) && w134.S1.mem == [] &&
    w134.S1.regions == [384, 8, 8] && keeps w134.S2 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w134.S2.reg .rax == some (.load 1 0 8) && w134.S2.reg .rcx == some (.load 2 0 8) &&
    w134.S2.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) &&
    w134.S2.reg .rsi == some (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.load 1 0 8) (.lit 8))) &&
    w134.S2.reg .rdi == some (.ptr 0 48) && w134.S2.reg .rsp == some (.ptr 0 8) &&
    w134.S2.reg .r12 == some (.ptr 0 288) && w134.S2.reg .r14 == some (.ptr 0 216) &&
    loadSym w134.S2.mem 0 8 8 == .retAddr && writesWithin w134.S2 [(0, 8, 16)] &&
    w134.S2.regions == [384, 8, 8]) = true := by
  decide +kernel

/-- `w125` cut at the merge `138`, so it reaches one call. -/
theorem w125b_ok : (keeps w125b.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w125b.S0.reg .rsp == some (.ptr 0 16) && w125b.S0.reg .r12 == some (.ptr 0 288) &&
    w125b.S0.reg .r14 == some (.ptr 0 216) && w125b.S0.mem == [] && w125b.S0.regions == [384, 8, 8] &&
    keeps w125b.S2 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w125b.S2.reg .rsi == some (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7))
      (.lit 2305843009213693944)) (.load 0 232 8)) && w125b.S2.reg .rdi == some (.ptr 0 216) &&
    w125b.S2.reg .rsp == some (.ptr 0 8) && w125b.S2.reg .r12 == some (.ptr 0 288) &&
    w125b.S2.reg .r14 == some (.ptr 0 216) && loadSym w125b.S2.mem 0 8 8 == .retAddr &&
    writesWithin w125b.S2 [(0, 8, 16)] && w125b.S2.regions == [384, 8, 8]) = true := by
  decide +kernel

theorem w138_ok : (keeps w138.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w138.S0.reg .rax == some (.load 1 0 8) && w138.S0.reg .rcx == some (.load 2 0 8) &&
    w138.S0.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) && w138.S0.reg .rsp == some (.ptr 0 16) &&
    w138.S0.reg .r12 == some (.ptr 0 288) && w138.S0.reg .r14 == some (.ptr 0 216) && w138.S0.mem == [] &&
    w138.S0.regions == [384, 8, 8] && keeps w138.S1 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w138.S1.reg .rax == some (.load 1 0 8) && w138.S1.reg .rcx == some (.load 2 0 8) &&
    w138.S1.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) && w138.S1.reg .rsp == some (.ptr 0 16) &&
    w138.S1.reg .r12 == some (.ptr 0 288) && w138.S1.reg .r14 == some (.ptr 0 216) && w138.S1.mem == [] &&
    w138.S1.regions == [384, 8, 8] && keeps w138.S2 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w138.S2.reg .rax == some (.load 1 0 8) && w138.S2.reg .rcx == some (.load 2 0 8) &&
    w138.S2.reg .rdx == some (.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)) &&
    w138.S2.reg .rsi == some (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.load 1 0 8) (.lit 8))) &&
    w138.S2.reg .rdi == some (.ptr 0 48) && w138.S2.reg .rsp == some (.ptr 0 8) &&
    w138.S2.reg .r12 == some (.ptr 0 288) && w138.S2.reg .r14 == some (.ptr 0 216) &&
    loadSym w138.S2.mem 0 8 8 == .retAddr && writesWithin w138.S2 [(0, 8, 16)] &&
    w138.S2.regions == [384, 8, 8]) = true := by
  decide +kernel

theorem w152_ok : (keeps w152.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w152.S0.reg .rax == some (.bin .shr .W64 (.load 0 64 8) (.lit 59)) && w152.S0.reg .rsp == some (.ptr 0 16) &&
    w152.S0.reg .r12 == some (.ptr 0 288) && w152.S0.reg .r14 == some (.load 0 64 8) && w152.S0.mem == [] &&
    w152.S0.regions == [384, 48] && keeps w152.S1 [.rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w152.S1.reg .rax == some (.load 0 192 8) && w152.S1.reg .rbx == some (.load 0 168 8) &&
    w152.S1.reg .rcx == some (.load 0 160 8) && w152.S1.reg .rdx == some (.lit 0) &&
    w152.S1.reg .rsi == some (.load 0 192 8) && w152.S1.reg .rsp == some (.ptr 0 16) &&
    w152.S1.reg .r12 == some (.ptr 0 288) && w152.S1.reg .r13 == some (.load 0 184 8) &&
    w152.S1.reg .r14 == some (.load 0 24 8) && w152.S1.reg .r15 == some (.lit 0) &&
    loadSym w152.S1.mem 1 24 8 == .lit 0 && loadSym w152.S1.mem 1 16 8 == .load 0 232 8 &&
    loadSym w152.S1.mem 1 40 8 == .lit 0 && loadSym w152.S1.mem 1 8 8 == .load 0 224 8 &&
    loadSym w152.S1.mem 1 0 8 == .load 0 216 8 && loadSym w152.S1.mem 1 32 8 == .lit 8 &&
    loadSym w152.S1.mem 0 256 8 == .load 0 232 8 && loadSym w152.S1.mem 0 248 8 == .load 0 224 8 &&
    loadSym w152.S1.mem 0 240 8 == .load 0 216 8 && loadSym w152.S1.mem 0 280 8 == .lit 0 &&
    loadSym w152.S1.mem 0 272 8 == .lit 8 && loadSym w152.S1.mem 0 264 8 == .lit 0 &&
    loadSym w152.S1.mem 0 104 8 == .lit 0 && loadSym w152.S1.mem 0 96 8 == .lit 8 &&
    loadSym w152.S1.mem 0 88 8 == .lit 0 && loadSym w152.S1.mem 0 128 8 == .load 0 56 8 &&
    loadSym w152.S1.mem 0 152 8 == .reg .r15 && loadSym w152.S1.mem 0 144 8 == .load 0 48 8 &&
    writesWithin w152.S1 [(0, 88, 112), (0, 128, 136), (0, 144, 160), (0, 240, 288), (1, 0, 48)] &&
    w152.S1.regions == [384, 48] && keeps w152.S2 [.rdi, .r8, .r9, .r10, .r11] &&
    w152.S2.reg .rax == some (.load 0 192 8) && w152.S2.reg .rbx == some (.load 0 328 8) &&
    w152.S2.reg .rcx == some (.load 0 160 8) && w152.S2.reg .rdx == some (.lit 0) &&
    w152.S2.reg .rsi == some (.load 0 192 8) && w152.S2.reg .rbp == some (.load 0 368 8) &&
    w152.S2.reg .rsp == some (.ptr 0 384) && w152.S2.reg .r12 == some (.load 0 336 8) &&
    w152.S2.reg .r13 == some (.load 0 344 8) && w152.S2.reg .r14 == some (.load 0 352 8) &&
    w152.S2.reg .r15 == some (.load 0 360 8) && loadSym w152.S2.mem 1 24 8 == .lit 0 &&
    loadSym w152.S2.mem 1 16 8 == .load 0 232 8 && loadSym w152.S2.mem 1 40 8 == .lit 0 &&
    loadSym w152.S2.mem 1 8 8 == .load 0 224 8 && loadSym w152.S2.mem 1 0 8 == .load 0 216 8 &&
    loadSym w152.S2.mem 1 32 8 == .lit 8 && loadSym w152.S2.mem 0 256 8 == .load 0 232 8 &&
    loadSym w152.S2.mem 0 248 8 == .load 0 224 8 && loadSym w152.S2.mem 0 240 8 == .load 0 216 8 &&
    loadSym w152.S2.mem 0 280 8 == .lit 0 && loadSym w152.S2.mem 0 272 8 == .lit 8 &&
    loadSym w152.S2.mem 0 264 8 == .lit 0 && loadSym w152.S2.mem 0 104 8 == .lit 0 &&
    loadSym w152.S2.mem 0 96 8 == .lit 8 && loadSym w152.S2.mem 0 88 8 == .lit 0 &&
    loadSym w152.S2.mem 0 128 8 == .load 0 56 8 && loadSym w152.S2.mem 0 152 8 == .reg .r15 &&
    loadSym w152.S2.mem 0 144 8 == .load 0 48 8 &&
    writesWithin w152.S2 [(0, 88, 112), (0, 128, 136), (0, 144, 160), (0, 240, 288), (1, 0, 48)] &&
    w152.S2.regions == [384, 48] && keeps w152.S3 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11] &&
    w152.S3.reg .rax == some (.load 0 232 8) && w152.S3.reg .rbx == some (.load 0 168 8) &&
    w152.S3.reg .rdi == some (.reg .rbp) && w152.S3.reg .rsp == some (.ptr 0 8) &&
    w152.S3.reg .r12 == some (.ptr 0 288) && w152.S3.reg .r13 == some (.load 0 184 8) &&
    w152.S3.reg .r14 == some (.load 0 24 8) && w152.S3.reg .r15 == some (.lit 0) &&
    loadSym w152.S3.mem 0 8 8 == .retAddr && loadSym w152.S3.mem 0 256 8 == .load 0 232 8 &&
    loadSym w152.S3.mem 0 248 8 == .load 0 224 8 && loadSym w152.S3.mem 0 240 8 == .load 0 216 8 &&
    loadSym w152.S3.mem 0 280 8 == .lit 0 && loadSym w152.S3.mem 0 272 8 == .lit 8 &&
    loadSym w152.S3.mem 0 264 8 == .lit 0 && loadSym w152.S3.mem 0 104 8 == .lit 0 &&
    loadSym w152.S3.mem 0 96 8 == .lit 8 && loadSym w152.S3.mem 0 88 8 == .lit 0 &&
    loadSym w152.S3.mem 0 128 8 == .load 0 56 8 && loadSym w152.S3.mem 0 152 8 == .reg .r15 &&
    loadSym w152.S3.mem 0 144 8 == .load 0 48 8 &&
    writesWithin w152.S3 [(0, 8, 16), (0, 88, 112), (0, 128, 136), (0, 144, 160), (0, 240, 288)] &&
    w152.S3.regions == [384, 48] && keeps w152.S4 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11] &&
    w152.S4.reg .rax == some (.lit 0) && w152.S4.reg .rdi == some (.load 0 56 8) &&
    w152.S4.reg .rsp == some (.ptr 0 8) && w152.S4.reg .r12 == some (.ptr 0 288) &&
    w152.S4.reg .r13 == some (.load 0 56 8) && w152.S4.reg .r14 == some (.load 0 64 8) &&
    w152.S4.reg .r15 == some (.lit 0) && loadSym w152.S4.mem 0 8 8 == .retAddr &&
    loadSym w152.S4.mem 0 104 8 == .lit 0 && loadSym w152.S4.mem 0 96 8 == .lit 8 &&
    loadSym w152.S4.mem 0 88 8 == .lit 0 && loadSym w152.S4.mem 0 128 8 == .load 0 56 8 &&
    loadSym w152.S4.mem 0 152 8 == .reg .r15 && loadSym w152.S4.mem 0 144 8 == .load 0 48 8 &&
    writesWithin w152.S4 [(0, 8, 16), (0, 88, 112), (0, 128, 136), (0, 144, 160)] && w152.S4.regions == [384, 48] &&
    keeps w152.S5 [.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r15] && w152.S5.reg .rax == some (.load 0 48 8) &&
    w152.S5.reg .rsi == some (.lit 8) && w152.S5.reg .rdi == some (.bin .shl .W64 (.load 0 64 8) (.lit 4)) &&
    w152.S5.reg .rsp == some (.ptr 0 8) && w152.S5.reg .r12 == some (.ptr 0 288) &&
    w152.S5.reg .r13 == some (.load 0 56 8) && w152.S5.reg .r14 == some (.load 0 64 8) &&
    loadSym w152.S5.mem 0 8 8 == .retAddr && loadSym w152.S5.mem 0 128 8 == .load 0 56 8 &&
    loadSym w152.S5.mem 0 152 8 == .reg .r15 && loadSym w152.S5.mem 0 144 8 == .load 0 48 8 &&
    writesWithin w152.S5 [(0, 8, 16), (0, 128, 136), (0, 144, 160)] && w152.S5.regions == [384, 48]) = true := by
  decide +kernel

theorem w167_ok : (
    keeps w167.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w167.S0.reg .rsp == some (.ptr 0 16) && w167.S0.reg .r12 == some (.ptr 0 288) && w167.S0.mem == [] &&
    w167.S0.regions == [384] && keeps w167.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w167.S1.reg .rax == some (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r14) (.lit 8))) &&
    w167.S1.reg .rbx == some (.reg .rax) && w167.S1.reg .rsp == some (.ptr 0 16) &&
    w167.S1.reg .r12 == some (.ptr 0 288) &&
    w167.S1.reg .r14 == some (.bin .add .W64 (.load 0 136 8) (.bin .shl .W64 (.load 0 24 8) (.lit 4))) &&
    w167.S1.reg .r15 == some (.lit 0) && loadSym w167.S1.mem 0 104 8 == .lit 0 &&
    loadSym w167.S1.mem 0 96 8 == .reg .rax && loadSym w167.S1.mem 0 88 8 == .reg .r14 &&
    loadSym w167.S1.mem 0 200 8 == .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r14) (.lit 8)) &&
    writesWithin w167.S1 [(0, 88, 112), (0, 200, 208)] && w167.S1.regions == [384]) = true := by
  decide +kernel

theorem w180_ok : (keeps w180.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w180.S0.reg .rax == some (.load 0 24 8) && w180.S0.reg .rsp == some (.ptr 0 16) &&
    w180.S0.reg .r12 == some (.ptr 0 288) && w180.S0.mem == [] && w180.S0.regions == [384, 16, 8] &&
    keeps w180.S1 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w180.S1.reg .rax == some (.ptr 0 312) && w180.S1.reg .rcx == some (.bin .merge .W8 (.reg .rcx) (.lit 1)) &&
    w180.S1.reg .rdx == some (.ptr 0 112) && w180.S1.reg .rsp == some (.ptr 0 16) &&
    w180.S1.reg .r12 == some (.ptr 0 288) && w180.S1.reg .r13 == some (.bin .add .W64 (.lit 8) (.reg .r13)) &&
    loadSym w180.S1.mem 0 320 8 == .load 1 8 8 && loadSym w180.S1.mem 0 312 8 == .load 1 0 8 &&
    writesWithin w180.S1 [(0, 312, 328)] && w180.S1.regions == [384, 16, 8]) = true := by
  decide +kernel

theorem w191_ok : (keeps w191.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w191.S0.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) && w191.S0.reg .rcx == some (.lit 0) &&
    w191.S0.reg .rdx == some (.ptr 0 288) && w191.S0.reg .rsi == some (.un .trunc .W32 (.reg .rcx)) &&
    w191.S0.reg .rsp == some (.ptr 0 16) && w191.S0.reg .r12 == some (.ptr 0 288) &&
loadSym w191.S0.mem 2 8 8 == .vlane (.un .low .W128 (.bin (.clmul 0) .W128 (.lanes4 (.load 1 0 8) (.lit 0) (.lit 0)
      (.lit 0)) (.reg .mm0))) 1 &&
loadSym w191.S0.mem 2 0 8 == .vlane (.un .low .W128 (.bin (.clmul 0) .W128 (.lanes4 (.load 1 0 8) (.lit 0) (.lit 0)
      (.lit 0)) (.reg .mm0))) 0 && writesWithin w191.S0 [(2, 0, 16)] && w191.S0.regions == [384, 8, 16] &&
    keeps w191.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w191.S1.reg .rax == some (.ptr 0 64) &&
    w191.S1.reg .rcx == some (.lit 0) && w191.S1.reg .rdx == some (.ptr 0 288) &&
    w191.S1.reg .rsi == some (.ptr 0 48) && w191.S1.reg .rdi == some (.ptr 0 112) &&
    w191.S1.reg .rsp == some (.ptr 0 8) && w191.S1.reg .r12 == some (.ptr 0 288) &&
    loadSym w191.S1.mem 0 8 8 == .retAddr && loadSym w191.S1.mem 0 72 8 == .load 0 296 8 &&
    loadSym w191.S1.mem 0 64 8 == .load 0 288 8 && loadSym w191.S1.mem 0 56 8 == .load 0 120 8 &&
    loadSym w191.S1.mem 0 48 8 == .load 0 112 8 &&
loadSym w191.S1.mem 2 8 8 == .vlane (.un .low .W128 (.bin (.clmul 0) .W128 (.lanes4 (.load 1 0 8) (.lit 0) (.lit 0)
      (.lit 0)) (.reg .mm0))) 1 &&
loadSym w191.S1.mem 2 0 8 == .vlane (.un .low .W128 (.bin (.clmul 0) .W128 (.lanes4 (.load 1 0 8) (.lit 0) (.lit 0)
      (.lit 0)) (.reg .mm0))) 0 && writesWithin w191.S1 [(0, 8, 16), (0, 48, 80), (2, 0, 16)] &&
    w191.S1.regions == [384, 8, 16]) = true := by
  decide +kernel

theorem w209_ok : (keeps w209.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w209.S0.reg .rax == some (.bin .shl .W64 (.reg .r15) (.lit 4)) && w209.S0.reg .rsp == some (.ptr 0 16) &&
    w209.S0.reg .r12 == some (.ptr 0 288) && w209.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w209.S0.mem 1 8 8 == .load 0 120 8 && loadSym w209.S0.mem 1 0 8 == .load 0 112 8 &&
    writesWithin w209.S0 [(1, 0, 16)] && w209.S0.regions == [384, 16, 48] &&
    keeps w209.S1 [.rdi, .rbp, .r8, .r9, .r10, .r11] && w209.S1.reg .rax == some (.load 0 192 8) &&
    w209.S1.reg .rbx == some (.load 0 168 8) && w209.S1.reg .rcx == some (.load 0 160 8) &&
    w209.S1.reg .rdx == some (.load 0 88 8) && w209.S1.reg .rsi == some (.load 0 192 8) &&
    w209.S1.reg .rsp == some (.ptr 0 16) && w209.S1.reg .r12 == some (.ptr 0 288) &&
    w209.S1.reg .r13 == some (.load 0 184 8) && w209.S1.reg .r14 == some (.load 0 24 8) &&
    w209.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && loadSym w209.S1.mem 2 24 8 == .load 0 88 8 &&
    loadSym w209.S1.mem 2 16 8 == .load 0 232 8 &&
    loadSym w209.S1.mem 2 40 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w209.S1.mem 2 8 8 == .load 0 224 8 && loadSym w209.S1.mem 2 0 8 == .load 0 216 8 &&
    loadSym w209.S1.mem 2 32 8 == .load 0 96 8 && loadSym w209.S1.mem 0 256 8 == .load 0 232 8 &&
    loadSym w209.S1.mem 0 248 8 == .load 0 224 8 && loadSym w209.S1.mem 0 240 8 == .load 0 216 8 &&
    loadSym w209.S1.mem 0 280 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w209.S1.mem 0 272 8 == .load 0 96 8 && loadSym w209.S1.mem 0 264 8 == .load 0 88 8 &&
    loadSym w209.S1.mem 0 104 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w209.S1.mem 1 8 8 == .load 0 120 8 && loadSym w209.S1.mem 1 0 8 == .load 0 112 8 &&
    writesWithin w209.S1 [(0, 104, 112), (0, 240, 288), (1, 0, 16), (2, 0, 48)] &&
    w209.S1.regions == [384, 16, 48] && keeps w209.S2 [.rdi, .r8, .r9, .r10, .r11] &&
    w209.S2.reg .rax == some (.load 0 192 8) && w209.S2.reg .rbx == some (.load 0 328 8) &&
    w209.S2.reg .rcx == some (.load 0 160 8) && w209.S2.reg .rdx == some (.load 0 88 8) &&
    w209.S2.reg .rsi == some (.load 0 192 8) && w209.S2.reg .rbp == some (.load 0 368 8) &&
    w209.S2.reg .rsp == some (.ptr 0 384) && w209.S2.reg .r12 == some (.load 0 336 8) &&
    w209.S2.reg .r13 == some (.load 0 344 8) && w209.S2.reg .r14 == some (.load 0 352 8) &&
    w209.S2.reg .r15 == some (.load 0 360 8) && loadSym w209.S2.mem 2 24 8 == .load 0 88 8 &&
    loadSym w209.S2.mem 2 16 8 == .load 0 232 8 &&
    loadSym w209.S2.mem 2 40 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w209.S2.mem 2 8 8 == .load 0 224 8 && loadSym w209.S2.mem 2 0 8 == .load 0 216 8 &&
    loadSym w209.S2.mem 2 32 8 == .load 0 96 8 && loadSym w209.S2.mem 0 256 8 == .load 0 232 8 &&
    loadSym w209.S2.mem 0 248 8 == .load 0 224 8 && loadSym w209.S2.mem 0 240 8 == .load 0 216 8 &&
    loadSym w209.S2.mem 0 280 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w209.S2.mem 0 272 8 == .load 0 96 8 && loadSym w209.S2.mem 0 264 8 == .load 0 88 8 &&
    loadSym w209.S2.mem 0 104 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w209.S2.mem 1 8 8 == .load 0 120 8 && loadSym w209.S2.mem 1 0 8 == .load 0 112 8 &&
    writesWithin w209.S2 [(0, 104, 112), (0, 240, 288), (1, 0, 16), (2, 0, 48)] &&
    w209.S2.regions == [384, 16, 48] && keeps w209.S3 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11] &&
    w209.S3.reg .rax == some (.load 0 232 8) && w209.S3.reg .rbx == some (.load 0 168 8) &&
    w209.S3.reg .rdi == some (.reg .rbp) && w209.S3.reg .rsp == some (.ptr 0 8) &&
    w209.S3.reg .r12 == some (.ptr 0 288) && w209.S3.reg .r13 == some (.load 0 184 8) &&
    w209.S3.reg .r14 == some (.load 0 24 8) && w209.S3.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w209.S3.mem 0 8 8 == .retAddr && loadSym w209.S3.mem 0 256 8 == .load 0 232 8 &&
    loadSym w209.S3.mem 0 248 8 == .load 0 224 8 && loadSym w209.S3.mem 0 240 8 == .load 0 216 8 &&
    loadSym w209.S3.mem 0 280 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w209.S3.mem 0 272 8 == .load 0 96 8 && loadSym w209.S3.mem 0 264 8 == .load 0 88 8 &&
    loadSym w209.S3.mem 0 104 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w209.S3.mem 1 8 8 == .load 0 120 8 && loadSym w209.S3.mem 1 0 8 == .load 0 112 8 &&
    writesWithin w209.S3 [(0, 8, 16), (0, 104, 112), (0, 240, 288), (1, 0, 16)] &&
    w209.S3.regions == [384, 16, 48] &&
    keeps w209.S4 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w209.S4.reg .rax == some (.bin .shl .W64 (.reg .r15) (.lit 4)) && w209.S4.reg .rdi == some (.load 0 128 8) &&
    w209.S4.reg .rsp == some (.ptr 0 8) && w209.S4.reg .r12 == some (.ptr 0 288) &&
    w209.S4.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && loadSym w209.S4.mem 0 8 8 == .retAddr &&
    loadSym w209.S4.mem 1 8 8 == .load 0 120 8 && loadSym w209.S4.mem 1 0 8 == .load 0 112 8 &&
    writesWithin w209.S4 [(0, 8, 16), (1, 0, 16)] && w209.S4.regions == [384, 16, 48]) = true := by
  decide +kernel

theorem w228_ok : (keeps w228.S0 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w228.S0.reg .rax == some (.load 0 192 8) && w228.S0.reg .rbx == some (.load 0 168 8) &&
    w228.S0.reg .rcx == some (.load 0 160 8) && w228.S0.reg .rdx == some (.load 0 88 8) &&
    w228.S0.reg .rsi == some (.load 0 192 8) && w228.S0.reg .rsp == some (.ptr 0 16) &&
    w228.S0.reg .r12 == some (.ptr 0 288) && w228.S0.reg .r13 == some (.load 0 184 8) &&
    w228.S0.reg .r14 == some (.load 0 24 8) && loadSym w228.S0.mem 1 24 8 == .load 0 88 8 &&
    loadSym w228.S0.mem 1 16 8 == .load 0 232 8 && loadSym w228.S0.mem 1 40 8 == .reg .r15 &&
    loadSym w228.S0.mem 1 8 8 == .load 0 224 8 && loadSym w228.S0.mem 1 0 8 == .load 0 216 8 &&
    loadSym w228.S0.mem 1 32 8 == .load 0 96 8 && loadSym w228.S0.mem 0 256 8 == .load 0 232 8 &&
    loadSym w228.S0.mem 0 248 8 == .load 0 224 8 && loadSym w228.S0.mem 0 240 8 == .load 0 216 8 &&
    loadSym w228.S0.mem 0 280 8 == .reg .r15 && loadSym w228.S0.mem 0 272 8 == .load 0 96 8 &&
    loadSym w228.S0.mem 0 264 8 == .load 0 88 8 && loadSym w228.S0.mem 0 104 8 == .reg .r15 &&
    writesWithin w228.S0 [(0, 104, 112), (0, 240, 288), (1, 0, 48)] && w228.S0.regions == [384, 48] &&
    keeps w228.S1 [.rdi, .r8, .r9, .r10, .r11] && w228.S1.reg .rax == some (.load 0 192 8) &&
    w228.S1.reg .rbx == some (.load 0 328 8) && w228.S1.reg .rcx == some (.load 0 160 8) &&
    w228.S1.reg .rdx == some (.load 0 88 8) && w228.S1.reg .rsi == some (.load 0 192 8) &&
    w228.S1.reg .rbp == some (.load 0 368 8) && w228.S1.reg .rsp == some (.ptr 0 384) &&
    w228.S1.reg .r12 == some (.load 0 336 8) && w228.S1.reg .r13 == some (.load 0 344 8) &&
    w228.S1.reg .r14 == some (.load 0 352 8) && w228.S1.reg .r15 == some (.load 0 360 8) &&
    loadSym w228.S1.mem 1 24 8 == .load 0 88 8 && loadSym w228.S1.mem 1 16 8 == .load 0 232 8 &&
    loadSym w228.S1.mem 1 40 8 == .reg .r15 && loadSym w228.S1.mem 1 8 8 == .load 0 224 8 &&
    loadSym w228.S1.mem 1 0 8 == .load 0 216 8 && loadSym w228.S1.mem 1 32 8 == .load 0 96 8 &&
    loadSym w228.S1.mem 0 256 8 == .load 0 232 8 && loadSym w228.S1.mem 0 248 8 == .load 0 224 8 &&
    loadSym w228.S1.mem 0 240 8 == .load 0 216 8 && loadSym w228.S1.mem 0 280 8 == .reg .r15 &&
    loadSym w228.S1.mem 0 272 8 == .load 0 96 8 && loadSym w228.S1.mem 0 264 8 == .load 0 88 8 &&
    loadSym w228.S1.mem 0 104 8 == .reg .r15 && writesWithin w228.S1 [(0, 104, 112), (0, 240, 288), (1, 0, 48)] &&
    w228.S1.regions == [384, 48] && keeps w228.S2 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w228.S2.reg .rax == some (.load 0 232 8) && w228.S2.reg .rbx == some (.load 0 168 8) &&
    w228.S2.reg .rdi == some (.reg .rbp) && w228.S2.reg .rsp == some (.ptr 0 8) &&
    w228.S2.reg .r12 == some (.ptr 0 288) && w228.S2.reg .r13 == some (.load 0 184 8) &&
    w228.S2.reg .r14 == some (.load 0 24 8) && loadSym w228.S2.mem 0 8 8 == .retAddr &&
    loadSym w228.S2.mem 0 256 8 == .load 0 232 8 && loadSym w228.S2.mem 0 248 8 == .load 0 224 8 &&
    loadSym w228.S2.mem 0 240 8 == .load 0 216 8 && loadSym w228.S2.mem 0 280 8 == .reg .r15 &&
    loadSym w228.S2.mem 0 272 8 == .load 0 96 8 && loadSym w228.S2.mem 0 264 8 == .load 0 88 8 &&
    loadSym w228.S2.mem 0 104 8 == .reg .r15 && writesWithin w228.S2 [(0, 8, 16), (0, 104, 112), (0, 240, 288)] &&
    w228.S2.regions == [384, 48]) = true := by
  decide +kernel

theorem w245_ok : (keeps w245.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w245.S0.reg .rax == some (.load 0 192 8) && w245.S0.reg .rcx == some (.load 0 160 8) &&
    w245.S0.reg .rdx == some (.load 0 264 8) && w245.S0.reg .rsi == some (.load 0 192 8) &&
    w245.S0.reg .rsp == some (.ptr 0 16) && w245.S0.reg .r12 == some (.ptr 0 288) &&
    loadSym w245.S0.mem 1 24 8 == .load 0 264 8 && loadSym w245.S0.mem 1 16 8 == .load 0 256 8 &&
    loadSym w245.S0.mem 1 40 8 == .load 0 280 8 && loadSym w245.S0.mem 1 8 8 == .load 0 248 8 &&
    loadSym w245.S0.mem 1 0 8 == .load 0 240 8 && loadSym w245.S0.mem 1 32 8 == .load 0 272 8 &&
    writesWithin w245.S0 [(1, 0, 48)] && w245.S0.regions == [384, 48] &&
    keeps w245.S1 [.rdi, .r8, .r9, .r10, .r11] && w245.S1.reg .rax == some (.load 0 192 8) &&
    w245.S1.reg .rbx == some (.load 0 328 8) && w245.S1.reg .rcx == some (.load 0 160 8) &&
    w245.S1.reg .rdx == some (.load 0 264 8) && w245.S1.reg .rsi == some (.load 0 192 8) &&
    w245.S1.reg .rbp == some (.load 0 368 8) && w245.S1.reg .rsp == some (.ptr 0 384) &&
    w245.S1.reg .r12 == some (.load 0 336 8) && w245.S1.reg .r13 == some (.load 0 344 8) &&
    w245.S1.reg .r14 == some (.load 0 352 8) && w245.S1.reg .r15 == some (.load 0 360 8) &&
    loadSym w245.S1.mem 1 24 8 == .load 0 264 8 && loadSym w245.S1.mem 1 16 8 == .load 0 256 8 &&
    loadSym w245.S1.mem 1 40 8 == .load 0 280 8 && loadSym w245.S1.mem 1 8 8 == .load 0 248 8 &&
    loadSym w245.S1.mem 1 0 8 == .load 0 240 8 && loadSym w245.S1.mem 1 32 8 == .load 0 272 8 &&
    writesWithin w245.S1 [(1, 0, 48)] && w245.S1.regions == [384, 48]) = true := by
  decide +kernel

/-- The return's pops. -/
theorem w245_pops : popsOk w245.S1 0 [(.rbx, 328), (.r12, 336), (.r13, 344), (.r14, 352), (.r15, 360),
    (.rbp, 368)] = true := by
  decide +kernel

/-- The loop's values the walk leaves: the next `w` and `what[t]`. -/
theorem w52_vals : (w52.S0.reg .r14 == some NC37Lanes.nxW && loadSym w52.S0.mem 2 0 8 == NC37Lanes.whS &&
    loadSym w52.S2.mem 2 0 8 == NC37Lanes.whS) = true := by
  decide +kernel

end

end X86.Pilot.NC37Walks
