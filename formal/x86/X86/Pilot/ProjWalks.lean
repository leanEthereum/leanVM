module

public import X86.Spec.Kit
public import X86.Cfg.Tac2Kit
public import X86.Code.F.Project
public import X86.Code.F.New_call_35
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# The walks of `stack_open::basis::Terms::project` (`Project`)

Drafted by `scripts/walkgen.py Project --cuts 72,160`. Walk `wI` starts at directive `I`; the cuts are the three
divisions (25, 34, 43; the walks after them start one past), the join before the closure (72), the summing loop's
heads (99, its division 105, the inner loop 122), the frees' loop (144) and the join before the last `free` (160).
Region 0 is the stack: 168 bytes up to the return address's end, RSP at its offset in each walk (the calls' return slot
at 0, the parts' capacity at 8, the result's pointer at 16, `n_ranges` at 24, `s` at 32, `n_blocks` at 40, `per` at 48,
the closure and then the rows' `Vec` at 56, the pushes from 112, the return address at 160).
-/

namespace X86.Pilot.ProjWalks

open X86.Sym X86.Cfg X86.Code.F.Project

@[expose] public section

/-- The task's label. -/
def taskL : Label := X86.Code.F.New_call_35.sym

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rsi`. -/
def S0 : SState := (init [168, 73] [(.rsp, .ptr 0 160)]).withAlias (.reg .rsi) 1 0
/-- Walk `w26` from directive 26, `xorl %ecx, %ecx`. -/
def S26 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w35` from directive 35, `xorl %ecx, %ecx`. -/
def S35 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w44` from directive 44, `movq %rax, %r14`. -/
def S44 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w63` from directive 63, `movq %r15, %r8`. -/
def S63 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w72` from directive 72, `.LProject_6:`. -/
def S72 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w88` from directive 88, `imulq %rbp, %r13`. -/
def S88 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w92` from directive 92, `testq %r14, %r14`; regions 1 at `.load 0 16 8`. -/
def S92 : SState := (init [168, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 16 8) 1 0
/-- Walk `w99` from directive 99, `.LProject_9:`. -/
def S99 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w106` from directive 106, `imulq %rbp, %rax`; regions 1 at `.reg .r8`, 2 at `.load 0 16 8`. -/
def S106 : SState := ((init [168, 24, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r8) 1 0).withAlias (.load 0 16 8) 2 0
/-- Walk `w122` from directive 122, `.LProject_14:`; regions 1 at `.reg .r9` -8, 2 at `.bin .add .W64 (.reg .rax)
(.bin .shl .W64 (.reg .r10) (.lit 4))`, 3 at `.load 0 16 8`. -/
def S122 : SState := (((init [168, 16, 16, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r9) 1 8).withAlias (.bin .add .W64
    (.reg .rax) (.bin .shl .W64 (.reg .r10) (.lit 4))) 2 0).withAlias (.load 0 16 8) 3 0
/-- Walk `w144` from directive 144, `.LProject_17:`; regions 1 at `.reg .rbx` -8. -/
def S144 : SState := (init [168, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 8
/-- Walk `w149` from directive 149, `.LProject_19:`. -/
def S149 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w160` from directive 160, `.LProject_20:`. -/
def S160 : SState := init [168] [(.rsp, .ptr 0 8)]
/-- Walk `w165` from directive 165, `.LProject_22:`. -/
def S165 : SState := init [168] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 0 S0
sym_walk w26 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 26 S26
sym_walk w35 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 35 S35
sym_walk w44 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 44 S44
sym_walk w63 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 63 S63
sym_walk w72 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 72 S72
sym_walk w88 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 88 S88
sym_walk w92 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 92 S92
sym_walk w99 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 99 S99
sym_walk w106 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 106 S106
sym_walk w122 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 122 S122
sym_walk w144 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 144 S144
sym_walk w149 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 149 S149
sym_walk w160 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 160 S160
sym_walk w165 := run code jumps [25, 34, 43, 72, 99, 105, 122, 144, 160] 165 S165

theorem w0_ok : (keeps w0.S0 [.rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w0.S0.reg .rax == some (.lit 128) &&
    w0.S0.reg .rbx == some (.reg .rsi) &&
w0.S0.reg .rcx == some (.bin .add .W64 (.bin .mul .W64 (.reg .rdx) (.reg .rcx)) (.ite (.cmp .ult .W64 (.bin .mul .W64
      (.reg .rdx) (.reg .rcx)) (.lit 1)) (.lit 1) (.lit 0))) && w0.S0.reg .rdx == some (.lit 0) &&
    w0.S0.reg .rbp == some (.bin .add .W64 (.load 1 16 8) (.bin .shl .W64 (.load 1 64 8) (.lit 7))) &&
    w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r13 == some (.bin .mul .W64 (.reg .rdx) (.reg .rcx)) &&
    loadSym w0.S0.mem 0 32 8 == .reg .rcx && loadSym w0.S0.mem 0 112 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 120 8 == .reg .r12 && loadSym w0.S0.mem 0 128 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 136 8 == .reg .r14 && loadSym w0.S0.mem 0 144 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 152 8 == .reg .rbp && writesWithin w0.S0 [(0, 32, 48), (0, 112, 160)] &&
    w0.S0.regions == [168, 73]) = true := by
  decide +kernel

theorem w26_ok : (csOk w26.S0 && keeps w26.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
w26.S0.reg .rcx == some (.bin .add .W64 (.reg .rax) (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.bin .and
      .W64 (.reg .rdx) (.reg .rdx)) (.lit 0))) (.lit 1) (.lit 0)))) && w26.S0.reg .rsp == some (.ptr 0 8) &&
    w26.S0.mem == [] && w26.S0.regions == [168] && csOk w26.S1 && keeps w26.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w26.S1.reg .rax == some (.reg .rsi) &&
w26.S1.reg .rcx == some (.bin .add .W64 (.reg .rax) (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.bin .and
      .W64 (.reg .rdx) (.reg .rdx)) (.lit 0))) (.lit 1) (.lit 0)))) && w26.S1.reg .rdx == some (.lit 0) &&
    w26.S1.reg .rsp == some (.ptr 0 8) && loadSym w26.S1.mem 0 16 8 == .reg .rdi &&
    writesWithin w26.S1 [(0, 16, 24)] && w26.S1.regions == [168]) = true := by
  decide +kernel

theorem w35_ok : (csOk w35.S0 && keeps w35.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
w35.S0.reg .rcx == some (.bin .add .W64 (.reg .rax) (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.bin .and
      .W64 (.reg .rdx) (.reg .rdx)) (.lit 0))) (.lit 1) (.lit 0)))) && w35.S0.reg .rsp == some (.ptr 0 8) &&
loadSym w35.S0.mem 0 48 8 == .bin .add .W64 (.reg .rax) (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.bin
      .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0))) (.lit 1) (.lit 0))) && writesWithin w35.S0 [(0, 48, 56)] &&
    w35.S0.regions == [168] && csOk w35.S1 && keeps w35.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w35.S1.reg .rax == some (.reg .rsi) &&
w35.S1.reg .rcx == some (.bin .add .W64 (.reg .rax) (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.bin .and
      .W64 (.reg .rdx) (.reg .rdx)) (.lit 0))) (.lit 1) (.lit 0)))) && w35.S1.reg .rdx == some (.lit 0) &&
    w35.S1.reg .rsp == some (.ptr 0 8) &&
loadSym w35.S1.mem 0 48 8 == .bin .add .W64 (.reg .rax) (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.bin
      .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0))) (.lit 1) (.lit 0))) && writesWithin w35.S1 [(0, 48, 56)] &&
    w35.S1.regions == [168]) = true := by
  decide +kernel

theorem w44_ok : (keeps w44.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
w44.S0.reg .rax == some (.bin .mul .W64 (.bin .mul .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit
      18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))) (.reg .r13)) (.lit 8)) &&
    w44.S0.reg .rsp == some (.ptr 0 8) &&
w44.S0.reg .r14 == some (.bin .mul .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite
      (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))) (.reg .r13)) && w44.S0.reg .r15 == some (.lit 8) &&
    loadSym w44.S0.mem 0 8 8 == .lit 0 &&
loadSym w44.S0.mem 0 24 8 == .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite (.cmp .ult
      .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0)) && writesWithin w44.S0 [(0, 8, 16), (0, 24, 32)] &&
    w44.S0.regions == [168] && keeps w44.S1 [.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13] &&
w44.S1.reg .rax == some (.bin .mul .W64 (.bin .mul .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit
      18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))) (.reg .r13)) (.lit 8)) &&
    w44.S1.reg .rsi == some (.lit 8) && w44.S1.reg .rsp == some (.ptr 0 0) &&
w44.S1.reg .r14 == some (.bin .mul .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite
      (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))) (.reg .r13)) && w44.S1.reg .r15 == some (.reg .r8) &&
    loadSym w44.S1.mem 0 0 8 == .retAddr &&
loadSym w44.S1.mem 0 24 8 == .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite (.cmp .ult
      .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0)) && writesWithin w44.S1 [(0, 0, 8), (0, 24, 32)] &&
    w44.S1.regions == [168] &&
    keeps w44.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w44.S2.reg .rax == some (.lit 384307168202282325) && w44.S2.reg .rsp == some (.ptr 0 8) &&
w44.S2.reg .r14 == some (.bin .mul .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite
      (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))) (.reg .r13)) &&
loadSym w44.S2.mem 0 24 8 == .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite (.cmp .ult
      .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0)) && writesWithin w44.S2 [(0, 24, 32)] &&
    w44.S2.regions == [168]) = true := by
  decide +kernel

theorem w63_ok : (keeps w63.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w63.S0.reg .rsp == some (.ptr 0 8) && w63.S0.reg .r8 == some (.reg .r15) &&
    w63.S0.reg .r15 == some (.reg .rax) && loadSym w63.S0.mem 0 8 8 == .reg .r14 &&
    writesWithin w63.S0 [(0, 8, 16)] && w63.S0.regions == [168]) = true := by
  decide +kernel

theorem w72_ok : (csOk w72.S0 && keeps w72.S0 [.rcx, .r8, .r9, .r10, .r11] && w72.S0.reg .rax == some (.ptr 0 32) &&
    w72.S0.reg .rdx == some (.ptr 0 56) &&
    w72.S0.reg .rsi == some (.un .trunc .W32 (.label taskL)) && w72.S0.reg .rdi == some (.reg .r14) &&
    w72.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w72.S0.mem 0 0 8 == .retAddr && loadSym w72.S0.mem 0 104 8 == .reg .r15 &&
    loadSym w72.S0.mem 0 96 8 == .ptr 0 32 && loadSym w72.S0.mem 0 88 8 == .reg .r8 &&
    loadSym w72.S0.mem 0 80 8 == .reg .rbx && loadSym w72.S0.mem 0 72 8 == .ptr 0 40 &&
    loadSym w72.S0.mem 0 64 8 == .ptr 0 48 && loadSym w72.S0.mem 0 56 8 == .ptr 0 24 &&
    writesWithin w72.S0 [(0, 0, 8), (0, 56, 112)] && w72.S0.regions == [168]) = true := by
  decide +kernel

theorem w88_ok : (keeps w88.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w88.S0.reg .rsi == some (.bin .mul .W64 (.reg .r13) (.reg .rbp)) && w88.S0.reg .rdi == some (.ptr 0 56) &&
    w88.S0.reg .rsp == some (.ptr 0 0) && w88.S0.reg .r13 == some (.bin .mul .W64 (.reg .r13) (.reg .rbp)) &&
    loadSym w88.S0.mem 0 0 8 == .retAddr && writesWithin w88.S0 [(0, 0, 8)] && w88.S0.regions == [168]) = true := by
  decide +kernel

theorem w92_ok : (csOk w92.S0 && keeps w92.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w92.S0.reg .rax == some (.load 0 72 8) && w92.S0.reg .rcx == some (.load 0 16 8) &&
    w92.S0.reg .rsp == some (.ptr 0 8) && loadSym w92.S0.mem 1 8 8 == .load 0 64 8 &&
    loadSym w92.S0.mem 1 0 8 == .load 0 56 8 && loadSym w92.S0.mem 1 16 8 == .load 0 72 8 &&
    writesWithin w92.S0 [(1, 0, 24)] && w92.S0.regions == [168, 24] &&
    keeps w92.S1 [.rax, .rbx, .rdx, .rbp, .r9, .r10, .r11, .r13, .r14, .r15] && w92.S1.reg .rcx == some (.lit 0) &&
    w92.S1.reg .rsi == some (.load 0 64 8) && w92.S1.reg .rdi == some (.load 0 72 8) &&
    w92.S1.reg .rsp == some (.ptr 0 8) && w92.S1.reg .r8 == some (.reg .r15) &&
    w92.S1.reg .r12 == some (.bin .add .W64 (.reg .r15) (.reg .r12)) && w92.S1.mem == [] &&
    w92.S1.regions == [168, 24]) = true := by
  decide +kernel

theorem w99_ok : (csOk w99.S0 && keeps w99.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10, .r11] &&
    w99.S0.reg .rsp == some (.ptr 0 8) && w99.S0.reg .r9 == some (.load 0 24 8) && w99.S0.mem == [] &&
    w99.S0.regions == [168] && csOk w99.S1 && keeps w99.S1 [.rcx, .rsi, .rdi, .r8, .r10, .r11] &&
    w99.S1.reg .rax == some (.reg .rcx) && w99.S1.reg .rdx == some (.lit 0) && w99.S1.reg .rsp == some (.ptr 0 8) &&
    w99.S1.reg .r9 == some (.load 0 24 8) && w99.S1.mem == [] && w99.S1.regions == [168]) = true := by
  decide +kernel

theorem w106_ok : (csOk w106.S0 && keeps w106.S0 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w106.S0.reg .rax == some (.bin .mul .W64 (.reg .rax) (.reg .rbp)) &&
    w106.S0.reg .rdx == some (.bin .sub .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rax) (.reg .rbp))) &&
    w106.S0.reg .rsp == some (.ptr 0 8) && w106.S0.mem == [] && w106.S0.regions == [168, 24, 24] && csOk w106.S1 &&
    keeps w106.S1 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w106.S1.reg .rax == some (.bin .mul .W64 (.reg .rax) (.reg .rbp)) &&
    w106.S1.reg .rdx == some (.bin .sub .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rax) (.reg .rbp))) &&
    w106.S1.reg .rsp == some (.ptr 0 8) && w106.S1.mem == [] && w106.S1.regions == [168, 24, 24] && csOk w106.S2 &&
    keeps w106.S2 [.rsi, .rdi, .r9, .r10, .r11] &&
    w106.S2.reg .rax == some (.bin .mul .W64 (.reg .rax) (.reg .rbp)) &&
    w106.S2.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w106.S2.reg .rdx == some (.ite (.cmp .ult .W64 (.reg .rbp) (.load 1 16 8)) (.reg .rbp) (.load 1 16 8)) &&
    w106.S2.reg .rsp == some (.ptr 0 8) && w106.S2.reg .r8 == some (.bin .add .W64 (.lit 24) (.reg .r8)) &&
    w106.S2.mem == [] && w106.S2.regions == [168, 24, 24] &&
    keeps w106.S3 [.rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w106.S3.reg .rax == some (.load 0 72 8) && w106.S3.reg .rbx == some (.bin .add .W64 (.reg .r15) (.lit 8)) &&
    w106.S3.reg .rcx == some (.load 0 16 8) &&
    w106.S3.reg .rdx == some (.ite (.cmp .ult .W64 (.reg .rbp) (.load 1 16 8)) (.reg .rbp) (.load 1 16 8)) &&
    w106.S3.reg .rsp == some (.ptr 0 8) && w106.S3.reg .r8 == some (.bin .add .W64 (.lit 24) (.reg .r8)) &&
    loadSym w106.S3.mem 2 8 8 == .load 0 64 8 && loadSym w106.S3.mem 2 0 8 == .load 0 56 8 &&
    loadSym w106.S3.mem 2 16 8 == .load 0 72 8 && writesWithin w106.S3 [(2, 0, 24)] &&
    w106.S3.regions == [168, 24, 24] && csOk w106.S4 && keeps w106.S4 [.rcx, .rsi, .rdi, .r8, .r11] &&
w106.S4.reg .rax == some (.bin .add .W64 (.reg .rsi) (.bin .shl .W64 (.bin .mul .W64 (.reg .rax) (.reg .rbp)) (.lit
      4))) &&
    w106.S4.reg .rdx == some (.ite (.cmp .ult .W64 (.reg .rbp) (.load 1 16 8)) (.reg .rbp) (.load 1 16 8)) &&
    w106.S4.reg .rsp == some (.ptr 0 8) && w106.S4.reg .r9 == some (.bin .add .W64 (.lit 8) (.load 1 8 8)) &&
    w106.S4.reg .r10 == some (.lit 0) && w106.S4.mem == [] && w106.S4.regions == [168, 24, 24]) = true := by
  decide +kernel

theorem w122_ok : (keeps w122.S0 [.rax, .rcx, .rsi, .rdi, .rbp, .r8, .r12, .r14, .r15] &&
    w122.S0.reg .rbx == some (.load 1 0 8) && w122.S0.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) &&
    w122.S0.reg .rsp == some (.ptr 0 8) && w122.S0.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) &&
    w122.S0.reg .r10 == some (.bin .add .W64 (.reg .r10) (.lit 1)) &&
    w122.S0.reg .r11 == some (.bin .add .W64 (.reg .r10) (.lit 1)) && w122.S0.reg .r13 == some (.load 1 8 8) &&
    loadSym w122.S0.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.load 1 8 8) &&
    loadSym w122.S0.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.load 1 0 8) && writesWithin w122.S0 [(2, 0, 16)] &&
    w122.S0.regions == [168, 16, 16, 24] && keeps w122.S1 [.rax, .rsi, .rdi, .rbp, .r12, .r14, .r15] &&
    w122.S1.reg .rbx == some (.load 1 0 8) && w122.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w122.S1.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) && w122.S1.reg .rsp == some (.ptr 0 8) &&
    w122.S1.reg .r8 == some (.bin .add .W64 (.lit 24) (.reg .r8)) &&
    w122.S1.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) &&
    w122.S1.reg .r10 == some (.bin .add .W64 (.reg .r10) (.lit 1)) &&
    w122.S1.reg .r11 == some (.bin .add .W64 (.reg .r10) (.lit 1)) && w122.S1.reg .r13 == some (.load 1 8 8) &&
    loadSym w122.S1.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.load 1 8 8) &&
    loadSym w122.S1.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.load 1 0 8) && writesWithin w122.S1 [(2, 0, 16)] &&
    w122.S1.regions == [168, 16, 16, 24] && keeps w122.S2 [.rsi, .rdi, .rbp, .r12, .r14, .r15] &&
    w122.S2.reg .rax == some (.load 0 72 8) && w122.S2.reg .rbx == some (.bin .add .W64 (.reg .r15) (.lit 8)) &&
    w122.S2.reg .rcx == some (.load 0 16 8) && w122.S2.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) &&
    w122.S2.reg .rsp == some (.ptr 0 8) && w122.S2.reg .r8 == some (.bin .add .W64 (.lit 24) (.reg .r8)) &&
    w122.S2.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) &&
    w122.S2.reg .r10 == some (.bin .add .W64 (.reg .r10) (.lit 1)) &&
    w122.S2.reg .r11 == some (.bin .add .W64 (.reg .r10) (.lit 1)) && w122.S2.reg .r13 == some (.load 1 8 8) &&
    loadSym w122.S2.mem 3 8 8 == .load 0 64 8 && loadSym w122.S2.mem 3 0 8 == .load 0 56 8 &&
    loadSym w122.S2.mem 3 16 8 == .load 0 72 8 &&
    loadSym w122.S2.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.load 1 8 8) &&
    loadSym w122.S2.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.load 1 0 8) &&
    writesWithin w122.S2 [(2, 0, 16), (3, 0, 24)] && w122.S2.regions == [168, 16, 16, 24]) = true := by
  decide +kernel

theorem w144_ok : (keeps w144.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w144.S0.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) && w144.S0.reg .rsp == some (.ptr 0 8) &&
    w144.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && w144.S0.mem == [] &&
    w144.S0.regions == [168, 16] && csOk w144.S1 && keeps w144.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w144.S1.reg .rdi == some (.load 1 8 8) && w144.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w144.S1.mem 0 0 8 == .retAddr && writesWithin w144.S1 [(0, 0, 8)] &&
    w144.S1.regions == [168, 16]) = true := by
  decide +kernel

theorem w149_ok : (keeps w149.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w149.S0.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) && w149.S0.reg .rsp == some (.ptr 0 8) &&
    w149.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && w149.S0.mem == [] &&
    w149.S0.regions == [168]) = true := by
  decide +kernel

theorem w160_ok : (keeps w160.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w160.S0.reg .rbx == some (.load 0 112 8) && w160.S0.reg .rbp == some (.load 0 152 8) &&
    w160.S0.reg .rsp == some (.ptr 0 168) && w160.S0.reg .r12 == some (.load 0 120 8) &&
    w160.S0.reg .r13 == some (.load 0 128 8) && w160.S0.reg .r14 == some (.load 0 136 8) &&
    w160.S0.reg .r15 == some (.load 0 144 8) && w160.S0.mem == [] && w160.S0.regions == [168] && csOk w160.S1 &&
    keeps w160.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w160.S1.reg .rdi == some (.reg .r15) &&
    w160.S1.reg .rsp == some (.ptr 0 0) && loadSym w160.S1.mem 0 0 8 == .retAddr &&
    writesWithin w160.S1 [(0, 0, 8)] && w160.S1.regions == [168]) = true := by
  decide +kernel

theorem w165_ok : (keeps w165.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w165.S0.reg .rbx == some (.load 0 112 8) && w165.S0.reg .rbp == some (.load 0 152 8) &&
    w165.S0.reg .rsp == some (.ptr 0 168) && w165.S0.reg .r12 == some (.load 0 120 8) &&
    w165.S0.reg .r13 == some (.load 0 128 8) && w165.S0.reg .r14 == some (.load 0 136 8) &&
    w165.S0.reg .r15 == some (.load 0 144 8) && w165.S0.mem == [] && w165.S0.regions == [168]) = true := by
  decide +kernel

/-! ## The entry's values -/

/-- `lane_vars`' byte. -/
def bS : Sym := .un .trunc .W8 (.load 1 72 1)
/-- `n_blocks`: `1 << (lane_vars + 58)` (`SHLX`). -/
def nBS : Sym := .bin .shl .W64 (.lit 1) (.bin .merge .W8 (.bin .merge .W8 (.reg .rax) bS)
  (.bin .add .W8 (.lit 58) (.bin .merge .W8 (.reg .rax) bS)))
/-- `n s`. -/
def nsS : Sym := .bin .mul .W64 (.reg .rdx) (.reg .rcx)
/-- `max(n s, 1)` (`CMP`, `ADC`). -/
def mxS : Sym := .bin .add .W64 nsS (.ite (.cmp .ult .W64 nsS (.lit 1)) (.lit 1) (.lit 0))
/-- `row`. -/
def rowS : Sym := .bin .add .W64 (.load 1 16 8) (.bin .shl .W64 (.load 1 64 8) (.lit 7))
/-- The entry's stores. -/
def wsE0 : List (Nat × Sym) := [(32, .reg .rcx), (40, nBS), (112, .reg .rbx), (120, .reg .r12), (128, .reg .r13),
  (136, .reg .r14), (144, .reg .r15), (152, .reg .rbp)]

theorem e0_ok : (keeps w0.S0 [.rdi, .r8] && w0.S0.reg .rax == some (.lit 128) &&
    w0.S0.reg .rbx == some (.reg .rsi) && w0.S0.reg .rcx == some mxS && w0.S0.reg .rdx == some (.lit 0) &&
    w0.S0.reg .rbp == some rowS && w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r13 == some nsS &&
    w0.S0.reg .rsi == some nBS && symsAt w0.S0 0 168 wsE0 && writesWithin w0.S0 [(0, 32, 48), (0, 112, 160)] &&
    w0.S0.regions == [168, 73]) = true := by
  decide +kernel

/-! ## After the divisions -/

/-- `q + (r != 0)`, the quotient RAX and remainder RDX of a division (`div_ceil`). -/
def cdS : Sym := .bin .add .W64 (.reg .rax) (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.bin .and .W64
  (.reg .rdx) (.reg .rdx)) (.lit 0))) (.lit 1) (.lit 0)))

theorem s26_ok : (csOk w26.S1 && keeps w26.S1 [.rsi, .rdi, .r8] && w26.S1.reg .rax == some (.reg .rsi) &&
    w26.S1.reg .rcx == some cdS && w26.S1.reg .rdx == some (.lit 0) && w26.S1.reg .rsp == some (.ptr 0 8) &&
    symsAt w26.S1 0 168 [(16, .reg .rdi)] && writesWithin w26.S1 [(0, 16, 24)] && w26.S1.regions == [168]) = true := by
  decide +kernel

theorem s35_ok : (csOk w35.S1 && keeps w35.S1 [.rsi, .rdi, .r8] && w35.S1.reg .rax == some (.reg .rsi) &&
    w35.S1.reg .rcx == some cdS && w35.S1.reg .rdx == some (.lit 0) && w35.S1.reg .rsp == some (.ptr 0 8) &&
    symsAt w35.S1 0 168 [(48, cdS)] && writesWithin w35.S1 [(0, 48, 56)] && w35.S1.regions == [168]) = true := by
  decide +kernel

/-! ## `n_ranges`, the tasks, the parts' bytes -/

/-- `n_ranges`: the quotient plus one, less one for a zero remainder (`CMP`, `SBB`). -/
def nRS : Sym := .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))
/-- The tasks, `n_ranges n_sequences`. -/
def totS : Sym := .bin .mul .W64 nRS (.reg .r13)
/-- The parts' bytes, `24 tasks`. -/
def szS : Sym := .bin .add .W64 (.bin .mul .W64 totS (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 totS (.lit 8)) (.lit 2))

theorem s44_ok : (keeps w44.S0 [.rbx, .rbp, .r8, .r13] && w44.S0.reg .r14 == some totS &&
    w44.S0.reg .r15 == some (.lit 8) && w44.S0.reg .r12 == some szS && w44.S0.reg .rsp == some (.ptr 0 8) &&
    symsAt w44.S0 0 168 [(8, .lit 0), (24, nRS)] && writesWithin w44.S0 [(0, 8, 16), (0, 24, 32)] &&
    w44.S0.regions == [168] && keeps w44.S1 [.rbx, .rbp, .r8, .r13] && w44.S1.reg .r12 == some szS &&
    w44.S1.reg .rdi == some szS && w44.S1.reg .rsi == some (.lit 8) && w44.S1.reg .rsp == some (.ptr 0 0) &&
    w44.S1.reg .r14 == some totS && w44.S1.reg .r15 == some (.reg .r8) && symsAt w44.S1 0 168 [(24, nRS)] &&
    writesWithin w44.S1 [(0, 0, 8), (0, 24, 32)] && w44.S1.regions == [168]) = true := by
  decide +kernel

/-! ## The stores from the join on -/

theorem s63_ok : symsAt w63.S0 0 168 [(8, .reg .r14)] = true := by
  decide +kernel

/-- The closure's words. -/
def clS : List (Nat × Sym) := [(56, .ptr 0 24), (64, .ptr 0 48), (72, .ptr 0 40), (80, .reg .rbx), (88, .reg .r8),
  (96, .ptr 0 32), (104, .reg .r15)]

theorem s72_ok : symsAt w72.S0 0 168 clS = true := by
  decide +kernel

/-- The rows' `Vec` moved to the result. -/
def resS : List (Nat × Sym) := [(0, .load 0 56 8), (8, .load 0 64 8), (16, .load 0 72 8)]

theorem s92_ok : symsAt w92.S0 1 24 resS = true := by
  decide +kernel

theorem s106_ok : symsAt w106.S3 2 24 resS = true := by
  decide +kernel

/-- An element's two words added. -/
def xS : List (Nat × Sym) := [(0, .bin .xor .W64 (.load 2 0 8) (.load 1 0 8)), (8, .bin .xor .W64 (.load 2 8 8)
  (.load 1 8 8))]

theorem s122_ok : (symsAt w122.S0 2 16 xS && symsAt w122.S1 2 16 xS && symsAt w122.S2 2 16 xS &&
    symsAt w122.S2 3 24 resS) = true := by
  decide +kernel

/-! ## The epilogue -/

/-- The epilogue's pops: each callee-saved register from its push. -/
def popL : List (Reg64 × Nat) := [(.rbx, 112), (.r12, 120), (.r13, 128), (.r14, 136), (.r15, 144), (.rbp, 152)]

theorem pop_ok : (popsOk w160.S0 0 popL && popsOk w165.S0 0 popL) = true := by
  decide +kernel

end

end X86.Pilot.ProjWalks
