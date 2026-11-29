module

public import X86.Spec.Kit
public import X86.Cfg.Tac2Kit
public import X86.Sym.Div
public import X86.Code.F.New_call_10
public meta import X86.Code.F.New_call_10
public meta import X86.Sym

/-!
# The stage walks of `New_call_10` outside a row

From `scripts/walkgen.py New_call_10 --cuts 86,116,393,404,414,440,464`: the stage head to the rows loop (`w86`),
the rows' end to the column loop (`w404`), the column head to the division (`w414`), after it (`w428`), the column's
rows loop (`w440`). Region 0 is the frame `G`, RSP at offset 8.
-/

namespace X86.Pilot.NC10StageWalks

open X86.Sym X86.Code.F.New_call_10

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w86` from directive 86, `.LNew_call_10_7:`; regions 1 at `.load 0 24 8`, 2 at `.reg .r13`. -/
def S86 : SState := ((init [392, 16, 8] [(.rsp, .ptr 0 8)]).withAlias (.load 0 24 8) 1 0).withAlias (.reg .r13) 2 0
/-- Walk `w404` from directive 404, `.LNew_call_10_18:`. -/
def S404 : SState := init [392] [(.rsp, .ptr 0 8)]
/-- Walk `w414` from directive 414, `.LNew_call_10_20:`; regions 1 at `.reg .r8`, 2 at `.reg .r13`. -/
def S414 : SState := ((init [392, 16, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r8) 1 0).withAlias (.reg .r13) 2 0
/-- Walk `w428` from directive 428, `cmpq $1, %rdx`. -/
def S428 : SState := init [392] [(.rsp, .ptr 0 8)]
/-- Walk `w440` from directive 440, `.LNew_call_10_26:`; regions 1 at `.reg .rbx`, 2 at `.bin .add .W64 (.reg
.r10) (.bin .mul .W64 (.reg .r14) (.lit 8))`. -/
def S440 : SState := ((init [392, 8, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0).withAlias (.bin .add .W64 (.reg
    .r10) (.bin .mul .W64 (.reg .r14) (.lit 8))) 2 0

sym_walk w86 := run code jumps [39, 86, 116, 170, 208, 335, 393, 404, 414, 427, 440, 464] 86 S86
sym_walk w404 := run code jumps [39, 86, 116, 170, 208, 335, 393, 404, 414, 427, 440, 464] 404 S404
sym_walk w414 := run code jumps [39, 86, 116, 170, 208, 335, 393, 404, 414, 427, 440, 464] 414 S414
sym_walk w428 := run code jumps [39, 86, 116, 170, 208, 335, 393, 404, 414, 427, 440, 464] 428 S428
sym_walk w440 := run code jumps [39, 86, 116, 170, 208, 335, 393, 404, 414, 427, 440, 464] 440 S440

theorem w86_ok : (keeps w86.S0 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w86.S0.reg .rax == some (.load 1 8 8) && w86.S0.reg .rbx == some (.load 2 0 8) &&
    w86.S0.reg .rcx == some (.lit 64) && w86.S0.reg .rdx == some (.bin .shl .W64 (.reg .rax) (.lit 6)) &&
w86.S0.reg .rsi == some (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit
      6))) (.lit 64))) (.lit 64) (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit 6)))) &&
    w86.S0.reg .rsp == some (.ptr 0 8) &&
loadSym w86.S0.mem 0 56 8 == .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax)
      (.lit 6))) (.lit 64))) (.lit 64) (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit 6))) &&
    loadSym w86.S0.mem 0 96 8 == .reg .rax && writesWithin w86.S0 [(0, 56, 64), (0, 96, 104)] &&
    w86.S0.regions == [392, 16, 8] && keeps w86.S1 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w86.S1.reg .rax == some (.load 1 8 8) && w86.S1.reg .rbx == some (.load 2 0 8) &&
    w86.S1.reg .rcx == some (.lit 64) && w86.S1.reg .rdx == some (.load 0 48 8) &&
w86.S1.reg .rsi == some (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit
      6))) (.lit 64))) (.lit 64) (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit 6)))) &&
    w86.S1.reg .rsp == some (.ptr 0 8) && loadSym w86.S1.mem 0 64 8 == .bin .shl .W64 (.reg .rax) (.lit 6) &&
loadSym w86.S1.mem 0 56 8 == .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax)
      (.lit 6))) (.lit 64))) (.lit 64) (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit 6))) &&
    loadSym w86.S1.mem 0 96 8 == .reg .rax && writesWithin w86.S1 [(0, 56, 72), (0, 96, 104)] &&
    w86.S1.regions == [392, 16, 8] && keeps w86.S2 [.rdi, .rbp, .r8, .r10, .r11, .r14, .r15] &&
    w86.S2.reg .rax == some (.load 0 80 8) && w86.S2.reg .rbx == some (.load 2 0 8) &&
    w86.S2.reg .rcx == some (.load 0 16 8) && w86.S2.reg .rdx == some (.load 0 48 8) &&
w86.S2.reg .rsi == some (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit
      6))) (.lit 64))) (.lit 64) (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit 6)))) &&
    w86.S2.reg .rsp == some (.ptr 0 8) && w86.S2.reg .r9 == some (.lit 0) &&
w86.S2.reg .r12 == some (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit
      6))) (.lit 64))) (.lit 64) (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit 6)))) &&
    w86.S2.reg .r13 == some (.load 0 88 8) && loadSym w86.S2.mem 0 224 8 == .load 2 0 8 &&
    loadSym w86.S2.mem 0 104 8 == .load 0 80 8 &&
    loadSym w86.S2.mem 0 248 8 == .bin .add .W64 (.bin .shl .W64 (.reg .rax) (.lit 6)) (.load 0 152 8) &&
    loadSym w86.S2.mem 0 64 8 == .bin .shl .W64 (.reg .rax) (.lit 6) &&
loadSym w86.S2.mem 0 56 8 == .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax)
      (.lit 6))) (.lit 64))) (.lit 64) (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit 6))) &&
    loadSym w86.S2.mem 0 96 8 == .reg .rax &&
    writesWithin w86.S2 [(0, 56, 72), (0, 96, 112), (0, 224, 232), (0, 248, 256)] &&
    w86.S2.regions == [392, 16, 8]) = true := by
  decide +kernel

theorem w404_ok : (keeps w404.S0 [.rbx, .rdx, .rbp, .r9, .r10, .r11, .r14, .r15] &&
    w404.S0.reg .rax == some (.load 0 64 8) &&
    w404.S0.reg .rcx == some (.bin .add .W64 (.load 0 64 8) (.load 0 56 8)) &&
    w404.S0.reg .rsi == some (.load 0 88 8) && w404.S0.reg .rdi == some (.lit 0) &&
    w404.S0.reg .rsp == some (.ptr 0 8) && w404.S0.reg .r8 == some (.load 0 24 8) &&
    w404.S0.reg .r12 == some (.load 0 168 8) && w404.S0.reg .r13 == some (.load 0 160 8) &&
    loadSym w404.S0.mem 0 96 8 == .bin .add .W64 (.load 0 96 8) (.lit 1) && writesWithin w404.S0 [(0, 96, 104)] &&
    w404.S0.regions == [392]) = true := by
  decide +kernel

theorem w414_ok : (csOk w414.S0 && keeps w414.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w414.S0.reg .rsp == some (.ptr 0 8) && w414.S0.mem == [] && w414.S0.regions == [392, 16, 8] && csOk w414.S1 &&
    keeps w414.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w414.S1.reg .rsp == some (.ptr 0 8) &&
    w414.S1.mem == [] && w414.S1.regions == [392, 16, 8] && csOk w414.S2 &&
    keeps w414.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10, .r11] && w414.S2.reg .rsp == some (.ptr 0 8) &&
    w414.S2.reg .r9 == some (.load 2 0 8) && w414.S2.mem == [] && w414.S2.regions == [392, 16, 8] && csOk w414.S3 &&
    keeps w414.S3 [.rcx, .rdx, .r10, .r11] && w414.S3.reg .rax == some (.load 0 64 8) &&
    w414.S3.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) &&
    w414.S3.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w414.S3.reg .rsp == some (.ptr 0 8) &&
    w414.S3.reg .r8 == some (.bin .add .W64 (.lit 16) (.reg .r8)) && w414.S3.reg .r9 == some (.load 2 0 8) &&
    w414.S3.mem == [] && w414.S3.regions == [392, 16, 8] && csOk w414.S4 && keeps w414.S4 [.rcx, .rdx, .r10, .r11] &&
    w414.S4.reg .rax == some (.load 0 96 8) && w414.S4.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) &&
    w414.S4.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w414.S4.reg .rsp == some (.ptr 0 8) &&
    w414.S4.reg .r8 == some (.bin .add .W64 (.lit 16) (.reg .r8)) && w414.S4.reg .r9 == some (.load 2 0 8) &&
    loadSym w414.S4.mem 0 112 8 == .bin .add .W64 (.lit 512) (.load 0 112 8) &&
    loadSym w414.S4.mem 0 80 8 == .bin .add .W64 (.lit 256) (.load 0 80 8) &&
    writesWithin w414.S4 [(0, 80, 88), (0, 112, 120)] && w414.S4.regions == [392, 16, 8] && csOk w414.S5 &&
    keeps w414.S5 [.rcx, .rsi, .rdi, .r8, .r11] && w414.S5.reg .rax == some (.load 0 16 8) &&
    w414.S5.reg .rdx == some (.lit 0) && w414.S5.reg .rsp == some (.ptr 0 8) &&
    w414.S5.reg .r9 == some (.load 2 0 8) && w414.S5.reg .r10 == some (.load 1 0 8) && w414.S5.mem == [] &&
    w414.S5.regions == [392, 16, 8]) = true := by
  decide +kernel

theorem w428_ok : (csOk w428.S0 && keeps w428.S0 [.rcx, .r9, .r10, .r11] &&
    w428.S0.reg .rax == some (.load 0 64 8) && w428.S0.reg .rdx == some (.load 0 56 8) &&
    w428.S0.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) &&
    w428.S0.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w428.S0.reg .rsp == some (.ptr 0 8) &&
    w428.S0.reg .r8 == some (.bin .add .W64 (.lit 16) (.reg .r8)) && w428.S0.mem == [] && w428.S0.regions == [392] &&
    csOk w428.S1 && keeps w428.S1 [.rcx, .r9, .r10, .r11] && w428.S1.reg .rax == some (.load 0 96 8) &&
    w428.S1.reg .rdx == some (.load 0 56 8) && w428.S1.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) &&
    w428.S1.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w428.S1.reg .rsp == some (.ptr 0 8) &&
    w428.S1.reg .r8 == some (.bin .add .W64 (.lit 16) (.reg .r8)) &&
    loadSym w428.S1.mem 0 112 8 == .bin .add .W64 (.lit 512) (.load 0 112 8) &&
    loadSym w428.S1.mem 0 80 8 == .bin .add .W64 (.lit 256) (.load 0 80 8) &&
    writesWithin w428.S1 [(0, 80, 88), (0, 112, 120)] && w428.S1.regions == [392] &&
    keeps w428.S2 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r12, .r13, .r15] && w428.S2.reg .rbx == some (.reg .rsi) &&
    w428.S2.reg .rdx == some (.bin .mul .W64 (.reg .r9) (.lit 8)) && w428.S2.reg .rsp == some (.ptr 0 8) &&
    w428.S2.reg .r10 == some (.bin .add .W64 (.load 0 112 8) (.reg .r10)) &&
    w428.S2.reg .r11 == some (.load 0 16 8) && w428.S2.reg .r14 == some (.lit 0) && w428.S2.mem == [] &&
    w428.S2.regions == [392]) = true := by
  decide +kernel

theorem w440_ok : (keeps w440.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r13, .r14] &&
    w440.S0.reg .rsp == some (.ptr 0 8) && w440.S0.reg .r11 == some (.bin .sub .W64 (.reg .r11) (.reg .r9)) &&
    w440.S0.reg .r15 == some (.ite (.not (.cmp .ult .W64 (.reg .r11) (.reg .r9))) (.reg .r9) (.reg .r11)) &&
    w440.S0.mem == [] && w440.S0.regions == [392, 8, 8] &&
    keeps w440.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r13] &&
    w440.S1.reg .rbx == some (.bin .add .W64 (.reg .rdx) (.reg .rbx)) && w440.S1.reg .rsp == some (.ptr 0 8) &&
    w440.S1.reg .r11 == some (.bin .sub .W64 (.reg .r11) (.reg .r9)) &&
    w440.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w440.S1.reg .r15 == some (.load 1 0 8) &&
    loadSym w440.S1.mem 2 0 8 == .load 1 0 8 && writesWithin w440.S1 [(2, 0, 8)] && w440.S1.regions == [392, 8, 8] &&
    keeps w440.S2 [.rcx, .rdx, .rbp, .r9, .r10, .r12, .r13] && w440.S2.reg .rax == some (.load 0 64 8) &&
    w440.S2.reg .rbx == some (.bin .add .W64 (.reg .rdx) (.reg .rbx)) &&
    w440.S2.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) &&
    w440.S2.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w440.S2.reg .rsp == some (.ptr 0 8) &&
    w440.S2.reg .r8 == some (.bin .add .W64 (.lit 16) (.reg .r8)) &&
    w440.S2.reg .r11 == some (.bin .sub .W64 (.reg .r11) (.reg .r9)) &&
    w440.S2.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w440.S2.reg .r15 == some (.load 1 0 8) &&
    loadSym w440.S2.mem 2 0 8 == .load 1 0 8 && writesWithin w440.S2 [(2, 0, 8)] && w440.S2.regions == [392, 8, 8] &&
    keeps w440.S3 [.rcx, .rdx, .rbp, .r9, .r10, .r12, .r13] && w440.S3.reg .rax == some (.load 0 96 8) &&
    w440.S3.reg .rbx == some (.bin .add .W64 (.reg .rdx) (.reg .rbx)) &&
    w440.S3.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) &&
    w440.S3.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w440.S3.reg .rsp == some (.ptr 0 8) &&
    w440.S3.reg .r8 == some (.bin .add .W64 (.lit 16) (.reg .r8)) &&
    w440.S3.reg .r11 == some (.bin .sub .W64 (.reg .r11) (.reg .r9)) &&
    w440.S3.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w440.S3.reg .r15 == some (.load 1 0 8) &&
    loadSym w440.S3.mem 0 112 8 == .bin .add .W64 (.lit 512) (.load 0 112 8) &&
    loadSym w440.S3.mem 0 80 8 == .bin .add .W64 (.lit 256) (.load 0 80 8) &&
    loadSym w440.S3.mem 2 0 8 == .load 1 0 8 && writesWithin w440.S3 [(0, 80, 88), (0, 112, 120), (2, 0, 8)] &&
    w440.S3.regions == [392, 8, 8]) = true := by
  decide +kernel


theorem w86_syms : X86.Cfg.symsAt w86.S2 0 392 [(56, .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 1 8 8)
    (.bin .shl .W64 (.reg .rax) (.lit 6))) (.lit 64))) (.lit 64) (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64
    (.reg .rax) (.lit 6)))), (64, .bin .shl .W64 (.reg .rax) (.lit 6)), (96, .reg .rax), (224, .load 2 0 8),
    (248, .bin .add .W64 (.bin .shl .W64 (.reg .rax) (.lit 6)) (.load 0 152 8)), (104, .load 0 80 8)] = true := by
  decide +kernel

/-- The chunk count `w428` computes from the quotient and the remainder. -/
def qS : Sym := .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))

theorem w414_ww : writesWithin w414.S5 [] = true := by
  decide +kernel

theorem w428_ww : (writesWithin w428.S2 [] && keeps w428.S2 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r12, .r13]) = true := by
  decide +kernel

theorem w428_rax : w428.S2.reg .rax == some (.ite (.cmp .ult .W64 (.load 0 56 8) qS) (.load 0 56 8) qS) := by
  decide +kernel

/-- The state after the division. -/
theorem w414_div : ((divState .W64 .r9 w414.S5).isSome && (divState .W64 .r9 w414.S5).all fun S =>
    csOk S && writesWithin S [] && S.regions == [392, 16, 8] && S.reg .rsp == some (.ptr 0 8) &&
    S.reg .rax == some (.bin .udiv .W64 (.load 0 16 8) (.load 2 0 8)) &&
    S.reg .rdx == some (.bin .umod .W64 (.load 0 16 8) (.load 2 0 8)) && keeps S [.rcx, .rsi, .rdi, .r8, .r11] &&
    S.reg .r9 == some (.load 2 0 8) && S.reg .r10 == some (.load 1 0 8)) = true := by
  decide +kernel

end

end X86.Pilot.NC10StageWalks
