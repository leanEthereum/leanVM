module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Execute_put_witness
public meta import X86.Code.F.Execute_put_witness
public meta import X86.Sym

/-!
# `cpu::execute::put_witness`: the walks

Written by `scripts/walkgen.py Execute_put_witness --cuts 42,80`. Walk `wI` starts at directive `I`; the cuts are
the search's two loop heads (22, 27), the match (42), the `put` loop's head (65) and the misfit path (80), which the
precondition excludes (its walks are left out). Region 0 is the stack: 136 bytes up to the return address's end
(`put`'s return slot at 0, the pushes at 80..128), RSP at its offset in each walk.
-/

namespace X86.Pilot.PWitWalks

open X86.Sym X86.Code.F.Execute_put_witness

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rsi`. -/
def S0 : SState := (init [136, 40] [(.rsp, .ptr 0 128)]).withAlias (.reg .rsi) 1 0
/-- Walk `w22` from directive 22, `.LExecute_put_witness_6:`; regions 1 at `.reg .rcx`. -/
def S22 : SState := (init [136, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rcx) 1 0
/-- Walk `w27` from directive 27, `.LExecute_put_witness_8:`; regions 1 at `.bin .add .W64 (.reg .rdx) (.reg
.rsi)`, 2 at `.bin .add .W64 (.reg .r15) (.reg .rsi)`. -/
def S27 : SState := ((init [136, 1, 1] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rdx) (.reg .rsi)) 1
    0).withAlias (.bin .add .W64 (.reg .r15) (.reg .rsi)) 2 0
/-- Walk `w42` from directive 42, `.LExecute_put_witness_19:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64
(.load 1 8 8) (.bin .mul .W64 (.reg .rbp) (.lit 8))`, 3 at `.bin .add .W64 (.reg .r8) (.bin .shl .W64 (.bin
.add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) (.lit 4))`, 4 at `.bin .add .W64 (.load 3 32 8)
(.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.load 2 0 8) (.lit 2))) (.lit 3))`. -/
def S42 : SState := ((((init [136, 24, 8, 48, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.bin .add
    .W64 (.load 1 8 8) (.bin .mul .W64 (.reg .rbp) (.lit 8))) 2 0).withAlias (.bin .add .W64 (.reg .r8) (.bin .shl
    .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) (.lit 4))) 3 0).withAlias (.bin .add .W64
    (.load 3 32 8) (.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.load 2 0 8) (.lit 2))) (.lit 3))) 4
    0
/-- Walk `w65` from directive 65, `.LExecute_put_witness_23:`; regions 1 at `.reg .rcx`. -/
def S65 : SState := (init [136, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rcx) 1 0
/-- Walk `w74` from directive 74, `addq $-16, %r14`. -/
def S74 : SState := init [136] [(.rsp, .ptr 0 8)]
sym_walk w0 := run code jumps [22, 27, 42, 65, 80] 0 S0
sym_walk w22 := run code jumps [22, 27, 42, 65, 80] 22 S22
sym_walk w27 := run code jumps [22, 27, 42, 65, 80] 27 S27
/-- Walk `w27e` from directive 27 with no alias: the comparison's end (`j` = the name's length), where no byte is
read. -/
def S27e : SState := init [136] [(.rsp, .ptr 0 8)]
sym_walk w27e := run code jumps [22, 27, 42, 65, 80] 27 S27e
sym_walk w42 := run code jumps [22, 27, 42, 65, 80] 42 S42
sym_walk w65 := run code jumps [22, 27, 42, 65, 80] 65 S65
/-- Walk `w65e` from directive 65 with no alias: the loop's end, where no value is read. -/
def S65e : SState := init [136] [(.rsp, .ptr 0 8)]
sym_walk w65e := run code jumps [22, 27, 42, 65, 80] 65 S65e
sym_walk w74 := run code jumps [22, 27, 42, 65, 80] 74 S74
theorem w0_ok : (keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r9, .r13] && w0.S0.reg .rbx == some (.reg .rcx) &&
    w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r8 == some (.load 1 24 8) &&
    w0.S0.reg .r10 == some (.load 1 32 8) && w0.S0.reg .r11 == some (.lit 0) &&
    w0.S0.reg .r12 == some (.un .trunc .W32 (.reg .r8)) && w0.S0.reg .r14 == some (.reg .rsi) &&
    w0.S0.reg .r15 == some (.reg .rdx) && loadSym w0.S0.mem 0 80 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 88 8 == .reg .r12 && loadSym w0.S0.mem 0 96 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 104 8 == .reg .r14 && loadSym w0.S0.mem 0 112 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 120 8 == .reg .rbp && writesWithin w0.S0 [(0, 80, 128)] && w0.S0.regions == [136, 40] &&
    keeps w0.S1 [.rdx, .rsi, .rdi, .r9, .r11] &&
w0.S1.reg .rax == some (.bin .add .W64 (.load 1 24 8) (.bin .shl .W64 (.bin .add .W64 (.load 1 32 8) (.bin .mul .W64
      (.load 1 32 8) (.lit 2))) (.lit 4))) && w0.S1.reg .rbx == some (.reg .rcx) &&
    w0.S1.reg .rcx == some (.load 1 24 8) && w0.S1.reg .rbp == some (.lit 0) && w0.S1.reg .rsp == some (.ptr 0 8) &&
    w0.S1.reg .r8 == some (.load 1 24 8) && w0.S1.reg .r10 == some (.load 1 32 8) &&
    w0.S1.reg .r12 == some (.un .trunc .W32 (.reg .r8)) && w0.S1.reg .r13 == some (.reg .rdi) &&
    w0.S1.reg .r14 == some (.reg .rsi) && w0.S1.reg .r15 == some (.reg .rdx) &&
    loadSym w0.S1.mem 0 80 8 == .reg .rbx && loadSym w0.S1.mem 0 88 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 96 8 == .reg .r13 && loadSym w0.S1.mem 0 104 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 112 8 == .reg .r15 && loadSym w0.S1.mem 0 120 8 == .reg .rbp &&
    writesWithin w0.S1 [(0, 80, 128)] && w0.S1.regions == [136, 40]) = true := by
  decide +kernel

theorem w22_ok : (keeps w22.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w22.S0.reg .rcx == some (.bin .add .W64 (.lit 48) (.reg .rcx)) &&
    w22.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w22.S0.reg .rsp == some (.ptr 0 8) &&
    w22.S0.mem == [] && w22.S0.regions == [136, 24] &&
    keeps w22.S1 [.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r12, .r13, .r14, .r15] &&
    w22.S1.reg .rcx == some (.bin .add .W64 (.lit 48) (.reg .rcx)) &&
    w22.S1.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w22.S1.reg .rsp == some (.ptr 0 8) &&
    w22.S1.reg .r11 == some (.lit 0) && w22.S1.mem == [] && w22.S1.regions == [136, 24] && csOk w22.S2 &&
    keeps w22.S2 [.rax, .rcx, .rdi, .r8, .r9, .r10, .r11] && w22.S2.reg .rdx == some (.load 1 8 8) &&
    w22.S2.reg .rsi == some (.lit 0) && w22.S2.reg .rsp == some (.ptr 0 8) && w22.S2.mem == [] &&
    w22.S2.regions == [136, 24]) = true := by
  decide +kernel

theorem w27_ok : (csOk w27.S0 && keeps w27.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w27.S0.reg .rsp == some (.ptr 0 8) && w27.S0.mem == [] && w27.S0.regions == [136, 1, 1] && csOk w27.S1 &&
    keeps w27.S1 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w27.S1.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    w27.S1.reg .rdi == some (.bin .merge .W8 (.reg .rdi) (.un .trunc .W8 (.load 1 0 1))) &&
    w27.S1.reg .rsp == some (.ptr 0 8) && w27.S1.mem == [] && w27.S1.regions == [136, 1, 1] &&
    keeps w27.S2 [.rax, .rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w27.S2.reg .rcx == some (.bin .add .W64 (.lit 48) (.reg .rcx)) &&
    w27.S2.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    w27.S2.reg .rdi == some (.bin .merge .W8 (.reg .rdi) (.un .trunc .W8 (.load 1 0 1))) &&
    w27.S2.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w27.S2.reg .rsp == some (.ptr 0 8) &&
    w27.S2.mem == [] && w27.S2.regions == [136, 1, 1] &&
    keeps w27.S3 [.rax, .rbx, .rdx, .r8, .r9, .r10, .r12, .r13, .r14, .r15] &&
    w27.S3.reg .rcx == some (.bin .add .W64 (.lit 48) (.reg .rcx)) &&
    w27.S3.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    w27.S3.reg .rdi == some (.bin .merge .W8 (.reg .rdi) (.un .trunc .W8 (.load 1 0 1))) &&
    w27.S3.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w27.S3.reg .rsp == some (.ptr 0 8) &&
    w27.S3.reg .r11 == some (.lit 0) && w27.S3.mem == [] && w27.S3.regions == [136, 1, 1]) = true := by
  decide +kernel

theorem w42_ok : (csOk w42.S0 && keeps w42.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w42.S0.reg .rsp == some (.ptr 0 8) && w42.S0.mem == [] && w42.S0.regions == [136, 24, 8, 48, 24] &&
    csOk w42.S1 && keeps w42.S1 [.rdx, .rdi, .r8, .r9, .r10] && w42.S1.reg .rax == some (.load 1 8 8) &&
    w42.S1.reg .rcx == some (.load 2 0 8) &&
w42.S1.reg .rsi == some (.bin .shl .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) (.lit 4))
      && w42.S1.reg .rsp == some (.ptr 0 8) && w42.S1.reg .r11 == some (.bin .merge .W8 (.reg .r11) (.lit 1)) &&
    w42.S1.mem == [] && w42.S1.regions == [136, 24, 8, 48, 24] && csOk w42.S2 &&
    keeps w42.S2 [.rdi, .r8, .r9, .r10] && w42.S2.reg .rax == some (.load 1 8 8) &&
    w42.S2.reg .rcx == some (.load 2 0 8) &&
w42.S2.reg .rdx == some (.bin .add .W64 (.load 3 32 8) (.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64
      (.load 2 0 8) (.lit 2))) (.lit 3))) && w42.S2.reg .rsi == some (.un .trunc .W32 (.reg .r9)) &&
    w42.S2.reg .rsp == some (.ptr 0 8) && w42.S2.reg .r11 == some (.bin .merge .W8 (.reg .r11) (.lit 1)) &&
    w42.S2.mem == [] && w42.S2.regions == [136, 24, 8, 48, 24] &&
    keeps w42.S3 [.rdi, .rbp, .r8, .r9, .r10, .r12, .r13, .r15] && w42.S3.reg .rax == some (.load 1 8 8) &&
    w42.S3.reg .rbx == some (.lit 0) && w42.S3.reg .rcx == some (.load 4 8 8) &&
w42.S3.reg .rdx == some (.bin .add .W64 (.load 3 32 8) (.bin .shl .W64 (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64
      (.load 2 0 8) (.lit 2))) (.lit 3))) && w42.S3.reg .rsi == some (.un .trunc .W32 (.reg .r9)) &&
    w42.S3.reg .rsp == some (.ptr 0 8) && w42.S3.reg .r11 == some (.bin .merge .W8 (.reg .r11) (.lit 1)) &&
    w42.S3.reg .r14 == some (.bin .shl .W64 (.load 4 16 8) (.lit 4)) &&
    loadSym w42.S3.mem 2 0 8 == .bin .add .W64 (.load 2 0 8) (.lit 1) && writesWithin w42.S3 [(2, 0, 8)] &&
    w42.S3.regions == [136, 24, 8, 48, 24]) = true := by
  decide +kernel

theorem w65_ok : (keeps w65.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w65.S0.reg .rax == some (.reg .rbx) && w65.S0.reg .rbx == some (.load 0 80 8) &&
    w65.S0.reg .rbp == some (.load 0 120 8) && w65.S0.reg .rsp == some (.ptr 0 136) &&
    w65.S0.reg .r12 == some (.load 0 88 8) && w65.S0.reg .r13 == some (.load 0 96 8) &&
    w65.S0.reg .r14 == some (.load 0 104 8) && w65.S0.reg .r15 == some (.load 0 112 8) && w65.S0.mem == [] &&
    w65.S0.regions == [136, 16] && keeps w65.S1 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w65.S1.reg .rcx == some (.load 1 8 8) && w65.S1.reg .rdx == some (.load 1 0 8) &&
    w65.S1.reg .rsi == some (.un .trunc .W32 (.reg .r12)) && w65.S1.reg .rdi == some (.reg .r13) &&
    w65.S1.reg .rsp == some (.ptr 0 0) && w65.S1.reg .r15 == some (.bin .add .W64 (.reg .rcx) (.lit 16)) &&
    loadSym w65.S1.mem 0 0 8 == .retAddr && writesWithin w65.S1 [(0, 0, 8)] &&
    w65.S1.regions == [136, 16]) = true := by
  decide +kernel

theorem w74_ok : (keeps w74.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w74.S0.reg .rcx == some (.reg .r15) && w74.S0.reg .rsp == some (.ptr 0 8) &&
    w74.S0.reg .r12 == some (.bin .add .W32 (.reg .r12) (.lit 1)) &&
    w74.S0.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551600) (.reg .r14)) && w74.S0.mem == [] &&
    w74.S0.regions == [136] && keeps w74.S1 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w74.S1.reg .rbx == some (.load 0 80 8) && w74.S1.reg .rcx == some (.reg .r15) &&
    w74.S1.reg .rbp == some (.load 0 120 8) && w74.S1.reg .rsp == some (.ptr 0 136) &&
    w74.S1.reg .r12 == some (.load 0 88 8) && w74.S1.reg .r13 == some (.load 0 96 8) &&
    w74.S1.reg .r14 == some (.load 0 104 8) && w74.S1.reg .r15 == some (.load 0 112 8) && w74.S1.mem == [] &&
    w74.S1.regions == [136]) = true := by
  decide +kernel

theorem w27e_ok : (keeps w27e.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] && w27e.S0.reg .rsp == some (.ptr 0 8) && w27e.S0.mem == []) = true := by
  decide +kernel

theorem w65e_ok : (keeps w65e.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w65e.S0.reg .rax == some (.reg .rbx) && w65e.S0.reg .rsp == some (.ptr 0 136) && w65e.S0.mem == []) = true := by
  decide +kernel

/-- The pops of every return. -/
def pops : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r13, 96), (.r14, 104), (.r15, 112), (.rbp, 120)]

theorem rets_ok : (popsOk w65.S0 0 pops && popsOk w74.S1 0 pops && popsOk w65e.S0 0 pops) = true := by
  decide +kernel

end

end X86.Pilot.PWitWalks
