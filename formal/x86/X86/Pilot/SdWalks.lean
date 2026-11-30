module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Statement_statement_digest
public meta import X86.Code.F.Statement_statement_digest
public meta import X86.Sym

/-!
# The walks of `statement::statement_digest`

Drafted by `scripts/walkgen.py Statement_statement_digest --cuts 77,86,91`. Walk `wI` starts at directive `I`; the
loop's head (64) is a cut, and so are the copy (77), the exit (86) and the final hash (91), so that each walk's calls
return to one place. Region 0 is the stack: 288 bytes up to the return address's end, RSP at its offset in each walk
(`Z`, 280 bytes below the entry's RSP; the body's RSP at 16). `w77`: region 0 the 104 bytes below the header (the
header itself may be the pair read), region 1 the pair at R14.
-/

namespace X86.Pilot.SdWalks

open X86.Sym X86.Code.F.Statement_statement_digest

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := (init [288] [(.rsp, .ptr 0 280)]).withAlign 0 4
/-- Walk `w17` from directive 17, `movq 8(%rbp), %rsi`; regions 1 at `.reg .rbp`. -/
def S17 : SState := ((init [288, 24] [(.r14, .ptr 0 104), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbp) 1 0
/-- Walk `w25` from directive 25, `movq %rbx, %rdi`. -/
def S25 : SState := (init [288] [(.r12, .ptr 0 72), (.r14, .ptr 0 104), (.rbx, .ptr 0 136), (.rsp, .ptr 0
    16)]).withAlign 0 4
/-- Walk `w28` from directive 28, `movq 32(%rbp), %rsi`; regions 1 at `.reg .rbp`. -/
def S28 : SState := ((init [288, 48] [(.r12, .ptr 0 72), (.r14, .ptr 0 104), (.rbx, .ptr 0 136), (.rsp, .ptr 0
    16)]).withAlign 0 4).withAlias (.reg .rbp) 1 0
/-- Walk `w36` from directive 36, `movq %rbx, %rdi`. -/
def S36 : SState := (init [288] [(.r12, .ptr 0 72), (.r14, .ptr 0 104), (.rbx, .ptr 0 168), (.rsp, .ptr 0 16), (.rbp,
    .ptr 0 72)]).withAlign 0 4
/-- Walk `w39` from directive 39, `leaq 56(%rsp), %rbx`. -/
def S39 : SState := (init [288] [(.r12, .ptr 0 72), (.r14, .ptr 0 104), (.rbx, .ptr 0 168), (.rsp, .ptr 0 16), (.rbp,
    .ptr 0 72)]).withAlign 0 4
/-- Walk `w43` from directive 43, `leaq 184(%rsp), %rdi`. -/
def S43 : SState := (init [288] [(.r12, .ptr 0 72), (.r14, .ptr 0 104), (.rbx, .ptr 0 72), (.rsp, .ptr 0 16), (.rbp,
    .ptr 0 72)]).withAlign 0 4
/-- Walk `w46` from directive 46, `addq %r14, %r15`. -/
def S46 : SState := (init [288] [(.r12, .ptr 0 72), (.r14, .ptr 0 104), (.rbx, .ptr 0 72), (.rsp, .ptr 0 16), (.rbp,
    .ptr 0 72)]).withAlign 0 4
/-- Walk `w52` from directive 52, `movq (%r15), %rax`. -/
def S52 : SState := (init [288] [(.r12, .ptr 0 72), (.r14, .ptr 0 104), (.r15, .ptr 0 72), (.rbx, .ptr 0 72), (.rsp,
    .ptr 0 16), (.rbp, .ptr 0 72)]).withAlign 0 4
/-- Walk `w64` from the head: registers only. -/
def S64 : SState := (init [288] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 48)]).withAlign 0 4
/-- Walk `w77` from directive 77, the copy: region 0 the frame below the header, region 1 the pair at R14. -/
def S77 : SState := ((init [104, 16] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 48)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w86` from directive 86, `.LStatement_statement_digest_7:`. -/
def S86 : SState := (init [288] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 48)]).withAlign 0 4
/-- Walk `w84` from directive 84, `movq %r15, %r14`. -/
def S84 : SState := (init [288] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 48)]).withAlign 0 4
/-- Walk `w91` from directive 91, `.LStatement_statement_digest_9:`. -/
def S91 : SState := (init [288] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 48)]).withAlign 0 4
/-- Walk `w100` from directive 100, `movq 24(%rsp), %rdi`. -/
def S100 : SState := (init [288] [(.rbx, .ptr 0 72), (.rsp, .ptr 0 16), (.rbp, .ptr 0 48)]).withAlign 0 4
/-- Walk `w103` from directive 103, `testq %r15, %r15`. -/
def S103 : SState := (init [288] [(.rbx, .ptr 0 72), (.rsp, .ptr 0 16), (.rbp, .ptr 0 48)]).withAlign 0 4
/-- Walk `w107` from directive 107, `.LStatement_statement_digest_11:`. -/
def S107 : SState := (init [288] [(.rbx, .ptr 0 72), (.rsp, .ptr 0 16), (.rbp, .ptr 0 48)]).withAlign 0 4

sym_walk w0 := run code jumps [64] 0 S0
sym_walk w17 := run code jumps [64] 17 S17
sym_walk w25 := run code jumps [64] 25 S25
sym_walk w28 := run code jumps [64] 28 S28
sym_walk w36 := run code jumps [64] 36 S36
sym_walk w39 := run code jumps [64] 39 S39
sym_walk w43 := run code jumps [64] 43 S43
sym_walk w46 := run code jumps [64] 46 S46
sym_walk w52 := run code jumps [64] 52 S52
sym_walk w64 := run code jumps [64, 77, 86, 91] 64 S64
sym_walk w77 := run code jumps [64, 77, 86, 91] 77 S77
sym_walk w86 := run code jumps [64, 77, 86, 91] 86 S86
sym_walk w84 := run code jumps [64] 84 S84
sym_walk w91 := run code jumps [64] 91 S91
sym_walk w100 := run code jumps [64] 100 S100
sym_walk w103 := run code jumps [64] 103 S103
sym_walk w107 := run code jumps [64] 107 S107

theorem w0_ok : (keeps w0.S0 [.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12] &&
    w0.S0.reg .rsi == some (.bin .add .W64 (.lit 128) (.reg .rsi)) && w0.S0.reg .rdi == some (.ptr 0 104) &&
    w0.S0.reg .rbp == some (.reg .rdx) && w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r13 == some (.reg .rcx) &&
    w0.S0.reg .r14 == some (.ptr 0 104) && w0.S0.reg .r15 == some (.lit 128) &&
    loadSym w0.S0.mem 0 8 8 == .retAddr && loadSym w0.S0.mem 0 40 8 == .reg .rdi &&
    loadSym w0.S0.mem 0 24 8 == .reg .r8 && loadSym w0.S0.mem 0 232 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 240 8 == .reg .r12 && loadSym w0.S0.mem 0 248 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 256 8 == .reg .r14 && loadSym w0.S0.mem 0 264 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 272 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 8, 16), (0, 24, 32), (0, 40, 48), (0, 232, 280)] && w0.S0.regions == [288]) = true := by
  decide +kernel

/-- The entry walk leaves the return address. -/
theorem w0_ret : (loadSym w0.S0.mem 0 280 8 == .load 0 280 8) = true := by decide +kernel

theorem w17_ok : (keeps w17.S0 [.rax, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w17.S0.reg .rbx == some (.ptr 0 136) &&
    w17.S0.reg .rcx == some (.un .trunc .W32 (.label ".Lanon.d12256a0162cfca439d7922472b72cd2.1")) &&
    w17.S0.reg .rdx == some (.bin .shl .W64 (.load 1 16 8) (.lit 6)) && w17.S0.reg .rsi == some (.load 1 8 8) &&
    w17.S0.reg .rdi == some (.ptr 0 72) && w17.S0.reg .rsp == some (.ptr 0 8) &&
    w17.S0.reg .r12 == some (.ptr 0 72) && w17.S0.reg .r14 == some (.ptr 0 104) &&
    loadSym w17.S0.mem 0 8 8 == .retAddr && writesWithin w17.S0 [(0, 8, 16)] &&
    w17.S0.regions == [288, 24]) = true := by
  decide +kernel

theorem w25_ok : (keeps w25.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w25.S0.reg .rbx == some (.ptr 0 136) && w25.S0.reg .rsi == some (.ptr 0 72) &&
    w25.S0.reg .rdi == some (.ptr 0 136) && w25.S0.reg .rsp == some (.ptr 0 8) &&
    w25.S0.reg .r12 == some (.ptr 0 72) && w25.S0.reg .r14 == some (.ptr 0 104) &&
    loadSym w25.S0.mem 0 8 8 == .retAddr && writesWithin w25.S0 [(0, 8, 16)] && w25.S0.regions == [288]) = true := by
  decide +kernel

theorem w28_ok : (keeps w28.S0 [.rax, .r8, .r9, .r10, .r11, .r13, .r15] && w28.S0.reg .rbx == some (.ptr 0 168) &&
    w28.S0.reg .rcx == some (.un .trunc .W32 (.label ".Lanon.d12256a0162cfca439d7922472b72cd2.1")) &&
    w28.S0.reg .rdx == some (.bin .shl .W64 (.load 1 40 8) (.lit 6)) && w28.S0.reg .rsi == some (.load 1 32 8) &&
    w28.S0.reg .rdi == some (.ptr 0 72) && w28.S0.reg .rbp == some (.ptr 0 72) &&
    w28.S0.reg .rsp == some (.ptr 0 8) && w28.S0.reg .r12 == some (.ptr 0 72) &&
    w28.S0.reg .r14 == some (.ptr 0 104) && loadSym w28.S0.mem 0 8 8 == .retAddr &&
    writesWithin w28.S0 [(0, 8, 16)] && w28.S0.regions == [288, 48]) = true := by
  decide +kernel

theorem w36_ok : (keeps w36.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w36.S0.reg .rbx == some (.ptr 0 168) && w36.S0.reg .rsi == some (.ptr 0 72) &&
    w36.S0.reg .rdi == some (.ptr 0 168) && w36.S0.reg .rbp == some (.ptr 0 72) &&
    w36.S0.reg .rsp == some (.ptr 0 8) && w36.S0.reg .r12 == some (.ptr 0 72) &&
    w36.S0.reg .r14 == some (.ptr 0 104) && loadSym w36.S0.mem 0 8 8 == .retAddr &&
    writesWithin w36.S0 [(0, 8, 16)] && w36.S0.regions == [288]) = true := by
  decide +kernel

theorem w39_ok : (keeps w39.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w39.S0.reg .rbx == some (.ptr 0 72) && w39.S0.reg .rsi == some (.reg .r13) &&
    w39.S0.reg .rdi == some (.ptr 0 72) && w39.S0.reg .rbp == some (.ptr 0 72) &&
    w39.S0.reg .rsp == some (.ptr 0 8) && w39.S0.reg .r12 == some (.ptr 0 72) &&
    w39.S0.reg .r14 == some (.ptr 0 104) && loadSym w39.S0.mem 0 8 8 == .retAddr &&
    writesWithin w39.S0 [(0, 8, 16)] && w39.S0.regions == [288]) = true := by
  decide +kernel

theorem w43_ok : (keeps w43.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w43.S0.reg .rbx == some (.ptr 0 72) && w43.S0.reg .rsi == some (.ptr 0 72) &&
    w43.S0.reg .rdi == some (.ptr 0 200) && w43.S0.reg .rbp == some (.ptr 0 72) &&
    w43.S0.reg .rsp == some (.ptr 0 8) && w43.S0.reg .r12 == some (.ptr 0 72) &&
    w43.S0.reg .r14 == some (.ptr 0 104) && loadSym w43.S0.mem 0 8 8 == .retAddr &&
    writesWithin w43.S0 [(0, 8, 16)] && w43.S0.regions == [288]) = true := by
  decide +kernel

theorem w46_ok : (keeps w46.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] && w46.S0.reg .rbx == some (.ptr 0 72) &&
    w46.S0.reg .rsi == some (.load 0 24 8) && w46.S0.reg .rdi == some (.ptr 0 72) &&
    w46.S0.reg .rbp == some (.ptr 0 72) && w46.S0.reg .rsp == some (.ptr 0 8) &&
    w46.S0.reg .r12 == some (.ptr 0 72) && w46.S0.reg .r13 == some (.bin .add .W64 (.ptr 0 104) (.reg .r15)) &&
    w46.S0.reg .r14 == some (.ptr 0 104) && w46.S0.reg .r15 == some (.ptr 0 72) &&
    loadSym w46.S0.mem 0 8 8 == .retAddr && writesWithin w46.S0 [(0, 8, 16)] && w46.S0.regions == [288]) = true := by
  decide +kernel

theorem w52_ok : (keeps w52.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13] &&
    w52.S0.reg .rax == some (.lit 0) &&
    w52.S0.reg .rbx == some (.bin .add .W64 (.load 0 80 8) (.bin .shl .W64 (.load 0 88 8) (.lit 4))) &&
    w52.S0.reg .rbp == some (.ptr 0 48) && w52.S0.reg .rsp == some (.ptr 0 16) &&
    w52.S0.reg .r12 == some (.load 0 80 8) && w52.S0.reg .r14 == some (.ptr 0 104) &&
    w52.S0.reg .r15 == some (.ptr 0 72) && loadSym w52.S0.mem 0 32 8 == .load 0 80 8 &&
    loadSym w52.S0.mem 0 88 8 == .lit 0 && loadSym w52.S0.mem 0 80 8 == .lit 1 &&
    loadSym w52.S0.mem 0 72 8 == .lit 0 && loadSym w52.S0.mem 0 24 8 == .load 0 72 8 &&
    writesWithin w52.S0 [(0, 24, 40), (0, 72, 96)] && w52.S0.regions == [288]) = true := by
  decide +kernel

theorem w64_ok : (keeps w64.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w64.S0.reg .rbp == some (.ptr 0 48) && w64.S0.reg .rsp == some (.ptr 0 16) && w64.S0.mem == [] &&
    w64.S0.regions == [288] && keeps w64.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13] &&
    w64.S1.reg .rbp == some (.ptr 0 48) && w64.S1.reg .rsp == some (.ptr 0 16) &&
    w64.S1.reg .r12 == some (.bin .add .W64 (.lit 16) (.reg .r12)) && w64.S1.reg .r14 == some (.reg .r12) &&
    w64.S1.reg .r15 == some (.lit 0) && w64.S1.mem == [] && w64.S1.regions == [288] &&
    keeps w64.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w64.S2.reg .rbp == some (.ptr 0 48) && w64.S2.reg .rsp == some (.ptr 0 16) &&
    w64.S2.reg .r15 == some (.bin .add .W64 (.reg .r14) (.lit 16)) && w64.S2.mem == [] &&
    w64.S2.regions == [288]) = true := by
  decide +kernel

theorem w77_ok : (keeps w77.S0 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w77.S0.reg .rdx == some (.ptr 0 64) && w77.S0.reg .rsi == some (.ptr 0 48) &&
    w77.S0.reg .rdi == some (.ptr 0 72) && w77.S0.reg .rbp == some (.ptr 0 48) &&
    w77.S0.reg .rsp == some (.ptr 0 8) && loadSym w77.S0.mem 0 8 8 == .retAddr &&
    loadSym w77.S0.mem 0 56 8 == .load 1 8 8 && loadSym w77.S0.mem 0 48 8 == .load 1 0 8 &&
    writesWithin w77.S0 [(0, 8, 16), (0, 48, 64)] && w77.S0.regions == [104, 16]) = true := by
  decide +kernel

theorem w86_ok : (keeps w86.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w86.S0.reg .rbp == some (.ptr 0 48) && w86.S0.reg .rsp == some (.ptr 0 16) && w86.S0.mem == [] &&
    w86.S0.regions == [288] &&
    keeps w86.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w86.S1.reg .rdi == some (.load 0 32 8) && w86.S1.reg .rbp == some (.ptr 0 48) &&
    w86.S1.reg .rsp == some (.ptr 0 8) && loadSym w86.S1.mem 0 8 8 == .retAddr && writesWithin w86.S1 [(0, 8, 16)] &&
    w86.S1.regions == [288]) = true := by
  decide +kernel

theorem w84_ok : (keeps w84.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w84.S0.reg .rbp == some (.ptr 0 48) && w84.S0.reg .rsp == some (.ptr 0 16) &&
    w84.S0.reg .r14 == some (.reg .r15) && w84.S0.mem == [] && w84.S0.regions == [288]) = true := by
  decide +kernel

theorem w91_ok : (keeps w91.S0 [.rax, .r8, .r9, .r10, .r11, .r12, .r13] && w91.S0.reg .rbx == some (.ptr 0 72) &&
    w91.S0.reg .rcx == some (.un .trunc .W32 (.label ".Lanon.d12256a0162cfca439d7922472b72cd2.1")) &&
    w91.S0.reg .rdx == some (.load 0 88 8) && w91.S0.reg .rsi == some (.load 0 80 8) &&
    w91.S0.reg .rdi == some (.ptr 0 72) && w91.S0.reg .rbp == some (.ptr 0 48) &&
    w91.S0.reg .rsp == some (.ptr 0 8) && w91.S0.reg .r14 == some (.load 0 80 8) &&
    w91.S0.reg .r15 == some (.load 0 72 8) && loadSym w91.S0.mem 0 8 8 == .retAddr &&
    writesWithin w91.S0 [(0, 8, 16)] && w91.S0.regions == [288]) = true := by
  decide +kernel

theorem w100_ok : (keeps w100.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w100.S0.reg .rbx == some (.ptr 0 72) && w100.S0.reg .rsi == some (.ptr 0 72) &&
    w100.S0.reg .rdi == some (.load 0 40 8) && w100.S0.reg .rbp == some (.ptr 0 48) &&
    w100.S0.reg .rsp == some (.ptr 0 8) && loadSym w100.S0.mem 0 8 8 == .retAddr &&
    writesWithin w100.S0 [(0, 8, 16)] && w100.S0.regions == [288]) = true := by
  decide +kernel

theorem w103_ok : (keeps w103.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w103.S0.reg .rbx == some (.load 0 232 8) && w103.S0.reg .rbp == some (.load 0 272 8) &&
    w103.S0.reg .rsp == some (.ptr 0 288) && w103.S0.reg .r12 == some (.load 0 240 8) &&
    w103.S0.reg .r13 == some (.load 0 248 8) && w103.S0.reg .r14 == some (.load 0 256 8) &&
    w103.S0.reg .r15 == some (.load 0 264 8) && w103.S0.mem == [] && w103.S0.regions == [288] &&
    keeps w103.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w103.S1.reg .rbx == some (.ptr 0 72) && w103.S1.reg .rdi == some (.reg .r14) &&
    w103.S1.reg .rbp == some (.ptr 0 48) && w103.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w103.S1.mem 0 8 8 == .retAddr && writesWithin w103.S1 [(0, 8, 16)] &&
    w103.S1.regions == [288]) = true := by
  decide +kernel

theorem w107_ok : (keeps w107.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w107.S0.reg .rbx == some (.load 0 232 8) && w107.S0.reg .rbp == some (.load 0 272 8) &&
    w107.S0.reg .rsp == some (.ptr 0 288) && w107.S0.reg .r12 == some (.load 0 240 8) &&
    w107.S0.reg .r13 == some (.load 0 248 8) && w107.S0.reg .r14 == some (.load 0 256 8) &&
    w107.S0.reg .r15 == some (.load 0 264 8) && w107.S0.mem == [] && w107.S0.regions == [288]) = true := by
  decide +kernel

/-- The exit's pops. -/
theorem w107_pops : popsOk w107.S0 0 [(.rbx, 232), (.r12, 240), (.r13, 248), (.r14, 256), (.r15, 264), (.rbp, 272)] =
    true := by
  decide +kernel

end

end X86.Pilot.SdWalks
