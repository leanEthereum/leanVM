module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_7
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s output, round, θ setup, latch, free and task-end walks, their leaves decided

`NC7Walks`' walks of these directives again (a walk state of another module does not unfold), each leaf state's
registers (changed, then kept) and writes decided. Trap leaves (`ud2`) have no facts.
-/

namespace X86.Pilot.NC7Facts3

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

@[expose] public section

sym_walk yO := run code jumps [274, 314] 238 SF
sym_walk yO2 := run code jumps [314] 285 SF
sym_walk yH := run code jumps [306, 533] 314 SF
sym_walk yC0 := run code jumps [327] 324 SS
sym_walk yD0 := run code jumps [366] 361 SD0
sym_walk yN := run code jumps [314] 306 SF
sym_walk yF2 := run code jumps [] 42 SF
sym_walk yG := run code jumps [58, 593] 44 SO
sym_walk yU0 := run code jumps [551] 548 SF
sym_walk yU1 := run code jumps [556] 551 SF
sym_walk yU2 := run code jumps [] 556 (SCol .rbx)
sym_walk yU4 := run code jumps [306, 551, 556] 578 SF

/-- leaf 1: call calloc (back at 285). -/
theorem yO_1 : (yO.S1.reg .rax == some (.lit 0) && yO.S1.reg .rbx == some (.lit 0) &&
    yO.S1.reg .rcx == some (.lit 0) && yO.S1.reg .rsi == some (.lit 1) && yO.S1.reg .rdi == some (.lit 0) &&
    yO.S1.reg .rbp == some (.ptr 0 21216) && yO.S1.reg .rsp == some (.ptr 0 0) &&
    yO.S1.reg .r12 == some (.load 0 72 8) && yO.S1.reg .r15 == some (.lit 14757395258967641293) &&
    [Reg64.rdx, .r8, .r9, .r10, .r11, .r13, .r14].all (fun q => yO.S1.reg q == some (.reg q)) &&
    loadSym yO.S1.mem 0 0 8 == .retAddr && loadSym yO.S1.mem 0 64 8 == .bin .sub .W64 (.lit 24) (.load 0 112 8) &&
    loadSym yO.S1.mem 0 32 8 == .lit 0 && writesWithin yO.S1 [(0, 0, 8), (0, 32, 40), (0, 64, 72)] &&
    yO.S1.regions == [41720]) = true := by
  decide +kernel

/-- leaf 2: at 274. -/
theorem yO_2 : (yO.S2.reg .rax == some (.lit 24) && yO.S2.reg .rbx == some (.lit 0) &&
    yO.S2.reg .rcx == some (.load 0 112 8) && yO.S2.reg .rdx == some (.lit 0) &&
    yO.S2.reg .rbp == some (.ptr 0 21216) && yO.S2.reg .rsp == some (.ptr 0 8) &&
    yO.S2.reg .r12 == some (.load 0 72 8) && yO.S2.reg .r15 == some (.lit 14757395258967641293) &&
    [Reg64.rsi, .rdi, .r8, .r9, .r10, .r11, .r13].all (fun q => yO.S2.reg q == some (.reg q)) &&
    [Reg64.r14].all (fun q => yO.S2.reg q == some (.reg q)) &&
    loadSym yO.S2.mem 0 64 8 == .bin .sub .W64 (.lit 24) (.load 0 112 8) && writesWithin yO.S2 [(0, 64, 72)] &&
    yO.S2.regions == [41720]) = true := by
  decide +kernel

/-- leaf 3: at 314. -/
theorem yO_3 : (yO.S3.reg .rax == some (.bin .add .W64 (.load 0 72 8) (.lit 32)) && yO.S3.reg .rbx == some (.lit 0) &&
    yO.S3.reg .rcx == some (.load 0 112 8) && yO.S3.reg .rbp == some (.ptr 0 21216) &&
    yO.S3.reg .rsp == some (.ptr 0 8) && yO.S3.reg .r10 == some (.lit 0) && yO.S3.reg .r12 == some (.load 0 72 8) &&
    yO.S3.reg .r14 == some (.lit 0) && yO.S3.reg .r15 == some (.lit 14757395258967641293) &&
    [Reg64.rdx, .rsi, .rdi, .r8, .r9, .r11, .r13].all (fun q => yO.S3.reg q == some (.reg q)) &&
    loadSym yO.S3.mem 0 176 8 == .bin .add .W64 (.load 0 72 8) (.lit 32) &&
    loadSym yO.S3.mem 0 88 8 == .bin .add .W64 (.load 0 72 8) (.lit 20512) &&
    loadSym yO.S3.mem 0 160 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) && loadSym yO.S3.mem 0 24 8 == .lit 8 &&
    loadSym yO.S3.mem 0 64 8 == .bin .sub .W64 (.lit 24) (.load 0 112 8) && loadSym yO.S3.mem 0 32 8 == .lit 0 &&
    writesWithin yO.S3 [(0, 24, 40), (0, 64, 72), (0, 88, 96), (0, 160, 168), (0, 176, 184)] &&
    yO.S3.regions == [41720]) = true := by
  decide +kernel

/-- leaf 4: call calloc (back at 285). -/
theorem yO_4 : (yO.S4.reg .rax == some (.lit 307200) && yO.S4.reg .rbx == some (.lit 0) &&
    yO.S4.reg .rsi == some (.lit 1) && yO.S4.reg .rdi == some (.lit 2457600) &&
    yO.S4.reg .rbp == some (.ptr 0 21216) && yO.S4.reg .rsp == some (.ptr 0 0) &&
    yO.S4.reg .r12 == some (.load 0 72 8) && yO.S4.reg .r15 == some (.lit 14757395258967641293) &&
    [Reg64.rcx, .rdx, .r8, .r9, .r10, .r11, .r13].all (fun q => yO.S4.reg q == some (.reg q)) &&
    [Reg64.r14].all (fun q => yO.S4.reg q == some (.reg q)) && loadSym yO.S4.mem 0 0 8 == .retAddr &&
    loadSym yO.S4.mem 0 32 8 == .lit 307200 && loadSym yO.S4.mem 0 64 8 == .lit 24 &&
    writesWithin yO.S4 [(0, 0, 8), (0, 32, 40), (0, 64, 72)] && yO.S4.regions == [41720]) = true := by
  decide +kernel

/-- leaf 1: at 314. -/
theorem yO2_1 : (yO2.S1.reg .rax == some (.bin .add .W64 (.reg .r12) (.lit 32)) &&
    yO2.S1.reg .rsp == some (.ptr 0 8) && yO2.S1.reg .r10 == some (.lit 0) && yO2.S1.reg .r14 == some (.lit 0) &&
    [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8].all (fun q => yO2.S1.reg q == some (.reg q)) &&
    [Reg64.r9, .r11, .r12, .r13, .r15].all (fun q => yO2.S1.reg q == some (.reg q)) &&
    loadSym yO2.S1.mem 0 176 8 == .bin .add .W64 (.reg .r12) (.lit 32) &&
    loadSym yO2.S1.mem 0 88 8 == .bin .add .W64 (.reg .r12) (.lit 20512) &&
    loadSym yO2.S1.mem 0 160 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) && loadSym yO2.S1.mem 0 24 8 == .reg .rax &&
    writesWithin yO2.S1 [(0, 24, 32), (0, 88, 96), (0, 160, 168), (0, 176, 184)] &&
    yO2.S1.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 306; leaf 1: at 533. -/
theorem yH_0 : (yH.S0.reg .rax == some (.bin .add .W64 (.reg .r10) (.lit 1)) && yH.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8].all (fun q => yH.S0.reg q == some (.reg q)) &&
    [Reg64.r9, .r10, .r11, .r12, .r13, .r14, .r15].all (fun q => yH.S0.reg q == some (.reg q)) &&
    loadSym yH.S0.mem 0 80 8 == .reg .r10 && loadSym yH.S0.mem 0 96 8 == .bin .add .W64 (.reg .r10) (.lit 1) &&
    writesWithin yH.S0 [(0, 80, 88), (0, 96, 104)] && yH.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 2: call memset (back at 324). -/
theorem yH_1 : (yH.S1.reg .rax == some (.bin .add .W64 (.reg .r10) (.lit 1)) && yH.S1.reg .rdx == some (.lit 20480) &&
    yH.S1.reg .rsi == some (.lit 0) && yH.S1.reg .rdi == some (.ptr 0 704) && yH.S1.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11].all (fun q => yH.S1.reg q == some (.reg q)) &&
    [Reg64.r12, .r13, .r14, .r15].all (fun q => yH.S1.reg q == some (.reg q)) && loadSym yH.S1.mem 0 0 8 == .retAddr &&
    loadSym yH.S1.mem 0 80 8 == .reg .r10 && loadSym yH.S1.mem 0 96 8 == .bin .add .W64 (.reg .r10) (.lit 1) &&
    writesWithin yH.S1 [(0, 0, 8), (0, 80, 88), (0, 96, 104)] && yH.S1.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 327. -/
theorem yC0_0 : (yC0.S0.reg .rax == some (.load 0 88 8) && yC0.S0.reg .rcx == some (.lit 0) &&
    yC0.S0.reg .rsp == some (.ptr 0 8) && yC0.S0.reg .r12 == some (.ptr 1 0) &&
    [Reg64.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9].all (fun q => yC0.S0.reg q == some (.reg q)) &&
    [Reg64.r10, .r11, .r13, .r14, .r15].all (fun q => yC0.S0.reg q == some (.reg q)) && yC0.S0.mem == [] &&
    yC0.S0.regions == [41720, 102400]) = true := by
  decide +kernel

/-- leaf 0: at 366. -/
theorem yD0_0 : (yD0.S0.reg .rax == some (.ptr 0 17088) && yD0.S0.reg .rbx == some (.lit 0) &&
    yD0.S0.reg .rcx == some (.ptr 0 21216) && yD0.S0.reg .rdx == some (.lit 4) && yD0.S0.reg .rsi == some (.lit 0) &&
    yD0.S0.reg .rbp == some (.ptr 0 21216) && yD0.S0.reg .rsp == some (.ptr 0 8) &&
    yD0.S0.reg .r15 == some (.lit 14757395258967641293) &&
    [Reg64.rdi, .r8, .r9, .r10, .r11, .r12, .r13].all (fun q => yD0.S0.reg q == some (.reg q)) &&
    [Reg64.r14].all (fun q => yD0.S0.reg q == some (.reg q)) && yD0.S0.mem == [] &&
    yD0.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: call free (back at 42). -/
theorem yN_0 : (yN.S0.reg .rax == some (.load 0 48 8) &&
    yN.S0.reg .rbx == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.load 0 48 8) (.lit 2))) &&
    yN.S0.reg .rdi == some (.load 0 40 8) && yN.S0.reg .rsp == some (.ptr 0 0) &&
    yN.S0.reg .r10 == some (.load 0 96 8) && yN.S0.reg .r12 == some (.load 0 72 8) &&
    yN.S0.reg .r15 == some (.lit 14757395258967641293) &&
    [Reg64.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r11].all (fun q => yN.S0.reg q == some (.reg q)) &&
    [Reg64.r13, .r14].all (fun q => yN.S0.reg q == some (.reg q)) && loadSym yN.S0.mem 0 0 8 == .retAddr &&
    writesWithin yN.S0 [(0, 0, 8)] && yN.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 1: at 314. -/
theorem yN_1 : (yN.S1.reg .rax == some (.load 0 80 8) && yN.S1.reg .rbx == some (.lit 0) &&
    yN.S1.reg .rsp == some (.ptr 0 8) && yN.S1.reg .r10 == some (.load 0 96 8) &&
    yN.S1.reg .r12 == some (.load 0 72 8) && yN.S1.reg .r15 == some (.lit 14757395258967641293) &&
    [Reg64.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9].all (fun q => yN.S1.reg q == some (.reg q)) &&
    [Reg64.r11, .r13, .r14].all (fun q => yN.S1.reg q == some (.reg q)) && yN.S1.mem == [] &&
    yN.S1.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: call free (back at 44). -/
theorem yF2_0 : (yF2.S0.reg .rdi == some (.reg .r12) && yF2.S0.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8].all (fun q => yF2.S0.reg q == some (.reg q)) &&
    [Reg64.r9, .r10, .r11, .r12, .r13, .r14, .r15].all (fun q => yF2.S0.reg q == some (.reg q)) &&
    loadSym yF2.S0.mem 0 0 8 == .retAddr && writesWithin yF2.S0 [(0, 0, 8)] &&
    yF2.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 593; leaf 1: at 58. -/
theorem yG_0 : (yG.S0.reg .rax == some (.load 0 120 8) &&
    yG.S0.reg .rbx == some (.bin .add .W64 (.lit 4096) (.load 0 168 8)) && yG.S0.reg .rcx == some (.load 0 160 8) &&
    yG.S0.reg .rdx == some (.load 0 24 8) && yG.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11].all (fun q => yG.S0.reg q == some (.reg q)) &&
    [Reg64.r12, .r13, .r14, .r15].all (fun q => yG.S0.reg q == some (.reg q)) &&
    loadSym yG.S0.mem 0 104 8 == .bin .add .W64 (.lit 102400) (.load 0 104 8) &&
    loadSym yG.S0.mem 0 56 8 == .bin .add .W64 (.lit 512) (.load 0 56 8) &&
    loadSym yG.S0.mem 0 48 8 == .load 0 160 8 && loadSym yG.S0.mem 1 0 8 == .load 0 32 8 &&
    loadSym yG.S0.mem 1 8 8 == .load 0 24 8 && loadSym yG.S0.mem 1 16 8 == .load 0 32 8 &&
    writesWithin yG.S0 [(0, 48, 64), (0, 104, 112), (1, 0, 24)] && yG.S0.regions == [41720, 24]) = true := by
  decide +kernel

/-- leaf 0: at 551. -/
theorem yU0_0 : (yU0.S0.reg .rsp == some (.ptr 0 8) && yU0.S0.reg .r13 == some (.lit 0) &&
    [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp].all (fun q => yU0.S0.reg q == some (.reg q)) &&
    [Reg64.r8, .r9, .r10, .r11, .r12, .r14, .r15].all (fun q => yU0.S0.reg q == some (.reg q)) && yU0.S0.mem == [] &&
    yU0.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 556. -/
theorem yU1_0 : (yU1.S0.reg .rbx == some (.reg .r12) && yU1.S0.reg .rsp == some (.ptr 0 8) &&
    yU1.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && yU1.S0.reg .r15 == some (.lit 0) &&
    [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8].all (fun q => yU1.S0.reg q == some (.reg q)) &&
    [Reg64.r9, .r10, .r11, .r12, .r14].all (fun q => yU1.S0.reg q == some (.reg q)) && yU1.S0.mem == [] &&
    yU1.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: call _RNvNtCshHhTsIzsM6C_17stable_keccak_gkr7witness11transpose64 (back at 567). -/
theorem yU2_0 : (yU2.S0.reg .rax == some (.lit 512) && yU2.S0.reg .rcx == some (.load 1 4032 8) &&
    yU2.S0.reg .rdi == some (.ptr 0 184) && yU2.S0.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10].all (fun q => yU2.S0.reg q == some (.reg q)) &&
    [Reg64.r11, .r12, .r13, .r14, .r15].all (fun q => yU2.S0.reg q == some (.reg q)) &&
    loadSym yU2.S0.mem 0 0 8 == .retAddr &&
    (List.range 64).all (fun i => loadSym yU2.S0.mem 0 (184 + 8 * i) 8 == .load 1 (0 + 64 * i) 8) &&
    writesWithin yU2.S0 [(0, 0, 8), (0, 184, 696)] && yU2.S0.regions == [41720, 4040]) = true := by
  decide +kernel

/-- leaf 0: at 556. -/
theorem yU4_0 : (yU4.S0.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && yU4.S0.reg .rsp == some (.ptr 0 8) &&
    yU4.S0.reg .r14 == some (.bin .add .W64 (.lit 64) (.reg .r14)) &&
    [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8].all (fun q => yU4.S0.reg q == some (.reg q)) &&
    [Reg64.r9, .r10, .r11, .r12, .r13, .r15].all (fun q => yU4.S0.reg q == some (.reg q)) && yU4.S0.mem == [] &&
    yU4.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 1: at 551; leaf 2: at 306. -/
theorem yU4_1 : (yU4.S1.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && yU4.S1.reg .rsp == some (.ptr 0 8) &&
    yU4.S1.reg .r12 == some (.bin .add .W64 (.lit 4096) (.reg .r12)) &&
    yU4.S1.reg .r14 == some (.bin .add .W64 (.lit 64) (.reg .r14)) &&
    [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8].all (fun q => yU4.S1.reg q == some (.reg q)) &&
    [Reg64.r9, .r10, .r11, .r13, .r15].all (fun q => yU4.S1.reg q == some (.reg q)) && yU4.S1.mem == [] &&
    yU4.S1.regions == [41720]) = true := by
  decide +kernel
end

end X86.Pilot.NC7Facts3
