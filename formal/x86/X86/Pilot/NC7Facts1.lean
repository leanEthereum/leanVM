module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_7
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s callocs and committed inputs' walks, their leaves decided

`NC7Walks`' walks of these directives again (a walk state of another module does not unfold), each leaf state's
registers (changed, then kept) and writes decided. Trap leaves (`ud2`) have no facts.
-/

namespace X86.Pilot.NC7Facts1

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

@[expose] public section

sym_walk yA1 := run code jumps [] 74 SF
sym_walk yA2 := run code jumps [111, 178] 80 SF
sym_walk yK8 := run code jumps [121] 111 SF
sym_walk yK85 := run code jumps [137] 121 SF
sym_walk yK86 := run code jumps [137, 142, 145] 137 SK
sym_walk yK42 := run code jumps [137, 145] 142 SK2
sym_walk yK91 := run code jumps [] 145 SF
sym_walk yK92 := run code jumps [111, 121, 238] 150 (SCol .r13)

/-- leaf 1: call calloc (back at 80). -/
theorem yA1_1 : (yA1.S1.reg .rsi == some (.lit 1) && yA1.S1.reg .rdi == some (.lit 102400) &&
    yA1.S1.reg .rsp == some (.ptr 0 0) && yA1.S1.reg .r15 == some (.reg .rax) &&
    [Reg64.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9].all (fun q => yA1.S1.reg q == some (.reg q)) &&
    [Reg64.r10, .r11, .r12, .r13, .r14].all (fun q => yA1.S1.reg q == some (.reg q)) &&
    loadSym yA1.S1.mem 0 0 8 == .retAddr && writesWithin yA1.S1 [(0, 0, 8)] &&
    yA1.S1.regions == [41720]) = true := by
  decide +kernel

/-- leaf 1: at 178. -/
theorem yA2_1 : (yA2.S1.reg .rdi == some (.load 0 24 8) && yA2.S1.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8].all (fun q => yA2.S1.reg q == some (.reg q)) &&
    [Reg64.r9, .r10, .r11, .r12, .r13, .r14, .r15].all (fun q => yA2.S1.reg q == some (.reg q)) &&
    loadSym yA2.S1.mem 0 168 8 == .reg .rbx && loadSym yA2.S1.mem 0 72 8 == .reg .r15 &&
    loadSym yA2.S1.mem 0 40 8 == .reg .rax &&
    (List.range 64).all (fun i => loadSym yA2.S1.mem 0 (184 + 8 * i) 8 == .lit 0) &&
    writesWithin yA2.S1 [(0, 40, 48), (0, 72, 80), (0, 168, 176), (0, 184, 696)] &&
    yA2.S1.regions == [41720]) = true := by
  decide +kernel

/-- leaf 2: at 111. -/
theorem yA2_2 : (yA2.S2.reg .rax == some (.bin .add .W64 (.reg .rbx) (.reg .r13)) &&
    yA2.S2.reg .rbx == some (.load 0 56 8) && yA2.S2.reg .rcx == some (.lit 0) &&
    yA2.S2.reg .rdi == some (.load 0 24 8) && yA2.S2.reg .rsp == some (.ptr 0 8) &&
    yA2.S2.reg .r13 == some (.reg .r15) &&
    [Reg64.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11].all (fun q => yA2.S2.reg q == some (.reg q)) &&
    [Reg64.r12, .r14, .r15].all (fun q => yA2.S2.reg q == some (.reg q)) && loadSym yA2.S2.mem 0 168 8 == .reg .rbx &&
    loadSym yA2.S2.mem 0 72 8 == .reg .r15 && loadSym yA2.S2.mem 0 40 8 == .reg .rax &&
    (List.range 64).all (fun i => loadSym yA2.S2.mem 0 (184 + 8 * i) 8 == .lit 0) &&
    writesWithin yA2.S2 [(0, 40, 48), (0, 72, 80), (0, 168, 176), (0, 184, 696)] &&
    yA2.S2.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 121. -/
theorem yK8_0 : (yK8.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    yK8.S0.reg .rbp == some (.load 0 56 8) && yK8.S0.reg .rsp == some (.ptr 0 8) && yK8.S0.reg .r9 == some (.lit 0) &&
    yK8.S0.reg .r15 == some (.reg .rax) &&
    [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r10].all (fun q => yK8.S0.reg q == some (.reg q)) &&
    [Reg64.r11, .r12, .r13, .r14].all (fun q => yK8.S0.reg q == some (.reg q)) &&
    loadSym yK8.S0.mem 0 80 8 == .reg .rax && loadSym yK8.S0.mem 0 64 8 == .reg .rbx &&
    loadSym yK8.S0.mem 0 96 8 == .reg .r13 && loadSym yK8.S0.mem 0 88 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    writesWithin yK8.S0 [(0, 64, 72), (0, 80, 104)] && yK8.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 137. -/
theorem yK85_0 : (yK85.S0.reg .rax == some (.reg .rbp) && yK85.S0.reg .rcx == some (.reg .rbx) &&
    yK85.S0.reg .rdx == some (.lit 0) && yK85.S0.reg .rsp == some (.ptr 0 8) &&
    yK85.S0.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    [Reg64.rbx, .rsi, .rdi, .rbp, .r8, .r10, .r11].all (fun q => yK85.S0.reg q == some (.reg q)) &&
    [Reg64.r12, .r13, .r14, .r15].all (fun q => yK85.S0.reg q == some (.reg q)) && yK85.S0.mem == [] &&
    yK85.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 145; leaf 1: at 137. -/
theorem yK86_0 : (yK86.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    yK86.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    yK86.S0.reg .rdx == some (.bin .add .W64 (.lit 8) (.reg .rdx)) && yK86.S0.reg .rsi == some (.lit 0) &&
    [Reg64.rbx, .rdi, .rbp, .rsp, .r8, .r9, .r10].all (fun q => yK86.S0.reg q == some (.reg q)) &&
    [Reg64.r11, .r12, .r13, .r14, .r15].all (fun q => yK86.S0.reg q == some (.reg q)) &&
    loadSym yK86.S0.mem 0 0 8 == .lit 0 && writesWithin yK86.S0 [(0, 0, 8)] &&
    yK86.S0.regions == [8]) = true := by
  decide +kernel

/-- leaf 2: stuck at 603; leaf 3: at 142. -/
theorem yK86_1 : ([Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp].all (fun q => yK86.S1.reg q == some (.reg q)) &&
    [Reg64.rsp, .r8, .r9, .r10, .r11, .r12, .r13].all (fun q => yK86.S1.reg q == some (.reg q)) &&
    [Reg64.r14, .r15].all (fun q => yK86.S1.reg q == some (.reg q)) && yK86.S1.mem == [] &&
    yK86.S1.regions == [8]) = true := by
  decide +kernel

/-- leaf 0: at 145; leaf 1: at 137. -/
theorem yK42_0 : (yK42.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    yK42.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    yK42.S0.reg .rdx == some (.bin .add .W64 (.lit 8) (.reg .rdx)) && yK42.S0.reg .rsi == some (.load 1 0 8) &&
    [Reg64.rbx, .rdi, .rbp, .rsp, .r8, .r9, .r10].all (fun q => yK42.S0.reg q == some (.reg q)) &&
    [Reg64.r11, .r12, .r13, .r14, .r15].all (fun q => yK42.S0.reg q == some (.reg q)) &&
    loadSym yK42.S0.mem 0 0 8 == .load 1 0 8 && writesWithin yK42.S0 [(0, 0, 8)] &&
    yK42.S0.regions == [8, 8]) = true := by
  decide +kernel

/-- leaf 0: call _RNvNtCshHhTsIzsM6C_17stable_keccak_gkr7witness11transpose64 (back at 150). -/
theorem yK91_0 : (yK91.S0.reg .rdi == some (.ptr 0 184) && yK91.S0.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8].all (fun q => yK91.S0.reg q == some (.reg q)) &&
    [Reg64.r9, .r10, .r11, .r12, .r13, .r14, .r15].all (fun q => yK91.S0.reg q == some (.reg q)) &&
    loadSym yK91.S0.mem 0 0 8 == .retAddr && loadSym yK91.S0.mem 0 32 8 == .reg .r9 &&
    writesWithin yK91.S0 [(0, 0, 8), (0, 32, 40)] && yK91.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 121. -/
theorem yK92_0 : (yK92.S0.reg .rax == some (.lit 512) &&
    yK92.S0.reg .rbx == some (.bin .add .W64 (.lit 64) (.reg .rbx)) && yK92.S0.reg .rcx == some (.load 0 688 8) &&
    yK92.S0.reg .rdi == some (.load 0 24 8) && yK92.S0.reg .rbp == some (.bin .add .W64 (.lit 64) (.reg .rbp)) &&
    yK92.S0.reg .rsp == some (.ptr 0 8) && yK92.S0.reg .r9 == some (.load 0 32 8) &&
    yK92.S0.reg .r13 == some (.bin .add .W64 (.lit 8) (.reg .r13)) &&
    yK92.S0.reg .r15 == some (.bin .add .W64 (.lit 512) (.reg .r15)) &&
    [Reg64.rdx, .rsi, .r8, .r10, .r11, .r12, .r14].all (fun q => yK92.S0.reg q == some (.reg q)) &&
    (List.range 64).all (fun i => loadSym yK92.S0.mem 1 (0 + 64 * i) 8 == .load 0 (184 + 8 * i) 8) &&
    writesWithin yK92.S0 [(1, 0, 4040)] && yK92.S0.regions == [41720, 4040]) = true := by
  decide +kernel

/-- leaf 1: at 111; leaf 2: at 238. -/
theorem yK92_1 : (yK92.S1.reg .rax == some (.bin .add .W64 (.bin .mul .W64 (.reg .r14) (.lit 8)) (.load 0 80 8)) &&
    yK92.S1.reg .rbx == some (.bin .add .W64 (.reg .r14) (.load 0 64 8)) && yK92.S1.reg .rcx == some (.load 0 88 8) &&
    yK92.S1.reg .rdi == some (.load 0 24 8) && yK92.S1.reg .rbp == some (.bin .add .W64 (.lit 64) (.reg .rbp)) &&
    yK92.S1.reg .rsp == some (.ptr 0 8) && yK92.S1.reg .r9 == some (.load 0 32 8) &&
    yK92.S1.reg .r13 == some (.bin .add .W64 (.lit 4096) (.load 0 96 8)) &&
    yK92.S1.reg .r15 == some (.bin .add .W64 (.lit 512) (.reg .r15)) &&
    [Reg64.rdx, .rsi, .r8, .r10, .r11, .r12, .r14].all (fun q => yK92.S1.reg q == some (.reg q)) &&
    (List.range 64).all (fun i => loadSym yK92.S1.mem 1 (0 + 64 * i) 8 == .load 0 (184 + 8 * i) 8) &&
    writesWithin yK92.S1 [(1, 0, 4040)] && yK92.S1.regions == [41720, 4040]) = true := by
  decide +kernel
end

end X86.Pilot.NC7Facts1
