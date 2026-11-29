module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_7
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s rows inputs' walks, their leaves decided

`NC7Walks`' walks of these directives again (a walk state of another module does not unfold), each leaf state's
registers (changed, then kept) and writes decided. Trap leaves (`ud2`) have no facts.
-/

namespace X86.Pilot.NC7Facts2

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

@[expose] public section

sym_walk yR30 := run code jumps [183] 178 SF
sym_walk yR10 := run code jumps [190] 183 SF
sym_walk yR11 := run code jumps [205] 190 SF
sym_walk yR12 := run code jumps [196, 205, 211] 205 SK
sym_walk yR17 := run code jumps [205, 211] 196 SR2
sym_walk yR19 := run code jumps [] 211 SF
sym_walk yR14 := run code jumps [183, 190, 238] 216 (SCol .rbx)

/-- leaf 0: at 183. -/
theorem yR30_0 : (yR30.S0.reg .rax == some (.lit 0) && yR30.S0.reg .rbx == some (.reg .r15) &&
    yR30.S0.reg .rdi == some (.bin .add .W64 (.load 0 104 8) (.reg .rdi)) && yR30.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10].all (fun q => yR30.S0.reg q == some (.reg q)) &&
    [Reg64.r11, .r12, .r13, .r14, .r15].all (fun q => yR30.S0.reg q == some (.reg q)) && yR30.S0.mem == [] &&
    yR30.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 190. -/
theorem yR10_0 : (yR10.S0.reg .rsp == some (.ptr 0 8) && yR10.S0.reg .r12 == some (.lit 0) &&
    yR10.S0.reg .r13 == some (.load 0 56 8) && yR10.S0.reg .r15 == some (.reg .rdi) &&
    [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp].all (fun q => yR10.S0.reg q == some (.reg q)) &&
    [Reg64.r8, .r9, .r10, .r11, .r14].all (fun q => yR10.S0.reg q == some (.reg q)) &&
    loadSym yR10.S0.mem 0 32 8 == .reg .rbx && loadSym yR10.S0.mem 0 24 8 == .reg .rax &&
    writesWithin yR10.S0 [(0, 24, 40)] && yR10.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 205. -/
theorem yR11_0 : (yR11.S0.reg .rax == some (.reg .r13) && yR11.S0.reg .rcx == some (.reg .r15) &&
    yR11.S0.reg .rdx == some (.lit 0) && yR11.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10].all (fun q => yR11.S0.reg q == some (.reg q)) &&
    [Reg64.r11, .r12, .r13, .r14, .r15].all (fun q => yR11.S0.reg q == some (.reg q)) && yR11.S0.mem == [] &&
    yR11.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 196. -/
theorem yR12_0 : ([Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp].all (fun q => yR12.S0.reg q == some (.reg q)) &&
    [Reg64.rsp, .r8, .r9, .r10, .r11, .r12, .r13].all (fun q => yR12.S0.reg q == some (.reg q)) &&
    [Reg64.r14, .r15].all (fun q => yR12.S0.reg q == some (.reg q)) && yR12.S0.mem == [] &&
    yR12.S0.regions == [8]) = true := by
  decide +kernel

/-- leaf 1: at 211; leaf 2: at 205. -/
theorem yR12_1 : (yR12.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    yR12.S1.reg .rcx == some (.bin .add .W64 (.lit 200) (.reg .rcx)) &&
    yR12.S1.reg .rdx == some (.bin .add .W64 (.lit 8) (.reg .rdx)) && yR12.S1.reg .rsi == some (.lit 0) &&
    [Reg64.rbx, .rdi, .rbp, .rsp, .r8, .r9, .r10].all (fun q => yR12.S1.reg q == some (.reg q)) &&
    [Reg64.r11, .r12, .r13, .r14, .r15].all (fun q => yR12.S1.reg q == some (.reg q)) &&
    loadSym yR12.S1.mem 0 0 8 == .lit 0 && writesWithin yR12.S1 [(0, 0, 8)] &&
    yR12.S1.regions == [8]) = true := by
  decide +kernel

/-- leaf 0: at 211; leaf 1: at 205. -/
theorem yR17_0 : (yR17.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    yR17.S0.reg .rcx == some (.bin .add .W64 (.lit 200) (.reg .rcx)) &&
    yR17.S0.reg .rdx == some (.bin .add .W64 (.lit 8) (.reg .rdx)) && yR17.S0.reg .rsi == some (.load 1 0 8) &&
    [Reg64.rbx, .rdi, .rbp, .rsp, .r8, .r9, .r10].all (fun q => yR17.S0.reg q == some (.reg q)) &&
    [Reg64.r11, .r12, .r13, .r14, .r15].all (fun q => yR17.S0.reg q == some (.reg q)) &&
    loadSym yR17.S0.mem 0 0 8 == .load 1 0 8 && writesWithin yR17.S0 [(0, 0, 8)] &&
    yR17.S0.regions == [8, 8]) = true := by
  decide +kernel

/-- leaf 0: call _RNvNtCshHhTsIzsM6C_17stable_keccak_gkr7witness11transpose64 (back at 216). -/
theorem yR19_0 : (yR19.S0.reg .rdi == some (.ptr 0 184) && yR19.S0.reg .rbp == some (.reg .rdi) &&
    yR19.S0.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9].all (fun q => yR19.S0.reg q == some (.reg q)) &&
    [Reg64.r10, .r11, .r12, .r13, .r14, .r15].all (fun q => yR19.S0.reg q == some (.reg q)) &&
    loadSym yR19.S0.mem 0 0 8 == .retAddr && writesWithin yR19.S0 [(0, 0, 8)] &&
    yR19.S0.regions == [41720]) = true := by
  decide +kernel

/-- leaf 0: at 190. -/
theorem yR14_0 : (yR14.S0.reg .rax == some (.lit 512) &&
    yR14.S0.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && yR14.S0.reg .rcx == some (.load 0 688 8) &&
    yR14.S0.reg .rdi == some (.reg .rbp) && yR14.S0.reg .rsp == some (.ptr 0 8) &&
    yR14.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    yR14.S0.reg .r13 == some (.bin .add .W64 (.lit 64) (.reg .r13)) &&
    yR14.S0.reg .r15 == some (.bin .add .W64 (.lit 12800) (.reg .r15)) &&
    [Reg64.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11].all (fun q => yR14.S0.reg q == some (.reg q)) &&
    [Reg64.r14].all (fun q => yR14.S0.reg q == some (.reg q)) &&
    (List.range 64).all (fun i => loadSym yR14.S0.mem 1 (0 + 64 * i) 8 == .load 0 (184 + 8 * i) 8) &&
    writesWithin yR14.S0 [(1, 0, 4040)] && yR14.S0.regions == [41720, 4040]) = true := by
  decide +kernel

/-- leaf 1: at 183; leaf 2: at 238. -/
theorem yR14_1 : (yR14.S1.reg .rax == some (.bin .add .W64 (.load 0 24 8) (.lit 1)) &&
    yR14.S1.reg .rbx == some (.bin .add .W64 (.lit 4096) (.load 0 32 8)) && yR14.S1.reg .rcx == some (.load 0 688 8) &&
    yR14.S1.reg .rdi == some (.bin .add .W64 (.lit 8) (.reg .rbp)) && yR14.S1.reg .rsp == some (.ptr 0 8) &&
    yR14.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    yR14.S1.reg .r13 == some (.bin .add .W64 (.lit 64) (.reg .r13)) &&
    yR14.S1.reg .r15 == some (.bin .add .W64 (.lit 12800) (.reg .r15)) &&
    [Reg64.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11].all (fun q => yR14.S1.reg q == some (.reg q)) &&
    [Reg64.r14].all (fun q => yR14.S1.reg q == some (.reg q)) &&
    (List.range 64).all (fun i => loadSym yR14.S1.mem 1 (0 + 64 * i) 8 == .load 0 (184 + 8 * i) 8) &&
    writesWithin yR14.S1 [(1, 0, 4040)] && yR14.S1.regions == [41720, 4040]) = true := by
  decide +kernel
end

end X86.Pilot.NC7Facts2
