module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.New_call
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the outer walks

Region 0 is the stack: 3392 bytes up to the return address's end (`NewCall0Model.R`), RSP at offset 16 inside the
body. `w0`: the prologue, to the first head (42) or, with no index, the return. `wJ`: the store of `out[i]` (1628,
region 1 the slot), to the next head or the return.
-/

namespace X86.Pilot.NewCall0Walks

open X86.Sym X86.Code.F.New_call

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The entry: region 1 the closure at RDI. -/
def S0 : SState := ((init [3392, 88] [(.rsp, .ptr 0 3384)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w0 := run code jumps [42] 0 S0

/-- The store: region 1 the slot at `out + 48 i`. -/
def SJ : SState := ((init [3392, 48] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.load 0 1152 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 1176 8) (.bin .mul .W64
    (.load 0 1176 8) (.lit 2))) (.lit 4))) 1 0

sym_walk wJ := run code jumps [42] 1628 SJ

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rsp == some (.ptr 0 3392) && loadSym w0.S0.mem 0 1168 8 == .reg .rdx &&
    loadSym w0.S0.mem 0 3336 8 == .reg .rbx && loadSym w0.S0.mem 0 3344 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 3352 8 == .reg .r13 && loadSym w0.S0.mem 0 3360 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 3368 8 == .reg .r15 && loadSym w0.S0.mem 0 3376 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 1168, 1176), (0, 3336, 3384)] && w0.S0.regions == [3392, 88] &&
    keeps w0.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14] &&
    w0.S1.reg .rax == some (.lit 576460752303423487) && w0.S1.reg .rbp == some (.lit 1) &&
    w0.S1.reg .rsp == some (.ptr 0 16) && w0.S1.reg .r12 == some (.ptr 0 1232) &&
    w0.S1.reg .r13 == some (.ptr 0 1247) && w0.S1.reg .r15 == some (.ptr 0 592) &&
    loadSym w0.S1.mem 0 1072 8 == .lit 576460752303423487 && loadSym w0.S1.mem 0 1080 8 == .load 1 40 8 &&
    loadSym w0.S1.mem 0 1104 8 == .bin .add .W64 (.lit 128) (.load 1 32 8) &&
    loadSym w0.S1.mem 0 1112 8 == .load 1 32 8 && loadSym w0.S1.mem 0 1120 8 == .load 1 16 8 &&
    loadSym w0.S1.mem 0 1128 8 == .load 1 24 8 && loadSym w0.S1.mem 0 1088 8 == .load 1 56 8 &&
    loadSym w0.S1.mem 0 1096 8 == .load 1 72 8 && loadSym w0.S1.mem 0 832 8 == .load 1 64 8 &&
    loadSym w0.S1.mem 0 1136 8 == .load 1 48 8 && loadSym w0.S1.mem 0 1144 8 == .load 1 8 8 &&
    loadSym w0.S1.mem 0 1160 8 == .load 1 0 8 && loadSym w0.S1.mem 0 1152 8 == .load 1 80 8 &&
    loadSym w0.S1.mem 0 1168 8 == .reg .rdx && loadSym w0.S1.mem 0 3336 8 == .reg .rbx &&
    loadSym w0.S1.mem 0 3344 8 == .reg .r12 && loadSym w0.S1.mem 0 3352 8 == .reg .r13 &&
    loadSym w0.S1.mem 0 3360 8 == .reg .r14 && loadSym w0.S1.mem 0 3368 8 == .reg .r15 &&
    loadSym w0.S1.mem 0 3376 8 == .reg .rbp &&
    writesWithin w0.S1 [(0, 832, 840), (0, 1072, 1176), (0, 3336, 3384)] && w0.S1.regions == [3392, 88]) = true := by
  decide +kernel

/-- The slot's address, as the binary computes it. -/
def oS : Sym := .bin .add .W64 (.load 0 1152 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 1176 8) (.bin .mul .W64
  (.load 0 1176 8) (.lit 2))) (.lit 4))

theorem wJ_ok : (keeps wJ.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    wJ.S0.reg .rsi == some (.bin .add .W64 (.load 0 1176 8) (.lit 1)) &&
    wJ.S0.reg .rsp == some (.ptr 0 16) && wJ.S0.reg .r12 == some (.ptr 0 1232) &&
    wJ.S0.reg .r13 == some (.ptr 0 1247) && wJ.S0.reg .r15 == some (.ptr 0 592) &&
    loadSym wJ.S0.mem 1 0 8 == .reg .r15 && loadSym wJ.S0.mem 1 8 8 == .reg .r8 &&
    loadSym wJ.S0.mem 1 16 8 == .reg .r9 && loadSym wJ.S0.mem 1 24 8 == .reg .r14 &&
    loadSym wJ.S0.mem 1 32 8 == .reg .rax && loadSym wJ.S0.mem 1 40 8 == .reg .rcx &&
    writesWithin wJ.S0 [(1, 0, 48)] && wJ.S0.regions == [3392, 48] &&
    wJ.S1.reg .rsp == some (.ptr 0 3392) &&
    loadSym wJ.S1.mem 1 0 8 == .reg .r15 && loadSym wJ.S1.mem 1 8 8 == .reg .r8 &&
    loadSym wJ.S1.mem 1 16 8 == .reg .r9 && loadSym wJ.S1.mem 1 24 8 == .reg .r14 &&
    loadSym wJ.S1.mem 1 32 8 == .reg .rax && loadSym wJ.S1.mem 1 40 8 == .reg .rcx &&
    writesWithin wJ.S1 [(1, 0, 48)] && wJ.S1.regions == [3392, 48]) = true := by
  decide +kernel

/-- The exit's pops, at their slots in region 0. -/
def pops : List (Reg64 × Nat) := [(.rbx, 3336), (.r12, 3344), (.r13, 3352), (.r14, 3360), (.r15, 3368), (.rbp, 3376)]

theorem wJ_pops : popsOk wJ.S1 0 pops = true := by decide +kernel

end

end X86.Pilot.NewCall0Walks
