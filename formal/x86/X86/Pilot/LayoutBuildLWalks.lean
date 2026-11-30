module

public import X86.Spec.Kit
public import X86.Code.F.Layout_build
public meta import X86.Code.F.Layout_build
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks of the output lanes' and spare runs' windows

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`), stopping at the windows' end
(directive 216). `wL0` from 159 (`virt` allocated; region 1 the windows' first five entries), `wL1` the output lanes'
loop at 173 (region 1 entry `106 + i`, region 2 the first five entries), `wL2` the spare runs' loop at 200 (region 1
the entry of KECCAK column `spare_local(j)`, `aS`).
-/

namespace X86.Pilot.LayoutBuildLWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def SL0 : SState := (init [760, 80] [(.rbx, .ptr 0 608), (.rsp, .ptr 0 8)]).withAlias (.load 0 64 8) 1 0
def SL1 : SState := ((init [760, 16, 80] [(.rsp, .ptr 0 8)]).withAlias (.reg .rdi) 1 8).withAlias (.reg .r9) 2 0
/-- The spare run's column: `66 + spare_local(j)`. -/
def colS : Sym := .bin .add .W64 (.lit 66) (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.lit 15)))
  (.bin .add .W64 (.reg .rsi) (.lit 50)) (.reg .rsi))
def aS : Sym := .bin .add .W64 (.reg .r9) (.bin .shl .W64 colS (.lit 4))
def SL2 : SState := (init [760, 16] [(.rsp, .ptr 0 8)]).withAlias aS 1 0

sym_walk wL0 := run code jumps [173, 200, 216] 159 SL0
sym_walk wL1 := run code jumps [173, 200, 216] 173 SL1
sym_walk wL2 := run code jumps [200, 216] 200 SL2

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- `steps`' negation, the length check's operands. -/
def negS : Sym := .un .neg .W64 (.reg .rbp)
def k50 : Sym := .bin .shl .W64 (.lit 50) (.reg .r12)
def remS : Sym := .bin .and .W64 (.bin .sub .W64 (.load 2 72 8) k50) (.reg .rax)

theorem wL0_ok : (keeps wL0.S4 [.rbp, .r10, .r11, .r12, .r13, .r15] && wL0.S4.reg .rax == some negS &&
    wL0.S4.reg .rcx == some (.bin .and .W64 (.load 0 624 8) negS) && wL0.S4.reg .rdx == some (.load 0 616 8) &&
    wL0.S4.reg .rsi == some (.ite (.not (.cmp .ult .W64 (.reg .r14) (.lit 106)))
      (.bin .add .W64 (.bin .sub .W64 (.reg .r14) (.lit 106)) (.lit 1)) (.bin .add .W64 (.lit 0) (.lit 1))) &&
    wL0.S4.reg .rdi == some (.bin .add .W64 (.load 0 64 8) (.lit 1704)) && wL0.S4.reg .rsp == some (.ptr 0 8) &&
    wL0.S4.reg .r8 == some (.bin .mul .W64 (.reg .rbp) (.lit 8)) && wL0.S4.reg .r9 == some (.load 0 64 8) &&
    wL0.S4.mem == [] && wL0.S4.regions == [760, 80]) = true := by
  decide +kernel

theorem wL1_ok : (keeps wL1.S1 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wL1.S1.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.reg .rbp)) &&
    wL1.S1.reg .rdx == some (.bin .add .W64 (.reg .r8) (.reg .rdx)) &&
    wL1.S1.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) &&
    wL1.S1.reg .rdi == some (.bin .add .W64 (.lit 16) (.reg .rdi)) && wL1.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym wL1.S1.mem 1 8 8 == .reg .rbp && loadSym wL1.S1.mem 1 0 8 == .reg .rdx &&
    writesWithin wL1.S1 [(1, 0, 16)] && wL1.S1.regions == [760, 16, 80] &&
    keeps wL1.S4 [.rax, .rbx, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] && wL1.S4.reg .rcx == some remS &&
    wL1.S4.reg .r8 == some (.load 0 72 8) && wL1.S4.reg .rsp == some (.ptr 0 8) &&
    loadSym wL1.S4.mem 1 8 8 == .reg .rbp && loadSym wL1.S4.mem 1 0 8 == .reg .rdx &&
    loadSym wL1.S4.mem 2 72 8 == k50 && writesWithin wL1.S4 [(1, 0, 16), (2, 72, 80)] &&
    wL1.S4.regions == [760, 16, 80] &&
    keeps wL1.S5 [.rbx, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wL1.S5.reg .rax == some (.bin .add .W64 (.load 2 64 8) (.bin .mul .W64 k50 (.lit 8))) &&
    wL1.S5.reg .rcx == some remS && wL1.S5.reg .rdx == some (.bin .mul .W64 (.reg .rbp) (.lit 8)) &&
    wL1.S5.reg .rsi == some (.lit 0) && wL1.S5.reg .r8 == some (.load 0 72 8) && wL1.S5.reg .rsp == some (.ptr 0 8) &&
    loadSym wL1.S5.mem 1 8 8 == .reg .rbp && loadSym wL1.S5.mem 1 0 8 == .reg .rdx &&
    loadSym wL1.S5.mem 2 72 8 == k50 && writesWithin wL1.S5 [(1, 0, 16), (2, 72, 80)] &&
    wL1.S5.regions == [760, 16, 80]) = true := by
  decide +kernel

theorem wL2_ok : (keeps wL2.S1 [.rbx, .rbp, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wL2.S1.reg .rax == some (.bin .add .W64 (.reg .rdx) (.reg .rax)) &&
    wL2.S1.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.reg .rbp)) &&
    wL2.S1.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) && wL2.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym wL2.S1.mem 1 8 8 == .reg .rbp && loadSym wL2.S1.mem 1 0 8 == .reg .rax &&
    writesWithin wL2.S1 [(1, 0, 16)] && wL2.S1.regions == [760, 16]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildLWalks
