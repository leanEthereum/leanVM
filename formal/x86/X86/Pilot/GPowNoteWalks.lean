module

public import X86.Spec.Kit
public import X86.Code.F.Note_4e443e88
public meta import X86.Code.F.Note_4e443e88
public meta import X86.Sym

/-!
# The walks of `GPow::note` (`Note`)

Written by `scripts/walkgen.py Note`: a draft for a pilot's walks module. Walk `wI` starts at directive `I`; the cuts
are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 40 bytes up to the return
address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.GPowNoteWalks

open X86.Sym X86.Code.F.Note_4e443e88

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`, 2 at `.bin .add .W64 (.load 1 8 8) (.bin .mul
.W64 (.reg .rsi) (.lit 8))`. -/
def S0 : SState := ((init [40, 24, 8] [(.rsp, .ptr 0 32)]).withAlias (.reg .rdi) 1 0).withAlias (.bin .add .W64 (.load
    1 8 8) (.bin .mul .W64 (.reg .rsi) (.lit 8))) 2 0
/-- Walk `w11` from directive 11, `cmpq 16(%r14), %rbx`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.load 1 8
8) (.bin .mul .W64 (.reg .rbx) (.lit 8))`. -/
def S11 : SState := ((init [40, 24, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.bin .add .W64 (.load
    1 8 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 2 0

sym_walk w0 := run code jumps [] 0 S0
sym_walk w11 := run code jumps [] 11 S11

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rcx, .r8, .r9, .r10, .r11] && w0.S0.reg .rax == some (.load 1 8 8) &&
    w0.S0.reg .rdx == some (.un .trunc .W32 (.reg .rsi)) && w0.S0.reg .rsi == some (.load 2 0 8) &&
    w0.S0.reg .rdi == some (.bin .add .W64 (.lit 24) (.reg .rdi)) && w0.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w0.S0.mem 0 8 8 == .reg .rax && loadSym w0.S0.mem 0 16 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 24 8 == .reg .r14 && writesWithin w0.S0 [(0, 8, 32)] && w0.S0.regions == [40, 24, 8] &&
    keeps w0.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w0.S1.reg .rbx == some (.reg .rsi) && w0.S1.reg .rsp == some (.ptr 0 0) && w0.S1.reg .r14 == some (.reg .rdi) &&
    loadSym w0.S1.mem 0 0 8 == .retAddr && loadSym w0.S1.mem 0 8 8 == .reg .rax &&
    loadSym w0.S1.mem 0 16 8 == .reg .rbx && loadSym w0.S1.mem 0 24 8 == .reg .r14 &&
    writesWithin w0.S1 [(0, 0, 32)] && w0.S1.regions == [40, 24, 8]) = true := by
  decide +kernel

theorem w11_ok : (csOk w11.S0 && keeps w11.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w11.S0.reg .rsp == some (.ptr 0 8) && w11.S0.mem == [] && w11.S0.regions == [40, 24, 8] &&
    keeps w11.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w11.S1.reg .rax == some (.load 1 8 8) &&
    w11.S1.reg .rbx == some (.load 0 16 8) && w11.S1.reg .rdx == some (.un .trunc .W32 (.reg .rbx)) &&
    w11.S1.reg .rsi == some (.load 2 0 8) && w11.S1.reg .rdi == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    w11.S1.reg .rsp == some (.ptr 0 32) && w11.S1.reg .r14 == some (.load 0 24 8) && w11.S1.mem == [] &&
    w11.S1.regions == [40, 24, 8]) = true := by
  decide +kernel

end

end X86.Pilot.GPowNoteWalks
