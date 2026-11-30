module

public import X86.Spec.Kit
public import X86.Code.F.At_69501356
public meta import X86.Code.F.At_69501356
public meta import X86.Sym

/-!
# The walks of `cpu::execute::Mem::at`

Region 0 is the frame: 40 bytes up to the return address's end. The entry (`w0`: `.LAt_69501356_2` when the cell is covered,
else the call to `grow`), the index (`w11`: two bound traps, the return), the header region 1, the page's descriptor
region 2.
-/

namespace X86.Pilot.ExecAtWalks

open X86.Sym X86.Code.F.At_69501356

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`. -/
def S0 : SState := (init [40, 136] [(.rsp, .ptr 0 32)]).withAlias (.reg .rdi) 1 0
/-- Walk `w11` from directive 11, `.LAt_69501356_2:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.load 1 8 8) (.bin
.mul .W64 (.bin .add .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) (.bin .mul .W64 (.bin .shr
.W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) (.lit 2))) (.lit 8))`. -/
def S11 : SState := ((init [40, 24, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.bin .add .W64
    (.load 1 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) (.bin .mul
    .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) (.lit 2))) (.lit 8))) 2 0

sym_walk w0 := run code jumps [11] 0 S0
sym_walk w11 := run code jumps [11] 11 S11

theorem w0_ok : (keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w0.S0.reg .rbx == some (.un .trunc .W32 (.reg .rsi)) && w0.S0.reg .rsp == some (.ptr 0 8) &&
    w0.S0.reg .r14 == some (.reg .rdi) && loadSym w0.S0.mem 0 8 8 == .reg .rax &&
    loadSym w0.S0.mem 0 16 8 == .reg .rbx && loadSym w0.S0.mem 0 24 8 == .reg .r14 &&
    writesWithin w0.S0 [(0, 8, 32)] && w0.S0.regions == [40, 136] &&
    keeps w0.S1 [.rax, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w0.S1.reg .rbx == some (.un .trunc .W32 (.reg .rsi)) && w0.S1.reg .rsi == some (.un .trunc .W32 (.reg .rsi)) &&
    w0.S1.reg .rsp == some (.ptr 0 0) && w0.S1.reg .r14 == some (.reg .rdi) && loadSym w0.S1.mem 0 0 8 == .retAddr &&
    loadSym w0.S1.mem 0 8 8 == .reg .rax && loadSym w0.S1.mem 0 16 8 == .reg .rbx &&
    loadSym w0.S1.mem 0 24 8 == .reg .r14 && writesWithin w0.S1 [(0, 0, 32)] &&
    w0.S1.regions == [40, 136]) = true := by
  decide +kernel

theorem w0_ret : (loadSym w0.S0.mem 0 32 8 == .load 0 32 8 && loadSym w0.S1.mem 0 32 8 == .load 0 32 8) = true := by
  decide +kernel

theorem w11_ok : (csOk w11.S0 && keeps w11.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w11.S0.reg .rcx == some (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) &&
    w11.S0.reg .rsp == some (.ptr 0 8) && w11.S0.mem == [] && w11.S0.regions == [40, 24, 24] && csOk w11.S1 &&
    keeps w11.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11] && w11.S1.reg .rax == some (.load 1 8 8) &&
w11.S1.reg .rcx == some (.bin .add .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) (.bin .mul .W64 (.bin
      .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) (.lit 2))) &&
    w11.S1.reg .rdx == some (.un (.zext .W16) .W32 (.reg .rbx)) && w11.S1.reg .rsp == some (.ptr 0 8) &&
    w11.S1.mem == [] && w11.S1.regions == [40, 24, 24] &&
    keeps w11.S2 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
w11.S2.reg .rax == some (.bin .add .W64 (.load 2 8 8) (.bin .shl .W32 (.bin .add .W64 (.un (.zext .W16) .W32 (.reg
      .rbx)) (.bin .mul .W64 (.un (.zext .W16) .W32 (.reg .rbx)) (.lit 2))) (.lit 3))) &&
    w11.S2.reg .rbx == some (.load 0 16 8) && w11.S2.reg .rdx == some (.un (.zext .W16) .W32 (.reg .rbx)) &&
    w11.S2.reg .rsp == some (.ptr 0 40) && w11.S2.reg .r14 == some (.load 0 24 8) && w11.S2.mem == [] &&
    w11.S2.regions == [40, 24, 24]) = true := by
  decide +kernel

end

end X86.Pilot.ExecAtWalks
