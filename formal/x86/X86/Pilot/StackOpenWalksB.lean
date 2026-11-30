module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the basis' walks (281 to 798)

`w281b`: the generated `w281` from a state that assumes nothing of RBX and R14 (cut 281 does not hold them).
-/

namespace X86.Pilot.StackOpenWalksB

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S281b : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w281b := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 283, 288, 309, 331, 353, 380, 385, 479, 508,
    547, 582, 601, 621, 733, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 281 S281b

theorem w281b_ok : (keeps w281b.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w281b.S0.reg .rdi == some (.load 0 136 8) && w281b.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w281b.S0.mem 0 24 8 == .retAddr && writesWithin w281b.S0 [(0, 24, 32)] &&
    w281b.S0.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksB
