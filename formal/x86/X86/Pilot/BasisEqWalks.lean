module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Basis_eq_part_396ddf76
public meta import X86.Code.F.Basis_eq_part_396ddf76
public meta import X86.Sym

/-!
# The walks of `stack_open::basis::eq_part`

Region 0 is the frame, 120 bytes from 112 below the return address: the callees' return slot, the `eq` table's
`Vec` at 16, the result's `Vec` at 40, the pushes of RBX, R12, R13, R14, R15, RBP from 64, the return address at 112.
`w0` runs from the entry to `eq_table_serial` (or the `clamp` assertion's `ud2`), `w35` to `from_elem`, `w42` to
`memcpy` (or the slice bounds' `ud2`s), `w59` to the return (zero capacity) or the tail jump to `free` (region 1 the
output).
-/

namespace X86.Pilot.BasisEq

open X86 X86.Sym X86.Code.F.Basis_eq_part_396ddf76

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- `mid = point.len().clamp(start, end)`. -/
def midS : Sym := .ite (.cmp .ult .W64 (.reg .rdx) (.reg .r8)) (.reg .r8)
  (.ite (.cmp .ult .W64 (.reg .rdx) (.reg .r9)) (.reg .rdx) (.reg .r9))
/-- CL after `setb` on `mid - start`, then after `orb` with `len < start`. -/
def cS : Sym := .bin .merge .W8 (.reg .rcx) (.ite (.cmp .ult .W64 midS (.reg .r8)) (.lit 1) (.lit 0))
def tS : Sym := .bin .merge .W8 cS (.bin .or .W8 cS
  (.bin .merge .W8 (.reg .rax) (.ite (.cmp .ult .W64 (.reg .rdx) (.reg .r8)) (.lit 1) (.lit 0))))
/-- `point.get(start..mid)` is `Some`. -/
def zS : SBool := .cmp .eq .W8 (.bin .and .W8 tS tS) (.lit 0)
/-- The slice `eq_table_serial` gets: `point + 16 start, mid - start`, else the empty slice at 8. -/
def rsiS : Sym := .ite zS (.bin .add .W64 (.bin .shl .W64 (.reg .r8) (.lit 4)) (.reg .rsi)) (.lit 8)
def rdxS : Sym := .ite zS (.bin .sub .W64 midS (.reg .r8)) (.lit 0)
/-- `at << (mid - start)`, `at = (offset >> mid) & ((1 << (end - mid)) - 1)`. -/
def posS : Sym := .bin .shl .W64 (.bin .bzhi .W64 (.bin .shr .W64 (.reg .r15) (.reg .rbp)) (.bin .and .W32
  (.bin .sub .W32 (.reg .r14) (.reg .rbp)) (.lit 63))) (.reg .r13)

def S0 : SState := init [120] [(.rsp, .ptr 0 112)]
def S35 : SState := init [120] [(.rsp, .ptr 0 8)]
def S42 : SState := init [120] [(.r12, .ptr 0 40), (.rsp, .ptr 0 8)]
def S59 : SState := (init [120, 24] [(.r12, .ptr 0 40), (.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0

sym_walk w0 := run code jumps [] 0 S0
sym_walk w35 := run code jumps [] 35 S35
sym_walk w42 := run code jumps [] 42 S42
sym_walk w59 := run code jumps [] 59 S59

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rsp == some (.ptr 0 8) && loadSym w0.S0.mem 0 64 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 72 8 == .reg .r12 && loadSym w0.S0.mem 0 80 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 88 8 == .reg .r14 && loadSym w0.S0.mem 0 96 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 104 8 == .reg .rbp && writesWithin w0.S0 [(0, 64, 112)] && w0.S0.regions == [120] &&
    keeps w0.S1 [.r8, .r9, .r10, .r11] && w0.S1.reg .rbx == some (.reg .rdi) && w0.S1.reg .rdi == some (.ptr 0 16) &&
    w0.S1.reg .rbp == some midS && w0.S1.reg .rsp == some (.ptr 0 0) &&
    w0.S1.reg .r12 == some (.reg .r8) &&
    w0.S1.reg .r13 == some (.bin .sub .W64 midS (.reg .r8)) && w0.S1.reg .r14 == some (.reg .r9) &&
    w0.S1.reg .r15 == some (.reg .rcx) && loadSym w0.S1.mem 0 0 8 == .retAddr &&
    loadSym w0.S1.mem 0 64 8 == .reg .rbx && loadSym w0.S1.mem 0 72 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 80 8 == .reg .r13 && loadSym w0.S1.mem 0 88 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 96 8 == .reg .r15 && loadSym w0.S1.mem 0 104 8 == .reg .rbp &&
    writesWithin w0.S1 [(0, 0, 8), (0, 64, 112)] && w0.S1.regions == [120]) = true := by
  decide +kernel

theorem w35_ok : (keeps w35.S0 [.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w35.S0.reg .rax == some (.bin .sub .W32 (.un .trunc .W32 (.reg .r14)) (.reg .r12)) &&
    w35.S0.reg .rcx == some (.lit 1) &&
    w35.S0.reg .rsi == some (.bin .shl .W64 (.lit 1) (.bin .sub .W32 (.un .trunc .W32 (.reg .r14)) (.reg .r12))) &&
    w35.S0.reg .rdi == some (.ptr 0 40) && w35.S0.reg .rsp == some (.ptr 0 0) &&
    w35.S0.reg .r12 == some (.ptr 0 40) && loadSym w35.S0.mem 0 0 8 == .retAddr && writesWithin w35.S0 [(0, 0, 8)] &&
    w35.S0.regions == [120]) = true := by
  decide +kernel

theorem w42_ok : (keeps w42.S0 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w42.S0.reg .rdi == some (.bin .shl .W64 (.bin .bzhi .W64 (.bin .shr .W64 (.reg .r15) (.reg .rbp)) (.bin .and .W32
      (.bin .sub .W32 (.reg .r14) (.reg .rbp)) (.lit 63))) (.reg .r13)) && w42.S0.reg .rsp == some (.ptr 0 8) &&
    w42.S0.reg .r12 == some (.ptr 0 40) &&
    w42.S0.reg .r14 == some (.bin .and .W32 (.bin .sub .W32 (.reg .r14) (.reg .rbp)) (.lit 63)) &&
    w42.S0.mem == [] && w42.S0.regions == [120] &&
    keeps w42.S1 [.rbx, .rcx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w42.S1.reg .rdx == some (.load 0 32 8) &&
    w42.S1.reg .rdi == some (.bin .shl .W64 (.bin .bzhi .W64 (.bin .shr .W64 (.reg .r15) (.reg .rbp)) (.bin .and .W32
      (.bin .sub .W32 (.reg .r14) (.reg .rbp)) (.lit 63))) (.reg .r13)) && w42.S1.reg .rsp == some (.ptr 0 8) &&
    w42.S1.reg .r12 == some (.ptr 0 40) &&
    w42.S1.reg .r14 == some (.bin .and .W32 (.bin .sub .W32 (.reg .r14) (.reg .rbp)) (.lit 63)) &&
    w42.S1.mem == [] && w42.S1.regions == [120] &&
    keeps w42.S2 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w42.S2.reg .rdx == some (.bin .shl .W64 (.load 0 32 8) (.lit 4)) && w42.S2.reg .rsi == some (.load 0 24 8) &&
    w42.S2.reg .rsp == some (.ptr 0 0) && w42.S2.reg .r12 == some (.ptr 0 40) &&
    w42.S2.reg .r14 == some (.load 0 24 8) && loadSym w42.S2.mem 0 0 8 == .retAddr &&
    writesWithin w42.S2 [(0, 0, 8)] && w42.S2.regions == [120]) = true := by
  decide +kernel

theorem w59_ok : (keeps w59.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w59.S0.reg .rax == some (.load 0 56 8) && w59.S0.reg .rbx == some (.load 0 64 8) &&
    w59.S0.reg .rbp == some (.load 0 104 8) && w59.S0.reg .rsp == some (.ptr 0 120) &&
    w59.S0.reg .r12 == some (.load 0 72 8) && w59.S0.reg .r13 == some (.load 0 80 8) &&
    w59.S0.reg .r14 == some (.load 0 88 8) && w59.S0.reg .r15 == some (.load 0 96 8) &&
    loadSym w59.S0.mem 1 8 8 == .load 0 48 8 && loadSym w59.S0.mem 1 0 8 == .load 0 40 8 &&
    loadSym w59.S0.mem 1 16 8 == .load 0 56 8 && writesWithin w59.S0 [(1, 0, 24)] && w59.S0.regions == [120, 24] &&
    keeps w59.S1 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w59.S1.reg .rax == some (.load 0 56 8) &&
    w59.S1.reg .rbx == some (.load 0 64 8) && w59.S1.reg .rdi == some (.reg .r14) &&
    w59.S1.reg .rbp == some (.load 0 104 8) && w59.S1.reg .rsp == some (.ptr 0 112) &&
    w59.S1.reg .r12 == some (.load 0 72 8) && w59.S1.reg .r13 == some (.load 0 80 8) &&
    w59.S1.reg .r14 == some (.load 0 88 8) && w59.S1.reg .r15 == some (.load 0 96 8) &&
    loadSym w59.S1.mem 1 8 8 == .load 0 48 8 && loadSym w59.S1.mem 1 0 8 == .load 0 40 8 &&
    loadSym w59.S1.mem 1 16 8 == .load 0 56 8 && writesWithin w59.S1 [(1, 0, 24)] &&
    w59.S1.regions == [120, 24]) = true := by
  decide +kernel

theorem w0_args : (w0.S1.reg .rsi == some rsiS && w0.S1.reg .rdx == some rdxS) = true := by
  decide +kernel

theorem w42_dst : w42.S2.reg .rdi == some (.bin .add .W64 (.load 0 48 8) (.bin .shl .W64 posS (.lit 4))) := by
  decide +kernel

end

end X86.Pilot.BasisEq
