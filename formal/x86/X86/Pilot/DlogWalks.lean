module

public import X86.Spec.Kit
public import X86.Pilot.XmulXAt
public import X86.Spec.CallFrame
public import X86.Cfg.Tac2Kit
public import X86.Code.F.Dlog_53c7eb9e
public meta import X86.Code.F.Dlog_53c7eb9e
public meta import X86.Sym

/-!
# The walks of `GPow::dlog` (`Dlog`)

Cuts at the baby steps' head (22), the merge before the giant steps (46) and the giant steps' head (54). Region 0 is
the frame: the callees' return slot, `sret` at 8, the baby map's header at 16, the pushes from 48, the return address
at 96. `w0` the entry, `w22` to `get_or_insert`, `w27` back from it (to 22, or `inv`), `w36` to `malloc`, `w39` the
box filled (region 1, `self` region 2), `w46` the box's fields (region 1), `w54` to `get`, `w60` back from it (the
`Option<u128>` at `sret`, region 1).
-/

namespace X86.Pilot.DlogWalks

open X86.Sym X86.Code.F.Dlog_53c7eb9e

@[expose] public section

def cuts : List Nat := [22, 46, 54]

/-- The entry: `self` region 1. -/
def S0 : SState := (init [104, 96] [(.rsp, .ptr 0 96)]).withAlias (.reg .rsi) 1 0
def S22 : SState := init [104] [(.r12, .ptr 0 16), (.rsp, .ptr 0 8)]
def S36 : SState := init [104] [(.rsp, .ptr 0 8)]
/-- Back from `malloc`: the box region 1, `self` region 2. -/
def S39 : SState := ((init [104, 40, 96] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0).withAlias (.reg .r13) 2 0
/-- The box region 1. -/
def S46 : SState := (init [104, 40] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 0
def S54 : SState := init [104] [(.rsp, .ptr 0 8)]
/-- Back from `get`: `sret` region 1, the box region 2. -/
def S60 : SState := ((init [104, 32, 40] [(.rsp, .ptr 0 8)]).withAlias (.load 0 8 8) 1 0).withAlias (.reg .r12) 2 0

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w22 := run code jumps cuts 22 S22
sym_walk w27 := run code jumps cuts 27 S22
sym_walk w36 := run code jumps cuts 36 S36
sym_walk w39 := run code jumps cuts 39 S39
sym_walk w46 := run code jumps cuts 46 S46
sym_walk w54 := run code jumps cuts 54 S54
sym_walk w60 := run code jumps cuts 60 S60

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The frame's words the entry writes: `sret` and the pushes. -/
def entryTbl : List (Nat × Sym) :=
  [(8, .reg .rdi), (48, .reg .rbx), (56, .reg .r12), (64, .reg .r13), (72, .reg .r14), (80, .reg .r15), (88, .reg .rbp)]

def entryW (S : SState) : Bool := X86.Cfg.symsAt S 0 104 entryTbl

/-- `mul_by_g` as the binary computes it. -/
def mulGS (p : Sym) : Sym :=
  .bin .xor .W64 (.bin .and .W32 (.bin .sar .W64 p (.lit 63)) (.lit 27)) (.bin .mul .W64 p (.lit 2))

/-- The giant steps' shift. -/
def shS (r : Sym) : Sym :=
  .bin .and .W32 (.ite (.cmp .ult .W32 r (.lit 17)) (.lit 0) (.bin .sub .W32 r (.lit 17))) (.lit 63)

/-- The pops of the exits. -/
def pops : List (Reg64 × Nat) := [(.rbx, 48), (.r12, 56), (.r13, 64), (.r14, 72), (.r15, 80), (.rbp, 88)]

theorem w0_ok : (w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r12 == some (.load 1 88 8) &&
    w0.S0.reg .r14 == some (.un .trunc .W32 (.reg .rcx)) && w0.S0.reg .r15 == some (.reg .rdx) && entryW w0.S0 &&
    writesWithin w0.S0 [(0, 8, 96)] && w0.S0.regions == [104, 96] &&
    w0.S1.reg .rsp == some (.ptr 0 8) && w0.S1.reg .rdx == some (.lit 0) && w0.S1.reg .rbp == some (.lit 1) &&
    w0.S1.reg .r12 == some (.ptr 0 16) && w0.S1.reg .r13 == some (.reg .rsi) &&
    w0.S1.reg .r14 == some (.un .trunc .W32 (.reg .rcx)) && w0.S1.reg .r15 == some (.reg .rdx) && entryW w0.S1 &&
    loadSym w0.S1.mem 0 16 8 == .lit 0 && loadSym w0.S1.mem 0 24 8 == .lit 8 && loadSym w0.S1.mem 0 32 8 == .lit 0 &&
    loadSym w0.S1.mem 0 40 8 == .lit 0 && writesWithin w0.S1 [(0, 8, 96)] && w0.S1.regions == [104, 96]) = true := by
  decide +kernel

theorem w22_ok : (w22.S0.reg .rdi == some (.ptr 0 16) && w22.S0.reg .rsi == some (.reg .rbp) &&
    w22.S0.reg .rbx == some (.un .trunc .W32 (.bin .add .W64 (.reg .rdx) (.lit 1))) &&
    w22.S0.reg .rsp == some (.ptr 0 0) && w22.S0.reg .r12 == some (.ptr 0 16) &&
    keeps w22.S0 [.rdx, .rbp, .r13, .r14, .r15] && loadSym w22.S0.mem 0 0 8 == .retAddr &&
    writesWithin w22.S0 [(0, 0, 8)] && w22.S0.regions == [104]) = true := by
  decide +kernel

theorem w27_ok : (w27.S0.reg .rdx == some (.un .trunc .W32 (.reg .rbx)) &&
    w27.S0.reg .rbp == some (mulGS (.reg .rbp)) && w27.S0.reg .rsp == some (.ptr 0 8) &&
    w27.S0.reg .r12 == some (.ptr 0 16) && keeps w27.S0 [.rbx, .r13, .r14, .r15] && w27.S0.mem == [] &&
    w27.S0.regions == [104] &&
    w27.S1.reg .rdi == some (mulGS (.reg .rbp)) && w27.S1.reg .rbp == some (mulGS (.reg .rbp)) &&
    w27.S1.reg .rsp == some (.ptr 0 0) && keeps w27.S1 [.r13, .r14, .r15] &&
    loadSym w27.S1.mem 0 0 8 == .retAddr && writesWithin w27.S1 [(0, 0, 8)] && w27.S1.regions == [104]) = true := by
  decide +kernel

theorem w36_ok : (w36.S0.reg .rdi == some (.lit 40) && w36.S0.reg .rbp == some (.reg .rax) &&
    w36.S0.reg .rsp == some (.ptr 0 0) && keeps w36.S0 [.r13, .r14, .r15] && loadSym w36.S0.mem 0 0 8 == .retAddr &&
    writesWithin w36.S0 [(0, 0, 8)] && w36.S0.regions == [104]) = true := by
  decide +kernel

theorem w39_ok : (w39.S1.reg .rsp == some (.ptr 0 8) && w39.S1.reg .r12 == some (.reg .rax) &&
    keeps w39.S1 [.rbp, .r13, .r14, .r15] && loadSym w39.S1.mem 1 0 8 == .load 0 16 8 &&
    loadSym w39.S1.mem 1 8 8 == .load 0 24 8 && loadSym w39.S1.mem 1 16 8 == .load 0 32 8 &&
    loadSym w39.S1.mem 1 24 8 == .load 0 40 8 && loadSym w39.S1.mem 1 32 8 == .reg .rbp &&
    loadSym w39.S1.mem 2 88 8 == .reg .rax && writesWithin w39.S1 [(1, 0, 40), (2, 88, 96)] &&
    w39.S1.regions == [104, 40, 96]) = true := by
  decide +kernel

theorem w46_ok : (w46.S0.reg .rbx == some (.lit 0) && w46.S0.reg .rbp == some (.load 1 16 8) &&
    w46.S0.reg .r13 == some (.load 1 8 8) && w46.S0.reg .r14 == some (shS (.reg .r14)) &&
    w46.S0.reg .rsp == some (.ptr 0 8) && keeps w46.S0 [.r12, .r15] && w46.S0.mem == [] &&
    w46.S0.regions == [104, 40]) = true := by
  decide +kernel

theorem w54_ok : (w54.S0.reg .rdi == some (.reg .r13) && w54.S0.reg .rsi == some (.reg .rbp) &&
    w54.S0.reg .rdx == some (.reg .r15) && w54.S0.reg .rsp == some (.ptr 0 0) && csOk w54.S0 &&
    loadSym w54.S0.mem 0 0 8 == .retAddr && writesWithin w54.S0 [(0, 0, 8)] && w54.S0.regions == [104]) = true := by
  decide +kernel

theorem w60_ok : (w60.S0.reg .rsp == some (.ptr 0 104) && X86.popsOk w60.S0 0 pops &&
    loadSym w60.S0.mem 1 0 8 == .lit 1 && loadSym w60.S0.mem 1 8 8 == .lit 0 &&
    loadSym w60.S0.mem 1 16 8 == .bin .or .W64 (.un .trunc .W32 (.reg .rdx)) (.bin .shl .W64 (.reg .rbx) (.lit 17)) &&
    loadSym w60.S0.mem 1 24 8 == .bin .shr .W64 (.reg .rbx) (.lit 47) && writesWithin w60.S0 [(1, 0, 32)] &&
    w60.S0.regions == [104, 32, 40] &&
    w60.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w60.S1.reg .r15 == some (XmulXAt.redT (.reg .r15) (.load 2 32 8)) && w60.S1.reg .rsp == some (.ptr 0 8) &&
    keeps w60.S1 [.rbp, .r12, .r13, .r14] && w60.S1.mem == [] && w60.S1.regions == [104, 32, 40] &&
    w60.S2.reg .rsp == some (.ptr 0 104) && X86.popsOk w60.S2 0 pops && loadSym w60.S2.mem 1 0 8 == .lit 0 &&
    loadSym w60.S2.mem 1 8 8 == .lit 0 && writesWithin w60.S2 [(1, 0, 16)] &&
    w60.S2.regions == [104, 32, 40]) = true := by
  decide +kernel

end

end X86.Pilot.DlogWalks
