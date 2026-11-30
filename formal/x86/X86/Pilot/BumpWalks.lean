module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Bump_access_counts_e4dfe3e1
public meta import X86.Code.F.Bump_access_counts_e4dfe3e1
public meta import X86.Sym

/-!
# Walks of `cpu::execute::Mem::bump_access_counts`

From `scripts/walkgen.py Bump_access_counts`. Walk `wI` starts at directive `I`. Region 0 is the stack: 72 bytes up
to the return address's end (the call slot, the pushes, the return address), RSP at its offset in each walk; region 1
of `w13` cell `i` of the input, of `w18` the cell `at` returned (20 bytes); region 2 of `w18` the `Mem`'s header,
region 3 output slot `i`.
-/

namespace X86.Pilot.Bump

open X86.Sym X86.Code.F.Bump_access_counts_e4dfe3e1

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [72] [(.rsp, .ptr 0 64)]
/-- Walk `w13` from the loop head; region 1 at `r15 + 4 r13`. -/
def S13 : SState := (init [72, 4] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg
    .r13) (.lit 4))) 1 0
/-- Walk `w18` from directive 18, back from `at`; regions 1 at RAX, 2 at R12, 3 at `rbx + 4 r13`. -/
def S18 : SState := (((init [72, 20, 140, 4] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0).withAlias (.reg .r12) 2
    0).withAlias (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .r13) (.lit 4))) 3 0

sym_walk w0 := run code jumps [13] 0 S0
sym_walk w13 := run code jumps [13] 13 S13
sym_walk w18 := run code jumps [13] 18 S18

theorem w0_ok : (keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rbx == some (.reg .rcx) && w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r12 == some (.reg .rdi) &&
    w0.S0.reg .r13 == some (.lit 0) && w0.S0.reg .r14 == some (.reg .rdx) && w0.S0.reg .r15 == some (.reg .rsi) &&
    loadSym w0.S0.mem 0 16 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 24 8 == .reg .r12 && loadSym w0.S0.mem 0 32 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 40 8 == .reg .r14 && loadSym w0.S0.mem 0 48 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 56 8 == .reg .rbp && writesWithin w0.S0 [(0, 8, 64)] && w0.S0.regions == [72] &&
    loadSym w0.S0.mem 0 64 8 == .load 0 64 8) = true := by
  decide +kernel

theorem w13_ok : (keeps w13.S0 [.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w13.S0.reg .rsi == some (.load 1 0 4) && w13.S0.reg .rdi == some (.reg .r12) &&
    w13.S0.reg .rbp == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w13.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w13.S0.mem 0 0 8 == .retAddr && writesWithin w13.S0 [(0, 0, 8)] &&
    w13.S0.regions == [72, 4]) = true := by
  decide +kernel

/-- The cell's count. -/
def cnt : Sym := .load 1 16 4
/-- The count plus one, a `u32`. -/
def inc : Sym := .un .trunc .W32 (.bin .add .W64 cnt (.lit 1))
/-- `max(counts, count + 1)` as `cmova` computes it. -/
def mx : Sym := .ite (.and (.not (.cmp .ult .W32 (.load 2 136 4) inc)) (.not (.cmp .eq .W32 (.load 2 136 4) inc)))
  (.load 2 136 4) inc

/-- What a leaf of `w18` writes. -/
def wrOk (S : SState) : Bool :=
  loadSym S.mem 3 0 4 == cnt && loadSym S.mem 1 16 4 == inc && loadSym S.mem 2 136 4 == .un .trunc .W32 mx &&
    writesWithin S [(1, 16, 20), (2, 136, 140), (3, 0, 4)] && S.regions == [72, 20, 140, 4]

theorem w18_ok : (keeps w18.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w18.S0.reg .rsp == some (.ptr 0 8) && w18.S0.reg .r13 == some (.reg .rbp) && wrOk w18.S0 &&
    popsOk w18.S1 0 [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)] &&
    w18.S1.reg .rsp == some (.ptr 0 72) && wrOk w18.S1) = true := by
  decide +kernel

end

end X86.Pilot.Bump
