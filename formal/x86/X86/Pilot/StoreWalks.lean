module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Store_57b0a0e0
public meta import X86.Code.F.Store_57b0a0e0
public meta import X86.Sym

/-!
# Walks of `cpu::execute::Mem::store`

From `scripts/walkgen.py Store`. Walk `wI` starts at directive `I`. Region 0 is the stack: 104 bytes up to the
return address's end, RSP at its offset in each walk; region 1 of `w13` the cell (21 bytes), region 2 the result's
first two bytes; region 1 of `w33` the result.
-/

namespace X86.Pilot.Store

open X86.Sym X86.Code.F.Store_57b0a0e0

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [104] [(.rsp, .ptr 0 96)]
/-- Walk `w13` from directive 13, `movb 20(%rax), %cl`; regions 1 at `.reg .rax`, 2 at `.reg .rbx`. -/
def S13 : SState := ((init [104, 21, 2] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0).withAlias (.reg .rbx) 2 0
/-- Walk `w33` from directive 33, `movq %rax, 8(%rbx)`; regions 1 at `.reg .rbx`. -/
def S33 : SState := (init [104, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0

sym_walk w0 := run code jumps [] 0 S0
sym_walk w13 := run code jumps [] 13 S13
sym_walk w33 := run code jumps [] 33 S33

theorem w0_ok : (keeps w0.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w0.S0.reg .rbx == some (.reg .rdi) && w0.S0.reg .rsi == some (.un .trunc .W32 (.reg .rdx)) &&
    w0.S0.reg .rdi == some (.reg .rsi) && w0.S0.reg .rbp == some (.un .trunc .W32 (.reg .rdx)) &&
    w0.S0.reg .rsp == some (.ptr 0 0) && w0.S0.reg .r14 == some (.reg .r8) && w0.S0.reg .r15 == some (.reg .rcx) &&
    loadSym w0.S0.mem 0 0 8 == .retAddr && loadSym w0.S0.mem 0 64 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 72 8 == .reg .r14 && loadSym w0.S0.mem 0 80 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 88 8 == .reg .rbp && writesWithin w0.S0 [(0, 0, 8), (0, 64, 96)] &&
    w0.S0.regions == [104] && loadSym w0.S0.mem 0 96 8 == .load 0 96 8) = true := by
  decide +kernel

theorem w13_ok : (keeps w13.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w13.S0.reg .rax == some (.lit 0) && w13.S0.reg .rbx == some (.load 0 64 8) &&
    w13.S0.reg .rcx == some (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load 1 20 1))) &&
    w13.S0.reg .rbp == some (.load 0 88 8) && w13.S0.reg .rsp == some (.ptr 0 104) &&
    w13.S0.reg .r14 == some (.load 0 72 8) && w13.S0.reg .r15 == some (.load 0 80 8) &&
    loadSym w13.S0.mem 2 0 1 == .lit 0 &&
loadSym w13.S0.mem 2 1 1 == .un (.bytes 0 1) .W64 (.ite (.cmp .eq .W8 (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8
      (.load 1 20 1))) (.lit 1)) (.lit 1) (.lit 0)) && loadSym w13.S0.mem 1 20 1 == .lit 2 &&
    loadSym w13.S0.mem 1 8 8 == .reg .r14 && loadSym w13.S0.mem 1 0 8 == .reg .r15 &&
    writesWithin w13.S0 [(1, 0, 16), (1, 20, 21), (2, 0, 2)] && w13.S0.regions == [104, 21, 2] &&
    keeps w13.S1 [.r9, .r10, .r11, .r12, .r13] && w13.S1.reg .rax == some (.lit 0) &&
    w13.S1.reg .rbx == some (.load 0 64 8) &&
    w13.S1.reg .rcx == some (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load 1 20 1))) &&
    w13.S1.reg .rdx == some (.load 1 0 8) && w13.S1.reg .rsi == some (.load 1 8 8) &&
    w13.S1.reg .rdi == some (.bin .xor .W64 (.load 1 0 8) (.reg .r15)) && w13.S1.reg .rbp == some (.load 0 88 8) &&
    w13.S1.reg .rsp == some (.ptr 0 104) &&
w13.S1.reg .r8 == some (.bin .or .W64 (.bin .xor .W64 (.load 1 8 8) (.reg .r14)) (.bin .xor .W64 (.load 1 0 8) (.reg
      .r15))) && w13.S1.reg .r14 == some (.load 0 72 8) && w13.S1.reg .r15 == some (.load 0 80 8) &&
    loadSym w13.S1.mem 2 0 1 == .lit 0 &&
loadSym w13.S1.mem 2 1 1 == .un (.bytes 0 1) .W64 (.ite (.cmp .eq .W8 (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8
      (.load 1 20 1))) (.lit 1)) (.lit 1) (.lit 0)) && loadSym w13.S1.mem 1 20 1 == .lit 2 &&
    loadSym w13.S1.mem 1 8 8 == .reg .r14 && loadSym w13.S1.mem 1 0 8 == .reg .r15 &&
    writesWithin w13.S1 [(1, 0, 16), (1, 20, 21), (2, 0, 2)] && w13.S1.regions == [104, 21, 2] && csOk w13.S2 &&
    keeps w13.S2 [.rax, .r9, .r10, .r11] &&
    w13.S2.reg .rcx == some (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load 1 20 1))) &&
    w13.S2.reg .rdx == some (.load 1 0 8) && w13.S2.reg .rsi == some (.load 1 8 8) &&
    w13.S2.reg .rdi == some (.ptr 0 8) && w13.S2.reg .rsp == some (.ptr 0 0) &&
w13.S2.reg .r8 == some (.bin .or .W64 (.bin .xor .W64 (.load 1 8 8) (.reg .r14)) (.bin .xor .W64 (.load 1 0 8) (.reg
      .r15))) && loadSym w13.S2.mem 0 0 8 == .retAddr && loadSym w13.S2.mem 0 8 4 == .lit 0 &&
    loadSym w13.S2.mem 0 48 8 == .lit 0 && loadSym w13.S2.mem 0 40 8 == .reg .r14 &&
    loadSym w13.S2.mem 0 32 8 == .reg .r15 && loadSym w13.S2.mem 0 24 8 == .load 1 8 8 &&
    loadSym w13.S2.mem 0 16 8 == .load 1 0 8 && loadSym w13.S2.mem 0 12 4 == .un .trunc .W32 (.reg .rbp) &&
    writesWithin w13.S2 [(0, 0, 56)] && w13.S2.regions == [104, 21, 2]) = true := by
  decide +kernel

theorem w33_ok : (keeps w33.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w33.S0.reg .rax == some (.bin .merge .W8 (.reg .rax) (.lit 1)) && w33.S0.reg .rbx == some (.load 0 64 8) &&
    w33.S0.reg .rbp == some (.load 0 88 8) && w33.S0.reg .rsp == some (.ptr 0 104) &&
    w33.S0.reg .r14 == some (.load 0 72 8) && w33.S0.reg .r15 == some (.load 0 80 8) &&
    loadSym w33.S0.mem 1 0 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 (.reg .rax) (.lit 1))) &&
    loadSym w33.S0.mem 1 8 8 == .reg .rax && writesWithin w33.S0 [(1, 0, 1), (1, 8, 16)] &&
    w33.S0.regions == [104, 16]) = true := by
  decide +kernel

/-- The cell's state byte as `cmpb` sees it. -/
def stB : Sym := .bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load 1 20 1))
/-- `sete`'s byte: the state was `Linked`. -/
def okB : Sym := .un (.bytes 0 1) .W64 (.ite (.cmp .eq .W8 stB (.lit 1)) (.lit 1) (.lit 0))

/-- What a return of `w13` leaves: the cell written, `Ok(state == 1)`, the pops. -/
def okOk (S : SState) : Bool :=
  popsOk S 0 [(.rbx, 64), (.r14, 72), (.r15, 80), (.rbp, 88)] && S.reg .rsp == some (.ptr 0 104) &&
    loadSym S.mem 2 0 1 == .lit 0 && loadSym S.mem 2 1 1 == okB && loadSym S.mem 1 20 1 == .lit 2 &&
    loadSym S.mem 1 8 8 == .reg .r14 && loadSym S.mem 1 0 8 == .reg .r15 &&
    writesWithin S [(1, 0, 16), (1, 20, 21), (2, 0, 2)] && S.regions == [104, 21, 2]

/-- What the call to `fault` sees: the fault in the frame at 8. -/
def errOk (S : SState) : Bool :=
  csOk S && S.reg .rdi == some (.ptr 0 8) && S.reg .rsp == some (.ptr 0 0) && loadSym S.mem 0 8 4 == .lit 0 &&
    loadSym S.mem 0 12 4 == .un .trunc .W32 (.reg .rbp) && loadSym S.mem 0 16 8 == .load 1 0 8 &&
    loadSym S.mem 0 24 8 == .load 1 8 8 && loadSym S.mem 0 32 8 == .reg .r15 &&
    loadSym S.mem 0 40 8 == .reg .r14 && loadSym S.mem 0 48 8 == .lit 0 && writesWithin S [(0, 0, 56)] &&
    S.regions == [104, 21, 2]

/-- The `Err` return: the tag, the box, the pops. -/
def errRet (S : SState) : Bool :=
  popsOk S 0 [(.rbx, 64), (.r14, 72), (.r15, 80), (.rbp, 88)] && S.reg .rsp == some (.ptr 0 104) &&
    loadSym S.mem 1 0 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 (.reg .rax) (.lit 1))) &&
    loadSym S.mem 1 8 8 == .reg .rax && writesWithin S [(1, 0, 1), (1, 8, 16)] && S.regions == [104, 16]

theorem w13_leaves : (okOk w13.S0 && okOk w13.S1 && errOk w13.S2 && errRet w33.S0) = true := by
  decide +kernel

end

end X86.Pilot.Store
