module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Extend_1a6ad599
public meta import X86.Code.F.Extend_1a6ad599
public meta import X86.Sym

/-!
# Walks of `aggregation::hints::Hints::extend`

From `scripts/walkgen.py Extend`, cut also at the copy's setup (directive 30), so a walk reaches at most one call.
Walk `wI` starts at directive `I`; the loop head is directive 15. Region 0 is the stack: 72 bytes up to the return
address's end (the call slot, `self` at 8, the pushes). `w0`: the entry (no streams: the return, else the loop head);
`w15`: other's entry `t` (region 1, its name's words) to `Hints::stream`; `w20`: back from it (region 1 other's entry,
region 2 the stream's header): to `grow_amortized`, the empty append and the next turn or the return, or the copy's
setup; `w53`: back from `grow_amortized` (`ud2` unless it succeeded) to the copy's setup; `w30`: to `memcpy`; `w38`:
back from `memcpy`, the lengths stored.
-/

namespace X86.Pilot.STE

open X86.Sym X86.Code.F.Extend_1a6ad599

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [72] [(.rsp, .ptr 0 64)]
/-- Walk `w15` from directive 15, `.LExtend_1a6ad599_2:`; regions 1 at `.bin .add .W64 (.reg .rbx) (.reg .r14)`. -/
def S15 : SState := (init [72, 24] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rbx) (.reg .r14)) 1 0
/-- Walk `w20` from directive 20, `movq %rax, %r15`; regions 1 at `.bin .add .W64 (.reg .rbx) (.reg .r14)`, 2 at
`.reg .rax`. -/
def S20 : SState := ((init [72, 48, 24] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rbx) (.reg .r14)) 1
    0).withAlias (.reg .rax) 2 0
/-- Walk `w38` from directive 38, `movq 16(%r15), %rsi`; regions 1 at `.reg .r15`, 2 at `.bin .add .W64 (.reg
.rbx) (.reg .r14)`. -/
def S38 : SState := ((init [72, 24, 48] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0).withAlias (.bin .add .W64 (.reg
    .rbx) (.reg .r14)) 2 0
/-- Walk `w53` from directive 53, `cmpq $-1, %rax`; regions 1 at `.reg .r15`. -/
def S53 : SState := (init [72, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0
/-- Walk `w30` from directive 30, `.LExtend_1a6ad599_7:` (the copy); regions 1 at `.reg .r15`. -/
def S30 : SState := (init [72, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0

sym_walk w0 := run code jumps [15] 0 S0
sym_walk w15 := run code jumps [15] 15 S15
sym_walk w20 := run code jumps [15, 30] 20 S20
sym_walk w38 := run code jumps [15] 38 S38
sym_walk w53 := run code jumps [15, 30] 53 S53
sym_walk w30 := run code jumps [15, 30] 30 S30

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rsp == some (.ptr 0 72) && loadSym w0.S0.mem 0 8 8 == .reg .rdi &&
    loadSym w0.S0.mem 0 16 8 == .reg .rbx && loadSym w0.S0.mem 0 24 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 32 8 == .reg .r13 && loadSym w0.S0.mem 0 40 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 48 8 == .reg .r15 && loadSym w0.S0.mem 0 56 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 8, 64)] && w0.S0.regions == [72] &&
    keeps w0.S1 [.rax, .rcx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w0.S1.reg .rbx == some (.reg .rsi) && w0.S1.reg .rdx == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) &&
w0.S1.reg .rbp == some (.bin .add .W64 (.bin .shl .W64 (.reg .rdx) (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .rdx) (.lit 4)) (.lit 2))) && w0.S1.reg .rsp == some (.ptr 0 8) && w0.S1.reg .r14 == some (.lit 0) &&
    loadSym w0.S1.mem 0 8 8 == .reg .rdi && loadSym w0.S1.mem 0 16 8 == .reg .rbx &&
    loadSym w0.S1.mem 0 24 8 == .reg .r12 && loadSym w0.S1.mem 0 32 8 == .reg .r13 &&
    loadSym w0.S1.mem 0 40 8 == .reg .r14 && loadSym w0.S1.mem 0 48 8 == .reg .r15 &&
    loadSym w0.S1.mem 0 56 8 == .reg .rbp && writesWithin w0.S1 [(0, 8, 64)] && w0.S1.regions == [72]) = true := by
  decide +kernel

theorem w15_ok : (csOk w15.S0 && keeps w15.S0 [.rax, .rcx, .r8, .r9, .r10, .r11] &&
    w15.S0.reg .rdx == some (.load 1 16 8) && w15.S0.reg .rsi == some (.load 1 8 8) &&
    w15.S0.reg .rdi == some (.load 0 8 8) && w15.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w15.S0.mem 0 0 8 == .retAddr && writesWithin w15.S0 [(0, 0, 8)] &&
    w15.S0.regions == [72, 24]) = true := by
  decide +kernel

theorem w20_ok : (keeps w20.S0 [.rbx, .rbp, .r9, .r10, .r11, .r14] &&
    w20.S0.reg .rax == some (.bin .sub .W64 (.load 2 0 8) (.load 2 16 8)) && w20.S0.reg .rcx == some (.lit 8) &&
    w20.S0.reg .rdx == some (.load 1 40 8) && w20.S0.reg .rsi == some (.load 2 16 8) &&
    w20.S0.reg .rdi == some (.reg .rax) && w20.S0.reg .rsp == some (.ptr 0 0) && w20.S0.reg .r8 == some (.lit 24) &&
    w20.S0.reg .r12 == some (.load 1 40 8) && w20.S0.reg .r13 == some (.load 1 32 8) &&
    w20.S0.reg .r15 == some (.reg .rax) && loadSym w20.S0.mem 0 0 8 == .retAddr && writesWithin w20.S0 [(0, 0, 8)] &&
    w20.S0.regions == [72, 48, 24] && keeps w20.S1 [.rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w20.S1.reg .rax == some (.bin .sub .W64 (.load 2 0 8) (.load 2 16 8)) &&
    w20.S1.reg .rsi == some (.bin .add .W64 (.load 1 40 8) (.load 2 16 8)) && w20.S1.reg .rsp == some (.ptr 0 8) &&
    w20.S1.reg .r12 == some (.load 1 40 8) && w20.S1.reg .r13 == some (.load 1 32 8) &&
    w20.S1.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && w20.S1.reg .r15 == some (.reg .rax) &&
    loadSym w20.S1.mem 1 40 8 == .lit 0 &&
    loadSym w20.S1.mem 2 16 8 == .bin .add .W64 (.load 1 40 8) (.load 2 16 8) &&
    writesWithin w20.S1 [(1, 40, 48), (2, 16, 24)] && w20.S1.regions == [72, 48, 24] &&
    keeps w20.S2 [.rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w20.S2.reg .rax == some (.bin .sub .W64 (.load 2 0 8) (.load 2 16 8)) &&
    w20.S2.reg .rbx == some (.load 0 16 8) &&
    w20.S2.reg .rsi == some (.bin .add .W64 (.load 1 40 8) (.load 2 16 8)) &&
    w20.S2.reg .rbp == some (.load 0 56 8) && w20.S2.reg .rsp == some (.ptr 0 72) &&
    w20.S2.reg .r12 == some (.load 0 24 8) && w20.S2.reg .r13 == some (.load 0 32 8) &&
    w20.S2.reg .r14 == some (.load 0 40 8) && w20.S2.reg .r15 == some (.load 0 48 8) &&
    loadSym w20.S2.mem 1 40 8 == .lit 0 &&
    loadSym w20.S2.mem 2 16 8 == .bin .add .W64 (.load 1 40 8) (.load 2 16 8) &&
    writesWithin w20.S2 [(1, 40, 48), (2, 16, 24)] && w20.S2.regions == [72, 48, 24] &&
    keeps w20.S3 [.rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w20.S3.reg .rsi == some (.load 2 16 8) && w20.S3.reg .rsp == some (.ptr 0 8) &&
    w20.S3.reg .r12 == some (.load 1 40 8) && w20.S3.reg .r13 == some (.load 1 32 8) &&
    w20.S3.reg .r15 == some (.reg .rax) && w20.S3.mem == [] && w20.S3.regions == [72, 48, 24]) = true := by
  decide +kernel

theorem w38_ok : (keeps w38.S0 [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w38.S0.reg .rsi == some (.bin .add .W64 (.reg .r12) (.load 1 16 8)) && w38.S0.reg .rsp == some (.ptr 0 8) &&
    w38.S0.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && loadSym w38.S0.mem 2 40 8 == .lit 0 &&
    loadSym w38.S0.mem 1 16 8 == .bin .add .W64 (.reg .r12) (.load 1 16 8) &&
    writesWithin w38.S0 [(1, 16, 24), (2, 40, 48)] && w38.S0.regions == [72, 24, 48] &&
    keeps w38.S1 [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] && w38.S1.reg .rbx == some (.load 0 16 8) &&
    w38.S1.reg .rsi == some (.bin .add .W64 (.reg .r12) (.load 1 16 8)) && w38.S1.reg .rbp == some (.load 0 56 8) &&
    w38.S1.reg .rsp == some (.ptr 0 72) && w38.S1.reg .r12 == some (.load 0 24 8) &&
    w38.S1.reg .r13 == some (.load 0 32 8) && w38.S1.reg .r14 == some (.load 0 40 8) &&
    w38.S1.reg .r15 == some (.load 0 48 8) && loadSym w38.S1.mem 2 40 8 == .lit 0 &&
    loadSym w38.S1.mem 1 16 8 == .bin .add .W64 (.reg .r12) (.load 1 16 8) &&
    writesWithin w38.S1 [(1, 16, 24), (2, 40, 48)] && w38.S1.regions == [72, 24, 48]) = true := by
  decide +kernel

theorem w53_ok : (csOk w53.S0 && keeps w53.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w53.S0.reg .rsp == some (.ptr 0 8) && w53.S0.mem == [] && w53.S0.regions == [72, 24] &&
    keeps w53.S1 [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w53.S1.reg .rsi == some (.load 1 16 8) && w53.S1.reg .rsp == some (.ptr 0 8) && w53.S1.mem == [] &&
    w53.S1.regions == [72, 24]) = true := by
  decide +kernel

theorem w30_ok : (csOk w30.S0 && keeps w30.S0 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w30.S0.reg .rax == some (.bin .mul .W64 (.reg .r12) (.lit 8)) &&
    w30.S0.reg .rdx == some (.bin .add .W64 (.bin .mul .W64 (.reg .r12) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.reg .r12) (.lit 8)) (.lit 2))) && w30.S0.reg .rsi == some (.reg .r13) &&
    w30.S0.reg .rdi == some (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .add .W64 (.reg .rsi) (.bin .mul .W64
      (.reg .rsi) (.lit 2))) (.lit 3))) && w30.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w30.S0.mem 0 0 8 == .retAddr && writesWithin w30.S0 [(0, 0, 8)] &&
    w30.S0.regions == [72, 24]) = true := by
  decide +kernel

/-- The pops at the returns. -/
def pops : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

theorem w0_ks : keeps w0.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

theorem w20_pop : popsOk w20.S2 0 pops = true := by
  decide +kernel

theorem w38_pop : popsOk w38.S1 0 pops = true := by
  decide +kernel

theorem w15_ks : keeps w15.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

theorem w53_ks : keeps w53.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

theorem w20_w3 : writesWithin w20.S3 [] = true := by
  decide +kernel

theorem w53_w1 : writesWithin w53.S1 [] = true := by
  decide +kernel

end

end X86.Pilot.STE
