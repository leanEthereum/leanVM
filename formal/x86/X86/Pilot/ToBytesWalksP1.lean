module

public import X86.Pilot.ToBytesWalksA
public meta import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# The walks of `AggregateProof::to_bytes`'s phase: its head and the insertion

Drafted by `scripts/walkgen.py To_bytes --no-unroll --cuts ...` (`cuts`); see `ToBytesWalksA`.
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym X86.Code.F.To_bytes

@[expose] public section

/-- Walk `w102` from directive 102, `.LTo_bytes_11:`; regions 1 at `.reg .rsi`, 2 at `.load 1 8 8`. -/
def S102 : SState := (((init [288, 24, 48] [(.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg
    .rsi) 1 0).withAlias (.load 1 8 8) 2 0
/-- Walk `w131` from directive 131, `.LTo_bytes_16:`; regions 1 at `.reg .rbp`. -/
def S131 : SState := ((init [288, 56] [(.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbp) 1 0
/-- Walk `w145` from directive 145, `.LTo_bytes_31:`; regions 1 at `.bin .add .W64 (.reg .r10) (.bin .mul .W64
(.bin .add .W64 (.bin .shr .W64 (.reg .rcx) (.lit 1)) (.reg .r15)) (.lit 8))`, 2 at `.load 1 0 8`. -/
def S145 : SState := (((init [288, 8, 56] [(.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.reg .r10) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.reg .rcx) (.lit 1)) (.reg .r15)) (.lit 8))) 1
    0).withAlias (.load 1 0 8) 2 0
/-- Walk `w156` from directive 156, `.LTo_bytes_20:`; regions 1 at `.bin .add .W64 (.reg .r10) (.bin .mul .W64
(.reg .r15) (.lit 8))`, 2 at `.load 1 0 8`. -/
def S156 : SState := (((init [288, 8, 56] [(.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.reg .r10) (.bin .mul .W64 (.reg .r15) (.lit 8))) 1 0).withAlias (.load 1 0 8) 2 0
/-- Walk `w161` from directive 161, `.LTo_bytes_22:`. -/
def S161 : SState := (init [288] [(.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w168` from directive 168, `movq %r13, %r9`. -/
def S168 : SState := (init [288] [(.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w170` from directive 170, `.LTo_bytes_24:`; regions 1 at `.bin .add .W64 (.reg .r10) (.bin .mul .W64
(.reg .r15) (.lit 8))`. -/
def S170 : SState := ((init [288, 8] [(.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64
    (.reg .r10) (.bin .mul .W64 (.reg .r15) (.lit 8))) 1 0
/-- Walk `w181` from directive 181, `movq %r15, %r9`; regions 1 at `.reg .r13`. -/
def S181 : SState := ((init [288, 8] [(.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r13) 1 0

sym_walk w102 := run code jumps cuts 102 S102
sym_walk w131 := run code jumps cuts 131 S131
sym_walk w145 := run code jumps cuts 145 S145
sym_walk w156 := run code jumps cuts 156 S156
sym_walk w161 := run code jumps cuts 161 S161
sym_walk w168 := run code jumps cuts 168 S168
sym_walk w170 := run code jumps cuts 170 S170
sym_walk w181 := run code jumps cuts 181 S181

theorem w102_ok : (keeps w102.S4 [.r8, .r11, .r13, .r15] &&
    w102.S4.reg .rax == some (.bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.load 1 16 8) (.lit 56))) &&
    w102.S4.reg .rbx == some (.load 1 8 8) && w102.S4.reg .rsi == some (.bin .add .W64 (.lit 24) (.reg .rsi)) &&
    w102.S4.reg .rbp == some (.load 1 8 8) &&
    w102.S4.reg .rsp == some (.ptr 0 16) && w102.S4.reg .r9 == some (.lit 0) && w102.S4.reg .r10 == some (.lit 8) &&
    w102.S4.reg .r12 == some (.bin .mul .W64 (.load 1 16 8) (.lit 56)) && w102.S4.reg .r14 == some (.ptr 0 36) &&
    loadSym w102.S4.mem 0 24 8 == .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.load 1 16 8) (.lit 56)) &&
    loadSym w102.S4.mem 0 104 8 == .load 1 16 8 && loadSym w102.S4.mem 0 160 8 == .reg .rax &&
    loadSym w102.S4.mem 0 152 8 == .lit 8 && loadSym w102.S4.mem 0 144 8 == .reg .rax &&
    loadSym w102.S4.mem 0 184 8 == .bin .add .W64 (.lit 24) (.reg .rsi) &&
    loadSym w102.S4.mem 0 200 8 == .load 2 16 8 && loadSym w102.S4.mem 0 96 8 == .load 2 40 8 &&
    writesWithin w102.S4 [(0, 24, 32), (0, 96, 112), (0, 144, 168), (0, 184, 192), (0, 200, 208)] &&
    w102.S4.regions == [288, 24, 48]) = true := by
  decide +kernel

theorem w131_ok : (keeps w131.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w131.S0.reg .rsp == some (.ptr 0 16) && w131.S0.reg .r14 == some (.ptr 0 36) &&
    w131.S0.reg .r15 == some (.lit 0) && w131.S0.mem == [] && w131.S0.regions == [288, 56] &&
    keeps w131.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w131.S1.reg .rax == some (.load 1 48 8) && w131.S1.reg .rcx == some (.reg .r9) &&
    w131.S1.reg .rsp == some (.ptr 0 16) && w131.S1.reg .r14 == some (.ptr 0 36) &&
    w131.S1.reg .r15 == some (.lit 0) && w131.S1.mem == [] && w131.S1.regions == [288, 56] &&
    keeps w131.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w131.S2.reg .rax == some (.load 1 48 8) && w131.S2.reg .rsp == some (.ptr 0 16) &&
    w131.S2.reg .r14 == some (.ptr 0 36) && w131.S2.reg .r15 == some (.lit 0) && w131.S2.mem == [] &&
    w131.S2.regions == [288, 56]) = true := by
  decide +kernel

theorem w145_ok : (keeps w145.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w145.S0.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.bin .shr .W64 (.reg .rcx) (.lit 1))) &&
    w145.S0.reg .rdx == some (.reg .r15) && w145.S0.reg .rsi == some (.bin .shr .W64 (.reg .rcx) (.lit 1)) &&
    w145.S0.reg .rdi == some (.load 1 0 8) && w145.S0.reg .rsp == some (.ptr 0 16) &&
    w145.S0.reg .r14 == some (.ptr 0 36) &&
    w145.S0.reg .r15 == some (.ite (.and (.not (.cmp .ult .W64 (.load 2 48 8) (.reg .rax)))
      (.not (.cmp .eq .W64 (.load 2 48 8) (.reg .rax)))) (.reg .r15) (.bin .add .W64 (.bin .shr .W64 (.reg .rcx)
      (.lit 1)) (.reg .r15))) && w145.S0.mem == [] && w145.S0.regions == [288, 8, 56]) = true := by
  decide +kernel

theorem w156_ok : (keeps w156.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r9, .r11, .r12, .r13, .r15] &&
    w156.S0.reg .rcx == some (.load 1 0 8) && w156.S0.reg .rbp == some (.bin .add .W64 (.lit 56) (.reg .rbp)) &&
    w156.S0.reg .rsp == some (.ptr 0 16) && w156.S0.reg .r10 == some (.load 0 152 8) &&
    w156.S0.reg .r14 == some (.ptr 0 36) && w156.S0.mem == [] && w156.S0.regions == [288, 8, 56] &&
    keeps w156.S1 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w156.S1.reg .rcx == some (.load 1 0 8) && w156.S1.reg .rsp == some (.ptr 0 16) &&
    w156.S1.reg .r14 == some (.ptr 0 36) &&
w156.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.ite (.cmp .ult .W64 (.load 2 48 8) (.reg .rax)) (.lit 1) (.lit
      0))) && w156.S1.mem == [] && w156.S1.regions == [288, 8, 56]) = true := by
  decide +kernel

theorem w161_ok : (
    keeps w161.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w161.S0.reg .rsp == some (.ptr 0 16) && w161.S0.reg .r14 == some (.ptr 0 36) && w161.S0.mem == [] &&
    w161.S0.regions == [288] &&
    keeps w161.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w161.S1.reg .rdi == some (.ptr 0 144) && w161.S1.reg .rsp == some (.ptr 0 8) &&
    w161.S1.reg .r13 == some (.reg .r9) && w161.S1.reg .r14 == some (.ptr 0 36) &&
    loadSym w161.S1.mem 0 8 8 == .retAddr && writesWithin w161.S1 [(0, 8, 16)] &&
    w161.S1.regions == [288]) = true := by
  decide +kernel

theorem w168_ok : (keeps w168.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r11, .r12, .r13, .r15] &&
    w168.S0.reg .rsp == some (.ptr 0 16) && w168.S0.reg .r9 == some (.reg .r13) &&
    w168.S0.reg .r10 == some (.load 0 152 8) && w168.S0.reg .r14 == some (.ptr 0 36) && w168.S0.mem == [] &&
    w168.S0.regions == [288]) = true := by
  decide +kernel

theorem w170_ok : (keeps w170.S0 [.rax, .rbx, .rcx, .rsi, .rdi, .r8, .r11, .r12, .r15] &&
    w170.S0.reg .rdx == some (.bin .sub .W64 (.reg .r9) (.reg .r15)) &&
    w170.S0.reg .rbp == some (.bin .add .W64 (.lit 56) (.reg .rbp)) && w170.S0.reg .rsp == some (.ptr 0 16) &&
    w170.S0.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) && w170.S0.reg .r10 == some (.load 0 152 8) &&
    w170.S0.reg .r13 == some (.bin .add .W64 (.reg .r10) (.bin .mul .W64 (.reg .r15) (.lit 8))) &&
    w170.S0.reg .r14 == some (.ptr 0 36) && loadSym w170.S0.mem 0 160 8 == .bin .add .W64 (.reg .r9) (.lit 1) &&
    loadSym w170.S0.mem 1 0 8 == .reg .rbp && writesWithin w170.S0 [(0, 160, 168), (1, 0, 8)] &&
    w170.S0.regions == [288, 8] && keeps w170.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w170.S1.reg .rdx == some (.bin .shl .W64 (.bin .sub .W64 (.reg .r9) (.reg .r15)) (.lit 3)) &&
    w170.S1.reg .rsi == some (.bin .add .W64 (.reg .r10) (.bin .mul .W64 (.reg .r15) (.lit 8))) &&
w170.S1.reg .rdi == some (.bin .add .W64 (.bin .add .W64 (.reg .r10) (.bin .mul .W64 (.reg .r15) (.lit 8))) (.lit 8))
      && w170.S1.reg .rsp == some (.ptr 0 8) &&
    w170.S1.reg .r13 == some (.bin .add .W64 (.reg .r10) (.bin .mul .W64 (.reg .r15) (.lit 8))) &&
    w170.S1.reg .r14 == some (.ptr 0 36) && w170.S1.reg .r15 == some (.reg .r9) &&
    loadSym w170.S1.mem 0 8 8 == .retAddr && writesWithin w170.S1 [(0, 8, 16)] &&
    w170.S1.regions == [288, 8]) = true := by
  decide +kernel

theorem w181_ok : (keeps w181.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r11, .r12, .r13, .r15] &&
    w181.S0.reg .rbp == some (.bin .add .W64 (.lit 56) (.reg .rbp)) && w181.S0.reg .rsp == some (.ptr 0 16) &&
    w181.S0.reg .r9 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && w181.S0.reg .r10 == some (.load 0 152 8) &&
    w181.S0.reg .r14 == some (.ptr 0 36) && loadSym w181.S0.mem 0 160 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w181.S0.mem 1 0 8 == .reg .rbp && writesWithin w181.S0 [(0, 160, 168), (1, 0, 8)] &&
    w181.S0.regions == [288, 8]) = true := by
  decide +kernel

end

end X86.Pilot.ToBytesWalksA
