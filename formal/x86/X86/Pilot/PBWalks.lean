module

public import X86.Spec.Kit
public import X86.Code.F.Plan
public meta import X86.Code.F.Plan
public meta import X86.Sym

/-!
# The walks of `Plan`, drafted by walkgen, kept as written

Written by `scripts/walkgen.py Plan`: a draft for a pilot's walks module. Walk `wI` starts at directive `I`; the cuts
are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 320 bytes up to the return
address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.PBWalks

open X86.Sym X86.Code.F.Plan

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := (init [320] [(.rsp, .ptr 0 312)]).withAlign 0 4
/-- Walk `w19` from directive 19, `movq 16(%r15), %r15`. -/
def S19 : SState := (init [320] [(.r15, .ptr 0 240), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w37` from directive 37, `movq %r15, %rcx`. -/
def S37 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w51` from directive 51, `.LPlan_7:`; regions 1 at `.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg
.rcx) (.lit 8))`, 2 at `.bin .add .W64 (.reg .rbp) (.bin .shl .W64 (.load 1 0 8) (.lit 6))`, 3 at `.reg .rax`. -/
def S51 : SState := ((((init [320, 8, 64, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg
    .rbx) (.bin .mul .W64 (.reg .rcx) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.reg .rbp) (.bin .shl .W64 (.load 1 0
    8) (.lit 6))) 2 0).withAlias (.reg .rax) 3 0
/-- Walk `w67` from directive 67, `.LPlan_9:`. -/
def S67 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w84` from directive 84, `.LPlan_30:`; regions 1 at `.bin .add .W64 (.reg .r13) (.reg .rbx)` -8. -/
def S84 : SState := ((init [320, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r13) (.reg
    .rbx)) 1 8
/-- Walk `w102` from directive 102, `.LPlan_35:`. -/
def S102 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w117` from directive 117, `cmpq $-1, %rax`. -/
def S117 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w130` from directive 130, `xorl %ebp, %ebp`. -/
def S130 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w140` from directive 140, `movq 8(%r13), %rdi`. -/
def S140 : SState := (init [320] [(.r13, .ptr 0 40), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w152` from directive 152, `.LPlan_13:`; regions 1 at `.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg
.rbp) (.lit 8))`, 2 at `.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.lit 8))`, 3 at `.bin .add
.W64 (.reg .r15) (.bin .shl .W64 (.load 1 0 8) (.lit 6))`, 4 at `.bin .add .W64 (.reg .rax) (.reg .r13)`. -/
def S152 : SState := (((((init [320, 8, 8, 64, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg
    .rdi) (.bin .mul .W64 (.reg .rbp) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0
    8) (.lit 8))) 2 0).withAlias (.bin .add .W64 (.reg .r15) (.bin .shl .W64 (.load 1 0 8) (.lit 6))) 3 0).withAlias
    (.bin .add .W64 (.reg .rax) (.reg .r13)) 4 0
/-- Walk `w170` from directive 170, `movq %r15, %rdx`; regions 1 at `.bin .add .W64 (.load 0 96 8) (.reg .r13)`. -/
def S170 : SState := ((init [320, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 96 8)
    (.reg .r13)) 1 0
/-- Walk `w184` from directive 184, `.LPlan_18:`. -/
def S184 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w189` from directive 189, `.LPlan_20:`. -/
def S189 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w204` from directive 204, `.LPlan_22:`; regions 1 at `.bin .add .W64 (.reg .rbx) (.reg .r12)`, 2 at
`.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))`, 3 at `.bin .add .W64 (.reg .rax) (.bin
.shl .W64 (.reg .r13) (.lit 6))`. -/
def S204 : SState := ((((init [320, 8, 64, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg
    .rbx) (.reg .r12)) 1 0).withAlias (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))) 2
    0).withAlias (.bin .add .W64 (.reg .rax) (.bin .shl .W64 (.reg .r13) (.lit 6))) 3 0
/-- Walk `w219` from directive 219, `movq 32(%rsp), %rax`; regions 1 at `.bin .add .W64 (.load 0 48 8) (.bin .shl
.W64 (.reg .r13) (.lit 6))`. -/
def S219 : SState := ((init [320, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 48 8)
    (.bin .shl .W64 (.reg .r13) (.lit 6))) 1 0
/-- Walk `w233` from directive 233, `.LPlan_27:`; regions 1 at `.load 0 232 8`. -/
def S233 : SState := ((init [320, 96] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 232 8) 1 0

sym_walk w0 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 0 S0
sym_walk w19 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 19 S19
sym_walk w37 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 37 S37
sym_walk w51 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 51 S51
sym_walk w67 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 67 S67
sym_walk w84 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 84 S84
sym_walk w102 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 102 S102
sym_walk w117 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 117 S117
sym_walk w130 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 130 S130
sym_walk w140 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 140 S140
sym_walk w152 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 152 S152
sym_walk w170 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 170 S170
sym_walk w184 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 184 S184
sym_walk w189 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 189 S189
sym_walk w204 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 204 S204
sym_walk w219 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 219 S219
sym_walk w233 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 233 S233

theorem w0_ok : (keeps w0.S0 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11] && w0.S0.reg .rdx == some (.reg .rcx) &&
    w0.S0.reg .rsi == some (.reg .rdx) && w0.S0.reg .rdi == some (.ptr 0 240) &&
    w0.S0.reg .rbp == some (.reg .rdx) && w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r12 == some (.reg .rsi) &&
    w0.S0.reg .r13 == some (.reg .rcx) && w0.S0.reg .r14 == some (.reg .r9) && w0.S0.reg .r15 == some (.ptr 0 240) &&
    loadSym w0.S0.mem 0 8 8 == .retAddr && loadSym w0.S0.mem 0 232 8 == .reg .rdi &&
    loadSym w0.S0.mem 0 24 8 == .reg .r8 && loadSym w0.S0.mem 0 264 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 272 8 == .reg .r12 && loadSym w0.S0.mem 0 280 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 288 8 == .reg .r14 && loadSym w0.S0.mem 0 296 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 304 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 8, 16), (0, 24, 32), (0, 232, 240), (0, 264, 312)] &&
    w0.S0.regions == [320]) = true := by
  decide +kernel

theorem w19_ok : (keeps w19.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w19.S0.reg .rax == some (.lit 1) && w19.S0.reg .rbx == some (.load 0 248 8) &&
    w19.S0.reg .rcx == some (.lit 0) && w19.S0.reg .rdi == some (.bin .shl .W64 (.load 0 256 8) (.lit 6)) &&
    w19.S0.reg .rsp == some (.ptr 0 16) && w19.S0.reg .r15 == some (.lit 0) &&
    loadSym w19.S0.mem 0 128 8 == .lit 0 && loadSym w19.S0.mem 0 120 8 == .lit 1 &&
    loadSym w19.S0.mem 0 112 8 == .lit 0 && writesWithin w19.S0 [(0, 112, 136)] && w19.S0.regions == [320] &&
    keeps w19.S1 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w19.S1.reg .rax == some (.lit 1) &&
    w19.S1.reg .rbx == some (.load 0 248 8) && w19.S1.reg .rcx == some (.lit 0) &&
    w19.S1.reg .rdi == some (.bin .shl .W64 (.load 0 256 8) (.lit 6)) && w19.S1.reg .rsp == some (.ptr 0 16) &&
    w19.S1.reg .r15 == some (.load 0 256 8) && loadSym w19.S1.mem 0 128 8 == .lit 0 &&
    loadSym w19.S1.mem 0 120 8 == .lit 1 && loadSym w19.S1.mem 0 112 8 == .lit 0 &&
    writesWithin w19.S1 [(0, 112, 136)] && w19.S1.regions == [320] &&
    keeps w19.S2 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
w19.S2.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.load 0 256 8) (.lit 58)) (.ite (.not (.cmp .eq .W64 (.bin
      .shr .W64 (.load 0 256 8) (.lit 58)) (.lit 0))) (.lit 1) (.lit 0))) &&
    w19.S2.reg .rbx == some (.load 0 248 8) && w19.S2.reg .rsi == some (.lit 1) &&
    w19.S2.reg .rdi == some (.bin .shl .W64 (.load 0 256 8) (.lit 6)) && w19.S2.reg .rsp == some (.ptr 0 8) &&
    w19.S2.reg .r15 == some (.load 0 256 8) && loadSym w19.S2.mem 0 8 8 == .retAddr &&
    writesWithin w19.S2 [(0, 8, 16)] && w19.S2.regions == [320] &&
    keeps w19.S3 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
w19.S3.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.load 0 256 8) (.lit 58)) (.ite (.not (.cmp .eq .W64 (.bin
      .shr .W64 (.load 0 256 8) (.lit 58)) (.lit 0))) (.lit 1) (.lit 0))) &&
    w19.S3.reg .rdi == some (.bin .shl .W64 (.load 0 256 8) (.lit 6)) && w19.S3.reg .rsp == some (.ptr 0 16) &&
    w19.S3.reg .r15 == some (.load 0 256 8) && w19.S3.mem == [] && w19.S3.regions == [320]) = true := by
  decide +kernel

theorem w37_ok : (csOk w37.S0 && keeps w37.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w37.S0.reg .rcx == some (.reg .r15) && w37.S0.reg .rsp == some (.ptr 0 16) && w37.S0.mem == [] &&
    w37.S0.regions == [320] &&
    keeps w37.S1 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w37.S1.reg .rcx == some (.reg .r15) && w37.S1.reg .rsp == some (.ptr 0 16) && w37.S1.reg .r15 == some (.lit 0) &&
    loadSym w37.S1.mem 0 128 8 == .lit 0 && loadSym w37.S1.mem 0 120 8 == .reg .rax &&
    loadSym w37.S1.mem 0 112 8 == .reg .r15 && writesWithin w37.S1 [(0, 112, 136)] && w37.S1.regions == [320] &&
    csOk w37.S2 && keeps w37.S2 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w37.S2.reg .rcx == some (.lit 0) &&
    w37.S2.reg .rsp == some (.ptr 0 16) && loadSym w37.S2.mem 0 128 8 == .lit 0 &&
    loadSym w37.S2.mem 0 120 8 == .reg .rax && loadSym w37.S2.mem 0 112 8 == .reg .r15 &&
    writesWithin w37.S2 [(0, 112, 136)] && w37.S2.regions == [320]) = true := by
  decide +kernel

theorem w51_ok : (csOk w51.S0 && keeps w51.S0 [.rax, .rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w51.S0.reg .rdx == some (.load 1 0 8) && w51.S0.reg .rsp == some (.ptr 0 16) && w51.S0.mem == [] &&
    w51.S0.regions == [320, 8, 64, 64] && csOk w51.S1 && keeps w51.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w51.S1.reg .rax == some (.bin .add .W64 (.lit 64) (.reg .rax)) &&
    w51.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w51.S1.reg .rdx == some (.bin .shl .W64 (.load 1 0 8) (.lit 6)) && w51.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym w51.S1.mem 3 24 8 == .load 2 24 8 && loadSym w51.S1.mem 3 16 8 == .load 2 16 8 &&
    loadSym w51.S1.mem 3 8 8 == .load 2 8 8 && loadSym w51.S1.mem 3 0 8 == .load 2 0 8 &&
    loadSym w51.S1.mem 3 56 8 == .load 2 56 8 && loadSym w51.S1.mem 3 48 8 == .load 2 48 8 &&
    loadSym w51.S1.mem 3 40 8 == .load 2 40 8 && loadSym w51.S1.mem 3 32 8 == .load 2 32 8 &&
    writesWithin w51.S1 [(3, 0, 64)] && w51.S1.regions == [320, 8, 64, 64]) = true := by
  decide +kernel

theorem w67_ok : (keeps w67.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w67.S0.reg .rdx == some (.reg .r15) && w67.S0.reg .rsi == some (.lit 18446744073709551615) &&
    w67.S0.reg .rdi == some (.ptr 0 208) && w67.S0.reg .rsp == some (.ptr 0 8) &&
    w67.S0.reg .r14 == some (.reg .r15) && loadSym w67.S0.mem 0 8 8 == .retAddr &&
    loadSym w67.S0.mem 0 80 8 == .reg .r15 && loadSym w67.S0.mem 0 72 8 == .load 0 120 8 &&
    loadSym w67.S0.mem 0 64 8 == .load 0 112 8 && writesWithin w67.S0 [(0, 8, 16), (0, 64, 88)] &&
    w67.S0.regions == [320] && keeps w67.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w67.S1.reg .rax == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) &&
    w67.S1.reg .rbx == some (.lit 0) && w67.S1.reg .rcx == some (.load 0 24 8) &&
    w67.S1.reg .rbp == some (.load 0 112 8) && w67.S1.reg .rsp == some (.ptr 0 16) &&
w67.S1.reg .r13 == some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.bin .add .W64 (.reg
      .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) (.lit 8)))) && w67.S1.reg .r14 == some (.reg .r15) &&
loadSym w67.S1.mem 0 32 8 == .bin .add .W64 (.bin .shl .W64 (.reg .r14) (.lit 4)) (.bin .mul .W64 (.bin .shl .W64
      (.reg .r14) (.lit 4)) (.lit 2)) && loadSym w67.S1.mem 0 80 8 == .reg .r15 &&
    loadSym w67.S1.mem 0 72 8 == .load 0 120 8 && loadSym w67.S1.mem 0 64 8 == .load 0 112 8 &&
    writesWithin w67.S1 [(0, 32, 40), (0, 64, 88)] && w67.S1.regions == [320]) = true := by
  decide +kernel

theorem w84_ok : (keeps w84.S0 [.rbx, .rbp, .r9, .r10, .r11, .r13, .r14] &&
    w84.S0.reg .rax == some (.bin .sub .W64 (.reg .rbp) (.reg .r14)) && w84.S0.reg .rcx == some (.lit 1) &&
    w84.S0.reg .rdx == some (.load 1 8 8) && w84.S0.reg .rsi == some (.reg .r14) &&
    w84.S0.reg .rdi == some (.ptr 0 64) && w84.S0.reg .rsp == some (.ptr 0 8) && w84.S0.reg .r8 == some (.lit 64) &&
    w84.S0.reg .r12 == some (.load 1 0 8) && w84.S0.reg .r15 == some (.load 1 8 8) &&
    loadSym w84.S0.mem 0 8 8 == .retAddr && writesWithin w84.S0 [(0, 8, 16)] && w84.S0.regions == [320, 16] &&
    keeps w84.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w84.S1.reg .rax == some (.bin .sub .W64 (.reg .rbp) (.reg .r14)) &&
    w84.S1.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) &&
    w84.S1.reg .rdx == some (.bin .add .W64 (.load 1 8 8) (.reg .r14)) &&
    w84.S1.reg .rsi == some (.lit 18446744073709551615) && w84.S1.reg .rdi == some (.ptr 0 208) &&
    w84.S1.reg .rsp == some (.ptr 0 8) && w84.S1.reg .r12 == some (.load 1 0 8) &&
    w84.S1.reg .r14 == some (.bin .add .W64 (.load 1 8 8) (.reg .r14)) && w84.S1.reg .r15 == some (.load 1 8 8) &&
    loadSym w84.S1.mem 0 8 8 == .retAddr && loadSym w84.S1.mem 0 80 8 == .bin .add .W64 (.load 1 8 8) (.reg .r14) &&
    writesWithin w84.S1 [(0, 8, 16), (0, 80, 88)] && w84.S1.regions == [320, 16] &&
    keeps w84.S2 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w84.S2.reg .rax == some (.bin .sub .W64 (.reg .rbp) (.reg .r14)) &&
    w84.S2.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) && w84.S2.reg .rsp == some (.ptr 0 16) &&
    w84.S2.reg .r12 == some (.load 1 0 8) && w84.S2.reg .r14 == some (.bin .add .W64 (.load 1 8 8) (.reg .r14)) &&
    w84.S2.reg .r15 == some (.load 1 8 8) && loadSym w84.S2.mem 0 80 8 == .bin .add .W64 (.load 1 8 8) (.reg .r14) &&
    writesWithin w84.S2 [(0, 80, 88)] && w84.S2.regions == [320, 16] &&
    keeps w84.S3 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w84.S3.reg .rax == some (.bin .sub .W64 (.reg .rbp) (.reg .r14)) &&
    w84.S3.reg .rdx == some (.bin .shl .W64 (.load 1 8 8) (.lit 6)) && w84.S3.reg .rsi == some (.load 1 0 8) &&
    w84.S3.reg .rdi == some (.bin .add .W64 (.load 0 72 8) (.bin .shl .W64 (.reg .r14) (.lit 6))) &&
    w84.S3.reg .rsp == some (.ptr 0 8) && w84.S3.reg .r12 == some (.load 1 0 8) &&
    w84.S3.reg .r15 == some (.load 1 8 8) && loadSym w84.S3.mem 0 8 8 == .retAddr &&
    writesWithin w84.S3 [(0, 8, 16)] && w84.S3.regions == [320, 16]) = true := by
  decide +kernel

theorem w102_ok : (keeps w102.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w102.S0.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) &&
    w102.S0.reg .rdx == some (.bin .add .W64 (.reg .r15) (.reg .r14)) &&
    w102.S0.reg .rsi == some (.lit 18446744073709551615) && w102.S0.reg .rdi == some (.ptr 0 208) &&
    w102.S0.reg .rsp == some (.ptr 0 8) && w102.S0.reg .r14 == some (.bin .add .W64 (.reg .r15) (.reg .r14)) &&
    loadSym w102.S0.mem 0 8 8 == .retAddr && loadSym w102.S0.mem 0 80 8 == .bin .add .W64 (.reg .r15) (.reg .r14) &&
    writesWithin w102.S0 [(0, 8, 16), (0, 80, 88)] && w102.S0.regions == [320] &&
    keeps w102.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w102.S1.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) && w102.S1.reg .rsp == some (.ptr 0 16) &&
    w102.S1.reg .r14 == some (.bin .add .W64 (.reg .r15) (.reg .r14)) &&
    loadSym w102.S1.mem 0 80 8 == .bin .add .W64 (.reg .r15) (.reg .r14) && writesWithin w102.S1 [(0, 80, 88)] &&
    w102.S1.regions == [320]) = true := by
  decide +kernel

theorem w117_ok : (csOk w117.S0 && keeps w117.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w117.S0.reg .rsp == some (.ptr 0 16) && w117.S0.mem == [] && w117.S0.regions == [320] &&
    keeps w117.S1 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w117.S1.reg .rdx == some (.bin .shl .W64 (.reg .r15) (.lit 6)) && w117.S1.reg .rsi == some (.reg .r12) &&
    w117.S1.reg .rdi == some (.bin .add .W64 (.load 0 72 8) (.bin .shl .W64 (.load 0 80 8) (.lit 6))) &&
    w117.S1.reg .rbp == some (.load 0 64 8) && w117.S1.reg .rsp == some (.ptr 0 8) &&
    w117.S1.reg .r14 == some (.load 0 80 8) && loadSym w117.S1.mem 0 8 8 == .retAddr &&
    writesWithin w117.S1 [(0, 8, 16)] && w117.S1.regions == [320]) = true := by
  decide +kernel

theorem w130_ok : (keeps w130.S0 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w130.S0.reg .rdx == some (.reg .r14) && w130.S0.reg .rsi == some (.load 0 72 8) &&
    w130.S0.reg .rdi == some (.ptr 0 40) && w130.S0.reg .rbp == some (.lit 0) &&
    w130.S0.reg .rsp == some (.ptr 0 8) && w130.S0.reg .r13 == some (.ptr 0 40) &&
    w130.S0.reg .r15 == some (.load 0 72 8) && loadSym w130.S0.mem 0 8 8 == .retAddr &&
    loadSym w130.S0.mem 0 104 8 == .lit 0 && loadSym w130.S0.mem 0 96 8 == .lit 1 &&
    loadSym w130.S0.mem 0 88 8 == .lit 0 && writesWithin w130.S0 [(0, 8, 16), (0, 88, 112)] &&
    w130.S0.regions == [320]) = true := by
  decide +kernel

theorem w140_ok : (keeps w140.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w140.S0.reg .rbx == some (.load 0 56 8) && w140.S0.reg .rdi == some (.load 0 48 8) &&
    w140.S0.reg .rsp == some (.ptr 0 16) && w140.S0.reg .r13 == some (.ptr 0 40) && w140.S0.mem == [] &&
    w140.S0.regions == [320] && keeps w140.S1 [.rcx, .rsi, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w140.S1.reg .rax == some (.lit 1) && w140.S1.reg .rbx == some (.bin .shl .W64 (.load 0 56 8) (.lit 3)) &&
    w140.S1.reg .rdx == some (.load 0 216 8) && w140.S1.reg .rdi == some (.load 0 48 8) &&
    w140.S1.reg .rbp == some (.lit 0) && w140.S1.reg .rsp == some (.ptr 0 16) &&
    w140.S1.reg .r12 == some (.load 0 224 8) && w140.S1.reg .r13 == some (.lit 0) &&
    loadSym w140.S1.mem 0 24 8 == .reg .r15 && loadSym w140.S1.mem 0 32 8 == .load 0 48 8 &&
    writesWithin w140.S1 [(0, 24, 40)] && w140.S1.regions == [320]) = true := by
  decide +kernel

theorem w152_ok : (csOk w152.S0 && keeps w152.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w152.S0.reg .rcx == some (.load 1 0 8) && w152.S0.reg .rsp == some (.ptr 0 16) && w152.S0.mem == [] &&
    w152.S0.regions == [320, 8, 8, 64, 64] && csOk w152.S1 &&
    keeps w152.S1 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w152.S1.reg .rcx == some (.load 1 0 8) &&
    w152.S1.reg .rsp == some (.ptr 0 16) && loadSym w152.S1.mem 2 0 8 == .reg .rbp &&
    writesWithin w152.S1 [(2, 0, 8)] && w152.S1.regions == [320, 8, 8, 64, 64] &&
    keeps w152.S2 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w152.S2.reg .rbx == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .rbx)) &&
    w152.S2.reg .rcx == some (.bin .shl .W64 (.load 1 0 8) (.lit 6)) &&
    w152.S2.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w152.S2.reg .rsp == some (.ptr 0 16) &&
    w152.S2.reg .r13 == some (.bin .add .W64 (.lit 64) (.reg .r13)) &&
    loadSym w152.S2.mem 0 104 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w152.S2.mem 4 24 8 == .load 3 24 8 && loadSym w152.S2.mem 4 16 8 == .load 3 16 8 &&
    loadSym w152.S2.mem 4 8 8 == .load 3 8 8 && loadSym w152.S2.mem 4 0 8 == .load 3 0 8 &&
    loadSym w152.S2.mem 4 56 8 == .load 3 56 8 && loadSym w152.S2.mem 4 48 8 == .load 3 48 8 &&
    loadSym w152.S2.mem 4 40 8 == .load 3 40 8 && loadSym w152.S2.mem 4 32 8 == .load 3 32 8 &&
    loadSym w152.S2.mem 0 136 8 == .load 3 24 8 && loadSym w152.S2.mem 0 128 8 == .load 3 16 8 &&
    loadSym w152.S2.mem 0 120 8 == .load 3 8 8 && loadSym w152.S2.mem 0 112 8 == .load 3 0 8 &&
    loadSym w152.S2.mem 0 168 8 == .load 3 56 8 && loadSym w152.S2.mem 0 160 8 == .load 3 48 8 &&
    loadSym w152.S2.mem 0 152 8 == .load 3 40 8 && loadSym w152.S2.mem 0 144 8 == .load 3 32 8 &&
    loadSym w152.S2.mem 2 0 8 == .reg .rbp && writesWithin w152.S2 [(0, 104, 176), (2, 0, 8), (4, 0, 64)] &&
    w152.S2.regions == [320, 8, 8, 64, 64] &&
    keeps w152.S3 [.rax, .rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w152.S3.reg .rcx == some (.bin .shl .W64 (.load 1 0 8) (.lit 6)) && w152.S3.reg .rdi == some (.ptr 0 88) &&
    w152.S3.reg .rsp == some (.ptr 0 8) && w152.S3.reg .r15 == some (.reg .rdx) &&
    loadSym w152.S3.mem 0 8 8 == .retAddr && loadSym w152.S3.mem 0 136 8 == .load 3 24 8 &&
    loadSym w152.S3.mem 0 128 8 == .load 3 16 8 && loadSym w152.S3.mem 0 120 8 == .load 3 8 8 &&
    loadSym w152.S3.mem 0 112 8 == .load 3 0 8 && loadSym w152.S3.mem 0 168 8 == .load 3 56 8 &&
    loadSym w152.S3.mem 0 160 8 == .load 3 48 8 && loadSym w152.S3.mem 0 152 8 == .load 3 40 8 &&
    loadSym w152.S3.mem 0 144 8 == .load 3 32 8 && loadSym w152.S3.mem 2 0 8 == .reg .rbp &&
    writesWithin w152.S3 [(0, 8, 16), (0, 112, 176), (2, 0, 8)] &&
    w152.S3.regions == [320, 8, 8, 64, 64]) = true := by
  decide +kernel

theorem w170_ok : (keeps w170.S0 [.rcx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w170.S0.reg .rax == some (.load 0 96 8) &&
    w170.S0.reg .rbx == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .rbx)) &&
    w170.S0.reg .rdx == some (.reg .r15) && w170.S0.reg .rdi == some (.load 0 32 8) &&
    w170.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w170.S0.reg .rsp == some (.ptr 0 16) &&
    w170.S0.reg .r13 == some (.bin .add .W64 (.lit 64) (.reg .r13)) && w170.S0.reg .r15 == some (.load 0 24 8) &&
    loadSym w170.S0.mem 0 104 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w170.S0.mem 1 24 8 == .load 0 136 8 && loadSym w170.S0.mem 1 16 8 == .load 0 128 8 &&
    loadSym w170.S0.mem 1 8 8 == .load 0 120 8 && loadSym w170.S0.mem 1 0 8 == .load 0 112 8 &&
    loadSym w170.S0.mem 1 56 8 == .load 0 168 8 && loadSym w170.S0.mem 1 48 8 == .load 0 160 8 &&
    loadSym w170.S0.mem 1 40 8 == .load 0 152 8 && loadSym w170.S0.mem 1 32 8 == .load 0 144 8 &&
    writesWithin w170.S0 [(0, 104, 112), (1, 0, 64)] && w170.S0.regions == [320, 64]) = true := by
  decide +kernel

theorem w184_ok : (csOk w184.S0 && keeps w184.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w184.S0.reg .rsp == some (.ptr 0 16) && w184.S0.mem == [] && w184.S0.regions == [320] && csOk w184.S1 &&
    keeps w184.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w184.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w184.S1.mem 0 8 8 == .retAddr && writesWithin w184.S1 [(0, 8, 16)] &&
    w184.S1.regions == [320]) = true := by
  decide +kernel

theorem w189_ok : (keeps w189.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w189.S0.reg .rax == some (.load 0 224 8) && w189.S0.reg .rsp == some (.ptr 0 16) &&
    w189.S0.reg .r14 == some (.ite (.cmp .ult .W64 (.load 0 224 8) (.reg .r14)) (.load 0 224 8) (.reg .r14)) &&
    loadSym w189.S0.mem 0 56 8 == .lit 0 && loadSym w189.S0.mem 0 48 8 == .lit 1 &&
    loadSym w189.S0.mem 0 40 8 == .lit 0 && writesWithin w189.S0 [(0, 40, 64)] && w189.S0.regions == [320] &&
    keeps w189.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r15] && w189.S1.reg .rax == some (.lit 1) &&
    w189.S1.reg .rbx == some (.load 0 216 8) && w189.S1.reg .rsp == some (.ptr 0 16) &&
    w189.S1.reg .r12 == some (.lit 0) && w189.S1.reg .r13 == some (.lit 0) &&
w189.S1.reg .r14 == some (.bin .shl .W64 (.ite (.cmp .ult .W64 (.load 0 224 8) (.reg .r14)) (.load 0 224 8) (.reg
      .r14)) (.lit 3)) && loadSym w189.S1.mem 0 56 8 == .lit 0 && loadSym w189.S1.mem 0 48 8 == .lit 1 &&
    loadSym w189.S1.mem 0 40 8 == .lit 0 && writesWithin w189.S1 [(0, 40, 64)] &&
    w189.S1.regions == [320]) = true := by
  decide +kernel

theorem w204_ok : (
    keeps w204.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w204.S0.reg .rsp == some (.ptr 0 16) && w204.S0.reg .r12 == some (.bin .add .W64 (.lit 8) (.reg .r12)) &&
    w204.S0.mem == [] && w204.S0.regions == [320, 8, 64, 64] &&
    keeps w204.S1 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w204.S1.reg .rcx == some (.bin .shl .W64 (.reg .r13) (.lit 6)) && w204.S1.reg .rsp == some (.ptr 0 16) &&
    w204.S1.reg .r12 == some (.bin .add .W64 (.lit 8) (.reg .r12)) &&
    w204.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    loadSym w204.S1.mem 0 56 8 == .bin .add .W64 (.reg .r13) (.lit 1) &&
    loadSym w204.S1.mem 3 24 8 == .load 2 24 8 && loadSym w204.S1.mem 3 16 8 == .load 2 16 8 &&
    loadSym w204.S1.mem 3 8 8 == .load 2 8 8 && loadSym w204.S1.mem 3 0 8 == .load 2 0 8 &&
    loadSym w204.S1.mem 3 56 8 == .load 2 56 8 && loadSym w204.S1.mem 3 48 8 == .load 2 48 8 &&
    loadSym w204.S1.mem 3 40 8 == .load 2 40 8 && loadSym w204.S1.mem 3 32 8 == .load 2 32 8 &&
    loadSym w204.S1.mem 0 136 8 == .load 2 24 8 && loadSym w204.S1.mem 0 128 8 == .load 2 16 8 &&
    loadSym w204.S1.mem 0 120 8 == .load 2 8 8 && loadSym w204.S1.mem 0 112 8 == .load 2 0 8 &&
    loadSym w204.S1.mem 0 168 8 == .load 2 56 8 && loadSym w204.S1.mem 0 160 8 == .load 2 48 8 &&
    loadSym w204.S1.mem 0 152 8 == .load 2 40 8 && loadSym w204.S1.mem 0 144 8 == .load 2 32 8 &&
    loadSym w204.S1.mem 1 0 8 == .bin .add .W64 (.reg .rbp) (.reg .r13) &&
    writesWithin w204.S1 [(0, 56, 64), (0, 112, 176), (1, 0, 8), (3, 0, 64)] &&
    w204.S1.regions == [320, 8, 64, 64] && csOk w204.S2 && keeps w204.S2 [.rax, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w204.S2.reg .rcx == some (.bin .add .W64 (.reg .rbp) (.reg .r13)) && w204.S2.reg .rdi == some (.ptr 0 40) &&
    w204.S2.reg .rsp == some (.ptr 0 8) && loadSym w204.S2.mem 0 8 8 == .retAddr &&
    loadSym w204.S2.mem 0 136 8 == .load 2 24 8 && loadSym w204.S2.mem 0 128 8 == .load 2 16 8 &&
    loadSym w204.S2.mem 0 120 8 == .load 2 8 8 && loadSym w204.S2.mem 0 112 8 == .load 2 0 8 &&
    loadSym w204.S2.mem 0 168 8 == .load 2 56 8 && loadSym w204.S2.mem 0 160 8 == .load 2 48 8 &&
    loadSym w204.S2.mem 0 152 8 == .load 2 40 8 && loadSym w204.S2.mem 0 144 8 == .load 2 32 8 &&
    loadSym w204.S2.mem 1 0 8 == .bin .add .W64 (.reg .rbp) (.reg .r13) &&
    writesWithin w204.S2 [(0, 8, 16), (0, 112, 176), (1, 0, 8)] && w204.S2.regions == [320, 8, 64, 64]) = true := by
  decide +kernel

theorem w219_ok : (keeps w219.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w219.S0.reg .rax == some (.load 0 48 8) && w219.S0.reg .rcx == some (.bin .shl .W64 (.reg .r13) (.lit 6)) &&
    w219.S0.reg .rsp == some (.ptr 0 16) && w219.S0.reg .r12 == some (.bin .add .W64 (.lit 8) (.reg .r12)) &&
    w219.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    loadSym w219.S0.mem 0 56 8 == .bin .add .W64 (.reg .r13) (.lit 1) &&
    loadSym w219.S0.mem 1 24 8 == .load 0 136 8 && loadSym w219.S0.mem 1 16 8 == .load 0 128 8 &&
    loadSym w219.S0.mem 1 8 8 == .load 0 120 8 && loadSym w219.S0.mem 1 0 8 == .load 0 112 8 &&
    loadSym w219.S0.mem 1 56 8 == .load 0 168 8 && loadSym w219.S0.mem 1 48 8 == .load 0 160 8 &&
    loadSym w219.S0.mem 1 40 8 == .load 0 152 8 && loadSym w219.S0.mem 1 32 8 == .load 0 144 8 &&
    writesWithin w219.S0 [(0, 56, 64), (1, 0, 64)] && w219.S0.regions == [320, 64]) = true := by
  decide +kernel

theorem w233_ok : (keeps w233.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w233.S0.reg .rax == some (.load 0 56 8) && w233.S0.reg .rbx == some (.load 0 264 8) &&
    w233.S0.reg .rcx == some (.load 0 232 8) && w233.S0.reg .rbp == some (.load 0 304 8) &&
    w233.S0.reg .rsp == some (.ptr 0 320) && w233.S0.reg .r12 == some (.load 0 272 8) &&
    w233.S0.reg .r13 == some (.load 0 280 8) && w233.S0.reg .r14 == some (.load 0 288 8) &&
    w233.S0.reg .r15 == some (.load 0 296 8) && loadSym w233.S0.mem 1 24 8 == .load 0 40 8 &&
    loadSym w233.S0.mem 1 16 8 == .load 0 104 8 && loadSym w233.S0.mem 1 8 8 == .load 0 96 8 &&
    loadSym w233.S0.mem 1 0 8 == .load 0 88 8 && loadSym w233.S0.mem 1 56 8 == .load 0 248 8 &&
    loadSym w233.S0.mem 1 48 8 == .load 0 240 8 && loadSym w233.S0.mem 1 40 8 == .load 0 56 8 &&
    loadSym w233.S0.mem 1 32 8 == .load 0 48 8 && loadSym w233.S0.mem 1 88 8 == .load 0 224 8 &&
    loadSym w233.S0.mem 1 80 8 == .load 0 216 8 && loadSym w233.S0.mem 1 72 8 == .load 0 208 8 &&
    loadSym w233.S0.mem 1 64 8 == .load 0 256 8 && loadSym w233.S0.mem 0 200 8 == .load 0 224 8 &&
    loadSym w233.S0.mem 0 192 8 == .load 0 216 8 && loadSym w233.S0.mem 0 184 8 == .load 0 208 8 &&
    loadSym w233.S0.mem 0 168 8 == .load 0 248 8 && loadSym w233.S0.mem 0 160 8 == .load 0 240 8 &&
    loadSym w233.S0.mem 0 176 8 == .load 0 256 8 && loadSym w233.S0.mem 0 144 8 == .load 0 48 8 &&
    loadSym w233.S0.mem 0 136 8 == .load 0 40 8 && loadSym w233.S0.mem 0 152 8 == .load 0 56 8 &&
    loadSym w233.S0.mem 0 128 8 == .load 0 104 8 && loadSym w233.S0.mem 0 120 8 == .load 0 96 8 &&
    loadSym w233.S0.mem 0 112 8 == .load 0 88 8 && writesWithin w233.S0 [(0, 112, 208), (1, 0, 96)] &&
    w233.S0.regions == [320, 96] && keeps w233.S1 [.rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w233.S1.reg .rax == some (.load 0 56 8) && w233.S1.reg .rbx == some (.load 0 264 8) &&
    w233.S1.reg .rcx == some (.load 0 232 8) && w233.S1.reg .rdi == some (.reg .r15) &&
    w233.S1.reg .rbp == some (.load 0 304 8) && w233.S1.reg .rsp == some (.ptr 0 312) &&
    w233.S1.reg .r12 == some (.load 0 272 8) && w233.S1.reg .r13 == some (.load 0 280 8) &&
    w233.S1.reg .r14 == some (.load 0 288 8) && w233.S1.reg .r15 == some (.load 0 296 8) &&
    loadSym w233.S1.mem 1 24 8 == .load 0 40 8 && loadSym w233.S1.mem 1 16 8 == .load 0 104 8 &&
    loadSym w233.S1.mem 1 8 8 == .load 0 96 8 && loadSym w233.S1.mem 1 0 8 == .load 0 88 8 &&
    loadSym w233.S1.mem 1 56 8 == .load 0 248 8 && loadSym w233.S1.mem 1 48 8 == .load 0 240 8 &&
    loadSym w233.S1.mem 1 40 8 == .load 0 56 8 && loadSym w233.S1.mem 1 32 8 == .load 0 48 8 &&
    loadSym w233.S1.mem 1 88 8 == .load 0 224 8 && loadSym w233.S1.mem 1 80 8 == .load 0 216 8 &&
    loadSym w233.S1.mem 1 72 8 == .load 0 208 8 && loadSym w233.S1.mem 1 64 8 == .load 0 256 8 &&
    loadSym w233.S1.mem 0 200 8 == .load 0 224 8 && loadSym w233.S1.mem 0 192 8 == .load 0 216 8 &&
    loadSym w233.S1.mem 0 184 8 == .load 0 208 8 && loadSym w233.S1.mem 0 168 8 == .load 0 248 8 &&
    loadSym w233.S1.mem 0 160 8 == .load 0 240 8 && loadSym w233.S1.mem 0 176 8 == .load 0 256 8 &&
    loadSym w233.S1.mem 0 144 8 == .load 0 48 8 && loadSym w233.S1.mem 0 136 8 == .load 0 40 8 &&
    loadSym w233.S1.mem 0 152 8 == .load 0 56 8 && loadSym w233.S1.mem 0 128 8 == .load 0 104 8 &&
    loadSym w233.S1.mem 0 120 8 == .load 0 96 8 && loadSym w233.S1.mem 0 112 8 == .load 0 88 8 &&
    writesWithin w233.S1 [(0, 112, 208), (1, 0, 96)] && w233.S1.regions == [320, 96]) = true := by
  decide +kernel

end

end X86.Pilot.PBWalks
