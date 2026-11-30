module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# The walks of `whir::replay_whir`

Drafted by `scripts/walkgen.py Whir_replay_whir`. Region 0 is the frame: 280 bytes from 272 below the return address
(the callees' return slot at 0, the locals at 8..224 with RSP at 8, the pushes at 224..272, the return address at 272).
Walk `wI` starts at directive `I`: the entry (`w0`), each return address, the loop heads (44, the levels; 50, the fold
rounds), and the joins that keep one call a walk: the last level (156), the error exit to the drop (189), the `Ok` exit
to the drop (146), the queries' `free` on an error (178). `w44` reads the level's fold count and rate through the
configuration's blocks (regions 1 and 2), `w107` and `w185` the level's query count through the table's slice
(region 1).
-/

namespace X86.Pilot.RV2Walks

open X86 X86.Sym X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [280] [(.rsp, .ptr 0 272)]
/-- Walk `w13` from directive 13, `movq (%rbx), %rax`. -/
def S13 : SState := init [280] [(.rbx, .ptr 0 64), (.rsp, .ptr 0 8)]
/-- Walk `w44` from directive 44, `.LWhir_replay_whir_ccdce52b_3:`; regions 1 at `.bin .add .W64 (.reg .rcx) (.bin .mul
.W64 (.reg .r13) (.lit 8))`, 2 at `.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .r13) (.lit 8))`. -/
def S44 : SState := ((init [280, 8, 8] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg
    .r13) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .r13) (.lit 8))) 2 0
/-- Walk `w50` from directive 50, `.LWhir_replay_whir_ccdce52b_4:`. -/
def S50 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w55` from directive 55, `cmpq $-1, %rax`. -/
def S55 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w60` from directive 60, `cmpq $-1, %rax`. -/
def S60 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w65` from directive 65, `decq %r12`. -/
def S65 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w88` from directive 88, `cmpq $-1, %rax`. -/
def S88 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w93` from directive 93, `cmpq $-1, %rax`. -/
def S93 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w98` from directive 98, `leaq 56(%rsp), %rbx`. -/
def S98 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w102` from directive 102, `cmpl $1, 56(%rsp)`. -/
def S102 : SState := init [280] [(.rbx, .ptr 0 64), (.rsp, .ptr 0 8)]
/-- Walk `w107` from directive 107, `cmpq $-1, %rax`; regions 1 at `.bin .add .W64 (.load 0 16 8) (.bin .mul .W64
(.reg .r13) (.lit 8))`. -/
def S107 : SState := (init [280, 8] [(.rbx, .ptr 0 64), (.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.load 0 16 8)
    (.bin .mul .W64 (.reg .r13) (.lit 8))) 1 0
/-- Walk `w119` from directive 119, `movq 56(%rsp), %r12`. -/
def S119 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w126` from directive 126, `leaq 56(%rsp), %rdi`. -/
def S126 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w133` from directive 133, `cmpl $1, 56(%rsp)`. -/
def S133 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w139` from directive 139, `.LWhir_replay_whir_ccdce52b_24:`. -/
def S139 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w146` from directive 146, `.LWhir_replay_whir_ccdce52b_25:`. -/
def S146 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w150` from directive 150, `movq $-1, %rbp`. -/
def S150 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w156` from directive 156, `.LWhir_replay_whir_ccdce52b_12:`. -/
def S156 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w164` from directive 164, `cmpq $-1, %rax`. -/
def S164 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w178` from directive 178, `.LWhir_replay_whir_ccdce52b_21:`. -/
def S178 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w180` from directive 180, `jmp .LWhir_replay_whir_ccdce52b_6`. -/
def S180 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w185` from directive 185, `cmpq $-1, %rax`; regions 1 at `.bin .add .W64 (.load 0 16 8) (.bin .mul .W64
(.load 0 48 8) (.lit 8))` -8. -/
def S185 : SState := (init [280, 8] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.load 0 16 8) (.bin .mul .W64
    (.load 0 48 8) (.lit 8))) 1 8
/-- Walk `w189` from directive 189, `.LWhir_replay_whir_ccdce52b_6:`. -/
def S189 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w192` from directive 192, `movq %r15, %rdx`. -/
def S192 : SState := init [280] [(.rsp, .ptr 0 8)]
/-- Walk `w216` from directive 216, `movq (%r15), %rbx`. -/
def S216 : SState := init [280] [(.r15, .ptr 0 64), (.rsp, .ptr 0 8)]
/-- Walk `w229` from directive 229, `cmpl $1, (%rbp)`. -/
def S229 : SState := init [280] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 64)]
/-- Walk `w243` from directive 243, `cmpq $-1, %rax`. -/
def S243 : SState := init [280] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 64)]
/-- Walk `w257` from directive 257, `jmp .LWhir_replay_whir_ccdce52b_25`. -/
def S257 : SState := init [280] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 64)]

sym_walk w0 := run code jumps [44, 50, 146, 156, 178, 189] 0 S0
sym_walk w13 := run code jumps [44, 50, 146, 156, 178, 189] 13 S13
sym_walk w44 := run code jumps [44, 50, 146, 156, 178, 189] 44 S44
sym_walk w50 := run code jumps [44, 50, 146, 156, 178, 189] 50 S50
sym_walk w55 := run code jumps [44, 50, 146, 156, 178, 189] 55 S55
sym_walk w60 := run code jumps [44, 50, 146, 156, 178, 189] 60 S60
sym_walk w65 := run code jumps [44, 50, 146, 156, 178, 189] 65 S65
sym_walk w88 := run code jumps [44, 50, 146, 156, 178, 189] 88 S88
sym_walk w93 := run code jumps [44, 50, 146, 156, 178, 189] 93 S93
sym_walk w98 := run code jumps [44, 50, 146, 156, 178, 189] 98 S98
sym_walk w102 := run code jumps [44, 50, 146, 156, 178, 189] 102 S102
sym_walk w107 := run code jumps [44, 50, 146, 156, 178, 189] 107 S107
sym_walk w119 := run code jumps [44, 50, 146, 156, 178, 189] 119 S119
sym_walk w126 := run code jumps [44, 50, 146, 156, 178, 189] 126 S126
sym_walk w133 := run code jumps [44, 50, 146, 156, 178, 189] 133 S133
sym_walk w139 := run code jumps [44, 50, 146, 156, 178, 189] 139 S139
sym_walk w146 := run code jumps [44, 50, 146, 156, 178, 189] 146 S146
sym_walk w150 := run code jumps [44, 50, 146, 156, 178, 189] 150 S150
sym_walk w156 := run code jumps [44, 50, 146, 156, 178, 189] 156 S156
sym_walk w164 := run code jumps [44, 50, 146, 156, 178, 189] 164 S164
sym_walk w178 := run code jumps [44, 50, 146, 156, 178, 189] 178 S178
sym_walk w180 := run code jumps [44, 50, 146, 156, 178, 189] 180 S180
sym_walk w185 := run code jumps [44, 50, 146, 156, 178, 189] 185 S185
sym_walk w189 := run code jumps [44, 50, 146, 156, 178, 189] 189 S189
sym_walk w192 := run code jumps [44, 50, 146, 156, 178, 189] 192 S192
sym_walk w216 := run code jumps [44, 50, 146, 156, 178, 189] 216 S216
sym_walk w229 := run code jumps [44, 50, 146, 156, 178, 189] 229 S229
sym_walk w243 := run code jumps [44, 50, 146, 156, 178, 189] 243 S243
sym_walk w257 := run code jumps [44, 50, 146, 156, 178, 189] 257 S257

theorem w0_ok : (keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w0.S0.reg .rbx == some (.ptr 0 64) && w0.S0.reg .rdi == some (.ptr 0 64) && w0.S0.reg .rsp == some (.ptr 0 0) &&
    w0.S0.reg .r14 == some (.reg .rdi) && loadSym w0.S0.mem 0 0 8 == .retAddr &&
    loadSym w0.S0.mem 0 8 8 == .reg .rsi && loadSym w0.S0.mem 0 224 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 232 8 == .reg .r12 && loadSym w0.S0.mem 0 240 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 248 8 == .reg .r14 && loadSym w0.S0.mem 0 256 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 264 8 == .reg .rbp && writesWithin w0.S0 [(0, 0, 16), (0, 224, 272)] &&
    w0.S0.regions == [280]) = true := by
  decide +kernel

theorem w13_ok : (keeps w13.S0 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w13.S0.reg .rax == some (.load 0 72 8) &&
    w13.S0.reg .rbx == some (.load 0 224 8) && w13.S0.reg .rdx == some (.load 0 80 8) &&
    w13.S0.reg .rbp == some (.load 0 264 8) && w13.S0.reg .rsp == some (.ptr 0 280) &&
    w13.S0.reg .r12 == some (.load 0 232 8) && w13.S0.reg .r13 == some (.load 0 240 8) &&
    w13.S0.reg .r14 == some (.load 0 248 8) && w13.S0.reg .r15 == some (.load 0 256 8) && w13.S0.mem == [] &&
    w13.S0.regions == [280] && keeps w13.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w13.S1.reg .rax == some (.load 0 64 8) && w13.S1.reg .rbx == some (.ptr 0 64) &&
    w13.S1.reg .rcx == some (.load 0 104 8) &&
    w13.S1.reg .rdx == some (.ite (.cmp .ult .W64 (.load 0 104 8) (.load 0 80 8)) (.load 0 104 8) (.load 0 80 8)) &&
    w13.S1.reg .rbp == some (.load 0 72 8) && w13.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w13.S1.mem 0 48 8 == .load 0 104 8 && loadSym w13.S1.mem 0 176 8 == .load 0 80 8 &&
    loadSym w13.S1.mem 0 168 8 == .load 0 72 8 && loadSym w13.S1.mem 0 160 8 == .load 0 64 8 &&
    loadSym w13.S1.mem 0 208 8 == .load 0 112 8 && loadSym w13.S1.mem 0 200 8 == .load 0 104 8 &&
    loadSym w13.S1.mem 0 192 8 == .load 0 96 8 && loadSym w13.S1.mem 0 184 8 == .load 0 88 8 &&
    loadSym w13.S1.mem 0 216 8 == .load 0 120 8 && writesWithin w13.S1 [(0, 48, 56), (0, 160, 224)] &&
    w13.S1.regions == [280] && keeps w13.S2 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w13.S2.reg .rax == some (.load 0 120 8) && w13.S2.reg .rbx == some (.ptr 0 64) &&
    w13.S2.reg .rcx == some (.load 0 96 8) &&
    w13.S2.reg .rdx == some (.ite (.cmp .ult .W64 (.load 0 104 8) (.load 0 80 8)) (.load 0 104 8) (.load 0 80 8)) &&
    w13.S2.reg .rbp == some (.load 0 72 8) && w13.S2.reg .rsp == some (.ptr 0 8) &&
    w13.S2.reg .r13 == some (.lit 0) && loadSym w13.S2.mem 0 136 8 == .load 0 96 8 &&
loadSym w13.S2.mem 0 144 8 == .ite (.cmp .ult .W64 (.load 0 104 8) (.load 0 80 8)) (.load 0 104 8) (.load 0 80 8) &&
    loadSym w13.S2.mem 0 152 8 == .load 0 72 8 && loadSym w13.S2.mem 0 56 8 == .lit 0 &&
    loadSym w13.S2.mem 0 24 8 == .load 0 120 8 && loadSym w13.S2.mem 0 16 8 == .load 0 112 8 &&
    loadSym w13.S2.mem 0 40 8 == .bin .sub .W64 (.load 0 104 8) (.lit 1) &&
    loadSym w13.S2.mem 0 48 8 == .load 0 104 8 && loadSym w13.S2.mem 0 176 8 == .load 0 80 8 &&
    loadSym w13.S2.mem 0 168 8 == .load 0 72 8 && loadSym w13.S2.mem 0 160 8 == .load 0 64 8 &&
    loadSym w13.S2.mem 0 208 8 == .load 0 112 8 && loadSym w13.S2.mem 0 200 8 == .load 0 104 8 &&
    loadSym w13.S2.mem 0 192 8 == .load 0 96 8 && loadSym w13.S2.mem 0 184 8 == .load 0 88 8 &&
    loadSym w13.S2.mem 0 216 8 == .load 0 120 8 && writesWithin w13.S2 [(0, 16, 32), (0, 40, 64), (0, 136, 224)] &&
    w13.S2.regions == [280]) = true := by
  decide +kernel

theorem w44_ok : (keeps w44.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
w44.S0.reg .rax == some (.bin .sub .W64 (.lit 2) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1) (.lit 0))) &&
    w44.S0.reg .rbx == some (.load 1 0 8) && w44.S0.reg .rcx == some (.bin .add .W64 (.load 1 0 8) (.load 0 56 8)) &&
w44.S0.reg .rbp == some (.bin .shl .W64 (.bin .sub .W64 (.lit 2) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1)
      (.lit 0))) (.load 1 0 8)) && w44.S0.reg .rsp == some (.ptr 0 8) &&
    w44.S0.reg .r12 == some (.bin .sub .W64 (.load 0 8 8) (.bin .add .W64 (.load 1 0 8) (.load 0 56 8))) &&
loadSym w44.S0.mem 0 32 8 == .bin .shl .W64 (.lit 1) (.bin .add .W32 (.bin .sub .W64 (.load 0 8 8) (.bin .add .W64
      (.load 1 0 8) (.load 0 56 8))) (.load 2 0 8)) && writesWithin w44.S0 [(0, 32, 40)] &&
    w44.S0.regions == [280, 8, 8] && keeps w44.S1 [.rdx, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
w44.S1.reg .rax == some (.bin .sub .W64 (.lit 2) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1) (.lit 0))) &&
    w44.S1.reg .rbx == some (.bin .add .W64 (.lit 2) (.load 1 0 8)) &&
    w44.S1.reg .rcx == some (.bin .add .W64 (.load 1 0 8) (.load 0 56 8)) &&
    w44.S1.reg .rsi == some (.bin .add .W64 (.lit 2) (.load 1 0 8)) && w44.S1.reg .rdi == some (.reg .r14) &&
w44.S1.reg .rbp == some (.bin .shl .W64 (.bin .sub .W64 (.lit 2) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1)
      (.lit 0))) (.load 1 0 8)) && w44.S1.reg .rsp == some (.ptr 0 0) &&
    w44.S1.reg .r12 == some (.bin .sub .W64 (.load 0 8 8) (.bin .add .W64 (.load 1 0 8) (.load 0 56 8))) &&
    loadSym w44.S1.mem 0 0 8 == .retAddr &&
    loadSym w44.S1.mem 0 56 8 == .bin .add .W64 (.load 1 0 8) (.load 0 56 8) &&
loadSym w44.S1.mem 0 32 8 == .bin .shl .W64 (.lit 1) (.bin .add .W32 (.bin .sub .W64 (.load 0 8 8) (.bin .add .W64
      (.load 1 0 8) (.load 0 56 8))) (.load 2 0 8)) && writesWithin w44.S1 [(0, 0, 8), (0, 32, 40), (0, 56, 64)] &&
    w44.S1.regions == [280, 8, 8] &&
    keeps w44.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w44.S2.reg .rbx == some (.load 1 0 8) && w44.S2.reg .rbp == some (.load 2 0 8) &&
    w44.S2.reg .rsp == some (.ptr 0 8) && w44.S2.reg .r12 == some (.load 1 0 8) && w44.S2.mem == [] &&
    w44.S2.regions == [280, 8, 8]) = true := by
  decide +kernel

theorem w50_ok : (csOk w50.S0 && keeps w50.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w50.S0.reg .rsi == some (.lit 4) && w50.S0.reg .rdi == some (.reg .r14) && w50.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w50.S0.mem 0 0 8 == .retAddr && writesWithin w50.S0 [(0, 0, 8)] && w50.S0.regions == [280]) = true := by
  decide +kernel

theorem w55_ok : (keeps w55.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w55.S0.reg .rbp == some (.reg .rax) && w55.S0.reg .rsp == some (.ptr 0 8) &&
    w55.S0.reg .r15 == some (.reg .rdx) && w55.S0.mem == [] && w55.S0.regions == [280] && csOk w55.S1 &&
    keeps w55.S1 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] && w55.S1.reg .rsi == some (.lit 7) &&
    w55.S1.reg .rdi == some (.reg .r14) && w55.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w55.S1.mem 0 0 8 == .retAddr && writesWithin w55.S1 [(0, 0, 8)] && w55.S1.regions == [280]) = true := by
  decide +kernel

theorem w60_ok : (keeps w60.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w60.S0.reg .rbp == some (.reg .rax) && w60.S0.reg .rsp == some (.ptr 0 8) && w60.S0.mem == [] &&
    w60.S0.regions == [280] && csOk w60.S1 && keeps w60.S1 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w60.S1.reg .rsi == some (.lit 2) && w60.S1.reg .rdi == some (.reg .r14) && w60.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w60.S1.mem 0 0 8 == .retAddr && writesWithin w60.S1 [(0, 0, 8)] && w60.S1.regions == [280]) = true := by
  decide +kernel

theorem w65_ok : (keeps w65.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w65.S0.reg .rsp == some (.ptr 0 8) && w65.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) &&
    w65.S0.mem == [] && w65.S0.regions == [280] &&
    keeps w65.S1 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
w65.S1.reg .rax == some (.bin .sub .W64 (.lit 2) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1) (.lit 0))) &&
    w65.S1.reg .rcx == some (.bin .add .W64 (.reg .rbx) (.load 0 56 8)) &&
w65.S1.reg .rbp == some (.bin .shl .W64 (.bin .sub .W64 (.lit 2) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1)
      (.lit 0))) (.reg .rbx)) && w65.S1.reg .rsp == some (.ptr 0 8) &&
    w65.S1.reg .r12 == some (.bin .sub .W64 (.load 0 8 8) (.bin .add .W64 (.reg .rbx) (.load 0 56 8))) &&
loadSym w65.S1.mem 0 32 8 == .bin .shl .W64 (.lit 1) (.bin .add .W32 (.bin .sub .W64 (.load 0 8 8) (.bin .add .W64
      (.reg .rbx) (.load 0 56 8))) (.reg .rbp)) && writesWithin w65.S1 [(0, 32, 40)] && w65.S1.regions == [280] &&
    keeps w65.S2 [.rdx, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
w65.S2.reg .rax == some (.bin .sub .W64 (.lit 2) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1) (.lit 0))) &&
    w65.S2.reg .rbx == some (.bin .add .W64 (.lit 2) (.reg .rbx)) &&
    w65.S2.reg .rcx == some (.bin .add .W64 (.reg .rbx) (.load 0 56 8)) &&
    w65.S2.reg .rsi == some (.bin .add .W64 (.lit 2) (.reg .rbx)) && w65.S2.reg .rdi == some (.reg .r14) &&
w65.S2.reg .rbp == some (.bin .shl .W64 (.bin .sub .W64 (.lit 2) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1)
      (.lit 0))) (.reg .rbx)) && w65.S2.reg .rsp == some (.ptr 0 0) &&
    w65.S2.reg .r12 == some (.bin .sub .W64 (.load 0 8 8) (.bin .add .W64 (.reg .rbx) (.load 0 56 8))) &&
    loadSym w65.S2.mem 0 0 8 == .retAddr && loadSym w65.S2.mem 0 56 8 == .bin .add .W64 (.reg .rbx) (.load 0 56 8) &&
loadSym w65.S2.mem 0 32 8 == .bin .shl .W64 (.lit 1) (.bin .add .W32 (.bin .sub .W64 (.load 0 8 8) (.bin .add .W64
      (.reg .rbx) (.load 0 56 8))) (.reg .rbp)) && writesWithin w65.S2 [(0, 0, 8), (0, 32, 40), (0, 56, 64)] &&
    w65.S2.regions == [280]) = true := by
  decide +kernel

theorem w88_ok : (keeps w88.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w88.S0.reg .rbp == some (.reg .rax) && w88.S0.reg .rsp == some (.ptr 0 8) &&
    w88.S0.reg .r15 == some (.reg .rdx) && w88.S0.mem == [] && w88.S0.regions == [280] && csOk w88.S1 &&
    keeps w88.S1 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] && w88.S1.reg .rsi == some (.lit 15) &&
    w88.S1.reg .rdi == some (.reg .r14) && w88.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w88.S1.mem 0 0 8 == .retAddr && writesWithin w88.S1 [(0, 0, 8)] && w88.S1.regions == [280]) = true := by
  decide +kernel

theorem w93_ok : (keeps w93.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w93.S0.reg .rbp == some (.reg .rax) && w93.S0.reg .rsp == some (.ptr 0 8) && w93.S0.mem == [] &&
    w93.S0.regions == [280] && csOk w93.S1 && keeps w93.S1 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w93.S1.reg .rsi == some (.reg .r12) && w93.S1.reg .rdi == some (.reg .r14) &&
    w93.S1.reg .rsp == some (.ptr 0 0) && loadSym w93.S1.mem 0 0 8 == .retAddr && writesWithin w93.S1 [(0, 0, 8)] &&
    w93.S1.regions == [280]) = true := by
  decide +kernel

theorem w98_ok : (keeps w98.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w98.S0.reg .rbx == some (.ptr 0 64) && w98.S0.reg .rsi == some (.reg .r14) &&
    w98.S0.reg .rdi == some (.ptr 0 64) && w98.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w98.S0.mem 0 0 8 == .retAddr && writesWithin w98.S0 [(0, 0, 8)] && w98.S0.regions == [280]) = true := by
  decide +kernel

theorem w102_ok : (keeps w102.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w102.S0.reg .rbx == some (.ptr 0 64) && w102.S0.reg .rbp == some (.load 0 72 8) &&
    w102.S0.reg .rsp == some (.ptr 0 8) && w102.S0.reg .r15 == some (.load 0 80 8) && w102.S0.mem == [] &&
    w102.S0.regions == [280] &&
    keeps w102.S1 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w102.S1.reg .rbx == some (.ptr 0 64) && w102.S1.reg .rsi == some (.lit 17) &&
    w102.S1.reg .rdi == some (.reg .r14) && w102.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w102.S1.mem 0 0 8 == .retAddr && writesWithin w102.S1 [(0, 0, 8)] &&
    w102.S1.regions == [280]) = true := by
  decide +kernel

theorem w107_ok : (keeps w107.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w107.S0.reg .rbx == some (.ptr 0 64) && w107.S0.reg .rbp == some (.reg .rax) &&
    w107.S0.reg .rsp == some (.ptr 0 8) && w107.S0.mem == [] && w107.S0.regions == [280, 8] &&
    keeps w107.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w107.S1.reg .rbx == some (.ptr 0 64) && w107.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w107.S1.mem 0 128 8 == .reg .rbp && writesWithin w107.S1 [(0, 128, 136)] &&
    w107.S1.regions == [280, 8] && keeps w107.S2 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w107.S2.reg .rax == some (.load 0 16 8) && w107.S2.reg .rbx == some (.load 0 32 8) &&
    w107.S2.reg .rcx == some (.load 1 0 8) && w107.S2.reg .rdx == some (.load 0 32 8) &&
    w107.S2.reg .rsi == some (.reg .r14) && w107.S2.reg .rdi == some (.ptr 0 64) &&
    w107.S2.reg .rsp == some (.ptr 0 0) && loadSym w107.S2.mem 0 0 8 == .retAddr &&
    loadSym w107.S2.mem 0 128 8 == .reg .rbp && writesWithin w107.S2 [(0, 0, 8), (0, 128, 136)] &&
    w107.S2.regions == [280, 8]) = true := by
  decide +kernel

theorem w119_ok : (keeps w119.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w119.S0.reg .rbp == some (.load 0 72 8) && w119.S0.reg .rsp == some (.ptr 0 8) &&
    w119.S0.reg .r12 == some (.load 0 64 8) && w119.S0.reg .r15 == some (.load 0 80 8) && w119.S0.mem == [] &&
    w119.S0.regions == [280] && keeps w119.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w119.S1.reg .rdi == some (.reg .r14) && w119.S1.reg .rbp == some (.load 0 72 8) &&
    w119.S1.reg .rsp == some (.ptr 0 0) && w119.S1.reg .r12 == some (.load 0 64 8) &&
    w119.S1.reg .r15 == some (.load 0 80 8) && loadSym w119.S1.mem 0 0 8 == .retAddr &&
    writesWithin w119.S1 [(0, 0, 8)] && w119.S1.regions == [280]) = true := by
  decide +kernel

theorem w126_ok : (csOk w126.S0 && keeps w126.S0 [.rax, .r10, .r11] && w126.S0.reg .rcx == some (.reg .rbp) &&
    w126.S0.reg .rdx == some (.reg .rbx) && w126.S0.reg .rsi == some (.reg .r14) &&
    w126.S0.reg .rdi == some (.ptr 0 64) && w126.S0.reg .rsp == some (.ptr 0 0) &&
    w126.S0.reg .r8 == some (.reg .r15) && w126.S0.reg .r9 == some (.load 0 128 8) &&
    loadSym w126.S0.mem 0 0 8 == .retAddr && writesWithin w126.S0 [(0, 0, 8)] &&
    w126.S0.regions == [280]) = true := by
  decide +kernel

theorem w133_ok : (keeps w133.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w133.S0.reg .rdi == some (.reg .rbp) && w133.S0.reg .rbp == some (.load 0 72 8) &&
    w133.S0.reg .rsp == some (.ptr 0 8) && w133.S0.reg .r15 == some (.load 0 80 8) && w133.S0.mem == [] &&
    w133.S0.regions == [280] && keeps w133.S1 [.rax, .rbx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w133.S1.reg .rcx == some (.load 0 136 8) && w133.S1.reg .rdx == some (.load 0 144 8) &&
    w133.S1.reg .rdi == some (.reg .rbp) && w133.S1.reg .rbp == some (.load 0 152 8) &&
    w133.S1.reg .rsp == some (.ptr 0 8) && w133.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w133.S1.mem == [] && w133.S1.regions == [280] && csOk w133.S2 &&
    keeps w133.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w133.S2.reg .rdi == some (.reg .rbp) &&
    w133.S2.reg .rsp == some (.ptr 0 0) && loadSym w133.S2.mem 0 0 8 == .retAddr &&
    writesWithin w133.S2 [(0, 0, 8)] && w133.S2.regions == [280]) = true := by
  decide +kernel

theorem w139_ok : (keeps w139.S0 [.rax, .rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w139.S0.reg .rcx == some (.load 0 136 8) && w139.S0.reg .rdx == some (.load 0 144 8) &&
    w139.S0.reg .rbp == some (.load 0 152 8) && w139.S0.reg .rsp == some (.ptr 0 8) &&
    w139.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w139.S0.mem == [] &&
    w139.S0.regions == [280]) = true := by
  decide +kernel

theorem w146_ok : (csOk w146.S0 && keeps w146.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w146.S0.reg .rdi == some (.ptr 0 160) && w146.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w146.S0.mem 0 0 8 == .retAddr && writesWithin w146.S0 [(0, 0, 8)] &&
    w146.S0.regions == [280]) = true := by
  decide +kernel

theorem w150_ok : (keeps w150.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w150.S0.reg .rax == some (.lit 18446744073709551615) && w150.S0.reg .rbx == some (.load 0 224 8) &&
    w150.S0.reg .rbp == some (.load 0 264 8) && w150.S0.reg .rsp == some (.ptr 0 280) &&
    w150.S0.reg .r12 == some (.load 0 232 8) && w150.S0.reg .r13 == some (.load 0 240 8) &&
    w150.S0.reg .r14 == some (.load 0 248 8) && w150.S0.reg .r15 == some (.load 0 256 8) && w150.S0.mem == [] &&
    w150.S0.regions == [280]) = true := by
  decide +kernel

theorem w156_ok : (keeps w156.S0 [.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w156.S0.reg .rax == some (.lit 1) &&
    w156.S0.reg .rsi == some (.bin .add .W64 (.reg .rbx) (.bin .shl .W64 (.lit 1) (.reg .r12))) &&
    w156.S0.reg .rdi == some (.reg .r14) && w156.S0.reg .rsp == some (.ptr 0 0) &&
    w156.S0.reg .r13 == some (.reg .rbp) && loadSym w156.S0.mem 0 0 8 == .retAddr &&
    writesWithin w156.S0 [(0, 0, 8)] && w156.S0.regions == [280]) = true := by
  decide +kernel

theorem w164_ok : (csOk w164.S0 && keeps w164.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w164.S0.reg .rsi == some (.lit 17) && w164.S0.reg .rdi == some (.reg .r14) &&
    w164.S0.reg .rsp == some (.ptr 0 0) && loadSym w164.S0.mem 0 0 8 == .retAddr &&
    writesWithin w164.S0 [(0, 0, 8)] && w164.S0.regions == [280] &&
    keeps w164.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w164.S1.reg .rbp == some (.reg .rax) && w164.S1.reg .rsp == some (.ptr 0 8) &&
    w164.S1.reg .r15 == some (.reg .rdx) && w164.S1.mem == [] && w164.S1.regions == [280]) = true := by
  decide +kernel

theorem w178_ok : (csOk w178.S0 && keeps w178.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w178.S0.reg .rsp == some (.ptr 0 0) && loadSym w178.S0.mem 0 0 8 == .retAddr &&
    writesWithin w178.S0 [(0, 0, 8)] && w178.S0.regions == [280]) = true := by
  decide +kernel

theorem w180_ok : (csOk w180.S0 && keeps w180.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w180.S0.reg .rsp == some (.ptr 0 8) && w180.S0.mem == [] && w180.S0.regions == [280]) = true := by
  decide +kernel

theorem w185_ok : (csOk w185.S0 && keeps w185.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w185.S0.reg .rax == some (.load 0 24 8) && w185.S0.reg .rsp == some (.ptr 0 8) && w185.S0.mem == [] &&
    w185.S0.regions == [280, 8] && keeps w185.S1 [.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w185.S1.reg .rax == some (.load 0 48 8) && w185.S1.reg .rcx == some (.load 1 0 8) &&
    w185.S1.reg .rdx == some (.load 0 32 8) && w185.S1.reg .rsi == some (.reg .r14) &&
    w185.S1.reg .rdi == some (.ptr 0 64) && w185.S1.reg .rbp == some (.load 0 32 8) &&
    w185.S1.reg .rsp == some (.ptr 0 0) && w185.S1.reg .r15 == some (.ptr 0 64) &&
    loadSym w185.S1.mem 0 0 8 == .retAddr && writesWithin w185.S1 [(0, 0, 8)] && w185.S1.regions == [280, 8] &&
    keeps w185.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w185.S2.reg .rbp == some (.reg .rax) && w185.S2.reg .rsp == some (.ptr 0 8) && w185.S2.mem == [] &&
    w185.S2.regions == [280, 8]) = true := by
  decide +kernel

theorem w189_ok : (csOk w189.S0 && keeps w189.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w189.S0.reg .rdi == some (.ptr 0 160) && w189.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w189.S0.mem 0 0 8 == .retAddr && writesWithin w189.S0 [(0, 0, 8)] &&
    w189.S0.regions == [280]) = true := by
  decide +kernel

theorem w192_ok : (keeps w192.S0 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w192.S0.reg .rax == some (.reg .rbp) &&
    w192.S0.reg .rbx == some (.load 0 224 8) && w192.S0.reg .rdx == some (.reg .r15) &&
    w192.S0.reg .rbp == some (.load 0 264 8) && w192.S0.reg .rsp == some (.ptr 0 280) &&
    w192.S0.reg .r12 == some (.load 0 232 8) && w192.S0.reg .r13 == some (.load 0 240 8) &&
    w192.S0.reg .r14 == some (.load 0 248 8) && w192.S0.reg .r15 == some (.load 0 256 8) && w192.S0.mem == [] &&
    w192.S0.regions == [280]) = true := by
  decide +kernel

theorem w216_ok : (keeps w216.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w216.S0.reg .rbx == some (.load 0 64 8) && w216.S0.reg .rcx == some (.load 0 72 8) &&
    w216.S0.reg .rbp == some (.load 0 72 8) && w216.S0.reg .rsp == some (.ptr 0 8) &&
    w216.S0.reg .r15 == some (.load 0 80 8) && w216.S0.mem == [] && w216.S0.regions == [280] &&
    keeps w216.S1 [.rax, .r10, .r11, .r12, .r13, .r14] && w216.S1.reg .rbx == some (.load 0 64 8) &&
    w216.S1.reg .rcx == some (.load 0 72 8) && w216.S1.reg .rdx == some (.reg .rbp) &&
    w216.S1.reg .rsi == some (.reg .r14) && w216.S1.reg .rdi == some (.ptr 0 64) &&
    w216.S1.reg .rbp == some (.ptr 0 64) && w216.S1.reg .rsp == some (.ptr 0 0) &&
    w216.S1.reg .r8 == some (.load 0 80 8) && w216.S1.reg .r9 == some (.reg .r13) &&
    w216.S1.reg .r15 == some (.load 0 80 8) && loadSym w216.S1.mem 0 0 8 == .retAddr &&
    loadSym w216.S1.mem 0 8 8 == .load 0 72 8 && writesWithin w216.S1 [(0, 0, 16)] &&
    w216.S1.regions == [280]) = true := by
  decide +kernel

theorem w229_ok : (keeps w229.S0 [.rax, .rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w229.S0.reg .rcx == some (.lit 0) && w229.S0.reg .rdx == some (.reg .r12) && w229.S0.reg .rsi == some (.lit 3) &&
    w229.S0.reg .rdi == some (.reg .r14) && w229.S0.reg .rbp == some (.ptr 0 64) &&
    w229.S0.reg .rsp == some (.ptr 0 0) && loadSym w229.S0.mem 0 0 8 == .retAddr &&
    writesWithin w229.S0 [(0, 0, 8)] && w229.S0.regions == [280] &&
    keeps w229.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w229.S1.reg .rdi == some (.load 0 8 8) && w229.S1.reg .rbp == some (.load 0 72 8) &&
    w229.S1.reg .rsp == some (.ptr 0 8) && w229.S1.reg .r15 == some (.load 0 80 8) && w229.S1.mem == [] &&
    w229.S1.regions == [280]) = true := by
  decide +kernel

theorem w243_ok : (keeps w243.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w243.S0.reg .rdi == some (.load 0 8 8) && w243.S0.reg .rbp == some (.ptr 0 64) &&
    w243.S0.reg .rsp == some (.ptr 0 8) && w243.S0.mem == [] && w243.S0.regions == [280] &&
    keeps w243.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w243.S1.reg .rdi == some (.load 0 8 8) && w243.S1.reg .rbp == some (.ptr 0 64) &&
    w243.S1.reg .rsp == some (.ptr 0 0) && loadSym w243.S1.mem 0 0 8 == .retAddr &&
    writesWithin w243.S1 [(0, 0, 8)] && w243.S1.regions == [280] &&
    keeps w243.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w243.S2.reg .rdi == some (.load 0 8 8) && w243.S2.reg .rbp == some (.reg .rax) &&
    w243.S2.reg .rsp == some (.ptr 0 8) && w243.S2.reg .r15 == some (.reg .rdx) && w243.S2.mem == [] &&
    w243.S2.regions == [280]) = true := by
  decide +kernel

theorem w257_ok : (
    keeps w257.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w257.S0.reg .rbp == some (.ptr 0 64) && w257.S0.reg .rsp == some (.ptr 0 8) && w257.S0.mem == [] &&
    w257.S0.regions == [280]) = true := by
  decide +kernel

/-! ## Facts the proofs use -/

def pushes : List (Reg64 × Nat) := [(.rbx, 224), (.r12, 232), (.r13, 240), (.r14, 248), (.r15, 256), (.rbp, 264)]

/-- A return: the pops, RSP past the return address, memory untouched. -/
def retOk (S : SState) : Bool := popsOk S 0 pushes && S.reg .rsp == some (.ptr 0 280) && S.mem == []

theorem r150 : (retOk w150.S0 && w150.S0.reg .rax == some (.lit 18446744073709551615)) = true := by decide +kernel
theorem r192 : (retOk w192.S0 && w192.S0.reg .rax == some (.reg .rbp)) = true := by decide +kernel
/-- A walk to the drop glue: RDI the configuration's copy, RSP the frame's base, only the call slot written. -/
def dropOk (S : SState) : Bool :=
  S.reg .rdi == some (.ptr 0 160) && S.reg .rsp == some (.ptr 0 0) && writesWithin S [(0, 0, 8)] &&
    S.regions == [280] && csOk S

/-- A leaf at the error exit (189): the callee's error word in RBP, RSP at 8, R14 kept, nothing written. -/
def errAt (S : SState) : Bool :=
  S.reg .rbp == some (.reg .rax) && S.reg .rsp == some (.ptr 0 8) && S.reg .r14 == some (.reg .r14) &&
    S.mem == [] && S.regions == [280]

/-- A call with the transcript in RDI: the return address at the frame's base, nothing else written, the callee-saved
registers kept. -/
def callOk (S : SState) : Bool :=
  S.reg .rdi == some (.reg .r14) && S.reg .rsp == some (.ptr 0 0) && loadSym S.mem 0 0 8 == .retAddr &&
    writesWithin S [(0, 0, 8)] && S.regions == [280] && csOk S

theorem c50 : (callOk w50.S0 && w50.S0.reg .rsi == some (.lit 4)) = true := by decide +kernel
theorem c55 : (errAt w55.S0 && callOk w55.S1 && w55.S1.reg .rsi == some (.lit 7)) = true := by decide +kernel
theorem c60 : (errAt w60.S0 && callOk w60.S1 && w60.S1.reg .rsi == some (.lit 2)) = true := by decide +kernel

theorem d189 : dropOk w189.S0 = true := by decide +kernel
theorem d146 : dropOk w146.S0 = true := by decide +kernel
theorem f178 : (csOk w178.S0 && w178.S0.reg .rdi == some (.reg .rdi) && w178.S0.reg .rsp == some (.ptr 0 0) &&
    writesWithin w178.S0 [(0, 0, 8)] && w178.S0.regions == [280]) = true := by decide +kernel
theorem f180 : (csOk w180.S0 && w180.S0.reg .rsp == some (.ptr 0 8) && w180.S0.mem == [] &&
    w180.S0.regions == [280]) = true := by decide +kernel

theorem r13 : (retOk w13.S0 && w13.S0.reg .rax == some (.load 0 72 8)) = true := by decide +kernel

end

end X86.Pilot.RV2Walks
