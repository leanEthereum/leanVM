module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 1200 to 1299

From `scripts/walkgen.py Prove_2` (its walks starting at 1200 to 1299, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksH2

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1207` from directive 1207, `.LProve_2_157:`. -/
def S1207 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4
/-- Walk `w1211` from directive 1211, `cmpq $0, 24(%rsp)`. -/
def S1211 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4
/-- Walk `w1215` from directive 1215, `.LProve_2_159:`. -/
def S1215 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4
/-- Walk `w1219` from directive 1219, `.LProve_2_161:`; regions 1 at `.reg .rbx` -8. -/
def S1219 : SState := ((init [2464, 16] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4).withAlias (.reg .rbx)
    1 8
/-- Walk `w1224` from directive 1224, `.LProve_2_163:`. -/
def S1224 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4
/-- Walk `w1233` from directive 1233, `.LProve_2_166:`. -/
def S1233 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4
/-- Walk `w1238` from directive 1238, `.LProve_2_168:`. -/
def S1238 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4
/-- Walk `w1243` from directive 1243, `.LProve_2_170:`. -/
def S1243 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4
/-- Walk `w1248` from directive 1248, `.LProve_2_172:`. -/
def S1248 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4
/-- Walk `w1253` from directive 1253, `.LProve_2_174:`. -/
def S1253 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4
/-- Walk `w1255` from directive 1255, `.LProve_2_175:`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.reg .rbx)`. -/
def S1255 : SState := ((init [2464, 520] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.ptr 0 16) (.reg .rbx)) 1 0
/-- Walk `w1260` from directive 1260, `.LProve_2_177:`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.reg .rbx)`. -/
def S1260 : SState := ((init [2464, 520] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.ptr 0 16) (.reg .rbx)) 1 0
/-- Walk `w1265` from directive 1265, `.LProve_2_179:`. -/
def S1265 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4
/-- Walk `w1271` from directive 1271, `jmp .LProve_2_5`. -/
def S1271 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4
/-- Walk `w1279` from directive 1279, `cmpq $-1, %rax`. -/
def S1279 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w1291` from directive 1291, `cmpq $-1, %rax`; regions 1 at `.bin .add .W64 (.load 0 192 8) (.bin .shl
.W64 (.load 0 200 8) (.lit 5))`. -/
def S1291 : SState := ((init [2464, 32] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 208)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.load 0 192 8) (.bin .shl .W64 (.load 0 200 8) (.lit 5))) 1 0

sym_walk w1207 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1207 S1207

sym_walk w1211 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1211 S1211

sym_walk w1215 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1215 S1215

sym_walk w1219 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1219 S1219

sym_walk w1224 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1224 S1224

sym_walk w1233 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1233 S1233

sym_walk w1238 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1238 S1238

sym_walk w1243 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1243 S1243

sym_walk w1248 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1248 S1248

sym_walk w1253 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1253 S1253

sym_walk w1255 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1255 S1255

sym_walk w1260 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1260 S1260

sym_walk w1265 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1265 S1265

sym_walk w1271 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1271 S1271

sym_walk w1279 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1279 S1279

sym_walk w1291 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1291 S1291

theorem w1207_ok0 : (keeps w1207.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1207.S0.reg .rdi == some (.reg .rbx) && w1207.S0.reg .rbp == some (.ptr 0 1552) && w1207.S0.reg .rsp == some
    (.ptr 0 8) && loadSym w1207.S0.mem 0 8 8 == .retAddr && writesWithin w1207.S0 [(0, 8, 16)] && w1207.S0.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1211_ok0 : (keeps w1211.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1211.S0.reg .rbx == some (.lit 88) && w1211.S0.reg .rbp == some (.ptr 0 1552) && w1211.S0.reg .rsp == some (.ptr
    0 16) && w1211.S0.mem == [] && w1211.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1211_ok1 : (keeps w1211.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1211.S1.reg .rdi == some (.load 0 560 8) && w1211.S1.reg .rbp == some (.ptr 0 1552) && w1211.S1.reg .rsp == some
    (.ptr 0 8) && loadSym w1211.S1.mem 0 8 8 == .retAddr && writesWithin w1211.S1 [(0, 8, 16)] && w1211.S1.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1211_ok2 : (keeps w1211.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1211.S2.reg .rdi == some (.load 0 536 8) && w1211.S2.reg .rbp == some (.ptr 0 1552) && w1211.S2.reg .rsp == some
    (.ptr 0 8) && loadSym w1211.S2.mem 0 8 8 == .retAddr && writesWithin w1211.S2 [(0, 8, 16)] && w1211.S2.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1211_ok3 : (keeps w1211.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1211.S3.reg .rdi == some (.load 0 512 8) && w1211.S3.reg .rbp == some (.ptr 0 1552) && w1211.S3.reg .rsp == some
    (.ptr 0 8) && loadSym w1211.S3.mem 0 8 8 == .retAddr && writesWithin w1211.S3 [(0, 8, 16)] && w1211.S3.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1211_ok4 : (keeps w1211.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1211.S4.reg .rdi == some (.load 0 80 8) && w1211.S4.reg .rbp == some (.ptr 0 1552) && w1211.S4.reg .rsp == some
    (.ptr 0 8) && loadSym w1211.S4.mem 0 8 8 == .retAddr && writesWithin w1211.S4 [(0, 8, 16)] && w1211.S4.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1211_ok5 : (keeps w1211.S5 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1211.S5.reg .rdi == some (.reg .r15) && w1211.S5.reg .rbp == some (.ptr 0 1552) && w1211.S5.reg .rsp == some
    (.ptr 0 8) && loadSym w1211.S5.mem 0 8 8 == .retAddr && writesWithin w1211.S5 [(0, 8, 16)] && w1211.S5.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1211_ok6 : (keeps w1211.S6 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1211.S6.reg .rbx == some (.bin .add .W64 (.reg .r15) (.lit 8)) && w1211.S6.reg .rbp == some (.ptr 0 1552) &&
    w1211.S6.reg .rsp == some (.ptr 0 16) && w1211.S6.mem == [] && w1211.S6.regions == [2464]) = true := by
  decide +kernel

theorem w1211_ok7 : (keeps w1211.S7 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1211.S7.reg .rdi == some (.load 0 32 8) && w1211.S7.reg .rbp == some (.ptr 0 1552) && w1211.S7.reg .rsp == some
    (.ptr 0 8) && loadSym w1211.S7.mem 0 8 8 == .retAddr && writesWithin w1211.S7 [(0, 8, 16)] && w1211.S7.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1215_ok0 : (keeps w1215.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1215.S0.reg .rbx == some (.lit 88) && w1215.S0.reg .rbp == some (.ptr 0 1552) && w1215.S0.reg .rsp == some (.ptr
    0 16) && w1215.S0.mem == [] && w1215.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1215_ok1 : (keeps w1215.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1215.S1.reg .rdi == some (.load 0 560 8) && w1215.S1.reg .rbp == some (.ptr 0 1552) && w1215.S1.reg .rsp == some
    (.ptr 0 8) && loadSym w1215.S1.mem 0 8 8 == .retAddr && writesWithin w1215.S1 [(0, 8, 16)] && w1215.S1.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1215_ok2 : (keeps w1215.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1215.S2.reg .rdi == some (.load 0 536 8) && w1215.S2.reg .rbp == some (.ptr 0 1552) && w1215.S2.reg .rsp == some
    (.ptr 0 8) && loadSym w1215.S2.mem 0 8 8 == .retAddr && writesWithin w1215.S2 [(0, 8, 16)] && w1215.S2.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1215_ok3 : (keeps w1215.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1215.S3.reg .rdi == some (.load 0 512 8) && w1215.S3.reg .rbp == some (.ptr 0 1552) && w1215.S3.reg .rsp == some
    (.ptr 0 8) && loadSym w1215.S3.mem 0 8 8 == .retAddr && writesWithin w1215.S3 [(0, 8, 16)] && w1215.S3.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1215_ok4 : (keeps w1215.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1215.S4.reg .rdi == some (.load 0 80 8) && w1215.S4.reg .rbp == some (.ptr 0 1552) && w1215.S4.reg .rsp == some
    (.ptr 0 8) && loadSym w1215.S4.mem 0 8 8 == .retAddr && writesWithin w1215.S4 [(0, 8, 16)] && w1215.S4.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1215_ok5 : (keeps w1215.S5 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1215.S5.reg .rdi == some (.reg .r15) && w1215.S5.reg .rbp == some (.ptr 0 1552) && w1215.S5.reg .rsp == some
    (.ptr 0 8) && loadSym w1215.S5.mem 0 8 8 == .retAddr && writesWithin w1215.S5 [(0, 8, 16)] && w1215.S5.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1215_ok6 : (keeps w1215.S6 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1215.S6.reg .rbx == some (.bin .add .W64 (.reg .r15) (.lit 8)) && w1215.S6.reg .rbp == some (.ptr 0 1552) &&
    w1215.S6.reg .rsp == some (.ptr 0 16) && w1215.S6.mem == [] && w1215.S6.regions == [2464]) = true := by
  decide +kernel

theorem w1219_ok0 : (keeps w1219.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1219.S0.reg .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1219.S0.reg .rbp == some (.ptr 0 1552) &&
    w1219.S0.reg .rsp == some (.ptr 0 16) && w1219.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) &&
    w1219.S0.mem == [] && w1219.S0.regions == [2464, 16]) = true := by
  decide +kernel

theorem w1219_ok1 : (keeps w1219.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1219.S1.reg .rbx == some (.lit 88) && w1219.S1.reg .rbp == some (.ptr 0 1552) && w1219.S1.reg .rsp == some (.ptr
    0 16) && w1219.S1.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && w1219.S1.mem == [] && w1219.S1.regions
    == [2464, 16]) = true := by
  decide +kernel

theorem w1219_ok2 : (keeps w1219.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1219.S2.reg
    .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1219.S2.reg .rdi == some (.load 0 560 8) && w1219.S2.reg
    .rbp == some (.ptr 0 1552) && w1219.S2.reg .rsp == some (.ptr 0 8) && w1219.S2.reg .r14 == some (.bin .sub .W64
    (.reg .r14) (.lit 1)) && loadSym w1219.S2.mem 0 8 8 == .retAddr && writesWithin w1219.S2 [(0, 8, 16)] &&
    w1219.S2.regions == [2464, 16]) = true := by
  decide +kernel

theorem w1219_ok3 : (keeps w1219.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1219.S3.reg
    .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1219.S3.reg .rdi == some (.load 0 536 8) && w1219.S3.reg
    .rbp == some (.ptr 0 1552) && w1219.S3.reg .rsp == some (.ptr 0 8) && w1219.S3.reg .r14 == some (.bin .sub .W64
    (.reg .r14) (.lit 1)) && loadSym w1219.S3.mem 0 8 8 == .retAddr && writesWithin w1219.S3 [(0, 8, 16)] &&
    w1219.S3.regions == [2464, 16]) = true := by
  decide +kernel

theorem w1219_ok4 : (keeps w1219.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1219.S4.reg
    .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1219.S4.reg .rdi == some (.load 0 512 8) && w1219.S4.reg
    .rbp == some (.ptr 0 1552) && w1219.S4.reg .rsp == some (.ptr 0 8) && w1219.S4.reg .r14 == some (.bin .sub .W64
    (.reg .r14) (.lit 1)) && loadSym w1219.S4.mem 0 8 8 == .retAddr && writesWithin w1219.S4 [(0, 8, 16)] &&
    w1219.S4.regions == [2464, 16]) = true := by
  decide +kernel

theorem w1219_ok5 : (keeps w1219.S5 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1219.S5.reg
    .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1219.S5.reg .rdi == some (.load 0 80 8) && w1219.S5.reg
    .rbp == some (.ptr 0 1552) && w1219.S5.reg .rsp == some (.ptr 0 8) && w1219.S5.reg .r14 == some (.bin .sub .W64
    (.reg .r14) (.lit 1)) && loadSym w1219.S5.mem 0 8 8 == .retAddr && writesWithin w1219.S5 [(0, 8, 16)] &&
    w1219.S5.regions == [2464, 16]) = true := by
  decide +kernel

theorem w1219_ok6 : (keeps w1219.S6 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1219.S6.reg
    .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1219.S6.reg .rdi == some (.reg .r15) && w1219.S6.reg .rbp
    == some (.ptr 0 1552) && w1219.S6.reg .rsp == some (.ptr 0 8) && w1219.S6.reg .r14 == some (.bin .sub .W64 (.reg
    .r14) (.lit 1)) && loadSym w1219.S6.mem 0 8 8 == .retAddr && writesWithin w1219.S6 [(0, 8, 16)] &&
    w1219.S6.regions == [2464, 16]) = true := by
  decide +kernel

theorem w1219_ok7 : (keeps w1219.S7 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1219.S7.reg .rdi == some (.load 1 8 8) && w1219.S7.reg .rbp == some (.ptr 0 1552) && w1219.S7.reg .rsp == some
    (.ptr 0 8) && loadSym w1219.S7.mem 0 8 8 == .retAddr && writesWithin w1219.S7 [(0, 8, 16)] && w1219.S7.regions ==
    [2464, 16]) = true := by
  decide +kernel

theorem w1224_ok0 : (keeps w1224.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1224.S0.reg .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1224.S0.reg .rbp == some (.ptr 0 1552) &&
    w1224.S0.reg .rsp == some (.ptr 0 16) && w1224.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) &&
    w1224.S0.mem == [] && w1224.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1224_ok1 : (keeps w1224.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1224.S1.reg .rbx == some (.lit 88) && w1224.S1.reg .rbp == some (.ptr 0 1552) && w1224.S1.reg .rsp == some (.ptr
    0 16) && w1224.S1.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && w1224.S1.mem == [] && w1224.S1.regions
    == [2464]) = true := by
  decide +kernel

theorem w1224_ok2 : (keeps w1224.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1224.S2.reg
    .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1224.S2.reg .rdi == some (.load 0 560 8) && w1224.S2.reg
    .rbp == some (.ptr 0 1552) && w1224.S2.reg .rsp == some (.ptr 0 8) && w1224.S2.reg .r14 == some (.bin .sub .W64
    (.reg .r14) (.lit 1)) && loadSym w1224.S2.mem 0 8 8 == .retAddr && writesWithin w1224.S2 [(0, 8, 16)] &&
    w1224.S2.regions == [2464]) = true := by
  decide +kernel

theorem w1224_ok3 : (keeps w1224.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1224.S3.reg
    .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1224.S3.reg .rdi == some (.load 0 536 8) && w1224.S3.reg
    .rbp == some (.ptr 0 1552) && w1224.S3.reg .rsp == some (.ptr 0 8) && w1224.S3.reg .r14 == some (.bin .sub .W64
    (.reg .r14) (.lit 1)) && loadSym w1224.S3.mem 0 8 8 == .retAddr && writesWithin w1224.S3 [(0, 8, 16)] &&
    w1224.S3.regions == [2464]) = true := by
  decide +kernel

theorem w1224_ok4 : (keeps w1224.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1224.S4.reg
    .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1224.S4.reg .rdi == some (.load 0 512 8) && w1224.S4.reg
    .rbp == some (.ptr 0 1552) && w1224.S4.reg .rsp == some (.ptr 0 8) && w1224.S4.reg .r14 == some (.bin .sub .W64
    (.reg .r14) (.lit 1)) && loadSym w1224.S4.mem 0 8 8 == .retAddr && writesWithin w1224.S4 [(0, 8, 16)] &&
    w1224.S4.regions == [2464]) = true := by
  decide +kernel

theorem w1224_ok5 : (keeps w1224.S5 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1224.S5.reg
    .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1224.S5.reg .rdi == some (.load 0 80 8) && w1224.S5.reg
    .rbp == some (.ptr 0 1552) && w1224.S5.reg .rsp == some (.ptr 0 8) && w1224.S5.reg .r14 == some (.bin .sub .W64
    (.reg .r14) (.lit 1)) && loadSym w1224.S5.mem 0 8 8 == .retAddr && writesWithin w1224.S5 [(0, 8, 16)] &&
    w1224.S5.regions == [2464]) = true := by
  decide +kernel

theorem w1224_ok6 : (keeps w1224.S6 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1224.S6.reg
    .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) && w1224.S6.reg .rdi == some (.reg .r15) && w1224.S6.reg .rbp
    == some (.ptr 0 1552) && w1224.S6.reg .rsp == some (.ptr 0 8) && w1224.S6.reg .r14 == some (.bin .sub .W64 (.reg
    .r14) (.lit 1)) && loadSym w1224.S6.mem 0 8 8 == .retAddr && writesWithin w1224.S6 [(0, 8, 16)] &&
    w1224.S6.regions == [2464]) = true := by
  decide +kernel

theorem w1233_ok0 : (keeps w1233.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1233.S0.reg .rbx == some (.lit 88) && w1233.S0.reg .rbp == some (.ptr 0 1552) && w1233.S0.reg .rsp == some (.ptr
    0 16) && w1233.S0.mem == [] && w1233.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1233_ok1 : (keeps w1233.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1233.S1.reg .rdi == some (.load 0 560 8) && w1233.S1.reg .rbp == some (.ptr 0 1552) && w1233.S1.reg .rsp == some
    (.ptr 0 8) && loadSym w1233.S1.mem 0 8 8 == .retAddr && writesWithin w1233.S1 [(0, 8, 16)] && w1233.S1.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1233_ok2 : (keeps w1233.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1233.S2.reg .rdi == some (.load 0 536 8) && w1233.S2.reg .rbp == some (.ptr 0 1552) && w1233.S2.reg .rsp == some
    (.ptr 0 8) && loadSym w1233.S2.mem 0 8 8 == .retAddr && writesWithin w1233.S2 [(0, 8, 16)] && w1233.S2.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1233_ok3 : (keeps w1233.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1233.S3.reg .rdi == some (.load 0 512 8) && w1233.S3.reg .rbp == some (.ptr 0 1552) && w1233.S3.reg .rsp == some
    (.ptr 0 8) && loadSym w1233.S3.mem 0 8 8 == .retAddr && writesWithin w1233.S3 [(0, 8, 16)] && w1233.S3.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1233_ok4 : (keeps w1233.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1233.S4.reg .rdi == some (.load 0 80 8) && w1233.S4.reg .rbp == some (.ptr 0 1552) && w1233.S4.reg .rsp == some
    (.ptr 0 8) && loadSym w1233.S4.mem 0 8 8 == .retAddr && writesWithin w1233.S4 [(0, 8, 16)] && w1233.S4.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1238_ok0 : (keeps w1238.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1238.S0.reg .rbx == some (.lit 88) && w1238.S0.reg .rbp == some (.ptr 0 1552) && w1238.S0.reg .rsp == some (.ptr
    0 16) && w1238.S0.mem == [] && w1238.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1238_ok1 : (keeps w1238.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1238.S1.reg .rdi == some (.load 0 560 8) && w1238.S1.reg .rbp == some (.ptr 0 1552) && w1238.S1.reg .rsp == some
    (.ptr 0 8) && loadSym w1238.S1.mem 0 8 8 == .retAddr && writesWithin w1238.S1 [(0, 8, 16)] && w1238.S1.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1238_ok2 : (keeps w1238.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1238.S2.reg .rdi == some (.load 0 536 8) && w1238.S2.reg .rbp == some (.ptr 0 1552) && w1238.S2.reg .rsp == some
    (.ptr 0 8) && loadSym w1238.S2.mem 0 8 8 == .retAddr && writesWithin w1238.S2 [(0, 8, 16)] && w1238.S2.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1238_ok3 : (keeps w1238.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1238.S3.reg .rdi == some (.load 0 512 8) && w1238.S3.reg .rbp == some (.ptr 0 1552) && w1238.S3.reg .rsp == some
    (.ptr 0 8) && loadSym w1238.S3.mem 0 8 8 == .retAddr && writesWithin w1238.S3 [(0, 8, 16)] && w1238.S3.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1243_ok0 : (keeps w1243.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1243.S0.reg .rbx == some (.lit 88) && w1243.S0.reg .rbp == some (.ptr 0 1552) && w1243.S0.reg .rsp == some (.ptr
    0 16) && w1243.S0.mem == [] && w1243.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1243_ok1 : (keeps w1243.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1243.S1.reg .rdi == some (.load 0 560 8) && w1243.S1.reg .rbp == some (.ptr 0 1552) && w1243.S1.reg .rsp == some
    (.ptr 0 8) && loadSym w1243.S1.mem 0 8 8 == .retAddr && writesWithin w1243.S1 [(0, 8, 16)] && w1243.S1.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1243_ok2 : (keeps w1243.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1243.S2.reg .rdi == some (.load 0 536 8) && w1243.S2.reg .rbp == some (.ptr 0 1552) && w1243.S2.reg .rsp == some
    (.ptr 0 8) && loadSym w1243.S2.mem 0 8 8 == .retAddr && writesWithin w1243.S2 [(0, 8, 16)] && w1243.S2.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1248_ok0 : (keeps w1248.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1248.S0.reg .rbx == some (.lit 88) && w1248.S0.reg .rbp == some (.ptr 0 1552) && w1248.S0.reg .rsp == some (.ptr
    0 16) && w1248.S0.mem == [] && w1248.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1248_ok1 : (keeps w1248.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1248.S1.reg .rdi == some (.load 0 560 8) && w1248.S1.reg .rbp == some (.ptr 0 1552) && w1248.S1.reg .rsp == some
    (.ptr 0 8) && loadSym w1248.S1.mem 0 8 8 == .retAddr && writesWithin w1248.S1 [(0, 8, 16)] && w1248.S1.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1253_ok0 : (keeps w1253.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1253.S0.reg .rbx == some (.lit 88) && w1253.S0.reg .rbp == some (.ptr 0 1552) && w1253.S0.reg .rsp == some (.ptr
    0 16) && w1253.S0.mem == [] && w1253.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1255_ok0 : (keeps w1255.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1255.S0.reg .rbx == some (.bin .add .W64 (.lit 88) (.reg .rbx)) && w1255.S0.reg .rbp == some (.ptr 0 1552) &&
    w1255.S0.reg .rsp == some (.ptr 0 16) && w1255.S0.mem == [] && w1255.S0.regions == [2464, 520]) = true := by
  decide +kernel

theorem w1255_ok1 : (keeps w1255.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1255.S1.reg .rbx == some (.bin .add .W64 (.lit 88) (.reg .rbx)) && w1255.S1.reg .rdi == some (.ptr 0 952) &&
    w1255.S1.reg .rbp == some (.ptr 0 1552) && w1255.S1.reg .rsp == some (.ptr 0 8) && loadSym w1255.S1.mem 0 8 8 ==
    .retAddr && writesWithin w1255.S1 [(0, 8, 16)] && w1255.S1.regions == [2464, 520]) = true := by
  decide +kernel

theorem w1255_ok2 : (keeps w1255.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1255.S2.reg .rdi == some (.load 1 512 8) && w1255.S2.reg .rbp == some (.ptr 0 1552) && w1255.S2.reg .rsp == some
    (.ptr 0 8) && loadSym w1255.S2.mem 0 8 8 == .retAddr && writesWithin w1255.S2 [(0, 8, 16)] && w1255.S2.regions ==
    [2464, 520]) = true := by
  decide +kernel

theorem w1255_ok3 : (keeps w1255.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1255.S3.reg .rdi == some (.load 1 480 8) && w1255.S3.reg .rbp == some (.ptr 0 1552) && w1255.S3.reg .rsp == some
    (.ptr 0 8) && loadSym w1255.S3.mem 0 8 8 == .retAddr && writesWithin w1255.S3 [(0, 8, 16)] && w1255.S3.regions ==
    [2464, 520]) = true := by
  decide +kernel

theorem w1260_ok0 : (keeps w1260.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1260.S0.reg .rbx == some (.bin .add .W64 (.lit 88) (.reg .rbx)) && w1260.S0.reg .rbp == some (.ptr 0 1552) &&
    w1260.S0.reg .rsp == some (.ptr 0 16) && w1260.S0.mem == [] && w1260.S0.regions == [2464, 520]) = true := by
  decide +kernel

theorem w1260_ok1 : (keeps w1260.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1260.S1.reg .rbx == some (.bin .add .W64 (.lit 88) (.reg .rbx)) && w1260.S1.reg .rdi == some (.ptr 0 952) &&
    w1260.S1.reg .rbp == some (.ptr 0 1552) && w1260.S1.reg .rsp == some (.ptr 0 8) && loadSym w1260.S1.mem 0 8 8 ==
    .retAddr && writesWithin w1260.S1 [(0, 8, 16)] && w1260.S1.regions == [2464, 520]) = true := by
  decide +kernel

theorem w1260_ok2 : (keeps w1260.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1260.S2.reg .rdi == some (.load 1 512 8) && w1260.S2.reg .rbp == some (.ptr 0 1552) && w1260.S2.reg .rsp == some
    (.ptr 0 8) && loadSym w1260.S2.mem 0 8 8 == .retAddr && writesWithin w1260.S2 [(0, 8, 16)] && w1260.S2.regions ==
    [2464, 520]) = true := by
  decide +kernel

theorem w1265_ok0 : (keeps w1265.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1265.S0.reg .rbx == some (.bin .add .W64 (.lit 88) (.reg .rbx)) && w1265.S0.reg .rbp == some (.ptr 0 1552) &&
    w1265.S0.reg .rsp == some (.ptr 0 16) && w1265.S0.mem == [] && w1265.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1265_ok1 : (keeps w1265.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1265.S1.reg .rbx == some (.bin .add .W64 (.lit 88) (.reg .rbx)) && w1265.S1.reg .rdi == some (.ptr 0 952) &&
    w1265.S1.reg .rbp == some (.ptr 0 1552) && w1265.S1.reg .rsp == some (.ptr 0 8) && loadSym w1265.S1.mem 0 8 8 ==
    .retAddr && writesWithin w1265.S1 [(0, 8, 16)] && w1265.S1.regions == [2464]) = true := by
  decide +kernel

theorem w1271_ok0 : (keeps w1271.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w1271.S0.reg .rbx == some
    (.load 0 2408 8) && w1271.S0.reg .rbp == some (.load 0 2448 8) && w1271.S0.reg .rsp == some (.ptr 0 2464) &&
    w1271.S0.reg .r12 == some (.load 0 2416 8) && w1271.S0.reg .r13 == some (.load 0 2424 8) && w1271.S0.reg .r14 ==
    some (.load 0 2432 8) && w1271.S0.reg .r15 == some (.load 0 2440 8) && w1271.S0.mem == [] && w1271.S0.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1279_ok0 : (csOk w1279.S0 && keeps w1279.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1279.S0.reg .rsp == some (.ptr 0 16) && w1279.S0.mem == [] && w1279.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1279_ok1_0 : (keeps w1279.S1 [.rbp, .r10, .r11, .r12, .r13, .r14, .r15] && w1279.S1.reg .rax == some (.load 0
    1192 8) && w1279.S1.reg .rbx == some (.ptr 0 1552) && w1279.S1.reg .rcx == some (.load 0 1208 8) && w1279.S1.reg
    .rdx == some (.load 0 1200 8) && w1279.S1.reg .rsi == some (.ptr 0 528) && w1279.S1.reg .rdi == some (.ptr 0 1192)
    && w1279.S1.reg .rsp == some (.ptr 0 8) && w1279.S1.reg .r8 == some (.ptr 0 1552) && w1279.S1.reg .r9 == some
    (.load 0 1208 8) && loadSym w1279.S1.mem 0 8 8 == .retAddr && loadSym w1279.S1.mem 0 56 8 == .load 0 1208 8) =
    true := by
  decide +kernel

theorem w1279_ok1_1 : (loadSym w1279.S1.mem 0 160 8 == .load 0 1200 8 && loadSym w1279.S1.mem 0 568 8 == .load 0 1016
    8 && loadSym w1279.S1.mem 0 560 8 == .load 0 1008 8 && loadSym w1279.S1.mem 0 552 8 == .load 0 992 8 && loadSym
    w1279.S1.mem 0 544 8 == .load 0 984 8 && loadSym w1279.S1.mem 0 536 8 == .load 0 968 8 && loadSym w1279.S1.mem 0
    528 8 == .load 0 960 8 && loadSym w1279.S1.mem 0 400 8 == .load 0 1192 8 && writesWithin w1279.S1 [(0, 8, 16), (0,
    56, 64), (0, 160, 168), (0, 400, 408), (0, 528, 576)] && w1279.S1.regions == [2464]) = true := by
  decide +kernel

theorem w1279_ok2 : (csOk w1279.S2 && keeps w1279.S2 [.r8, .r10, .r11] && w1279.S2.reg .rax == some (.bin .add .W64
    (.lit 8) (.bin .add .W64 (.load 0 1200 8) (.bin .shl .W64 (.load 0 1208 8) (.lit 4)))) && w1279.S2.reg .rcx ==
    some (.bin .mul .W64 (.reg .r12) (.lit 8)) && w1279.S2.reg .rdx == some (.load 0 1200 8) && w1279.S2.reg .rsi ==
    some (.load 0 40 8) && w1279.S2.reg .rdi == some (.bin .sub .W64 (.load 0 56 8) (.reg .r15)) && w1279.S2.reg .rsp
    == some (.ptr 0 16) && w1279.S2.reg .r9 == some (.load 0 1208 8) && w1279.S2.mem == [] && w1279.S2.regions ==
    [2464]) = true := by
  decide +kernel

theorem w1291_ok0 : (keeps w1291.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w1291.S0.reg .rbp == some (.ptr 0 208) && w1291.S0.reg .rsp == some (.ptr 0 16) && w1291.S0.mem == [] &&
    w1291.S0.regions == [2464, 32]) = true := by
  decide +kernel

theorem w1291_ok1_0 : (keeps w1291.S1 [.rax, .rbx, .r10, .r11, .r12, .r13] && w1291.S1.reg .rcx == some (.load 0 192
    8) && w1291.S1.reg .rdx == some (.ptr 0 904) && w1291.S1.reg .rsi == some (.ptr 0 2296) && w1291.S1.reg .rdi ==
    some (.ptr 0 1552) && w1291.S1.reg .rbp == some (.ptr 0 1552) && w1291.S1.reg .rsp == some (.ptr 0 8) &&
    w1291.S1.reg .r8 == some (.load 0 200 8) && w1291.S1.reg .r9 == some (.ptr 0 448) && w1291.S1.reg .r14 == some
    (.load 0 200 8) && w1291.S1.reg .r15 == some (.load 0 192 8) && loadSym w1291.S1.mem 0 8 8 == .retAddr) = true :=
    by
  decide +kernel

theorem w1291_ok1_1 : (writesWithin w1291.S1 [(0, 8, 16)] && w1291.S1.regions == [2464, 32]) = true := by
  decide +kernel

theorem w1291_ok2_0 : (keeps w1291.S2 [.rbx, .r10, .r11, .r12, .r13] && w1291.S2.reg .rax == some (.bin .shl .W64
    (.load 0 200 8) (.lit 5)) && w1291.S2.reg .rcx == some (.load 0 192 8) && w1291.S2.reg .rdx == some (.ptr 0 904)
    && w1291.S2.reg .rsi == some (.ptr 0 2296) && w1291.S2.reg .rdi == some (.ptr 0 1552) && w1291.S2.reg .rbp == some
    (.ptr 0 1552) && w1291.S2.reg .rsp == some (.ptr 0 8) && w1291.S2.reg .r8 == some (.bin .add .W64 (.load 0 200 8)
    (.lit 1)) && w1291.S2.reg .r9 == some (.ptr 0 448) && w1291.S2.reg .r14 == some (.bin .add .W64 (.load 0 200 8)
    (.lit 1)) && w1291.S2.reg .r15 == some (.load 0 192 8)) = true := by
  decide +kernel

theorem w1291_ok2_1 : (loadSym w1291.S2.mem 0 8 8 == .retAddr && loadSym w1291.S2.mem 1 24 8 == .load 0 56 8 &&
    loadSym w1291.S2.mem 1 16 8 == .load 0 856 8 && loadSym w1291.S2.mem 1 8 8 == .load 0 848 8 && loadSym
    w1291.S2.mem 1 0 8 == .reg .r12 && writesWithin w1291.S2 [(0, 8, 16), (1, 0, 32)] && w1291.S2.regions == [2464,
    32]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksH2
