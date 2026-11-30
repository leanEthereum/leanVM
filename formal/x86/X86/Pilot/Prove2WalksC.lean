module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 240 to 360

From `scripts/walkgen.py Prove_2` (its walks starting at 240 to 360, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksC

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w240` from directive 240, `leaq 1176(%rsp), %r13`. -/
def S240 : SState := (init [2464] [(.rbx, .ptr 0 1840), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w245` from directive 245, `movq 8(%r13), %rbx`. -/
def S245 : SState := (init [2464] [(.r13, .ptr 0 1192), (.rbx, .ptr 0 1840), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w250` from directive 250, `.LProve_2_29:`; regions 1 at `.reg .r13` -8. -/
def S250 : SState := ((init [2464, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r13) 1 8
/-- Walk `w255` from directive 255, `.LProve_2_31:`. -/
def S255 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w264` from directive 264, `.LProve_2_34:`. -/
def S264 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w269` from directive 269, `.LProve_2_36:`. -/
def S269 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w273` from directive 273, `vxorps %xmm0, %xmm0, %xmm0`; regions 1 at `.reg .rbp`. -/
def S273 : SState := ((init [2464, 160] [(.rbx, .ptr 0 1248), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbp)
    1 0
/-- Walk `w305` from directive 305, `vxorps %xmm0, %xmm0, %xmm0`. -/
def S305 : SState := (init [2464] [(.r13, .ptr 0 1552), (.rbx, .ptr 0 1216), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w316` from directive 316, `movq %r12, 232(%r13)`. -/
def S316 : SState := (init [2464] [(.r13, .ptr 0 1552), (.rbx, .ptr 0 1216), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w323` from directive 323, `.LProve_2_39:`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.bin .mul .W64
(.reg .r12) (.lit 8))`. -/
def S323 : SState := ((init [2464, 520] [(.r13, .ptr 0 1552), (.rbx, .ptr 0 1216), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.reg .r12) (.lit 8))) 1 0
/-- Walk `w343` from directive 343, `.LProve_2_41:`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.bin .mul .W64
(.reg .r15) (.lit 8))`. -/
def S343 : SState := ((init [2464, 1200] [(.r13, .ptr 0 1552), (.rbx, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.reg .r15) (.lit 8))) 1 0
/-- Walk `w350` from directive 350, `cmpq $8, %r15`. -/
def S350 : SState := (init [2464] [(.r13, .ptr 0 1552), (.rbx, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w240 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 240 S240

sym_walk w245 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 245 S245

sym_walk w250 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 250 S250

sym_walk w255 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 255 S255

sym_walk w264 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 264 S264

sym_walk w269 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 269 S269

sym_walk w273 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 273 S273

sym_walk w305 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 305 S305

sym_walk w316 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 316 S316

sym_walk w323 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 323 S323

sym_walk w343 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 343 S343

sym_walk w350 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 350 S350

theorem w240_ok0 : (keeps w240.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w240.S0.reg .rbx ==
    some (.ptr 0 1840) && w240.S0.reg .rdx == some (.lit 248) && w240.S0.reg .rsi == some (.ptr 0 1840) && w240.S0.reg
    .rdi == some (.ptr 0 1192) && w240.S0.reg .rsp == some (.ptr 0 8) && w240.S0.reg .r13 == some (.ptr 0 1192) &&
    loadSym w240.S0.mem 0 8 8 == .retAddr && writesWithin w240.S0 [(0, 8, 16)] && w240.S0.regions == [2464]) = true :=
    by
  decide +kernel

theorem w245_ok0 : (keeps w245.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] && w245.S0.reg .rbx
    == some (.ptr 0 1248) && w245.S0.reg .rdi == some (.ptr 0 1248) && w245.S0.reg .rsp == some (.ptr 0 8) &&
    w245.S0.reg .r12 == some (.load 0 1208 8) && w245.S0.reg .r13 == some (.ptr 0 1192) && loadSym w245.S0.mem 0 8 8
    == .retAddr && writesWithin w245.S0 [(0, 8, 16)] && w245.S0.regions == [2464]) = true := by
  decide +kernel

theorem w245_ok1 : (keeps w245.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] && w245.S1.reg .rbx
    == some (.load 0 1200 8) && w245.S1.reg .rdi == some (.load 0 1232 8) && w245.S1.reg .rsp == some (.ptr 0 8) &&
    w245.S1.reg .r12 == some (.load 0 1208 8) && w245.S1.reg .r13 == some (.ptr 0 1192) && loadSym w245.S1.mem 0 8 8
    == .retAddr && writesWithin w245.S1 [(0, 8, 16)] && w245.S1.regions == [2464]) = true := by
  decide +kernel

theorem w245_ok2 : (keeps w245.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] && w245.S2.reg .rbx
    == some (.load 0 1200 8) && w245.S2.reg .rdi == some (.load 0 1200 8) && w245.S2.reg .rsp == some (.ptr 0 8) &&
    w245.S2.reg .r12 == some (.load 0 1208 8) && w245.S2.reg .r13 == some (.ptr 0 1192) && loadSym w245.S2.mem 0 8 8
    == .retAddr && writesWithin w245.S2 [(0, 8, 16)] && w245.S2.regions == [2464]) = true := by
  decide +kernel

theorem w245_ok3 : (keeps w245.S3 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w245.S3.reg .rbx == some (.load 0 1200 8) && w245.S3.reg .rsp == some (.ptr 0 16) && w245.S3.reg .r12 == some
    (.load 0 1208 8) && w245.S3.reg .r13 == some (.bin .add .W64 (.load 0 1200 8) (.lit 8)) && w245.S3.mem == [] &&
    w245.S3.regions == [2464]) = true := by
  decide +kernel

theorem w250_ok0 : (keeps w250.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w250.S0.reg .rsp == some (.ptr 0 16) && w250.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) &&
    w250.S0.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) && w250.S0.mem == [] && w250.S0.regions == [2464,
    16]) = true := by
  decide +kernel

theorem w250_ok1 : (keeps w250.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] && w250.S1.reg .rbx
    == some (.ptr 0 1248) && w250.S1.reg .rdi == some (.ptr 0 1248) && w250.S1.reg .rsp == some (.ptr 0 8) &&
    w250.S1.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) && w250.S1.reg .r13 == some (.bin .add .W64 (.lit
    24) (.reg .r13)) && loadSym w250.S1.mem 0 8 8 == .retAddr && writesWithin w250.S1 [(0, 8, 16)] && w250.S1.regions
    == [2464, 16]) = true := by
  decide +kernel

theorem w250_ok2 : (keeps w250.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w250.S2.reg .rdi == some (.load 0 1232 8) && w250.S2.reg .rsp == some (.ptr 0 8) && w250.S2.reg .r12 == some (.bin
    .sub .W64 (.reg .r12) (.lit 1)) && w250.S2.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) && loadSym
    w250.S2.mem 0 8 8 == .retAddr && writesWithin w250.S2 [(0, 8, 16)] && w250.S2.regions == [2464, 16]) = true := by
  decide +kernel

theorem w250_ok3 : (keeps w250.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w250.S3.reg .rdi == some (.reg .rbx) && w250.S3.reg .rsp == some (.ptr 0 8) && w250.S3.reg .r12 == some (.bin .sub
    .W64 (.reg .r12) (.lit 1)) && w250.S3.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) && loadSym
    w250.S3.mem 0 8 8 == .retAddr && writesWithin w250.S3 [(0, 8, 16)] && w250.S3.regions == [2464, 16]) = true := by
  decide +kernel

theorem w250_ok4 : (csOk w250.S4 && keeps w250.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w250.S4.reg .rdi
    == some (.load 1 8 8) && w250.S4.reg .rsp == some (.ptr 0 8) && loadSym w250.S4.mem 0 8 8 == .retAddr &&
    writesWithin w250.S4 [(0, 8, 16)] && w250.S4.regions == [2464, 16]) = true := by
  decide +kernel

theorem w255_ok0 : (keeps w255.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w255.S0.reg .rsp == some (.ptr 0 16) && w255.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) &&
    w255.S0.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) && w255.S0.mem == [] && w255.S0.regions == [2464])
    = true := by
  decide +kernel

theorem w255_ok1 : (keeps w255.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] && w255.S1.reg .rbx
    == some (.ptr 0 1248) && w255.S1.reg .rdi == some (.ptr 0 1248) && w255.S1.reg .rsp == some (.ptr 0 8) &&
    w255.S1.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) && w255.S1.reg .r13 == some (.bin .add .W64 (.lit
    24) (.reg .r13)) && loadSym w255.S1.mem 0 8 8 == .retAddr && writesWithin w255.S1 [(0, 8, 16)] && w255.S1.regions
    == [2464]) = true := by
  decide +kernel

theorem w255_ok2 : (keeps w255.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w255.S2.reg .rdi == some (.load 0 1232 8) && w255.S2.reg .rsp == some (.ptr 0 8) && w255.S2.reg .r12 == some (.bin
    .sub .W64 (.reg .r12) (.lit 1)) && w255.S2.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) && loadSym
    w255.S2.mem 0 8 8 == .retAddr && writesWithin w255.S2 [(0, 8, 16)] && w255.S2.regions == [2464]) = true := by
  decide +kernel

theorem w255_ok3 : (keeps w255.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w255.S3.reg .rdi == some (.reg .rbx) && w255.S3.reg .rsp == some (.ptr 0 8) && w255.S3.reg .r12 == some (.bin .sub
    .W64 (.reg .r12) (.lit 1)) && w255.S3.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) && loadSym
    w255.S3.mem 0 8 8 == .retAddr && writesWithin w255.S3 [(0, 8, 16)] && w255.S3.regions == [2464]) = true := by
  decide +kernel

theorem w264_ok0 : (keeps w264.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w264.S0.reg .rbx == some (.ptr 0 1248) && w264.S0.reg .rdi == some (.ptr 0 1248) && w264.S0.reg .rsp == some (.ptr
    0 8) && loadSym w264.S0.mem 0 8 8 == .retAddr && writesWithin w264.S0 [(0, 8, 16)] && w264.S0.regions == [2464]) =
    true := by
  decide +kernel

theorem w264_ok1 : (csOk w264.S1 && keeps w264.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w264.S1.reg .rdi
    == some (.load 0 1232 8) && w264.S1.reg .rsp == some (.ptr 0 8) && loadSym w264.S1.mem 0 8 8 == .retAddr &&
    writesWithin w264.S1 [(0, 8, 16)] && w264.S1.regions == [2464]) = true := by
  decide +kernel

theorem w269_ok0 : (keeps w269.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w269.S0.reg .rbx == some (.ptr 0 1248) && w269.S0.reg .rdi == some (.ptr 0 1248) && w269.S0.reg .rsp == some (.ptr
    0 8) && loadSym w269.S0.mem 0 8 8 == .retAddr && writesWithin w269.S0 [(0, 8, 16)] && w269.S0.regions == [2464]) =
    true := by
  decide +kernel

theorem w273_ok0_0 : (keeps w273.S0 [.rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] && w273.S0.reg .rax == some (.bin
    .add .W64 (.reg .rbp) (.lit 128)) && w273.S0.reg .rbx == some (.ptr 0 1216) && w273.S0.reg .rcx == some (.lit 32)
    && w273.S0.reg .rdx == some (.load 0 896 8) && w273.S0.reg .rdi == some (.ptr 0 1216) && w273.S0.reg .rsp == some
    (.ptr 0 8) && w273.S0.reg .r12 == some (.lit 0) && w273.S0.reg .r13 == some (.ptr 0 1552) && loadSym w273.S0.mem 0
    8 8 == .retAddr && loadSym w273.S0.mem 0 1272 8 == .load 0 896 8 && loadSym w273.S0.mem 0 1264 8 == .load 0 888 8)
    = true := by
  decide +kernel

theorem w273_ok0_1 : (loadSym w273.S0.mem 0 1256 8 == .load 0 880 8 && loadSym w273.S0.mem 0 1248 8 == .load 0 872 8
    && loadSym w273.S0.mem 0 1240 8 == .load 1 152 8 && loadSym w273.S0.mem 0 1232 8 == .load 1 144 8 && loadSym
    w273.S0.mem 0 1224 8 == .load 1 136 8 && loadSym w273.S0.mem 0 1216 8 == .load 1 128 8 && loadSym w273.S0.mem 0
    1416 8 == .lit 0 && loadSym w273.S0.mem 0 1408 8 == .lit 0 && loadSym w273.S0.mem 0 1400 8 == .lit 0 && loadSym
    w273.S0.mem 0 1392 8 == .lit 0 && loadSym w273.S0.mem 0 1384 8 == .lit 0 && loadSym w273.S0.mem 0 1376 8 == .lit
    0) = true := by
  decide +kernel

theorem w273_ok0_2 : (loadSym w273.S0.mem 0 1368 8 == .lit 0 && loadSym w273.S0.mem 0 1360 8 == .lit 0 && loadSym
    w273.S0.mem 0 1352 8 == .lit 0 && loadSym w273.S0.mem 0 1344 8 == .lit 0 && loadSym w273.S0.mem 0 1336 8 == .lit 0
    && loadSym w273.S0.mem 0 1328 8 == .lit 0 && loadSym w273.S0.mem 0 1320 8 == .lit 0 && loadSym w273.S0.mem 0 1312
    8 == .lit 0 && loadSym w273.S0.mem 0 1304 8 == .lit 0 && loadSym w273.S0.mem 0 1296 8 == .lit 0 && loadSym
    w273.S0.mem 0 1288 8 == .lit 0 && loadSym w273.S0.mem 0 1280 8 == .lit 0) = true := by
  decide +kernel

theorem w273_ok0_3 : (loadSym w273.S0.mem 0 1192 8 == .lit 0 && loadSym w273.S0.mem 0 584 8 == .load 0 896 8 &&
    loadSym w273.S0.mem 0 576 8 == .load 0 888 8 && loadSym w273.S0.mem 0 568 8 == .load 0 880 8 && loadSym
    w273.S0.mem 0 560 8 == .load 0 872 8 && loadSym w273.S0.mem 0 1576 8 == .load 0 896 8 && loadSym w273.S0.mem 0
    1568 8 == .load 0 888 8 && loadSym w273.S0.mem 0 1560 8 == .load 0 880 8 && loadSym w273.S0.mem 0 1552 8 == .load
    0 872 8 && writesWithin w273.S0 [(0, 8, 16), (0, 560, 592), (0, 1192, 1200), (0, 1216, 1424), (0, 1552, 1584)] &&
    w273.S0.regions == [2464, 160]) = true := by
  decide +kernel

theorem w305_ok0_0 : (keeps w305.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w305.S0.reg .rbx ==
    some (.ptr 0 1216) && w305.S0.reg .rdx == some (.lit 232) && w305.S0.reg .rsi == some (.ptr 0 1192) && w305.S0.reg
    .rdi == some (.ptr 0 1552) && w305.S0.reg .rsp == some (.ptr 0 8) && w305.S0.reg .r13 == some (.ptr 0 1552) &&
    loadSym w305.S0.mem 0 8 8 == .retAddr && loadSym w305.S0.mem 0 1416 8 == .reg .r12 && loadSym w305.S0.mem 0 1240 8
    == .lit 0 && loadSym w305.S0.mem 0 1232 8 == .lit 0 && loadSym w305.S0.mem 0 1224 8 == .lit 0) = true := by
  decide +kernel

theorem w305_ok0_1 : (loadSym w305.S0.mem 0 1216 8 == .lit 0 && loadSym w305.S0.mem 0 1272 8 == .lit 0 && loadSym
    w305.S0.mem 0 1264 8 == .lit 0 && loadSym w305.S0.mem 0 1256 8 == .lit 0 && loadSym w305.S0.mem 0 1248 8 == .lit 0
    && loadSym w305.S0.mem 0 1304 8 == .lit 0 && loadSym w305.S0.mem 0 1296 8 == .lit 0 && loadSym w305.S0.mem 0 1288
    8 == .lit 0 && loadSym w305.S0.mem 0 1280 8 == .lit 0 && loadSym w305.S0.mem 0 1336 8 == .lit 0 && loadSym
    w305.S0.mem 0 1328 8 == .lit 0 && loadSym w305.S0.mem 0 1320 8 == .lit 0) = true := by
  decide +kernel

theorem w305_ok0_2 : (loadSym w305.S0.mem 0 1312 8 == .lit 0 && writesWithin w305.S0 [(0, 8, 16), (0, 1216, 1344), (0,
    1416, 1424)] && w305.S0.regions == [2464]) = true := by
  decide +kernel

theorem w316_ok0_0 : (keeps w316.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w316.S0.reg .rax == some (.lit 8) && w316.S0.reg .rbx == some (.ptr 0 1216) && w316.S0.reg .rsp == some (.ptr 0
    16) && w316.S0.reg .r13 == some (.ptr 0 1552) && loadSym w316.S0.mem 0 1824 8 == .reg .r12 && loadSym w316.S0.mem
    0 1816 8 == .lit 8 && loadSym w316.S0.mem 0 1808 8 == .lit 0 && loadSym w316.S0.mem 0 1800 8 == .lit 0 && loadSym
    w316.S0.mem 0 1792 8 == .lit 8 && loadSym w316.S0.mem 0 1784 8 == .reg .r12 && writesWithin w316.S0 [(0, 1784,
    1832)]) = true := by
  decide +kernel

theorem w316_ok0_1 : (w316.S0.regions == [2464]) = true := by
  decide +kernel

theorem w323_ok0 : (keeps w323.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w323.S0.reg .rbx == some (.ptr 0 1216) && w323.S0.reg .rsp == some (.ptr 0 16) && w323.S0.reg .r12 == some (.bin
    .add .W64 (.reg .r12) (.lit 1)) && w323.S0.reg .r13 == some (.ptr 0 1552) && loadSym w323.S0.mem 1 512 8 == .reg
    .r15 && writesWithin w323.S0 [(1, 512, 520)] && w323.S0.regions == [2464, 520]) = true := by
  decide +kernel

theorem w323_ok1_0 : (keeps w323.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] && w323.S1.reg .rax ==
    some (.reg .r14) && w323.S1.reg .rbx == some (.ptr 0 1552) && w323.S1.reg .rsp == some (.ptr 0 16) && w323.S1.reg
    .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w323.S1.reg .r13 == some (.ptr 0 1552) && w323.S1.reg .r15
    == some (.lit 0) && loadSym w323.S1.mem 0 1232 8 == .load 0 1128 8 && loadSym w323.S1.mem 0 1224 8 == .load 0 1120
    8 && loadSym w323.S1.mem 0 1216 8 == .load 0 1112 8 && loadSym w323.S1.mem 0 1208 8 == .load 0 528 8 && loadSym
    w323.S1.mem 0 1264 8 == .reg .r14) = true := by
  decide +kernel

theorem w323_ok1_1 : (loadSym w323.S1.mem 0 1256 8 == .load 0 1152 8 && loadSym w323.S1.mem 0 1248 8 == .load 0 1144 8
    && loadSym w323.S1.mem 0 1240 8 == .load 0 1136 8 && loadSym w323.S1.mem 0 584 8 == .reg .r14 && loadSym
    w323.S1.mem 0 560 8 == .load 0 1136 8 && loadSym w323.S1.mem 0 552 8 == .load 0 1128 8 && loadSym w323.S1.mem 0
    544 8 == .load 0 1120 8 && loadSym w323.S1.mem 0 536 8 == .load 0 1112 8 && loadSym w323.S1.mem 0 576 8 == .load 0
    1152 8 && loadSym w323.S1.mem 0 568 8 == .load 0 1144 8 && loadSym w323.S1.mem 1 512 8 == .reg .r15 &&
    writesWithin w323.S1 [(0, 536, 592), (0, 1208, 1272), (1, 512, 520)]) = true := by
  decide +kernel

theorem w323_ok1_2 : (w323.S1.regions == [2464, 520]) = true := by
  decide +kernel

theorem w343_ok0 : (keeps w343.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] && w343.S0.reg .rbx == some
    (.ptr 0 1552) && w343.S0.reg .rdx == some (.lit 0) && w343.S0.reg .rsi == some (.load 1 1192 8) && w343.S0.reg
    .rdi == some (.ptr 0 1552) && w343.S0.reg .rsp == some (.ptr 0 8) && w343.S0.reg .r13 == some (.ptr 0 1552) &&
    w343.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && loadSym w343.S0.mem 0 8 8 == .retAddr &&
    writesWithin w343.S0 [(0, 8, 16)] && w343.S0.regions == [2464, 1200]) = true := by
  decide +kernel

theorem w350_ok0 : (keeps w350.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w350.S0.reg .rbx == some (.ptr 0 1552) && w350.S0.reg .rsp == some (.ptr 0 16) && w350.S0.reg .r13 == some (.ptr 0
    1552) && w350.S0.mem == [] && w350.S0.regions == [2464]) = true := by
  decide +kernel

theorem w350_ok1_0 : (keeps w350.S1 [.rax, .rbp, .r10, .r11, .r12, .r14, .r15] && w350.S1.reg .rbx == some (.ptr 0
    1552) && w350.S1.reg .rcx == some (.load 0 920 8) && w350.S1.reg .rdx == some (.load 0 912 8) && w350.S1.reg .rsi
    == some (.ptr 0 1552) && w350.S1.reg .rdi == some (.ptr 0 2296) && w350.S1.reg .rsp == some (.ptr 0 8) &&
    w350.S1.reg .r8 == some (.load 0 1048 8) && w350.S1.reg .r9 == some (.reg .r14) && w350.S1.reg .r13 == some (.ptr
    0 1552) && loadSym w350.S1.mem 0 8 8 == .retAddr && loadSym w350.S1.mem 0 32 8 == .load 0 920 8) = true := by
  decide +kernel

theorem w350_ok1_1 : (loadSym w350.S1.mem 0 48 8 == .load 0 912 8 && writesWithin w350.S1 [(0, 8, 16), (0, 32, 40),
    (0, 48, 56)] && w350.S1.regions == [2464]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksC
