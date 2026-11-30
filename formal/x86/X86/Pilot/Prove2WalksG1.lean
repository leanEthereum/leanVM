module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 887 to 951

From `scripts/walkgen.py Prove_2` (its walks starting at 887 to 951, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksG1

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w887` from directive 887, `xorl %ebx, %ebx`. -/
def S887 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w888` from directive 888, `.LProve_2_111:`; regions 1 at `.bin .add .W64 (.load 0 40 8) (.bin .mul .W64
(.reg .rbx) (.lit 88))`. -/
def S888 : SState := ((init [2464, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 40 8)
    (.bin .mul .W64 (.reg .rbx) (.lit 88))) 1 0
/-- Walk `w896` from directive 896, `.LProve_2_113:`; regions 1 at `.reg .r14`. -/
def S896 : SState := ((init [2464, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w902` from directive 902, `.LProve_2_115:`; regions 1 at `.reg .r12` -8, 2 at `.reg .r14`. -/
def S902 : SState := (((init [2464, 16, 40] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r12) 1 8).withAlias
    (.reg .r14) 2 0
/-- Walk `w907` from directive 907, `.LProve_2_117:`; regions 1 at `.reg .r14`. -/
def S907 : SState := ((init [2464, 40] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w916` from directive 916, `.LProve_2_120:`. -/
def S916 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w922` from directive 922, `cmpq $0, 384(%rsp)`. -/
def S922 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w926` from directive 926, `.LProve_2_123:`. -/
def S926 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w931` from directive 931, `movq 920(%rsp), %rdi`. -/
def S931 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w939` from directive 939, `.LProve_2_125:`. -/
def S939 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w942` from directive 942, `movq 472(%rsp), %r15`. -/
def S942 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w887 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 887 S887

sym_walk w888 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 888 S888

sym_walk w896 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 896 S896

sym_walk w902 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 902 S902

sym_walk w907 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 907 S907

sym_walk w916 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 916 S916

sym_walk w922 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 922 S922

sym_walk w926 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 926 S926

sym_walk w931 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 931 S931

sym_walk w939 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 939 S939

sym_walk w942 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 942 S942

theorem w887_ok0 : (keeps w887.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w887.S0.reg .rbx == some (.lit 0) && w887.S0.reg .rsp == some (.ptr 0 16) && w887.S0.mem == [] &&
    w887.S0.regions == [2464]) = true := by
  decide +kernel

theorem w888_ok0 : (keeps w888.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w888.S0.reg .rax ==
    some (.bin .mul .W64 (.reg .rbx) (.lit 88)) && w888.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w888.S0.reg .rcx == some (.load 0 40 8) && w888.S0.reg .rsp == some (.ptr 0 16) && w888.S0.reg .r14 == some (.bin
    .add .W64 (.load 0 40 8) (.bin .mul .W64 (.reg .rbx) (.lit 88))) && w888.S0.reg .r15 == some (.load 1 40 8) &&
    w888.S0.mem == [] && w888.S0.regions == [2464, 48]) = true := by
  decide +kernel

theorem w888_ok1 : (keeps w888.S1 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w888.S1.reg .rax == some
    (.bin .mul .W64 (.reg .rbx) (.lit 88)) && w888.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w888.S1.reg .rcx == some (.load 0 40 8) && w888.S1.reg .rdi == some (.load 0 40 8) && w888.S1.reg .rsp == some
    (.ptr 0 8) && w888.S1.reg .r14 == some (.bin .add .W64 (.load 0 40 8) (.bin .mul .W64 (.reg .rbx) (.lit 88))) &&
    w888.S1.reg .r15 == some (.load 1 40 8) && loadSym w888.S1.mem 0 8 8 == .retAddr && writesWithin w888.S1 [(0, 8,
    16)] && w888.S1.regions == [2464, 48]) = true := by
  decide +kernel

theorem w888_ok2 : (keeps w888.S2 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w888.S2.reg .rax ==
    some (.bin .mul .W64 (.reg .rbx) (.lit 88)) && w888.S2.reg .rcx == some (.load 0 40 8) && w888.S2.reg .rdi == some
    (.load 1 32 8) && w888.S2.reg .rsp == some (.ptr 0 8) && w888.S2.reg .r14 == some (.bin .add .W64 (.load 0 40 8)
    (.bin .mul .W64 (.reg .rbx) (.lit 88))) && w888.S2.reg .r15 == some (.load 1 40 8) && loadSym w888.S2.mem 0 8 8 ==
    .retAddr && writesWithin w888.S2 [(0, 8, 16)] && w888.S2.regions == [2464, 48]) = true := by
  decide +kernel

theorem w888_ok3 : (keeps w888.S3 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] && w888.S3.reg .rax ==
    some (.bin .mul .W64 (.reg .rbx) (.lit 88)) && w888.S3.reg .rcx == some (.load 0 40 8) && w888.S3.reg .rsp == some
    (.ptr 0 16) && w888.S3.reg .r12 == some (.bin .add .W64 (.lit 16) (.load 1 32 8)) && w888.S3.reg .r14 == some
    (.bin .add .W64 (.load 0 40 8) (.bin .mul .W64 (.reg .rbx) (.lit 88))) && w888.S3.reg .r15 == some (.load 1 40 8)
    && w888.S3.mem == [] && w888.S3.regions == [2464, 48]) = true := by
  decide +kernel

theorem w888_ok4 : (keeps w888.S4 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w888.S4.reg .rax
    == some (.bin .mul .W64 (.reg .rbx) (.lit 88)) && w888.S4.reg .rcx == some (.load 0 40 8) && w888.S4.reg .rdi ==
    some (.load 1 8 8) && w888.S4.reg .rsp == some (.ptr 0 8) && w888.S4.reg .r14 == some (.bin .add .W64 (.load 0 40
    8) (.bin .mul .W64 (.reg .rbx) (.lit 88))) && loadSym w888.S4.mem 0 8 8 == .retAddr && writesWithin w888.S4 [(0,
    8, 16)] && w888.S4.regions == [2464, 48]) = true := by
  decide +kernel

theorem w896_ok0 : (keeps w896.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w896.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w896.S0.reg .rsp == some (.ptr 0 16) &&
    w896.S0.reg .r15 == some (.load 1 40 8) && w896.S0.mem == [] && w896.S0.regions == [2464, 48]) = true := by
  decide +kernel

theorem w896_ok1 : (keeps w896.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w896.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w896.S1.reg .rdi == some (.load 0 40 8) &&
    w896.S1.reg .rsp == some (.ptr 0 8) && w896.S1.reg .r15 == some (.load 1 40 8) && loadSym w896.S1.mem 0 8 8 ==
    .retAddr && writesWithin w896.S1 [(0, 8, 16)] && w896.S1.regions == [2464, 48]) = true := by
  decide +kernel

theorem w896_ok2 : (keeps w896.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w896.S2.reg .rdi == some (.load 1 32 8) && w896.S2.reg .rsp == some (.ptr 0 8) && w896.S2.reg .r15 == some (.load
    1 40 8) && loadSym w896.S2.mem 0 8 8 == .retAddr && writesWithin w896.S2 [(0, 8, 16)] && w896.S2.regions == [2464,
    48]) = true := by
  decide +kernel

theorem w896_ok3 : (keeps w896.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w896.S3.reg .rsp == some (.ptr 0 16) && w896.S3.reg .r12 == some (.bin .add .W64 (.lit 16) (.load 1 32 8)) &&
    w896.S3.reg .r15 == some (.load 1 40 8) && w896.S3.mem == [] && w896.S3.regions == [2464, 48]) = true := by
  decide +kernel

theorem w902_ok0 : (keeps w902.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w902.S0.reg .rsp == some (.ptr 0 16) && w902.S0.reg .r12 == some (.bin .add .W64 (.lit 32) (.reg .r12)) &&
    w902.S0.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) && w902.S0.mem == [] && w902.S0.regions == [2464,
    16, 40]) = true := by
  decide +kernel

theorem w902_ok1 : (keeps w902.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w902.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w902.S1.reg .rsp == some (.ptr 0 16) &&
    w902.S1.reg .r12 == some (.bin .add .W64 (.lit 32) (.reg .r12)) && w902.S1.reg .r15 == some (.bin .sub .W64 (.reg
    .r15) (.lit 1)) && w902.S1.mem == [] && w902.S1.regions == [2464, 16, 40]) = true := by
  decide +kernel

theorem w902_ok2 : (keeps w902.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] && w902.S2.reg .rbx
    == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w902.S2.reg .rdi == some (.load 0 40 8) && w902.S2.reg .rsp ==
    some (.ptr 0 8) && w902.S2.reg .r12 == some (.bin .add .W64 (.lit 32) (.reg .r12)) && w902.S2.reg .r15 == some
    (.bin .sub .W64 (.reg .r15) (.lit 1)) && loadSym w902.S2.mem 0 8 8 == .retAddr && writesWithin w902.S2 [(0, 8,
    16)] && w902.S2.regions == [2464, 16, 40]) = true := by
  decide +kernel

theorem w902_ok3 : (keeps w902.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w902.S3.reg .rdi == some (.load 2 32 8) && w902.S3.reg .rsp == some (.ptr 0 8) && w902.S3.reg .r12 == some (.bin
    .add .W64 (.lit 32) (.reg .r12)) && w902.S3.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) && loadSym
    w902.S3.mem 0 8 8 == .retAddr && writesWithin w902.S3 [(0, 8, 16)] && w902.S3.regions == [2464, 16, 40]) = true :=
    by
  decide +kernel

theorem w902_ok4 : (csOk w902.S4 && keeps w902.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w902.S4.reg .rdi
    == some (.load 1 8 8) && w902.S4.reg .rsp == some (.ptr 0 8) && loadSym w902.S4.mem 0 8 8 == .retAddr &&
    writesWithin w902.S4 [(0, 8, 16)] && w902.S4.regions == [2464, 16, 40]) = true := by
  decide +kernel

theorem w907_ok0 : (keeps w907.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w907.S0.reg .rsp == some (.ptr 0 16) && w907.S0.reg .r12 == some (.bin .add .W64 (.lit 32) (.reg .r12)) &&
    w907.S0.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) && w907.S0.mem == [] && w907.S0.regions == [2464,
    40]) = true := by
  decide +kernel

theorem w907_ok1 : (keeps w907.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w907.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w907.S1.reg .rsp == some (.ptr 0 16) &&
    w907.S1.reg .r12 == some (.bin .add .W64 (.lit 32) (.reg .r12)) && w907.S1.reg .r15 == some (.bin .sub .W64 (.reg
    .r15) (.lit 1)) && w907.S1.mem == [] && w907.S1.regions == [2464, 40]) = true := by
  decide +kernel

theorem w907_ok2 : (keeps w907.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] && w907.S2.reg .rbx
    == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w907.S2.reg .rdi == some (.load 0 40 8) && w907.S2.reg .rsp ==
    some (.ptr 0 8) && w907.S2.reg .r12 == some (.bin .add .W64 (.lit 32) (.reg .r12)) && w907.S2.reg .r15 == some
    (.bin .sub .W64 (.reg .r15) (.lit 1)) && loadSym w907.S2.mem 0 8 8 == .retAddr && writesWithin w907.S2 [(0, 8,
    16)] && w907.S2.regions == [2464, 40]) = true := by
  decide +kernel

theorem w907_ok3 : (keeps w907.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w907.S3.reg .rdi == some (.load 1 32 8) && w907.S3.reg .rsp == some (.ptr 0 8) && w907.S3.reg .r12 == some (.bin
    .add .W64 (.lit 32) (.reg .r12)) && w907.S3.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) && loadSym
    w907.S3.mem 0 8 8 == .retAddr && writesWithin w907.S3 [(0, 8, 16)] && w907.S3.regions == [2464, 40]) = true := by
  decide +kernel

theorem w916_ok0 : (keeps w916.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w916.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w916.S0.reg .rsp == some (.ptr 0 16) &&
    w916.S0.mem == [] && w916.S0.regions == [2464]) = true := by
  decide +kernel

theorem w916_ok1 : (keeps w916.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w916.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w916.S1.reg .rdi == some (.load 0 40 8) &&
    w916.S1.reg .rsp == some (.ptr 0 8) && loadSym w916.S1.mem 0 8 8 == .retAddr && writesWithin w916.S1 [(0, 8, 16)]
    && w916.S1.regions == [2464]) = true := by
  decide +kernel

theorem w922_ok0 : (csOk w922.S0 && keeps w922.S0 [.rax, .rcx, .r8, .r9, .r10, .r11] && w922.S0.reg .rdx == some (.lit
    312) && w922.S0.reg .rsi == some (.ptr 0 1192) && w922.S0.reg .rdi == some (.ptr 0 528) && w922.S0.reg .rsp ==
    some (.ptr 0 8) && loadSym w922.S0.mem 0 8 8 == .retAddr && writesWithin w922.S0 [(0, 8, 16)] && w922.S0.regions
    == [2464]) = true := by
  decide +kernel

theorem w922_ok1 : (csOk w922.S1 && keeps w922.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w922.S1.reg .rdi
    == some (.load 0 160 8) && w922.S1.reg .rsp == some (.ptr 0 8) && loadSym w922.S1.mem 0 8 8 == .retAddr &&
    writesWithin w922.S1 [(0, 8, 16)] && w922.S1.regions == [2464]) = true := by
  decide +kernel

theorem w926_ok0 : (csOk w926.S0 && keeps w926.S0 [.rax, .rcx, .r8, .r9, .r10, .r11] && w926.S0.reg .rdx == some (.lit
    312) && w926.S0.reg .rsi == some (.ptr 0 1192) && w926.S0.reg .rdi == some (.ptr 0 528) && w926.S0.reg .rsp ==
    some (.ptr 0 8) && loadSym w926.S0.mem 0 8 8 == .retAddr && writesWithin w926.S0 [(0, 8, 16)] && w926.S0.regions
    == [2464]) = true := by
  decide +kernel

theorem w931_ok0 : (csOk w931.S0 && keeps w931.S0 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w931.S0.reg .rax == some
    (.lit 0) && w931.S0.reg .rdi == some (.ptr 0 1552) && w931.S0.reg .rsp == some (.ptr 0 8) && loadSym w931.S0.mem 0
    8 8 == .retAddr && loadSym w931.S0.mem 0 944 8 == .lit 0 && loadSym w931.S0.mem 0 936 8 == .lit 8 && loadSym
    w931.S0.mem 0 928 8 == .lit 0 && writesWithin w931.S0 [(0, 8, 16), (0, 928, 952)] && w931.S0.regions == [2464]) =
    true := by
  decide +kernel

theorem w931_ok1 : (csOk w931.S1 && keeps w931.S1 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w931.S1.reg .rax == some
    (.lit 0) && w931.S1.reg .rdi == some (.load 0 936 8) && w931.S1.reg .rsp == some (.ptr 0 8) && loadSym w931.S1.mem
    0 8 8 == .retAddr && loadSym w931.S1.mem 0 944 8 == .lit 0 && loadSym w931.S1.mem 0 936 8 == .lit 8 && loadSym
    w931.S1.mem 0 928 8 == .lit 0 && writesWithin w931.S1 [(0, 8, 16), (0, 928, 952)] && w931.S1.regions == [2464]) =
    true := by
  decide +kernel

theorem w939_ok0 : (csOk w939.S0 && keeps w939.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w939.S0.reg .rdi
    == some (.ptr 0 1552) && w939.S0.reg .rsp == some (.ptr 0 8) && loadSym w939.S0.mem 0 8 8 == .retAddr &&
    writesWithin w939.S0 [(0, 8, 16)] && w939.S0.regions == [2464]) = true := by
  decide +kernel

theorem w942_ok0_0 : (keeps w942.S0 [.rax, .rbp, .r10, .r11, .r12, .r13, .r14] && w942.S0.reg .rbx == some (.load 0
    496 8) && w942.S0.reg .rcx == some (.load 0 488 8) && w942.S0.reg .rdx == some (.ptr 0 1192) && w942.S0.reg .rsi
    == some (.ptr 0 952) && w942.S0.reg .rdi == some (.ptr 0 184) && w942.S0.reg .rsp == some (.ptr 0 8) &&
    w942.S0.reg .r8 == some (.load 0 496 8) && w942.S0.reg .r9 == some (.reg .rax) && w942.S0.reg .r15 == some (.load
    0 488 8) && loadSym w942.S0.mem 0 8 8 == .retAddr && loadSym w942.S0.mem 0 16 8 == .reg .rdx) = true := by
  decide +kernel

theorem w942_ok0_1 : (writesWithin w942.S0 [(0, 8, 24)] && w942.S0.regions == [2464]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksG1
