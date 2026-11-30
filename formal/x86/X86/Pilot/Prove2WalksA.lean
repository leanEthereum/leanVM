module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 0 to 149

From `scripts/walkgen.py Prove_2` (its walks starting at 0 to 149, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksA

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- `tables::row_len`'s switch table at `prove`'s label. -/
def swL : Label := ".Lswitch.table._RNvXNtCsadhuIQTyA0g_19stable_lean_vm_core6proverNtB2_12StableProverNtNtCsaLb\
  VFTWdKgj_3isa6prover6Prover5prove"

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .r8`, 2 at `.bin .add .W64 (.lit 16) (.reg .r8)`, 3
at `.reg .rdi`. -/
def S0 : SState := ((((init [2464, 16, 16, 24] [(.rsp, .ptr 0 2456)]).withAlign 0 4).withAlias (.reg .r8) 1
    0).withAlias (.bin .add .W64 (.lit 16) (.reg .r8)) 2 0).withAlias (.reg .rdi) 3 0
/-- Walk `w31` from directive 31, `vmovups 8(%rbx), %ymm0`; regions 1 at `.reg .r12`. -/
def S31 : SState := ((init [2464, 96] [(.rbx, .ptr 0 1192), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r12) 1
    0
/-- Walk `w46` from directive 46, `vmovups 512(%rsp), %ymm0`; regions 1 at `.reg .rbp`, 2 at `.reg .r12`. -/
def S46 : SState := (((init [2464, 24, 40] [(.rbx, .ptr 0 1936), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg
    .rbp) 1 0).withAlias (.reg .r12) 2 0
/-- Walk `w73` from directive 73, `.LProve_2_11:`; regions 1 at `.reg .r15` -8. -/
def S73 : SState := ((init [2464, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r15) 1 8
/-- Walk `w79` from directive 79, `.LProve_2_13:`. -/
def S79 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w126` from directive 126, `.LProve_2_21:`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.bin .mul .W64
(.bin .add .W64 (.un (.zext .W8) .W32 (.reg .rax)) (.bin .mul .W64 (.un (.zext .W8) .W32 (.reg .rax)) (.lit
2))) (.lit 8))`, 2 at `.bin .add .W64 (.un (.zext .W8) .W32 (.reg .rax)) (.label swL)`. -/
def S126 : SState := (((init [2464, 1904, 1] [(.rbx, .ptr 0 1936), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.ptr 0 16) (.bin .mul .W64 (.bin .add .W64 (.un (.zext .W8) .W32 (.reg .rax)) (.bin .mul .W64 (.un
    (.zext .W8) .W32 (.reg .rax)) (.lit 2))) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.un (.zext .W8) .W32 (.reg
    .rax)) (.label swL)) 2 0
/-- Walk `w133` from directive 133, `movq %rax, 1176(%rsp,%rcx,8)`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.bin
.mul .W64 (.reg .rcx) (.lit 8))`, 2 at `.bin .add .W64 (.ptr 0 16) (.reg .rcx)`. -/
def S133 : SState := (((init [2464, 1184, 1538] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.ptr 0
    16) (.bin .mul .W64 (.reg .rcx) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.ptr 0 16) (.reg .rcx)) 2 0

sym_walk w0 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 0 S0

sym_walk w31 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 31 S31

sym_walk w46 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 46 S46

sym_walk w73 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 73 S73

sym_walk w79 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 79 S79

sym_walk w126 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 126 S126

sym_walk w133 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 133 S133

theorem w0_ok0_0 : (csOk w0.S0 && keeps w0.S0 [.rcx, .rdx, .r10, .r11] && w0.S0.reg .rax == some (.lit
    9223372036854775808) && w0.S0.reg .rsi == some (.lit 0) && w0.S0.reg .rdi == some (.ptr 0 888) && w0.S0.reg .rsp
    == some (.ptr 0 2464) && w0.S0.reg .r8 == some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.lit 16) (.reg .r8))) &&
    w0.S0.reg .r9 == some (.lit 0) && loadSym w0.S0.mem 3 0 8 == .lit 18446744073709551615 && loadSym w0.S0.mem 3 16 8
    == .reg .r9 && loadSym w0.S0.mem 3 8 8 == .lit 9223372036854775808 && loadSym w0.S0.mem 0 896 8 == .load 2 8 8) =
    true := by
  decide +kernel

theorem w0_ok0_1 : (loadSym w0.S0.mem 0 888 8 == .load 2 0 8 && loadSym w0.S0.mem 0 880 8 == .load 1 8 8 && loadSym
    w0.S0.mem 0 872 8 == .load 1 0 8 && loadSym w0.S0.mem 0 2408 8 == .reg .rbx && loadSym w0.S0.mem 0 2416 8 == .reg
    .r12 && loadSym w0.S0.mem 0 2424 8 == .reg .r13 && loadSym w0.S0.mem 0 2432 8 == .reg .r14 && loadSym w0.S0.mem 0
    2440 8 == .reg .r15 && loadSym w0.S0.mem 0 2448 8 == .reg .rbp && writesWithin w0.S0 [(0, 872, 904), (0, 2408,
    2456), (3, 0, 24)] && w0.S0.regions == [2464, 16, 16, 24]) = true := by
  decide +kernel

theorem w0_ok1_0 : (keeps w0.S1 [.rcx, .rdx, .rsi, .r10, .r11, .r13, .r15] && w0.S1.reg .rax == some (.bin .add .W64
    (.reg .r9) (.lit 18446744073709551615)) && w0.S1.reg .rbx == some (.ptr 0 1192) && w0.S1.reg .rdi == some (.ptr 0
    1192) && w0.S1.reg .rbp == some (.reg .rsi) && w0.S1.reg .rsp == some (.ptr 0 8) && w0.S1.reg .r8 == some (.ptr 0
    872) && w0.S1.reg .r9 == some (.lit 0) && w0.S1.reg .r12 == some (.reg .rdi) && w0.S1.reg .r14 == some (.reg .r9)
    && loadSym w0.S1.mem 0 8 8 == .retAddr && loadSym w0.S1.mem 0 896 8 == .load 2 8 8) = true := by
  decide +kernel

theorem w0_ok1_1 : (loadSym w0.S1.mem 0 888 8 == .load 2 0 8 && loadSym w0.S1.mem 0 880 8 == .load 1 8 8 && loadSym
    w0.S1.mem 0 872 8 == .load 1 0 8 && loadSym w0.S1.mem 0 2408 8 == .reg .rbx && loadSym w0.S1.mem 0 2416 8 == .reg
    .r12 && loadSym w0.S1.mem 0 2424 8 == .reg .r13 && loadSym w0.S1.mem 0 2432 8 == .reg .r14 && loadSym w0.S1.mem 0
    2440 8 == .reg .r15 && loadSym w0.S1.mem 0 2448 8 == .reg .rbp && writesWithin w0.S1 [(0, 8, 16), (0, 872, 904),
    (0, 2408, 2456)] && w0.S1.regions == [2464, 16, 16, 24]) = true := by
  decide +kernel

theorem w0_ok2_0 : (csOk w0.S2 && keeps w0.S2 [.rcx, .rdx, .r10, .r11] && w0.S2.reg .rax == some (.lit
    9223372036854775808) && w0.S2.reg .rsi == some (.lit 0) && w0.S2.reg .rdi == some (.ptr 0 888) && w0.S2.reg .rsp
    == some (.ptr 0 2464) && w0.S2.reg .r8 == some (.bin .add .W64 (.lit 16) (.reg .r8)) && w0.S2.reg .r9 == some (.un
    .trunc .W32 (.bin .merge .W8 (.reg .rsi) (.lit 1))) && loadSym w0.S2.mem 3 0 8 == .lit 18446744073709551615 &&
    loadSym w0.S2.mem 3 16 8 == .reg .r9 && loadSym w0.S2.mem 3 8 8 == .lit 9223372036854775808 && loadSym w0.S2.mem 0
    880 8 == .load 1 8 8) = true := by
  decide +kernel

theorem w0_ok2_1 : (loadSym w0.S2.mem 0 872 8 == .load 1 0 8 && loadSym w0.S2.mem 0 2408 8 == .reg .rbx && loadSym
    w0.S2.mem 0 2416 8 == .reg .r12 && loadSym w0.S2.mem 0 2424 8 == .reg .r13 && loadSym w0.S2.mem 0 2432 8 == .reg
    .r14 && loadSym w0.S2.mem 0 2440 8 == .reg .r15 && loadSym w0.S2.mem 0 2448 8 == .reg .rbp && writesWithin w0.S2
    [(0, 872, 888), (0, 2408, 2456), (3, 0, 24)] && w0.S2.regions == [2464, 16, 16, 24]) = true := by
  decide +kernel

theorem w0_ok3_0 : (keeps w0.S3 [.rcx, .rdx, .rsi, .r10, .r11, .r13, .r15] && w0.S3.reg .rax == some (.bin .add .W64
    (.reg .r9) (.lit 18446744073709551615)) && w0.S3.reg .rbx == some (.ptr 0 1192) && w0.S3.reg .rdi == some (.ptr 0
    1192) && w0.S3.reg .rbp == some (.reg .rsi) && w0.S3.reg .rsp == some (.ptr 0 8) && w0.S3.reg .r8 == some (.ptr 0
    872) && w0.S3.reg .r9 == some (.un .trunc .W32 (.bin .merge .W8 (.reg .rsi) (.lit 1))) && w0.S3.reg .r12 == some
    (.reg .rdi) && w0.S3.reg .r14 == some (.reg .r9) && loadSym w0.S3.mem 0 8 8 == .retAddr && loadSym w0.S3.mem 0 880
    8 == .load 1 8 8) = true := by
  decide +kernel

theorem w0_ok3_1 : (loadSym w0.S3.mem 0 872 8 == .load 1 0 8 && loadSym w0.S3.mem 0 2408 8 == .reg .rbx && loadSym
    w0.S3.mem 0 2416 8 == .reg .r12 && loadSym w0.S3.mem 0 2424 8 == .reg .r13 && loadSym w0.S3.mem 0 2432 8 == .reg
    .r14 && loadSym w0.S3.mem 0 2440 8 == .reg .r15 && loadSym w0.S3.mem 0 2448 8 == .reg .rbp && writesWithin w0.S3
    [(0, 8, 16), (0, 872, 888), (0, 2408, 2456)] && w0.S3.regions == [2464, 16, 16, 24]) = true := by
  decide +kernel

theorem w31_ok0_0 : (keeps w31.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w31.S0.reg .rbx == some
    (.load 0 2408 8) && w31.S0.reg .rbp == some (.load 0 2448 8) && w31.S0.reg .rsp == some (.ptr 0 2464) &&
    w31.S0.reg .r12 == some (.load 0 2416 8) && w31.S0.reg .r13 == some (.load 0 2424 8) && w31.S0.reg .r14 == some
    (.load 0 2432 8) && w31.S0.reg .r15 == some (.load 0 2440 8) && loadSym w31.S0.mem 1 0 8 == .lit
    18446744073709551615 && loadSym w31.S0.mem 1 32 8 == .load 0 1224 8 && loadSym w31.S0.mem 1 24 8 == .load 0 1216 8
    && loadSym w31.S0.mem 1 16 8 == .load 0 1208 8) = true := by
  decide +kernel

theorem w31_ok0_1 : (loadSym w31.S0.mem 1 8 8 == .load 0 1200 8 && loadSym w31.S0.mem 1 64 8 == .load 0 1256 8 &&
    loadSym w31.S0.mem 1 56 8 == .load 0 1248 8 && loadSym w31.S0.mem 1 48 8 == .load 0 1240 8 && loadSym w31.S0.mem 1
    40 8 == .load 0 1232 8 && loadSym w31.S0.mem 1 88 8 == .load 0 1280 8 && loadSym w31.S0.mem 1 80 8 == .load 0 1272
    8 && loadSym w31.S0.mem 1 72 8 == .load 0 1264 8 && loadSym w31.S0.mem 0 1576 8 == .load 0 1224 8 && loadSym
    w31.S0.mem 0 1568 8 == .load 0 1216 8 && loadSym w31.S0.mem 0 1560 8 == .load 0 1208 8 && loadSym w31.S0.mem 0
    1552 8 == .load 0 1200 8) = true := by
  decide +kernel

theorem w31_ok0_2 : (loadSym w31.S0.mem 0 1608 8 == .load 0 1256 8 && loadSym w31.S0.mem 0 1600 8 == .load 0 1248 8 &&
    loadSym w31.S0.mem 0 1592 8 == .load 0 1240 8 && loadSym w31.S0.mem 0 1584 8 == .load 0 1232 8 && loadSym
    w31.S0.mem 0 1632 8 == .load 0 1280 8 && loadSym w31.S0.mem 0 1624 8 == .load 0 1272 8 && loadSym w31.S0.mem 0
    1616 8 == .load 0 1264 8 && loadSym w31.S0.mem 0 608 8 == .load 0 1280 8 && loadSym w31.S0.mem 0 600 8 == .load 0
    1272 8 && loadSym w31.S0.mem 0 592 8 == .load 0 1264 8 && loadSym w31.S0.mem 0 584 8 == .load 0 1256 8 && loadSym
    w31.S0.mem 0 576 8 == .load 0 1248 8) = true := by
  decide +kernel

theorem w31_ok0_3 : (loadSym w31.S0.mem 0 568 8 == .load 0 1240 8 && loadSym w31.S0.mem 0 560 8 == .load 0 1232 8 &&
    loadSym w31.S0.mem 0 552 8 == .load 0 1224 8 && loadSym w31.S0.mem 0 544 8 == .load 0 1216 8 && loadSym w31.S0.mem
    0 536 8 == .load 0 1208 8 && loadSym w31.S0.mem 0 528 8 == .load 0 1200 8 && writesWithin w31.S0 [(0, 528, 616),
    (0, 1552, 1640), (1, 0, 96)] && w31.S0.regions == [2464, 96]) = true := by
  decide +kernel

theorem w31_ok1_0 : (keeps w31.S1 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w31.S1.reg .rbx ==
    some (.ptr 0 1936) && w31.S1.reg .rdx == some (.lit 152) && w31.S1.reg .rsi == some (.ptr 0 1288) && w31.S1.reg
    .rdi == some (.ptr 0 1936) && w31.S1.reg .rsp == some (.ptr 0 8) && w31.S1.reg .r13 == some (.load 0 1192 8) &&
    loadSym w31.S1.mem 0 8 8 == .retAddr && loadSym w31.S1.mem 0 608 8 == .load 0 1280 8 && loadSym w31.S1.mem 0 600 8
    == .load 0 1272 8 && loadSym w31.S1.mem 0 592 8 == .load 0 1264 8 && loadSym w31.S1.mem 0 584 8 == .load 0 1256 8)
    = true := by
  decide +kernel

theorem w31_ok1_1 : (loadSym w31.S1.mem 0 576 8 == .load 0 1248 8 && loadSym w31.S1.mem 0 568 8 == .load 0 1240 8 &&
    loadSym w31.S1.mem 0 560 8 == .load 0 1232 8 && loadSym w31.S1.mem 0 552 8 == .load 0 1224 8 && loadSym w31.S1.mem
    0 544 8 == .load 0 1216 8 && loadSym w31.S1.mem 0 536 8 == .load 0 1208 8 && loadSym w31.S1.mem 0 528 8 == .load 0
    1200 8 && writesWithin w31.S1 [(0, 8, 16), (0, 528, 616)] && w31.S1.regions == [2464, 96]) = true := by
  decide +kernel

theorem w46_ok0_0 : (keeps w46.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w46.S0.reg
    .rax == some (.load 0 544 8) && w46.S0.reg .rbx == some (.ptr 0 1936) && w46.S0.reg .rcx == some (.un .popcnt .W64
    (.load 0 544 8)) && w46.S0.reg .rsp == some (.ptr 0 16) && loadSym w46.S0.mem 0 1840 8 == .reg .r13 && loadSym
    w46.S0.mem 0 1928 8 == .load 0 608 8 && loadSym w46.S0.mem 0 1920 8 == .load 0 600 8 && loadSym w46.S0.mem 0 1912
    8 == .load 0 592 8 && loadSym w46.S0.mem 0 1904 8 == .load 0 584 8 && loadSym w46.S0.mem 0 1896 8 == .load 0 576 8
    && loadSym w46.S0.mem 0 1888 8 == .load 0 568 8) = true := by
  decide +kernel

theorem w46_ok0_1 : (loadSym w46.S0.mem 0 1880 8 == .load 0 560 8 && loadSym w46.S0.mem 0 1872 8 == .load 0 552 8 &&
    loadSym w46.S0.mem 0 1864 8 == .load 0 544 8 && loadSym w46.S0.mem 0 1856 8 == .load 0 536 8 && loadSym w46.S0.mem
    0 1848 8 == .load 0 528 8 && loadSym w46.S0.mem 0 1608 8 == .load 0 584 8 && loadSym w46.S0.mem 0 1600 8 == .load
    0 576 8 && loadSym w46.S0.mem 0 1592 8 == .load 0 568 8 && loadSym w46.S0.mem 0 1584 8 == .load 0 560 8 && loadSym
    w46.S0.mem 0 1632 8 == .load 0 608 8 && loadSym w46.S0.mem 0 1624 8 == .load 0 600 8 && loadSym w46.S0.mem 0 1616
    8 == .load 0 592 8) = true := by
  decide +kernel

theorem w46_ok0_2 : (writesWithin w46.S0 [(0, 1584, 1640), (0, 1840, 1936)] && w46.S0.regions == [2464, 24, 40]) =
    true := by
  decide +kernel

theorem w46_ok1_0 : (keeps w46.S1 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w46.S1.reg .rax
    == some (.load 0 544 8) && w46.S1.reg .rbx == some (.ptr 0 1936) && w46.S1.reg .rcx == some (.load 1 16 8) &&
    w46.S1.reg .rdx == some (.un .popcnt .W64 (.load 1 16 8)) && w46.S1.reg .rsp == some (.ptr 0 16) && loadSym
    w46.S1.mem 0 1840 8 == .reg .r13 && loadSym w46.S1.mem 0 1928 8 == .load 0 608 8 && loadSym w46.S1.mem 0 1920 8 ==
    .load 0 600 8 && loadSym w46.S1.mem 0 1912 8 == .load 0 592 8 && loadSym w46.S1.mem 0 1904 8 == .load 0 584 8 &&
    loadSym w46.S1.mem 0 1896 8 == .load 0 576 8) = true := by
  decide +kernel

theorem w46_ok1_1 : (loadSym w46.S1.mem 0 1888 8 == .load 0 568 8 && loadSym w46.S1.mem 0 1880 8 == .load 0 560 8 &&
    loadSym w46.S1.mem 0 1872 8 == .load 0 552 8 && loadSym w46.S1.mem 0 1864 8 == .load 0 544 8 && loadSym w46.S1.mem
    0 1856 8 == .load 0 536 8 && loadSym w46.S1.mem 0 1848 8 == .load 0 528 8 && loadSym w46.S1.mem 0 1608 8 == .load
    0 584 8 && loadSym w46.S1.mem 0 1600 8 == .load 0 576 8 && loadSym w46.S1.mem 0 1592 8 == .load 0 568 8 && loadSym
    w46.S1.mem 0 1584 8 == .load 0 560 8 && loadSym w46.S1.mem 0 1632 8 == .load 0 608 8 && loadSym w46.S1.mem 0 1624
    8 == .load 0 600 8) = true := by
  decide +kernel

theorem w46_ok1_2 : (loadSym w46.S1.mem 0 1616 8 == .load 0 592 8 && writesWithin w46.S1 [(0, 1584, 1640), (0, 1840,
    1936)] && w46.S1.regions == [2464, 24, 40]) = true := by
  decide +kernel

theorem w46_ok2_0 : (keeps w46.S2 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w46.S2.reg .rax == some
    (.lit 0) && w46.S2.reg .rbx == some (.ptr 0 1936) && w46.S2.reg .rcx == some (.lit 0) && w46.S2.reg .rdx == some
    (.un .popcnt .W64 (.load 1 16 8)) && w46.S2.reg .rsi == some (.un .tzcnt .W64 (.load 1 16 8)) && w46.S2.reg .rsp
    == some (.ptr 0 16) && w46.S2.reg .r15 == some (.un .tzcnt .W64 (.load 0 544 8)) && loadSym w46.S2.mem 0 1556 2 ==
    .lit 1284 && loadSym w46.S2.mem 0 1552 4 == .lit 50462976 && loadSym w46.S2.mem 0 1840 8 == .reg .r13 && loadSym
    w46.S2.mem 0 1928 8 == .load 0 608 8) = true := by
  decide +kernel

theorem w46_ok2_1 : (loadSym w46.S2.mem 0 1920 8 == .load 0 600 8 && loadSym w46.S2.mem 0 1912 8 == .load 0 592 8 &&
    loadSym w46.S2.mem 0 1904 8 == .load 0 584 8 && loadSym w46.S2.mem 0 1896 8 == .load 0 576 8 && loadSym w46.S2.mem
    0 1888 8 == .load 0 568 8 && loadSym w46.S2.mem 0 1880 8 == .load 0 560 8 && loadSym w46.S2.mem 0 1872 8 == .load
    0 552 8 && loadSym w46.S2.mem 0 1864 8 == .load 0 544 8 && loadSym w46.S2.mem 0 1856 8 == .load 0 536 8 && loadSym
    w46.S2.mem 0 1848 8 == .load 0 528 8 && loadSym w46.S2.mem 0 1608 8 == .load 0 584 8 && loadSym w46.S2.mem 0 1600
    8 == .load 0 576 8) = true := by
  decide +kernel

theorem w46_ok2_2 : (loadSym w46.S2.mem 0 1592 8 == .load 0 568 8 && loadSym w46.S2.mem 0 1584 8 == .load 0 560 8 &&
    loadSym w46.S2.mem 0 1632 8 == .load 0 608 8 && loadSym w46.S2.mem 0 1624 8 == .load 0 600 8 && loadSym w46.S2.mem
    0 1616 8 == .load 0 592 8 && writesWithin w46.S2 [(0, 1552, 1558), (0, 1584, 1640), (0, 1840, 1936)] &&
    w46.S2.regions == [2464, 24, 40]) = true := by
  decide +kernel

theorem w46_ok3_0 : (keeps w46.S3 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w46.S3.reg .rax ==
    some (.ptr 0 1872) && w46.S3.reg .rbx == some (.load 0 528 8) && w46.S3.reg .rcx == some (.lit
    9223372036854775810) && w46.S3.reg .rdi == some (.load 0 528 8) && w46.S3.reg .rsp == some (.ptr 0 8) &&
    w46.S3.reg .r14 == some (.load 0 536 8) && loadSym w46.S3.mem 0 8 8 == .retAddr && loadSym w46.S3.mem 2 0 8 ==
    .lit 18446744073709551615 && loadSym w46.S3.mem 2 8 8 == .lit 9223372036854775810 && loadSym w46.S3.mem 2 32 8 ==
    .load 0 568 8 && loadSym w46.S3.mem 2 24 8 == .load 0 560 8) = true := by
  decide +kernel

theorem w46_ok3_1 : (loadSym w46.S3.mem 2 16 8 == .load 0 552 8 && loadSym w46.S3.mem 0 1840 8 == .reg .r13 && loadSym
    w46.S3.mem 0 1928 8 == .load 0 608 8 && loadSym w46.S3.mem 0 1920 8 == .load 0 600 8 && loadSym w46.S3.mem 0 1912
    8 == .load 0 592 8 && loadSym w46.S3.mem 0 1904 8 == .load 0 584 8 && loadSym w46.S3.mem 0 1896 8 == .load 0 576 8
    && loadSym w46.S3.mem 0 1888 8 == .load 0 568 8 && loadSym w46.S3.mem 0 1880 8 == .load 0 560 8 && loadSym
    w46.S3.mem 0 1872 8 == .load 0 552 8 && loadSym w46.S3.mem 0 1864 8 == .load 0 544 8 && loadSym w46.S3.mem 0 1856
    8 == .load 0 536 8) = true := by
  decide +kernel

theorem w46_ok3_2 : (loadSym w46.S3.mem 0 1848 8 == .load 0 528 8 && loadSym w46.S3.mem 0 1608 8 == .load 0 584 8 &&
    loadSym w46.S3.mem 0 1600 8 == .load 0 576 8 && loadSym w46.S3.mem 0 1592 8 == .load 0 568 8 && loadSym w46.S3.mem
    0 1584 8 == .load 0 560 8 && loadSym w46.S3.mem 0 1632 8 == .load 0 608 8 && loadSym w46.S3.mem 0 1624 8 == .load
    0 600 8 && loadSym w46.S3.mem 0 1616 8 == .load 0 592 8 && writesWithin w46.S3 [(0, 8, 16), (0, 1584, 1640), (0,
    1840, 1936), (2, 0, 40)] && w46.S3.regions == [2464, 24, 40]) = true := by
  decide +kernel

theorem w46_ok4_0 : (keeps w46.S4 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w46.S4.reg .rax ==
    some (.ptr 0 1872) && w46.S4.reg .rbx == some (.load 0 528 8) && w46.S4.reg .rcx == some (.lit
    9223372036854775810) && w46.S4.reg .rdi == some (.ptr 0 1896) && w46.S4.reg .rsp == some (.ptr 0 8) && w46.S4.reg
    .r14 == some (.load 0 536 8) && loadSym w46.S4.mem 0 8 8 == .retAddr && loadSym w46.S4.mem 2 0 8 == .lit
    18446744073709551615 && loadSym w46.S4.mem 2 8 8 == .lit 9223372036854775810 && loadSym w46.S4.mem 2 32 8 == .load
    0 568 8 && loadSym w46.S4.mem 2 24 8 == .load 0 560 8) = true := by
  decide +kernel

theorem w46_ok4_1 : (loadSym w46.S4.mem 2 16 8 == .load 0 552 8 && loadSym w46.S4.mem 0 1840 8 == .reg .r13 && loadSym
    w46.S4.mem 0 1928 8 == .load 0 608 8 && loadSym w46.S4.mem 0 1920 8 == .load 0 600 8 && loadSym w46.S4.mem 0 1912
    8 == .load 0 592 8 && loadSym w46.S4.mem 0 1904 8 == .load 0 584 8 && loadSym w46.S4.mem 0 1896 8 == .load 0 576 8
    && loadSym w46.S4.mem 0 1888 8 == .load 0 568 8 && loadSym w46.S4.mem 0 1880 8 == .load 0 560 8 && loadSym
    w46.S4.mem 0 1872 8 == .load 0 552 8 && loadSym w46.S4.mem 0 1864 8 == .load 0 544 8 && loadSym w46.S4.mem 0 1856
    8 == .load 0 536 8) = true := by
  decide +kernel

theorem w46_ok4_2 : (loadSym w46.S4.mem 0 1848 8 == .load 0 528 8 && loadSym w46.S4.mem 0 1608 8 == .load 0 584 8 &&
    loadSym w46.S4.mem 0 1600 8 == .load 0 576 8 && loadSym w46.S4.mem 0 1592 8 == .load 0 568 8 && loadSym w46.S4.mem
    0 1584 8 == .load 0 560 8 && loadSym w46.S4.mem 0 1632 8 == .load 0 608 8 && loadSym w46.S4.mem 0 1624 8 == .load
    0 600 8 && loadSym w46.S4.mem 0 1616 8 == .load 0 592 8 && writesWithin w46.S4 [(0, 8, 16), (0, 1584, 1640), (0,
    1840, 1936), (2, 0, 40)] && w46.S4.regions == [2464, 24, 40]) = true := by
  decide +kernel

theorem w46_ok5_0 : (keeps w46.S5 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w46.S5.reg .rax ==
    some (.ptr 0 1872) && w46.S5.reg .rbx == some (.load 0 528 8) && w46.S5.reg .rcx == some (.lit
    9223372036854775810) && w46.S5.reg .rsp == some (.ptr 0 16) && w46.S5.reg .r14 == some (.load 0 536 8) &&
    w46.S5.reg .r15 == some (.bin .add .W64 (.load 0 528 8) (.lit 8)) && loadSym w46.S5.mem 2 0 8 == .lit
    18446744073709551615 && loadSym w46.S5.mem 2 8 8 == .lit 9223372036854775810 && loadSym w46.S5.mem 2 32 8 == .load
    0 568 8 && loadSym w46.S5.mem 2 24 8 == .load 0 560 8 && loadSym w46.S5.mem 2 16 8 == .load 0 552 8) = true := by
  decide +kernel

theorem w46_ok5_1 : (loadSym w46.S5.mem 0 1840 8 == .reg .r13 && loadSym w46.S5.mem 0 1928 8 == .load 0 608 8 &&
    loadSym w46.S5.mem 0 1920 8 == .load 0 600 8 && loadSym w46.S5.mem 0 1912 8 == .load 0 592 8 && loadSym w46.S5.mem
    0 1904 8 == .load 0 584 8 && loadSym w46.S5.mem 0 1896 8 == .load 0 576 8 && loadSym w46.S5.mem 0 1888 8 == .load
    0 568 8 && loadSym w46.S5.mem 0 1880 8 == .load 0 560 8 && loadSym w46.S5.mem 0 1872 8 == .load 0 552 8 && loadSym
    w46.S5.mem 0 1864 8 == .load 0 544 8 && loadSym w46.S5.mem 0 1856 8 == .load 0 536 8 && loadSym w46.S5.mem 0 1848
    8 == .load 0 528 8) = true := by
  decide +kernel

theorem w46_ok5_2 : (loadSym w46.S5.mem 0 1608 8 == .load 0 584 8 && loadSym w46.S5.mem 0 1600 8 == .load 0 576 8 &&
    loadSym w46.S5.mem 0 1592 8 == .load 0 568 8 && loadSym w46.S5.mem 0 1584 8 == .load 0 560 8 && loadSym w46.S5.mem
    0 1632 8 == .load 0 608 8 && loadSym w46.S5.mem 0 1624 8 == .load 0 600 8 && loadSym w46.S5.mem 0 1616 8 == .load
    0 592 8 && writesWithin w46.S5 [(0, 1584, 1640), (0, 1840, 1936), (2, 0, 40)] && w46.S5.regions == [2464, 24, 40])
    = true := by
  decide +kernel

theorem w73_ok0 : (keeps w73.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w73.S0.reg .rsp == some (.ptr 0 16) && w73.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && w73.S0.reg
    .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && w73.S0.mem == [] && w73.S0.regions == [2464, 16]) = true :=
    by
  decide +kernel

theorem w73_ok1 : (keeps w73.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w73.S1.reg
    .rdi == some (.reg .rbx) && w73.S1.reg .rsp == some (.ptr 0 8) && w73.S1.reg .r14 == some (.bin .sub .W64 (.reg
    .r14) (.lit 1)) && w73.S1.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && loadSym w73.S1.mem 0 8 8 ==
    .retAddr && writesWithin w73.S1 [(0, 8, 16)] && w73.S1.regions == [2464, 16]) = true := by
  decide +kernel

theorem w73_ok2 : (keeps w73.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w73.S2.reg
    .rdi == some (.ptr 0 1896) && w73.S2.reg .rsp == some (.ptr 0 8) && w73.S2.reg .r14 == some (.bin .sub .W64 (.reg
    .r14) (.lit 1)) && w73.S2.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && loadSym w73.S2.mem 0 8 8 ==
    .retAddr && writesWithin w73.S2 [(0, 8, 16)] && w73.S2.regions == [2464, 16]) = true := by
  decide +kernel

theorem w73_ok3 : (csOk w73.S3 && keeps w73.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w73.S3.reg .rdi ==
    some (.load 1 8 8) && w73.S3.reg .rsp == some (.ptr 0 8) && loadSym w73.S3.mem 0 8 8 == .retAddr && writesWithin
    w73.S3 [(0, 8, 16)] && w73.S3.regions == [2464, 16]) = true := by
  decide +kernel

theorem w79_ok0 : (keeps w79.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w79.S0.reg .rsp == some (.ptr 0 16) && w79.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && w79.S0.reg
    .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && w79.S0.mem == [] && w79.S0.regions == [2464]) = true := by
  decide +kernel

theorem w79_ok1 : (keeps w79.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w79.S1.reg
    .rdi == some (.reg .rbx) && w79.S1.reg .rsp == some (.ptr 0 8) && w79.S1.reg .r14 == some (.bin .sub .W64 (.reg
    .r14) (.lit 1)) && w79.S1.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && loadSym w79.S1.mem 0 8 8 ==
    .retAddr && writesWithin w79.S1 [(0, 8, 16)] && w79.S1.regions == [2464]) = true := by
  decide +kernel

theorem w79_ok2 : (keeps w79.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w79.S2.reg
    .rdi == some (.ptr 0 1896) && w79.S2.reg .rsp == some (.ptr 0 8) && w79.S2.reg .r14 == some (.bin .sub .W64 (.reg
    .r14) (.lit 1)) && w79.S2.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && loadSym w79.S2.mem 0 8 8 ==
    .retAddr && writesWithin w79.S2 [(0, 8, 16)] && w79.S2.regions == [2464]) = true := by
  decide +kernel

theorem w126_ok0 : (keeps w126.S0 [.rcx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w126.S0.reg .rax
    == some (.load 1 1896 8) && w126.S0.reg .rbx == some (.ptr 0 1936) && w126.S0.reg .rdx == some (.lit 0) &&
    w126.S0.reg .rdi == some (.un (.zext .W8) .W32 (.load 2 0 1)) && w126.S0.reg .rsp == some (.ptr 0 16) &&
    w126.S0.mem == [] && w126.S0.regions == [2464, 1904, 1]) = true := by
  decide +kernel

theorem w133_ok0_0 : (keeps w133.S0 [.rax, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w133.S0.reg
    .rbx == some (.ptr 0 2088) && w133.S0.reg .rcx == some (.ptr 0 528) && w133.S0.reg .rdx == some (.reg .r15) &&
    w133.S0.reg .rdi == some (.ptr 0 2088) && w133.S0.reg .rsp == some (.ptr 0 8) && loadSym w133.S0.mem 0 8 8 ==
    .retAddr && loadSym w133.S0.mem 0 552 8 == .load 0 1216 8 && loadSym w133.S0.mem 0 544 8 == .load 0 1208 8 &&
    loadSym w133.S0.mem 0 536 8 == .load 0 1200 8 && loadSym w133.S0.mem 0 528 8 == .load 0 1192 8 && loadSym
    w133.S0.mem 0 568 8 == .load 0 1232 8) = true := by
  decide +kernel

theorem w133_ok0_1 : (loadSym w133.S0.mem 0 560 8 == .load 0 1224 8 && loadSym w133.S0.mem 1 1176 8 == .reg .rax &&
    writesWithin w133.S0 [(0, 8, 16), (0, 528, 576), (1, 1176, 1184)] && w133.S0.regions == [2464, 1184, 1538]) = true
    := by
  decide +kernel

theorem w133_ok1 : (csOk w133.S1 && keeps w133.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w133.S1.reg .rax == some
    (.bin .merge .W8 (.reg .rax) (.un .trunc .W8 (.load 2 1537 1))) && w133.S1.reg .rcx == some (.bin .add .W64 (.reg
    .rcx) (.lit 1)) && w133.S1.reg .rsp == some (.ptr 0 16) && loadSym w133.S1.mem 1 1176 8 == .reg .rax &&
    writesWithin w133.S1 [(1, 1176, 1184)] && w133.S1.regions == [2464, 1184, 1538]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksA
