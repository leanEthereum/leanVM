module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the head's walks (directives 0 to 281)

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting at 0 to 281, the cuts of the whole function):
the entry to `derive_config`, the `Vec<&StackClaim>`'s allocation, the assertions' loops (56, 95, 118), the grind,
the samples' loop (143, 146), `coordinate_weights`' loops (159, 179, 195, 209; 215 unrolled) and the copy to 281.
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksA

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rsi`. -/
def S0 : SState := ((init [5456, 112] [(.rsp, .ptr 0 5448)]).withAlign 0 4).withAlias (.reg .rsi) 1 0
/-- Walk `w26` from directive 26, `movq (%r12), %rax`. -/
def S26 : SState := (init [5456] [(.r12, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w47` from directive 47, `testq %rax, %rax`; regions 1 at `.reg .rax`, 2 at `.reg .rbx`, 3 at `.load 2 8
8`, 4 at `.load 0 184 8`. -/
def S47 : SState := (((((init [5456, 8, 32, 24, 24] [(.r12, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
    (.reg .rax) 1 0).withAlias (.reg .rbx) 2 0).withAlias (.load 2 8 8) 3 0).withAlias (.load 0 184 8) 4 0
/-- Walk `w56` from directive 56, `.LStack_open_open_3:`; regions 1 at `.bin .add .W64 (.reg .rax) (.bin .mul .W64
(.reg .rdi) (.lit 8))`, 2 at `.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.bin .add .W64 (.reg .rdi) (.lit 1))
(.lit 8))`, 3 at `.reg .rbx`, 4 at `.load 3 8 8`, 5 at `.load 0 184 8`. -/
def S56 : SState := ((((((init [5456, 8, 8, 32, 24, 24] [(.r12, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0
    4).withAlias (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8))) 1 0).withAlias (.bin .add .W64
    (.reg .rax) (.bin .mul .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.lit 8))) 2 0).withAlias (.reg .rbx) 3
    0).withAlias (.load 3 8 8) 4 0).withAlias (.load 0 184 8) 5 0
/-- Walk `w95` from directive 95, `.LStack_open_open_10:`; regions 1 at `.reg .rcx`, 2 at `.load 0 176 8`. -/
def S95 : SState := (((init [5456, 24, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rcx) 1 0).withAlias
    (.load 0 176 8) 2 0
/-- Walk `w118` from directive 118, `.LStack_open_open_17:`; regions 1 at `.bin .add .W64 (.reg .rax) (.reg
.rsi)`, 2 at `.load 1 0 8`. -/
def S118 : SState := (((init [5456, 8, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rax)
    (.reg .rsi)) 1 0).withAlias (.load 1 0 8) 2 0
/-- Walk `w142` from directive 142, `xorl %ebx, %ebx`. -/
def S142 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w143` from directive 143, `.LStack_open_open_21:`. -/
def S143 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w146` from directive 146, `movq %rax, 1264(%rsp,%rbx)`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.rbx)`. -/
def S146 : SState := ((init [5456, 1280] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.ptr 0 32)
    (.reg .rbx)) 1 0
/-- Walk `w155` from directive 155, `leaq 3336(%rsp), %rdx`. -/
def S155 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w159` from directive 159, `.LStack_open_open_23:`. -/
def S159 : SState := (init [5456] [(.r14, .ptr 0 224), (.rbx, .ptr 0 720), (.rdx, .ptr 0 3368), (.rsp, .ptr 0
    32)]).withAlign 0 4
/-- Walk `w179` from directive 179, `.LStack_open_open_25:`; regions 1 at `.bin .add .W64 (.ptr 0 3368) (.bin .mul
.W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))`, 2 at `.bin .add .W64 (.ptr
0 32) (.bin .shl .W64 (.load 0 80 8) (.lit 4))`. -/
def S179 : SState := (((init [5456, 20, 1280] [(.r14, .ptr 0 224), (.rbx, .ptr 0 720), (.rdx, .ptr 0 3368), (.rsp,
    .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.ptr 0 3368) (.bin .mul .W64 (.bin .add .W64 (.reg .rax)
    (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64
    (.load 0 80 8) (.lit 4))) 2 0
/-- Walk `w195` from directive 195, `.LStack_open_open_37:`; regions 1 at `.reg .r9`. -/
def S195 : SState := ((init [5456, 16] [(.r14, .ptr 0 224), (.rbx, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0
    4).withAlias (.reg .r9) 1 0
/-- Walk `w204` from directive 204, `movq %rax, 80(%rsp)`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin .shl
.W64 (.load 0 80 8) (.lit 4))`. -/
def S204 : SState := ((init [5456, 1280] [(.r14, .ptr 0 224), (.rbx, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0
    4).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.load 0 80 8) (.lit 4))) 1 0
/-- Walk `w209` from directive 209, `.LStack_open_open_39:`. -/
def S209 : SState := (init [5456] [(.r14, .ptr 0 224), (.rbx, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w238` from directive 238, `movq 192(%rsp), %r15`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin .shl
.W64 (.load 0 80 8) (.lit 4))`. -/
def S238 : SState := ((init [5456, 1280] [(.r14, .ptr 0 224), (.rbx, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0
    4).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.load 0 80 8) (.lit 4))) 1 0
/-- Walk `w281` from directive 281, `movq 104(%rsp), %rdi`. -/
def S281 : SState := (init [5456] [(.r14, .ptr 0 224), (.rbx, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w0 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621, 798,
    851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 0 S0
sym_walk w26 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 26 S26
sym_walk w47 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 47 S47
sym_walk w56 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 56 S56
sym_walk w95 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 95 S95
sym_walk w118 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 118 S118
sym_walk w142 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 142 S142
sym_walk w143 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 143 S143
sym_walk w146 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 146 S146
sym_walk w155 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 155 S155
sym_walk w159 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 159 S159
sym_walk w179 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 179 S179
sym_walk w195 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 195 S195
sym_walk w204 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 204 S204
sym_walk w209 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 209 S209
sym_walk w238 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 238 S238
sym_walk w281 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 281 S281

theorem w0_ok : (keeps w0.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r13] && w0.S0.reg .rax == some (.load 1 96 8) &&
    w0.S0.reg .rbx == some (.reg .r9) && w0.S0.reg .rdx == some (.load 1 104 8) &&
    w0.S0.reg .rsi == some (.load 1 96 8) && w0.S0.reg .rdi == some (.ptr 0 1296) &&
    w0.S0.reg .rsp == some (.ptr 0 24) && w0.S0.reg .r12 == some (.ptr 0 1296) &&
    w0.S0.reg .r14 == some (.reg .r8) && w0.S0.reg .r15 == some (.reg .rcx) &&
    loadSym w0.S0.mem 0 24 8 == .retAddr && loadSym w0.S0.mem 0 120 8 == .load 1 96 8 &&
    loadSym w0.S0.mem 0 1112 8 == .load 1 88 8 && loadSym w0.S0.mem 0 1104 8 == .load 1 80 8 &&
    loadSym w0.S0.mem 0 1096 8 == .load 1 72 8 && loadSym w0.S0.mem 0 1088 8 == .load 1 64 8 &&
    loadSym w0.S0.mem 0 304 8 == .reg .rsi && loadSym w0.S0.mem 0 136 8 == .reg .rdi &&
    loadSym w0.S0.mem 0 184 8 == .reg .rdx && loadSym w0.S0.mem 0 1304 8 == .lit 0 &&
    loadSym w0.S0.mem 0 5400 8 == .reg .rbx && loadSym w0.S0.mem 0 5408 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 5416 8 == .reg .r13 && loadSym w0.S0.mem 0 5424 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 5432 8 == .reg .r15 && loadSym w0.S0.mem 0 5440 8 == .reg .rbp &&
writesWithin w0.S0 [(0, 24, 32), (0, 120, 128), (0, 136, 144), (0, 184, 192), (0, 304, 312), (0, 1088, 1120), (0,
      1304, 1312), (0, 5400, 5448)] && w0.S0.regions == [5456, 112]) = true := by
  decide +kernel

theorem w26_ok : (keeps w26.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w26.S0.reg .rax == some (.load 0 1296 8) && w26.S0.reg .rsp == some (.ptr 0 32) &&
    w26.S0.reg .r12 == some (.ptr 0 1296) && loadSym w26.S0.mem 0 984 8 == .load 0 1296 8 &&
    writesWithin w26.S0 [(0, 984, 992)] && w26.S0.regions == [5456] &&
    keeps w26.S1 [.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w26.S1.reg .rax == some (.load 0 1352 8) && w26.S1.reg .rsi == some (.lit 8) &&
    w26.S1.reg .rdi == some (.bin .add .W64 (.bin .mul .W64 (.reg .r14) (.lit 8)) (.lit 8)) &&
    w26.S1.reg .rsp == some (.ptr 0 24) && w26.S1.reg .r12 == some (.ptr 0 1296) &&
    loadSym w26.S1.mem 0 24 8 == .retAddr && loadSym w26.S1.mem 0 1008 8 == .load 0 1352 8 &&
    loadSym w26.S1.mem 0 1000 8 == .load 0 1344 8 && loadSym w26.S1.mem 0 320 8 == .load 0 1336 8 &&
    loadSym w26.S1.mem 0 312 8 == .load 0 1328 8 && loadSym w26.S1.mem 0 976 8 == .load 0 1320 8 &&
    loadSym w26.S1.mem 0 992 8 == .load 0 1312 8 && loadSym w26.S1.mem 0 912 8 == .load 0 1304 8 &&
    loadSym w26.S1.mem 0 984 8 == .load 0 1296 8 &&
    writesWithin w26.S1 [(0, 24, 32), (0, 312, 328), (0, 912, 920), (0, 976, 1016)] &&
    w26.S1.regions == [5456]) = true := by
  decide +kernel

theorem w47_ok : (keeps w47.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w47.S0.reg .rsp == some (.ptr 0 32) && w47.S0.reg .r12 == some (.ptr 0 1296) && w47.S0.mem == [] &&
    w47.S0.regions == [5456, 8, 32, 24, 24] && keeps w47.S1 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w47.S1.reg .rcx == some (.bin .bzhi .W64 (.load 2 24 8) (.lit 0)) && w47.S1.reg .rdx == some (.lit 0) &&
    w47.S1.reg .rsi == some (.load 2 24 8) && w47.S1.reg .rdi == some (.lit 0) &&
    w47.S1.reg .rsp == some (.ptr 0 32) && w47.S1.reg .r12 == some (.ptr 0 1296) &&
    w47.S1.reg .r14 == some (.load 0 136 8) && w47.S1.reg .r15 == some (.load 2 16 8) &&
    loadSym w47.S1.mem 1 0 8 == .ptr 0 1088 && loadSym w47.S1.mem 0 1312 8 == .lit 0 &&
    loadSym w47.S1.mem 0 1304 8 == .reg .rax && loadSym w47.S1.mem 0 1296 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    writesWithin w47.S1 [(0, 1296, 1320), (1, 0, 8)] && w47.S1.regions == [5456, 8, 32, 24, 24] &&
    keeps w47.S2 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r13] &&
    w47.S2.reg .rcx == some (.bin .add .W64 (.load 2 24 8) (.lit 1)) && w47.S2.reg .rdx == some (.load 0 184 8) &&
    w47.S2.reg .rsi == some (.load 2 24 8) && w47.S2.reg .rdi == some (.lit 0) &&
    w47.S2.reg .rsp == some (.ptr 0 32) && w47.S2.reg .r11 == some (.load 4 16 8) &&
    w47.S2.reg .r12 == some (.ptr 0 1296) && w47.S2.reg .r14 == some (.load 0 136 8) &&
    w47.S2.reg .r15 == some (.load 2 16 8) && loadSym w47.S2.mem 0 152 8 == .load 2 24 8 &&
    loadSym w47.S2.mem 1 0 8 == .ptr 0 1088 && loadSym w47.S2.mem 0 1312 8 == .lit 0 &&
    loadSym w47.S2.mem 0 1304 8 == .reg .rax && loadSym w47.S2.mem 0 1296 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    writesWithin w47.S2 [(0, 152, 160), (0, 1296, 1320), (1, 0, 8)] && w47.S2.regions == [5456, 8, 32, 24, 24] &&
    keeps w47.S3 [.rax, .rbx, .rbp, .r8, .r9, .r13] && w47.S3.reg .rcx == some (.load 2 8 8) &&
    w47.S3.reg .rdx == some (.load 2 8 8) &&
w47.S3.reg .rsi == some (.bin .add .W64 (.bin .mul .W64 (.load 2 16 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 2 16 8) (.lit 8)) (.lit 2))) && w47.S3.reg .rdi == some (.lit 0) &&
    w47.S3.reg .rsp == some (.ptr 0 32) && w47.S3.reg .r10 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w47.S3.reg .r11 == some (.load 4 16 8) && w47.S3.reg .r12 == some (.lit 1) &&
    w47.S3.reg .r14 == some (.load 0 136 8) && w47.S3.reg .r15 == some (.load 2 16 8) &&
    loadSym w47.S3.mem 0 176 8 == .load 2 8 8 && loadSym w47.S3.mem 0 128 8 == .lit 0 &&
    loadSym w47.S3.mem 0 152 8 == .load 2 24 8 && loadSym w47.S3.mem 1 0 8 == .ptr 0 1088 &&
    loadSym w47.S3.mem 0 1312 8 == .lit 0 && loadSym w47.S3.mem 0 1304 8 == .reg .rax &&
    loadSym w47.S3.mem 0 1296 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    writesWithin w47.S3 [(0, 128, 136), (0, 152, 160), (0, 176, 184), (0, 1296, 1320), (1, 0, 8)] &&
    w47.S3.regions == [5456, 8, 32, 24, 24] && keeps w47.S4 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w47.S4.reg .rcx == some (.bin .bzhi .W64 (.load 2 24 8) (.bin .and .W32 (.load 3 16 8) (.lit 63))) &&
    w47.S4.reg .rdx == some (.bin .and .W32 (.load 3 16 8) (.lit 63)) && w47.S4.reg .rsi == some (.load 2 24 8) &&
    w47.S4.reg .rdi == some (.lit 0) && w47.S4.reg .rsp == some (.ptr 0 32) &&
    w47.S4.reg .r12 == some (.ptr 0 1296) && w47.S4.reg .r14 == some (.load 0 136 8) &&
    w47.S4.reg .r15 == some (.load 2 16 8) && loadSym w47.S4.mem 1 0 8 == .ptr 0 1088 &&
    loadSym w47.S4.mem 0 1312 8 == .lit 0 && loadSym w47.S4.mem 0 1304 8 == .reg .rax &&
    loadSym w47.S4.mem 0 1296 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    writesWithin w47.S4 [(0, 1296, 1320), (1, 0, 8)] && w47.S4.regions == [5456, 8, 32, 24, 24] &&
    keeps w47.S5 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r13] &&
w47.S5.reg .rcx == some (.bin .add .W64 (.load 2 24 8) (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 3 16 8) (.lit
      63)))) && w47.S5.reg .rdx == some (.load 0 184 8) && w47.S5.reg .rsi == some (.load 2 24 8) &&
    w47.S5.reg .rdi == some (.lit 0) && w47.S5.reg .rsp == some (.ptr 0 32) &&
    w47.S5.reg .r11 == some (.load 4 16 8) && w47.S5.reg .r12 == some (.ptr 0 1296) &&
    w47.S5.reg .r14 == some (.load 0 136 8) && w47.S5.reg .r15 == some (.load 2 16 8) &&
    loadSym w47.S5.mem 0 152 8 == .load 2 24 8 && loadSym w47.S5.mem 1 0 8 == .ptr 0 1088 &&
    loadSym w47.S5.mem 0 1312 8 == .lit 0 && loadSym w47.S5.mem 0 1304 8 == .reg .rax &&
    loadSym w47.S5.mem 0 1296 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    writesWithin w47.S5 [(0, 152, 160), (0, 1296, 1320), (1, 0, 8)] && w47.S5.regions == [5456, 8, 32, 24, 24] &&
    keeps w47.S6 [.rax, .rbx, .rbp, .r8, .r9, .r13] && w47.S6.reg .rcx == some (.load 2 8 8) &&
    w47.S6.reg .rdx == some (.load 2 8 8) &&
w47.S6.reg .rsi == some (.bin .add .W64 (.bin .mul .W64 (.load 2 16 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 2 16 8) (.lit 8)) (.lit 2))) && w47.S6.reg .rdi == some (.lit 0) &&
    w47.S6.reg .rsp == some (.ptr 0 32) && w47.S6.reg .r10 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w47.S6.reg .r11 == some (.load 4 16 8) && w47.S6.reg .r12 == some (.lit 1) &&
    w47.S6.reg .r14 == some (.load 0 136 8) && w47.S6.reg .r15 == some (.load 2 16 8) &&
    loadSym w47.S6.mem 0 176 8 == .load 2 8 8 && loadSym w47.S6.mem 0 128 8 == .lit 0 &&
    loadSym w47.S6.mem 0 152 8 == .load 2 24 8 && loadSym w47.S6.mem 1 0 8 == .ptr 0 1088 &&
    loadSym w47.S6.mem 0 1312 8 == .lit 0 && loadSym w47.S6.mem 0 1304 8 == .reg .rax &&
    loadSym w47.S6.mem 0 1296 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    writesWithin w47.S6 [(0, 128, 136), (0, 152, 160), (0, 176, 184), (0, 1296, 1320), (1, 0, 8)] &&
    w47.S6.regions == [5456, 8, 32, 24, 24] &&
    keeps w47.S7 [.rax, .rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w47.S7.reg .rcx == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w47.S7.reg .rdi == some (.lit 0) &&
    w47.S7.reg .rsp == some (.ptr 0 32) && w47.S7.reg .r12 == some (.ptr 0 1296) &&
    loadSym w47.S7.mem 0 1312 8 == .lit 0 && loadSym w47.S7.mem 0 1304 8 == .reg .rax &&
    loadSym w47.S7.mem 0 1296 8 == .bin .add .W64 (.reg .r14) (.lit 1) && writesWithin w47.S7 [(0, 1296, 1320)] &&
    w47.S7.regions == [5456, 8, 32, 24, 24]) = true := by
  decide +kernel

theorem w56_ok : (keeps w56.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w56.S0.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w56.S0.reg .rsp == some (.ptr 0 32) &&
    w56.S0.reg .r12 == some (.ptr 0 1296) && w56.S0.reg .r15 == some (.bin .add .W64 (.lit 32) (.reg .r15)) &&
    loadSym w56.S0.mem 1 0 8 == .reg .r15 && writesWithin w56.S0 [(1, 0, 8)] &&
    w56.S0.regions == [5456, 8, 8, 32, 24, 24] && keeps w56.S1 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w56.S1.reg .rcx == some (.bin .bzhi .W64 (.load 3 24 8) (.lit 0)) && w56.S1.reg .rdx == some (.lit 0) &&
    w56.S1.reg .rsi == some (.load 3 24 8) && w56.S1.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) &&
    w56.S1.reg .rsp == some (.ptr 0 32) && w56.S1.reg .r12 == some (.ptr 0 1296) &&
    w56.S1.reg .r14 == some (.load 0 136 8) && w56.S1.reg .r15 == some (.load 3 16 8) &&
    loadSym w56.S1.mem 2 0 8 == .ptr 0 1088 && loadSym w56.S1.mem 1 0 8 == .reg .r15 &&
    writesWithin w56.S1 [(1, 0, 8), (2, 0, 8)] && w56.S1.regions == [5456, 8, 8, 32, 24, 24] &&
    keeps w56.S2 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r13] &&
    w56.S2.reg .rcx == some (.bin .add .W64 (.load 3 24 8) (.lit 1)) && w56.S2.reg .rdx == some (.load 0 184 8) &&
    w56.S2.reg .rsi == some (.load 3 24 8) && w56.S2.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) &&
    w56.S2.reg .rsp == some (.ptr 0 32) && w56.S2.reg .r11 == some (.load 5 16 8) &&
    w56.S2.reg .r12 == some (.ptr 0 1296) && w56.S2.reg .r14 == some (.load 0 136 8) &&
    w56.S2.reg .r15 == some (.load 3 16 8) && loadSym w56.S2.mem 0 152 8 == .load 3 24 8 &&
    loadSym w56.S2.mem 2 0 8 == .ptr 0 1088 && loadSym w56.S2.mem 1 0 8 == .reg .r15 &&
    writesWithin w56.S2 [(0, 152, 160), (1, 0, 8), (2, 0, 8)] && w56.S2.regions == [5456, 8, 8, 32, 24, 24] &&
    keeps w56.S3 [.rax, .rbx, .rbp, .r8, .r9, .r13] && w56.S3.reg .rcx == some (.load 3 8 8) &&
    w56.S3.reg .rdx == some (.load 3 8 8) &&
w56.S3.reg .rsi == some (.bin .add .W64 (.bin .mul .W64 (.load 3 16 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 3 16 8) (.lit 8)) (.lit 2))) && w56.S3.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) &&
    w56.S3.reg .rsp == some (.ptr 0 32) && w56.S3.reg .r10 == some (.load 0 1296 8) &&
    w56.S3.reg .r11 == some (.load 5 16 8) && w56.S3.reg .r12 == some (.bin .add .W64 (.reg .rdi) (.lit 2)) &&
    w56.S3.reg .r14 == some (.load 0 136 8) && w56.S3.reg .r15 == some (.load 3 16 8) &&
    loadSym w56.S3.mem 0 176 8 == .load 3 8 8 && loadSym w56.S3.mem 0 128 8 == .bin .add .W64 (.reg .rdi) (.lit 1) &&
    loadSym w56.S3.mem 0 152 8 == .load 3 24 8 && loadSym w56.S3.mem 2 0 8 == .ptr 0 1088 &&
    loadSym w56.S3.mem 1 0 8 == .reg .r15 &&
    writesWithin w56.S3 [(0, 128, 136), (0, 152, 160), (0, 176, 184), (1, 0, 8), (2, 0, 8)] &&
    w56.S3.regions == [5456, 8, 8, 32, 24, 24] && keeps w56.S4 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w56.S4.reg .rcx == some (.bin .bzhi .W64 (.load 3 24 8) (.bin .and .W32 (.load 4 16 8) (.lit 63))) &&
    w56.S4.reg .rdx == some (.bin .and .W32 (.load 4 16 8) (.lit 63)) && w56.S4.reg .rsi == some (.load 3 24 8) &&
    w56.S4.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w56.S4.reg .rsp == some (.ptr 0 32) &&
    w56.S4.reg .r12 == some (.ptr 0 1296) && w56.S4.reg .r14 == some (.load 0 136 8) &&
    w56.S4.reg .r15 == some (.load 3 16 8) && loadSym w56.S4.mem 2 0 8 == .ptr 0 1088 &&
    loadSym w56.S4.mem 1 0 8 == .reg .r15 && writesWithin w56.S4 [(1, 0, 8), (2, 0, 8)] &&
    w56.S4.regions == [5456, 8, 8, 32, 24, 24] && keeps w56.S5 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r13] &&
w56.S5.reg .rcx == some (.bin .add .W64 (.load 3 24 8) (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 4 16 8) (.lit
      63)))) && w56.S5.reg .rdx == some (.load 0 184 8) && w56.S5.reg .rsi == some (.load 3 24 8) &&
    w56.S5.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w56.S5.reg .rsp == some (.ptr 0 32) &&
    w56.S5.reg .r11 == some (.load 5 16 8) && w56.S5.reg .r12 == some (.ptr 0 1296) &&
    w56.S5.reg .r14 == some (.load 0 136 8) && w56.S5.reg .r15 == some (.load 3 16 8) &&
    loadSym w56.S5.mem 0 152 8 == .load 3 24 8 && loadSym w56.S5.mem 2 0 8 == .ptr 0 1088 &&
    loadSym w56.S5.mem 1 0 8 == .reg .r15 && writesWithin w56.S5 [(0, 152, 160), (1, 0, 8), (2, 0, 8)] &&
    w56.S5.regions == [5456, 8, 8, 32, 24, 24] && keeps w56.S6 [.rax, .rbx, .rbp, .r8, .r9, .r13] &&
    w56.S6.reg .rcx == some (.load 3 8 8) && w56.S6.reg .rdx == some (.load 3 8 8) &&
w56.S6.reg .rsi == some (.bin .add .W64 (.bin .mul .W64 (.load 3 16 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 3 16 8) (.lit 8)) (.lit 2))) && w56.S6.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) &&
    w56.S6.reg .rsp == some (.ptr 0 32) && w56.S6.reg .r10 == some (.load 0 1296 8) &&
    w56.S6.reg .r11 == some (.load 5 16 8) && w56.S6.reg .r12 == some (.bin .add .W64 (.reg .rdi) (.lit 2)) &&
    w56.S6.reg .r14 == some (.load 0 136 8) && w56.S6.reg .r15 == some (.load 3 16 8) &&
    loadSym w56.S6.mem 0 176 8 == .load 3 8 8 && loadSym w56.S6.mem 0 128 8 == .bin .add .W64 (.reg .rdi) (.lit 1) &&
    loadSym w56.S6.mem 0 152 8 == .load 3 24 8 && loadSym w56.S6.mem 2 0 8 == .ptr 0 1088 &&
    loadSym w56.S6.mem 1 0 8 == .reg .r15 &&
    writesWithin w56.S6 [(0, 128, 136), (0, 152, 160), (0, 176, 184), (1, 0, 8), (2, 0, 8)] &&
    w56.S6.regions == [5456, 8, 8, 32, 24, 24]) = true := by
  decide +kernel

theorem w95_ok : (csOk w95.S0 && keeps w95.S0 [.rax, .rdi, .r8, .r10, .r11] &&
    w95.S0.reg .rcx == some (.bin .shl .W64 (.lit 1) (.load 0 120 8)) &&
    w95.S0.reg .rdx == some (.bin .add .W64 (.bin .mul .W64 (.load 0 128 8) (.lit 8)) (.lit 8)) &&
    w95.S0.reg .rsi == some (.lit 0) && w95.S0.reg .rsp == some (.ptr 0 32) && w95.S0.reg .r9 == some (.lit 1) &&
    w95.S0.mem == [] && w95.S0.regions == [5456, 24, 24] && csOk w95.S1 &&
    keeps w95.S1 [.rax, .rdi, .r8, .r9, .r10, .r11] &&
    w95.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 24)) && w95.S1.reg .rdx == some (.lit 0) &&
    w95.S1.reg .rsi == some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rsi)) &&
    w95.S1.reg .rsp == some (.ptr 0 32) && w95.S1.mem == [] && w95.S1.regions == [5456, 24, 24] && csOk w95.S2 &&
    keeps w95.S2 [.rax, .rdi, .r8, .r9, .r10, .r11] &&
    w95.S2.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 24)) && w95.S2.reg .rdx == some (.load 2 16 8) &&
    w95.S2.reg .rsi == some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rsi)) &&
    w95.S2.reg .rsp == some (.ptr 0 32) && w95.S2.mem == [] && w95.S2.regions == [5456, 24, 24]) = true := by
  decide +kernel

theorem w118_ok : (csOk w118.S0 && keeps w118.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w118.S0.reg .rax == some (.bin .add .W64 (.reg .r12) (.reg .r15)) && w118.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w118.S0.mem 0 96 8 == .bin .add .W64 (.reg .r12) (.reg .r15) &&
    loadSym w118.S0.mem 0 328 8 == .reg .rax && loadSym w118.S0.mem 0 968 8 == .reg .r10 &&
    writesWithin w118.S0 [(0, 96, 104), (0, 328, 336), (0, 968, 976)] && w118.S0.regions == [5456, 8, 32] &&
    csOk w118.S1 && keeps w118.S1 [.rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w118.S1.reg .rax == some (.bin .add .W64 (.reg .r12) (.reg .r15)) && w118.S1.reg .rsi == some (.lit 13) &&
    w118.S1.reg .rdi == some (.reg .r14) && w118.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w118.S1.mem 0 24 8 == .retAddr && loadSym w118.S1.mem 0 192 8 == .reg .r11 &&
    loadSym w118.S1.mem 0 144 8 == .reg .r15 && loadSym w118.S1.mem 0 200 8 == .reg .r12 &&
    loadSym w118.S1.mem 0 96 8 == .bin .add .W64 (.reg .r12) (.reg .r15) &&
    loadSym w118.S1.mem 0 328 8 == .reg .rax && loadSym w118.S1.mem 0 968 8 == .reg .r10 &&
    writesWithin w118.S1 [(0, 24, 32), (0, 96, 104), (0, 144, 152), (0, 192, 208), (0, 328, 336), (0, 968, 976)] &&
    w118.S1.regions == [5456, 8, 32] && csOk w118.S2 && keeps w118.S2 [.rax, .rcx, .rdx, .r9, .r10, .r11] &&
    w118.S2.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && w118.S2.reg .rdi == some (.load 1 0 8) &&
    w118.S2.reg .rsp == some (.ptr 0 32) &&
w118.S2.reg .r8 == some (.bin .add .W64 (.load 2 24 8) (.bin .shl .W64 (.reg .r9) (.bin .merge .W8 (.reg .r8) (.un
      .trunc .W8 (.load 2 16 1))))) && w118.S2.mem == [] && w118.S2.regions == [5456, 8, 32]) = true := by
  decide +kernel

theorem w142_ok : (
    keeps w142.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w142.S0.reg .rbx == some (.lit 0) && w142.S0.reg .rsp == some (.ptr 0 32) && w142.S0.mem == [] &&
    w142.S0.regions == [5456]) = true := by
  decide +kernel

theorem w143_ok : (csOk w143.S0 && keeps w143.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w143.S0.reg .rdi == some (.reg .r14) && w143.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w143.S0.mem 0 24 8 == .retAddr && writesWithin w143.S0 [(0, 24, 32)] &&
    w143.S0.regions == [5456]) = true := by
  decide +kernel

theorem w146_ok : (
    keeps w146.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w146.S0.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) && w146.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w146.S0.mem 1 1272 8 == .reg .rdx && loadSym w146.S0.mem 1 1264 8 == .reg .rax &&
    writesWithin w146.S0 [(1, 1264, 1280)] && w146.S0.regions == [5456, 1280] &&
    keeps w146.S1 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w146.S1.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) && w146.S1.reg .rdx == some (.lit 256) &&
    w146.S1.reg .rsi == some (.ptr 0 1296) && w146.S1.reg .rdi == some (.ptr 0 336) &&
    w146.S1.reg .rsp == some (.ptr 0 24) && loadSym w146.S1.mem 0 24 8 == .retAddr &&
    loadSym w146.S1.mem 1 1272 8 == .reg .rdx && loadSym w146.S1.mem 1 1264 8 == .reg .rax &&
    writesWithin w146.S1 [(0, 24, 32), (1, 1264, 1280)] && w146.S1.regions == [5456, 1280]) = true := by
  decide +kernel

theorem w155_ok : (keeps w155.S0 [.rax, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w155.S0.reg .rbx == some (.ptr 0 720) && w155.S0.reg .rcx == some (.lit 0) &&
    w155.S0.reg .rdx == some (.ptr 0 3368) && w155.S0.reg .rsp == some (.ptr 0 32) &&
    w155.S0.reg .r14 == some (.ptr 0 224) && w155.S0.mem == [] && w155.S0.regions == [5456]) = true := by
  decide +kernel

theorem w159_ok : (keeps w159.S0 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r13] && w159.S0.reg .rax == some (.lit 0) &&
    w159.S0.reg .rbx == some (.ptr 0 720) && w159.S0.reg .rcx == some (.lit 8) &&
    w159.S0.reg .rdx == some (.ptr 0 3368) && w159.S0.reg .rsi == some (.lit 0) &&
    w159.S0.reg .rsp == some (.ptr 0 32) &&
w159.S0.reg .r12 == some (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rcx) (.lit 64)) (.lit 0))) (.bin .shl .W64
      (.lit 1) (.reg .rcx)) (.tern .shld .W64 (.lit 0) (.lit 1) (.reg .rcx))) &&
    w159.S0.reg .r14 == some (.ptr 0 224) &&
w159.S0.reg .r15 == some (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rcx) (.lit 64)) (.lit 0))) (.lit 0) (.bin
      .shl .W64 (.lit 1) (.reg .rcx))) && loadSym w159.S0.mem 0 3408 4 == .lit 8 &&
    loadSym w159.S0.mem 0 3400 8 == .lit 8 && loadSym w159.S0.mem 0 3392 8 == .ptr 0 336 &&
    loadSym w159.S0.mem 0 3384 4 == .lit 1 && loadSym w159.S0.mem 0 3376 8 == .lit 8 &&
    loadSym w159.S0.mem 0 3368 8 == .ptr 0 464 && loadSym w159.S0.mem 0 80 8 == .reg .rcx &&
    writesWithin w159.S0 [(0, 80, 88), (0, 3368, 3388), (0, 3392, 3412)] && w159.S0.regions == [5456]) = true := by
  decide +kernel

theorem w179_ok : (keeps w179.S0 [.rsi, .rbp, .r10, .r11, .r12, .r13, .r15] &&
    w179.S0.reg .rax == some (.bin .shl .W64 (.load 0 80 8) (.lit 4)) && w179.S0.reg .rbx == some (.ptr 0 720) &&
    w179.S0.reg .rcx == some (.bin .add .W64 (.load 0 80 8) (.lit 1)) && w179.S0.reg .rdx == some (.ptr 0 3368) &&
    w179.S0.reg .rdi == some (.reg .r12) && w179.S0.reg .rsp == some (.ptr 0 32) &&
    w179.S0.reg .r8 == some (.reg .r15) && w179.S0.reg .r9 == some (.load 1 0 8) &&
    w179.S0.reg .r14 == some (.ptr 0 224) && loadSym w179.S0.mem 2 1272 8 == .reg .r12 &&
    loadSym w179.S0.mem 2 1264 8 == .reg .r15 && writesWithin w179.S0 [(2, 1264, 1280)] &&
    w179.S0.regions == [5456, 20, 1280] && keeps w179.S1 [.rbp, .r10, .r11, .r12, .r13, .r15] &&
    w179.S1.reg .rax == some (.bin .shl .W64 (.load 0 80 8) (.lit 4)) && w179.S1.reg .rbx == some (.ptr 0 720) &&
    w179.S1.reg .rcx == some (.bin .add .W64 (.load 0 80 8) (.lit 1)) && w179.S1.reg .rdx == some (.lit 2048) &&
    w179.S1.reg .rsi == some (.ptr 0 1296) && w179.S1.reg .rdi == some (.ptr 0 3352) &&
    w179.S1.reg .rsp == some (.ptr 0 24) && w179.S1.reg .r8 == some (.reg .r15) &&
    w179.S1.reg .r9 == some (.load 1 0 8) && w179.S1.reg .r14 == some (.ptr 0 224) &&
    loadSym w179.S1.mem 0 24 8 == .retAddr && loadSym w179.S1.mem 2 1272 8 == .reg .r12 &&
    loadSym w179.S1.mem 2 1264 8 == .reg .r15 && writesWithin w179.S1 [(0, 24, 32), (2, 1264, 1280)] &&
    w179.S1.regions == [5456, 20, 1280] && keeps w179.S2 [.rbp, .r10, .r11, .r13] &&
    w179.S2.reg .rax == some (.bin .shl .W64 (.load 0 80 8) (.lit 4)) && w179.S2.reg .rbx == some (.ptr 0 720) &&
    w179.S2.reg .rcx == some (.bin .add .W64 (.load 0 80 8) (.lit 1)) && w179.S2.reg .rdx == some (.ptr 0 3368) &&
    w179.S2.reg .rsi == some (.bin .merge .W8 (.reg .rsi) (.lit 1)) && w179.S2.reg .rdi == some (.lit 0) &&
    w179.S2.reg .rsp == some (.ptr 0 32) && w179.S2.reg .r8 == some (.lit 0) &&
    w179.S2.reg .r9 == some (.load 1 0 8) && w179.S2.reg .r12 == some (.lit 0) &&
    w179.S2.reg .r14 == some (.ptr 0 224) && w179.S2.reg .r15 == some (.lit 0) &&
    loadSym w179.S2.mem 2 1272 8 == .lit 0 && loadSym w179.S2.mem 2 1264 8 == .lit 0 &&
    loadSym w179.S2.mem 0 104 8 == .reg .rsi && writesWithin w179.S2 [(0, 104, 112), (2, 1264, 1280)] &&
    w179.S2.regions == [5456, 20, 1280] && keeps w179.S3 [.rbp, .r10, .r11, .r13] &&
    w179.S3.reg .rax == some (.bin .shl .W64 (.load 0 80 8) (.lit 4)) && w179.S3.reg .rbx == some (.ptr 0 720) &&
    w179.S3.reg .rcx == some (.bin .add .W64 (.load 0 80 8) (.lit 1)) && w179.S3.reg .rdx == some (.lit 2048) &&
    w179.S3.reg .rsi == some (.ptr 0 1296) && w179.S3.reg .rdi == some (.ptr 0 3352) &&
    w179.S3.reg .rsp == some (.ptr 0 24) && w179.S3.reg .r8 == some (.lit 0) &&
    w179.S3.reg .r9 == some (.load 1 0 8) && w179.S3.reg .r12 == some (.lit 0) &&
    w179.S3.reg .r14 == some (.ptr 0 224) && w179.S3.reg .r15 == some (.lit 0) &&
    loadSym w179.S3.mem 0 24 8 == .retAddr && loadSym w179.S3.mem 2 1272 8 == .lit 0 &&
    loadSym w179.S3.mem 2 1264 8 == .lit 0 && loadSym w179.S3.mem 0 104 8 == .reg .rsi &&
    writesWithin w179.S3 [(0, 24, 32), (0, 104, 112), (2, 1264, 1280)] && w179.S3.regions == [5456, 20, 1280] &&
    keeps w179.S4 [.rbp, .r10, .r11, .r13] && w179.S4.reg .rax == some (.lit 1) &&
    w179.S4.reg .rbx == some (.ptr 0 720) && w179.S4.reg .rcx == some (.load 1 8 8) &&
    w179.S4.reg .rdx == some (.ptr 0 3368) && w179.S4.reg .rsi == some (.bin .merge .W8 (.reg .rsi) (.lit 1)) &&
    w179.S4.reg .rdi == some (.lit 0) && w179.S4.reg .rsp == some (.ptr 0 32) && w179.S4.reg .r8 == some (.lit 0) &&
    w179.S4.reg .r9 == some (.load 1 0 8) && w179.S4.reg .r12 == some (.lit 0) &&
    w179.S4.reg .r14 == some (.ptr 0 224) && w179.S4.reg .r15 == some (.lit 0) &&
    loadSym w179.S4.mem 0 104 8 == .reg .rsi && writesWithin w179.S4 [(0, 104, 112)] &&
    w179.S4.regions == [5456, 20, 1280] && keeps w179.S5 [.rsi, .rbp, .r10, .r11, .r12, .r15] &&
    w179.S5.reg .rax == some (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) &&
    w179.S5.reg .rbx == some (.ptr 0 720) &&
    w179.S5.reg .rcx == some (.bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.load 1 8 8) (.lit 4))) &&
    w179.S5.reg .rdx == some (.ptr 0 3368) && w179.S5.reg .rdi == some (.lit 0) &&
    w179.S5.reg .rsp == some (.ptr 0 32) && w179.S5.reg .r8 == some (.lit 0) &&
    w179.S5.reg .r9 == some (.load 1 0 8) && w179.S5.reg .r13 == some (.load 1 16 4) &&
    w179.S5.reg .r14 == some (.ptr 0 224) &&
    loadSym w179.S5.mem 0 88 8 == .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.load 1 8 8) (.lit 4)) &&
    loadSym w179.S5.mem 0 104 8 == .reg .rsi && writesWithin w179.S5 [(0, 88, 96), (0, 104, 112)] &&
    w179.S5.regions == [5456, 20, 1280]) = true := by
  decide +kernel

theorem w195_ok : (keeps w195.S0 [.rax, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w195.S0.reg .rbx == some (.ptr 0 720) && w195.S0.reg .rcx == some (.reg .r12) &&
    w195.S0.reg .rdx == some (.reg .r15) && w195.S0.reg .rsi == some (.load 1 8 8) &&
    w195.S0.reg .rdi == some (.load 1 0 8) && w195.S0.reg .rsp == some (.ptr 0 24) &&
    w195.S0.reg .r14 == some (.ptr 0 224) && loadSym w195.S0.mem 0 24 8 == .retAddr &&
    loadSym w195.S0.mem 0 48 8 == .reg .r9 && loadSym w195.S0.mem 0 40 8 == .reg .rdi &&
    loadSym w195.S0.mem 0 56 8 == .reg .r8 && writesWithin w195.S0 [(0, 24, 32), (0, 40, 64)] &&
    w195.S0.regions == [5456, 16]) = true := by
  decide +kernel

theorem w204_ok : (keeps w204.S0 [.rbp, .r10, .r11, .r13] &&
    w204.S0.reg .rax == some (.bin .shl .W64 (.load 0 80 8) (.lit 4)) && w204.S0.reg .rbx == some (.ptr 0 720) &&
    w204.S0.reg .rcx == some (.bin .add .W64 (.load 0 80 8) (.lit 1)) && w204.S0.reg .rdx == some (.ptr 0 3368) &&
    w204.S0.reg .rsi == some (.bin .merge .W8 (.reg .rsi) (.lit 1)) &&
    w204.S0.reg .rdi == some (.bin .xor .W64 (.load 0 40 8) (.reg .rdx)) && w204.S0.reg .rsp == some (.ptr 0 32) &&
    w204.S0.reg .r8 == some (.bin .xor .W64 (.load 0 56 8) (.reg .rax)) &&
    w204.S0.reg .r9 == some (.bin .add .W64 (.lit 16) (.load 0 48 8)) &&
    w204.S0.reg .r12 == some (.bin .xor .W64 (.load 0 40 8) (.reg .rdx)) && w204.S0.reg .r14 == some (.ptr 0 224) &&
    w204.S0.reg .r15 == some (.bin .xor .W64 (.load 0 56 8) (.reg .rax)) &&
    loadSym w204.S0.mem 1 1272 8 == .bin .xor .W64 (.load 0 40 8) (.reg .rdx) &&
    loadSym w204.S0.mem 1 1264 8 == .bin .xor .W64 (.load 0 56 8) (.reg .rax) &&
    loadSym w204.S0.mem 0 72 8 == .reg .rdx && loadSym w204.S0.mem 0 112 8 == .reg .rax &&
    writesWithin w204.S0 [(0, 72, 80), (0, 112, 120), (1, 1264, 1280)] && w204.S0.regions == [5456, 1280] &&
    keeps w204.S1 [.rbp, .r10, .r11, .r13] && w204.S1.reg .rax == some (.bin .shl .W64 (.load 0 80 8) (.lit 4)) &&
    w204.S1.reg .rbx == some (.ptr 0 720) && w204.S1.reg .rcx == some (.bin .add .W64 (.load 0 80 8) (.lit 1)) &&
    w204.S1.reg .rdx == some (.lit 2048) && w204.S1.reg .rsi == some (.ptr 0 1296) &&
    w204.S1.reg .rdi == some (.ptr 0 3352) && w204.S1.reg .rsp == some (.ptr 0 24) &&
    w204.S1.reg .r8 == some (.bin .xor .W64 (.load 0 56 8) (.reg .rax)) &&
    w204.S1.reg .r9 == some (.bin .add .W64 (.lit 16) (.load 0 48 8)) &&
    w204.S1.reg .r12 == some (.bin .xor .W64 (.load 0 40 8) (.reg .rdx)) && w204.S1.reg .r14 == some (.ptr 0 224) &&
    w204.S1.reg .r15 == some (.bin .xor .W64 (.load 0 56 8) (.reg .rax)) && loadSym w204.S1.mem 0 24 8 == .retAddr &&
    loadSym w204.S1.mem 1 1272 8 == .bin .xor .W64 (.load 0 40 8) (.reg .rdx) &&
    loadSym w204.S1.mem 1 1264 8 == .bin .xor .W64 (.load 0 56 8) (.reg .rax) &&
    loadSym w204.S1.mem 0 72 8 == .reg .rdx && loadSym w204.S1.mem 0 112 8 == .reg .rax &&
    writesWithin w204.S1 [(0, 24, 32), (0, 72, 80), (0, 112, 120), (1, 1264, 1280)] &&
    w204.S1.regions == [5456, 1280] && keeps w204.S2 [.rbp, .r10, .r11, .r13] && w204.S2.reg .rax == some (.lit 1) &&
    w204.S2.reg .rbx == some (.ptr 0 720) && w204.S2.reg .rcx == some (.load 0 88 8) &&
    w204.S2.reg .rdx == some (.ptr 0 3368) && w204.S2.reg .rsi == some (.bin .merge .W8 (.reg .rsi) (.lit 1)) &&
    w204.S2.reg .rdi == some (.bin .xor .W64 (.load 0 40 8) (.reg .rdx)) && w204.S2.reg .rsp == some (.ptr 0 32) &&
    w204.S2.reg .r8 == some (.bin .xor .W64 (.load 0 56 8) (.reg .rax)) &&
    w204.S2.reg .r9 == some (.bin .add .W64 (.lit 16) (.load 0 48 8)) &&
    w204.S2.reg .r12 == some (.bin .xor .W64 (.load 0 40 8) (.reg .rdx)) && w204.S2.reg .r14 == some (.ptr 0 224) &&
    w204.S2.reg .r15 == some (.bin .xor .W64 (.load 0 56 8) (.reg .rax)) &&
    loadSym w204.S2.mem 0 72 8 == .reg .rdx && loadSym w204.S2.mem 0 112 8 == .reg .rax &&
    writesWithin w204.S2 [(0, 72, 80), (0, 112, 120)] && w204.S2.regions == [5456, 1280] &&
    keeps w204.S3 [.rax, .rdx, .rsi, .rbp, .r10, .r11, .r12, .r13, .r15] && w204.S3.reg .rbx == some (.ptr 0 720) &&
    w204.S3.reg .rcx == some (.load 0 88 8) &&
    w204.S3.reg .rdi == some (.bin .xor .W64 (.load 0 40 8) (.reg .rdx)) && w204.S3.reg .rsp == some (.ptr 0 32) &&
    w204.S3.reg .r8 == some (.bin .xor .W64 (.load 0 56 8) (.reg .rax)) &&
    w204.S3.reg .r9 == some (.bin .add .W64 (.lit 16) (.load 0 48 8)) && w204.S3.reg .r14 == some (.ptr 0 224) &&
    loadSym w204.S3.mem 0 72 8 == .reg .rdx && loadSym w204.S3.mem 0 112 8 == .reg .rax &&
    writesWithin w204.S3 [(0, 72, 80), (0, 112, 120)] && w204.S3.regions == [5456, 1280] &&
    keeps w204.S4 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w204.S4.reg .rbx == some (.ptr 0 720) && w204.S4.reg .rbp == some (.lit 0) &&
    w204.S4.reg .rsp == some (.ptr 0 32) && w204.S4.reg .r14 == some (.ptr 0 224) &&
    loadSym w204.S4.mem 0 72 8 == .reg .rdx && loadSym w204.S4.mem 0 112 8 == .reg .rax &&
    writesWithin w204.S4 [(0, 72, 80), (0, 112, 120)] && w204.S4.regions == [5456, 1280]) = true := by
  decide +kernel

theorem w209_ok : (keeps w209.S0 [.r8, .r9, .r10, .r11, .r12, .r13, .r15] && w209.S0.reg .rbx == some (.ptr 0 720) &&
    w209.S0.reg .rdx == some (.ptr 0 224) && w209.S0.reg .rsi == some (.ptr 0 720) &&
    w209.S0.reg .rdi == some (.ptr 0 224) && w209.S0.reg .rbp == some (.bin .add .W32 (.reg .rbp) (.lit 1)) &&
    w209.S0.reg .rsp == some (.ptr 0 24) && w209.S0.reg .r14 == some (.ptr 0 224) &&
    loadSym w209.S0.mem 0 24 8 == .retAddr &&
loadSym w209.S0.mem 0 232 8 == .vlane (.un .low .W128 (.bin (.clmul 0) .W128 (.lanes4 (.reg .r12) (.lit 0) (.lit 0)
      (.lit 0)) (.lanes4 (.reg .r12) (.lit 0) (.lit 0) (.lit 0)))) 1 &&
loadSym w209.S0.mem 0 224 8 == .vlane (.un .low .W128 (.bin (.clmul 0) .W128 (.lanes4 (.reg .r12) (.lit 0) (.lit 0)
      (.lit 0)) (.lanes4 (.reg .r12) (.lit 0) (.lit 0) (.lit 0)))) 0 && loadSym w209.S0.mem 0 600 8 == .reg .r12 &&
    loadSym w209.S0.mem 0 592 8 == .reg .r15 &&
    writesWithin w209.S0 [(0, 24, 32), (0, 224, 240), (0, 592, 608), (0, 720, 752)] && w209.S0.regions == [5456] &&
    keeps w209.S1 [.r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w209.S1.reg .rax == some (.bin .add .W64 (.load 0 224 8) (.load 0 224 8)) &&
    w209.S1.reg .rbx == some (.ptr 0 720) &&
    w209.S1.reg .rcx == some (.tern .shld .W64 (.load 0 232 8) (.load 0 224 8) (.lit 1)) &&
    w209.S1.reg .rdx == some (.ptr 0 224) && w209.S1.reg .rsi == some (.ptr 0 720) &&
    w209.S1.reg .rdi == some (.ptr 0 224) && w209.S1.reg .rbp == some (.bin .add .W32 (.reg .rbp) (.lit 1)) &&
    w209.S1.reg .rsp == some (.ptr 0 24) && w209.S1.reg .r14 == some (.ptr 0 224) &&
    loadSym w209.S1.mem 0 24 8 == .retAddr &&
    loadSym w209.S1.mem 0 736 8 == .bin .add .W64 (.load 0 224 8) (.load 0 224 8) &&
    loadSym w209.S1.mem 0 744 8 == .tern .shld .W64 (.load 0 232 8) (.load 0 224 8) (.lit 1) &&
    loadSym w209.S1.mem 0 600 8 == .reg .r12 && loadSym w209.S1.mem 0 592 8 == .reg .r15 &&
    writesWithin w209.S1 [(0, 24, 32), (0, 592, 608), (0, 720, 752)] && w209.S1.regions == [5456]) = true := by
  decide +kernel

theorem w238_ok : (keeps w238.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w238.S0.reg .rbx == some (.ptr 0 720) && w238.S0.reg .rsp == some (.ptr 0 32) &&
    w238.S0.reg .r12 == some (.load 0 232 8) && w238.S0.reg .r14 == some (.ptr 0 224) &&
    w238.S0.reg .r15 == some (.load 0 224 8) && w238.S0.mem == [] && w238.S0.regions == [5456, 1280] &&
    keeps w238.S1 [.rbp, .r10, .r11, .r13] && w238.S1.reg .rax == some (.bin .shl .W64 (.load 0 80 8) (.lit 4)) &&
    w238.S1.reg .rbx == some (.ptr 0 720) && w238.S1.reg .rcx == some (.bin .add .W64 (.load 0 80 8) (.lit 1)) &&
    w238.S1.reg .rdx == some (.ptr 0 3368) && w238.S1.reg .rsi == some (.bin .merge .W8 (.reg .rsi) (.lit 1)) &&
    w238.S1.reg .rdi == some (.bin .xor .W64 (.load 0 40 8) (.load 0 72 8)) &&
    w238.S1.reg .rsp == some (.ptr 0 32) &&
    w238.S1.reg .r8 == some (.bin .xor .W64 (.load 0 56 8) (.load 0 112 8)) &&
    w238.S1.reg .r9 == some (.bin .add .W64 (.lit 16) (.load 0 48 8)) &&
    w238.S1.reg .r12 == some (.bin .xor .W64 (.load 0 40 8) (.load 0 72 8)) &&
    w238.S1.reg .r14 == some (.ptr 0 224) &&
    w238.S1.reg .r15 == some (.bin .xor .W64 (.load 0 56 8) (.load 0 112 8)) &&
    loadSym w238.S1.mem 1 1272 8 == .bin .xor .W64 (.load 0 40 8) (.load 0 72 8) &&
    loadSym w238.S1.mem 1 1264 8 == .bin .xor .W64 (.load 0 56 8) (.load 0 112 8) &&
    writesWithin w238.S1 [(1, 1264, 1280)] && w238.S1.regions == [5456, 1280] &&
    keeps w238.S2 [.rbp, .r10, .r11, .r13] && w238.S2.reg .rax == some (.bin .shl .W64 (.load 0 80 8) (.lit 4)) &&
    w238.S2.reg .rbx == some (.ptr 0 720) && w238.S2.reg .rcx == some (.bin .add .W64 (.load 0 80 8) (.lit 1)) &&
    w238.S2.reg .rdx == some (.lit 2048) && w238.S2.reg .rsi == some (.ptr 0 1296) &&
    w238.S2.reg .rdi == some (.ptr 0 3352) && w238.S2.reg .rsp == some (.ptr 0 24) &&
    w238.S2.reg .r8 == some (.bin .xor .W64 (.load 0 56 8) (.load 0 112 8)) &&
    w238.S2.reg .r9 == some (.bin .add .W64 (.lit 16) (.load 0 48 8)) &&
    w238.S2.reg .r12 == some (.bin .xor .W64 (.load 0 40 8) (.load 0 72 8)) &&
    w238.S2.reg .r14 == some (.ptr 0 224) &&
    w238.S2.reg .r15 == some (.bin .xor .W64 (.load 0 56 8) (.load 0 112 8)) &&
    loadSym w238.S2.mem 0 24 8 == .retAddr &&
    loadSym w238.S2.mem 1 1272 8 == .bin .xor .W64 (.load 0 40 8) (.load 0 72 8) &&
    loadSym w238.S2.mem 1 1264 8 == .bin .xor .W64 (.load 0 56 8) (.load 0 112 8) &&
    writesWithin w238.S2 [(0, 24, 32), (1, 1264, 1280)] && w238.S2.regions == [5456, 1280] &&
    keeps w238.S3 [.rbp, .r10, .r11, .r13] && w238.S3.reg .rax == some (.lit 1) &&
    w238.S3.reg .rbx == some (.ptr 0 720) && w238.S3.reg .rcx == some (.load 0 88 8) &&
    w238.S3.reg .rdx == some (.ptr 0 3368) && w238.S3.reg .rsi == some (.bin .merge .W8 (.reg .rsi) (.lit 1)) &&
    w238.S3.reg .rdi == some (.bin .xor .W64 (.load 0 40 8) (.load 0 72 8)) &&
    w238.S3.reg .rsp == some (.ptr 0 32) &&
    w238.S3.reg .r8 == some (.bin .xor .W64 (.load 0 56 8) (.load 0 112 8)) &&
    w238.S3.reg .r9 == some (.bin .add .W64 (.lit 16) (.load 0 48 8)) &&
    w238.S3.reg .r12 == some (.bin .xor .W64 (.load 0 40 8) (.load 0 72 8)) &&
    w238.S3.reg .r14 == some (.ptr 0 224) &&
    w238.S3.reg .r15 == some (.bin .xor .W64 (.load 0 56 8) (.load 0 112 8)) && w238.S3.mem == [] &&
    w238.S3.regions == [5456, 1280] && keeps w238.S4 [.rax, .rdx, .rsi, .rbp, .r10, .r11, .r13] &&
    w238.S4.reg .rbx == some (.ptr 0 720) && w238.S4.reg .rcx == some (.load 0 88 8) &&
    w238.S4.reg .rdi == some (.bin .xor .W64 (.load 0 40 8) (.load 0 72 8)) &&
    w238.S4.reg .rsp == some (.ptr 0 32) &&
    w238.S4.reg .r8 == some (.bin .xor .W64 (.load 0 56 8) (.load 0 112 8)) &&
    w238.S4.reg .r9 == some (.bin .add .W64 (.lit 16) (.load 0 48 8)) && w238.S4.reg .r12 == some (.load 0 232 8) &&
    w238.S4.reg .r14 == some (.ptr 0 224) && w238.S4.reg .r15 == some (.load 0 224 8) && w238.S4.mem == [] &&
    w238.S4.regions == [5456, 1280]) = true := by
  decide +kernel

theorem w281_ok : (keeps w281.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w281.S0.reg .rbx == some (.ptr 0 720) && w281.S0.reg .rdi == some (.load 0 136 8) &&
    w281.S0.reg .rsp == some (.ptr 0 24) && w281.S0.reg .r14 == some (.ptr 0 224) &&
    loadSym w281.S0.mem 0 24 8 == .retAddr && writesWithin w281.S0 [(0, 24, 32)] &&
    w281.S0.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksA
