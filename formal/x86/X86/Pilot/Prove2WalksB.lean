module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 150 to 239

From `scripts/walkgen.py Prove_2` (its walks starting at 150 to 239, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksB

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w150` from directive 150, `movq 96(%rbx), %rax`; regions 1 at `.reg .r12`. -/
def S150 : SState := ((init [2464, 24] [(.rbx, .ptr 0 2088), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r12)
    1 0
/-- Walk `w160` from directive 160, `movq 1832(%rsp), %rbx`. -/
def S160 : SState := (init [2464] [(.rbx, .ptr 0 2088), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w165` from directive 165, `.LProve_2_183:`; regions 1 at `.reg .r15` -8. -/
def S165 : SState := ((init [2464, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r15) 1 8
/-- Walk `w170` from directive 170, `.LProve_2_185:`. -/
def S170 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w179` from directive 179, `.LProve_2_188:`. -/
def S179 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w187` from directive 187, `.LProve_2_16:`. -/
def S187 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w191` from directive 191, `.LProve_2_5:`. -/
def S191 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w210` from directive 210, `.LProve_2_26:`; regions 1 at `.reg .rdx`. -/
def S210 : SState := ((init [2464, 8] [(.rax, .ptr 0 2248), (.rbx, .ptr 0 2088), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.reg .rdx) 1 0

sym_walk w150 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 150 S150

sym_walk w160 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 160 S160

sym_walk w165 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 165 S165

sym_walk w170 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 170 S170

sym_walk w179 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 179 S179

sym_walk w187 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 187 S187

sym_walk w191 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 191 S191

sym_walk w210 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 210 S210

theorem w150_ok0_0 : (keeps w150.S0 [.rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15] && w150.S0.reg .rax == some (.ptr
    0 2248) && w150.S0.reg .rbx == some (.ptr 0 1840) && w150.S0.reg .rcx == some (.ptr 0 2088) && w150.S0.reg .rdx ==
    some (.ptr 0 1840) && w150.S0.reg .rsi == some (.reg .rbp) && w150.S0.reg .rdi == some (.ptr 0 904) && w150.S0.reg
    .rsp == some (.ptr 0 8) && w150.S0.reg .r9 == some (.lit 0) && loadSym w150.S0.mem 0 8 8 == .retAddr && loadSym
    w150.S0.mem 0 1544 8 == .load 0 2288 8 && loadSym w150.S0.mem 0 1536 8 == .load 0 2280 8) = true := by
  decide +kernel

theorem w150_ok0_1 : (loadSym w150.S0.mem 0 1528 8 == .load 0 2272 8 && loadSym w150.S0.mem 0 1520 8 == .load 0 2264 8
    && loadSym w150.S0.mem 0 1512 8 == .load 0 2256 8 && loadSym w150.S0.mem 0 1504 8 == .load 0 2248 8 && loadSym
    w150.S0.mem 0 360 8 == .load 0 2080 8 && loadSym w150.S0.mem 0 352 8 == .load 0 2072 8 && loadSym w150.S0.mem 0
    368 8 == .lit 0 && loadSym w150.S0.mem 0 376 8 == .reg .r12 && writesWithin w150.S0 [(0, 8, 16), (0, 352, 384),
    (0, 1504, 1552)] && w150.S0.regions == [2464, 24]) = true := by
  decide +kernel

theorem w150_ok1 : (keeps w150.S1 [.rdi, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15] && w150.S1.reg .rax == some
    (.ptr 0 2248) && w150.S1.reg .rbx == some (.ptr 0 2088) && w150.S1.reg .rcx == some (.load 0 2176 8) &&
    w150.S1.reg .rdx == some (.load 0 2168 8) && w150.S1.reg .rsi == some (.lit 1) && w150.S1.reg .rsp == some (.ptr 0
    16) && w150.S1.reg .r9 == some (.lit 0) && loadSym w150.S1.mem 0 376 8 == .reg .r12 && writesWithin w150.S1 [(0,
    376, 384)] && w150.S1.regions == [2464, 24]) = true := by
  decide +kernel

theorem w150_ok2 : (keeps w150.S2 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w150.S2.reg .rax
    == some (.load 0 2184 8) && w150.S2.reg .rbx == some (.ptr 0 2088) && w150.S2.reg .rcx == some (.lit
    9223372036854775811) && w150.S2.reg .rdi == some (.ptr 0 2088) && w150.S2.reg .rsp == some (.ptr 0 8) && loadSym
    w150.S2.mem 0 8 8 == .retAddr && loadSym w150.S2.mem 1 0 8 == .lit 18446744073709551615 && loadSym w150.S2.mem 1
    16 8 == .load 0 2184 8 && loadSym w150.S2.mem 1 8 8 == .lit 9223372036854775811 && writesWithin w150.S2 [(0, 8,
    16), (1, 0, 24)] && w150.S2.regions == [2464, 24]) = true := by
  decide +kernel

theorem w160_ok0 : (keeps w160.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w160.S0.reg .rbx == some (.load 0 1848 8) && w160.S0.reg .rdi == some (.ptr 0 1896) && w160.S0.reg .rsp == some
    (.ptr 0 8) && w160.S0.reg .r14 == some (.load 0 1856 8) && loadSym w160.S0.mem 0 8 8 == .retAddr && writesWithin
    w160.S0 [(0, 8, 16)] && w160.S0.regions == [2464]) = true := by
  decide +kernel

theorem w160_ok1 : (keeps w160.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w160.S1.reg .rbx == some (.load 0 1880 8) && w160.S1.reg .rdi == some (.load 0 1880 8) && w160.S1.reg .rsp == some
    (.ptr 0 8) && w160.S1.reg .r14 == some (.load 0 1856 8) && loadSym w160.S1.mem 0 8 8 == .retAddr && writesWithin
    w160.S1 [(0, 8, 16)] && w160.S1.regions == [2464]) = true := by
  decide +kernel

theorem w160_ok2 : (keeps w160.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w160.S2.reg .rbx == some (.load 0 1848 8) && w160.S2.reg .rdi == some (.load 0 1848 8) && w160.S2.reg .rsp == some
    (.ptr 0 8) && w160.S2.reg .r14 == some (.load 0 1856 8) && loadSym w160.S2.mem 0 8 8 == .retAddr && writesWithin
    w160.S2 [(0, 8, 16)] && w160.S2.regions == [2464]) = true := by
  decide +kernel

theorem w160_ok3 : (keeps w160.S3 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w160.S3.reg .rbx == some (.load 0 1848 8) && w160.S3.reg .rsp == some (.ptr 0 16) && w160.S3.reg .r14 == some
    (.load 0 1856 8) && w160.S3.reg .r15 == some (.bin .add .W64 (.load 0 1848 8) (.lit 8)) && w160.S3.mem == [] &&
    w160.S3.regions == [2464]) = true := by
  decide +kernel

theorem w165_ok0 : (keeps w165.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w165.S0.reg .rsp == some (.ptr 0 16) && w165.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) &&
    w165.S0.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && w165.S0.mem == [] && w165.S0.regions == [2464,
    16]) = true := by
  decide +kernel

theorem w165_ok1 : (keeps w165.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w165.S1.reg .rdi == some (.ptr 0 1896) && w165.S1.reg .rsp == some (.ptr 0 8) && w165.S1.reg .r14 == some (.bin
    .sub .W64 (.reg .r14) (.lit 1)) && w165.S1.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && loadSym
    w165.S1.mem 0 8 8 == .retAddr && writesWithin w165.S1 [(0, 8, 16)] && w165.S1.regions == [2464, 16]) = true := by
  decide +kernel

theorem w165_ok2 : (keeps w165.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w165.S2.reg .rbx
    == some (.load 0 1880 8) && w165.S2.reg .rdi == some (.load 0 1880 8) && w165.S2.reg .rsp == some (.ptr 0 8) &&
    w165.S2.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && w165.S2.reg .r15 == some (.bin .add .W64 (.lit
    24) (.reg .r15)) && loadSym w165.S2.mem 0 8 8 == .retAddr && writesWithin w165.S2 [(0, 8, 16)] && w165.S2.regions
    == [2464, 16]) = true := by
  decide +kernel

theorem w165_ok3 : (keeps w165.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w165.S3.reg .rdi == some (.reg .rbx) && w165.S3.reg .rsp == some (.ptr 0 8) && w165.S3.reg .r14 == some (.bin .sub
    .W64 (.reg .r14) (.lit 1)) && w165.S3.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && loadSym
    w165.S3.mem 0 8 8 == .retAddr && writesWithin w165.S3 [(0, 8, 16)] && w165.S3.regions == [2464, 16]) = true := by
  decide +kernel

theorem w165_ok4 : (csOk w165.S4 && keeps w165.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w165.S4.reg .rdi
    == some (.load 1 8 8) && w165.S4.reg .rsp == some (.ptr 0 8) && loadSym w165.S4.mem 0 8 8 == .retAddr &&
    writesWithin w165.S4 [(0, 8, 16)] && w165.S4.regions == [2464, 16]) = true := by
  decide +kernel

theorem w170_ok0 : (keeps w170.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w170.S0.reg .rsp == some (.ptr 0 16) && w170.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) &&
    w170.S0.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && w170.S0.mem == [] && w170.S0.regions == [2464])
    = true := by
  decide +kernel

theorem w170_ok1 : (keeps w170.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w170.S1.reg .rdi == some (.ptr 0 1896) && w170.S1.reg .rsp == some (.ptr 0 8) && w170.S1.reg .r14 == some (.bin
    .sub .W64 (.reg .r14) (.lit 1)) && w170.S1.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && loadSym
    w170.S1.mem 0 8 8 == .retAddr && writesWithin w170.S1 [(0, 8, 16)] && w170.S1.regions == [2464]) = true := by
  decide +kernel

theorem w170_ok2 : (keeps w170.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w170.S2.reg .rbx
    == some (.load 0 1880 8) && w170.S2.reg .rdi == some (.load 0 1880 8) && w170.S2.reg .rsp == some (.ptr 0 8) &&
    w170.S2.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && w170.S2.reg .r15 == some (.bin .add .W64 (.lit
    24) (.reg .r15)) && loadSym w170.S2.mem 0 8 8 == .retAddr && writesWithin w170.S2 [(0, 8, 16)] && w170.S2.regions
    == [2464]) = true := by
  decide +kernel

theorem w170_ok3 : (keeps w170.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w170.S3.reg .rdi == some (.reg .rbx) && w170.S3.reg .rsp == some (.ptr 0 8) && w170.S3.reg .r14 == some (.bin .sub
    .W64 (.reg .r14) (.lit 1)) && w170.S3.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && loadSym
    w170.S3.mem 0 8 8 == .retAddr && writesWithin w170.S3 [(0, 8, 16)] && w170.S3.regions == [2464]) = true := by
  decide +kernel

theorem w179_ok0 : (csOk w179.S0 && keeps w179.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w179.S0.reg .rdi
    == some (.ptr 0 1896) && w179.S0.reg .rsp == some (.ptr 0 8) && loadSym w179.S0.mem 0 8 8 == .retAddr &&
    writesWithin w179.S0 [(0, 8, 16)] && w179.S0.regions == [2464]) = true := by
  decide +kernel

theorem w179_ok1 : (keeps w179.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w179.S1.reg .rbx == some (.load 0 1880 8) && w179.S1.reg .rdi == some (.load 0 1880 8) && w179.S1.reg .rsp == some
    (.ptr 0 8) && loadSym w179.S1.mem 0 8 8 == .retAddr && writesWithin w179.S1 [(0, 8, 16)] && w179.S1.regions ==
    [2464]) = true := by
  decide +kernel

theorem w187_ok0 : (csOk w187.S0 && keeps w187.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w187.S0.reg .rdi
    == some (.ptr 0 1896) && w187.S0.reg .rsp == some (.ptr 0 8) && loadSym w187.S0.mem 0 8 8 == .retAddr &&
    writesWithin w187.S0 [(0, 8, 16)] && w187.S0.regions == [2464]) = true := by
  decide +kernel

theorem w191_ok0 : (keeps w191.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w191.S0.reg .rbx == some
    (.load 0 2408 8) && w191.S0.reg .rbp == some (.load 0 2448 8) && w191.S0.reg .rsp == some (.ptr 0 2464) &&
    w191.S0.reg .r12 == some (.load 0 2416 8) && w191.S0.reg .r13 == some (.load 0 2424 8) && w191.S0.reg .r14 == some
    (.load 0 2432 8) && w191.S0.reg .r15 == some (.load 0 2440 8) && w191.S0.mem == [] && w191.S0.regions == [2464]) =
    true := by
  decide +kernel

theorem w210_ok0 : (keeps w210.S0 [.rsi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] && w210.S0.reg .rax == some (.ptr 0
    2248) && w210.S0.reg .rbx == some (.ptr 0 2088) && w210.S0.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.lit 1))
    && w210.S0.reg .rdx == some (.bin .add .W64 (.lit 16) (.reg .rdx)) && w210.S0.reg .rdi == some (.bin .shl .W64
    (.reg .rsi) (.load 1 0 8)) && w210.S0.reg .rsp == some (.ptr 0 16) && w210.S0.reg .r8 == some (.ite (.not (.cmp
    .eq .W64 (.load 1 0 8) (.lit 18446744073709551615))) (.bin .shl .W64 (.reg .rsi) (.load 1 0 8)) (.lit 0)) &&
    w210.S0.reg .r9 == some (.bin .add .W64 (.ite (.not (.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)))
    (.bin .shl .W64 (.reg .rsi) (.load 1 0 8)) (.lit 0)) (.reg .r9)) && w210.S0.mem == [] && w210.S0.regions == [2464,
    8]) = true := by
  decide +kernel

theorem w210_ok1_0 : (keeps w210.S1 [.rbp, .r10, .r11, .r12, .r13, .r14, .r15] && w210.S1.reg .rax == some (.ptr 0
    2248) && w210.S1.reg .rbx == some (.ptr 0 1840) && w210.S1.reg .rcx == some (.ptr 0 2088) && w210.S1.reg .rdx ==
    some (.ptr 0 1840) && w210.S1.reg .rsi == some (.reg .rbp) && w210.S1.reg .rdi == some (.ptr 0 904) && w210.S1.reg
    .rsp == some (.ptr 0 8) && w210.S1.reg .r8 == some (.ite (.not (.cmp .eq .W64 (.load 1 0 8) (.lit
    18446744073709551615))) (.bin .shl .W64 (.reg .rsi) (.load 1 0 8)) (.lit 0)) && w210.S1.reg .r9 == some (.bin .add
    .W64 (.ite (.not (.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615))) (.bin .shl .W64 (.reg .rsi) (.load 1 0
    8)) (.lit 0)) (.reg .r9)) && loadSym w210.S1.mem 0 8 8 == .retAddr && loadSym w210.S1.mem 0 1544 8 == .load 0 2288
    8) = true := by
  decide +kernel

theorem w210_ok1_1 : (loadSym w210.S1.mem 0 1536 8 == .load 0 2280 8 && loadSym w210.S1.mem 0 1528 8 == .load 0 2272 8
    && loadSym w210.S1.mem 0 1520 8 == .load 0 2264 8 && loadSym w210.S1.mem 0 1512 8 == .load 0 2256 8 && loadSym
    w210.S1.mem 0 1504 8 == .load 0 2248 8 && loadSym w210.S1.mem 0 360 8 == .load 0 2080 8 && loadSym w210.S1.mem 0
    352 8 == .load 0 2072 8 && loadSym w210.S1.mem 0 368 8 == .bin .add .W64 (.ite (.not (.cmp .eq .W64 (.load 1 0 8)
    (.lit 18446744073709551615))) (.bin .shl .W64 (.reg .rsi) (.load 1 0 8)) (.lit 0)) (.reg .r9) && writesWithin
    w210.S1 [(0, 8, 16), (0, 352, 376), (0, 1504, 1552)] && w210.S1.regions == [2464, 8]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksB
