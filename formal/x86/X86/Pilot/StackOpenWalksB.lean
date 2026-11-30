module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the basis' walks (281 to 798)

`w281b`, `w283b`, `w288b`: the generated `w281`, `w283`, `w288` from states that assume nothing of RBX and R14 (the
cuts do not hold them), RBX frame 1128 from 288; `w331b` cut at `.LStack_open_open_58` (449); `w309b` from a state
assuming nothing of RBX.
-/

namespace X86.Pilot.StackOpenWalksB

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S281b : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w281b := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 283, 288, 309, 331, 353, 380, 385, 479, 508,
    547, 582, 601, 621, 733, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 281 S281b

theorem w281b_ok : (keeps w281b.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w281b.S0.reg .rdi == some (.load 0 136 8) && w281b.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w281b.S0.mem 0 24 8 == .retAddr && writesWithin w281b.S0 [(0, 24, 32)] &&
    w281b.S0.regions == [5456]) = true := by
  decide +kernel

def S283b : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w283b := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 283, 288, 309, 331, 353, 380, 385, 479, 508,
    547, 582, 601, 621, 733, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 283 S283b

theorem w283b_ok : (keeps w283b.S0 [.rax, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w283b.S0.reg .rbx == some (.ptr 0 1160) && w283b.S0.reg .rcx == some (.load 0 96 8) &&
    w283b.S0.reg .rsi == some (.reg .rax) && w283b.S0.reg .rdi == some (.ptr 0 1160) &&
    w283b.S0.reg .rsp == some (.ptr 0 24) && loadSym w283b.S0.mem 0 24 8 == .retAddr &&
    writesWithin w283b.S0 [(0, 24, 32)] && w283b.S0.regions == [5456]) = true := by
  decide +kernel

def S288b : SState := (init [5456] [(.rbx, .ptr 0 1160), (.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w288b := run code jumps [56, 95, 118, 314, 143, 159, 179, 195, 209, 283, 288, 309, 331, 353, 380, 385, 479,
    508,
    547, 582, 601, 621, 733, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 288 S288b

theorem w288b_ok : (w288b.S4.reg .rdi == some (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.load 0 128 8)
      (.lit 1)) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.lit 8))
      (.lit 4))) &&
    w288b.S4.reg .rsi == some (.lit 8) && w288b.S4.reg .rsp == some (.ptr 0 24) &&
    w288b.S4.reg .r12 == some (.bin .add .W64 (.load 0 128 8) (.lit 1)) && w288b.S4.reg .r14 == some (.lit 8) &&
    loadSym w288b.S4.mem 0 24 8 == .retAddr &&
    loadSym w288b.S4.mem 0 656 8 == .bin .add .W64 (.lit 18446744073709551610) (.load 0 120 8) &&
    loadSym w288b.S4.mem 0 168 8 == .load 0 1168 8 &&
    writesWithin w288b.S4 [(0, 24, 32), (0, 168, 176), (0, 656, 664)] && w288b.S4.regions == [5456]) = true := by
  decide +kernel

def S331b : SState := (init [5456] [(.r12, .ptr 0 656), (.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w331b := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 283, 288, 309, 331, 353, 380, 385, 449, 479,
    508,
    547, 582, 601, 621, 733, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 331 S331b

theorem w331b_ok : (keeps w331b.S1 [.r13, .r14, .r15] &&
    w331b.S1.reg .rax == some (.bin .add .W64 (.load 0 328 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.lit 1))
      (.lit 8))) && w331b.S1.reg .rbx == some (.lit 0) && w331b.S1.reg .rbp == some (.load 0 328 8) &&
    w331b.S1.reg .rsp == some (.ptr 0 32) && w331b.S1.reg .r12 == some (.lit 8) &&
    loadSym w331b.S1.mem 0 40 8 == .bin .add .W64 (.load 0 328 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r13)
      (.lit 1)) (.lit 8)) && loadSym w331b.S1.mem 0 400 8 == .lit 0 && loadSym w331b.S1.mem 0 392 8 == .reg .r14 &&
    loadSym w331b.S1.mem 0 384 8 == .lit 0 && loadSym w331b.S1.mem 0 376 8 == .lit 0 &&
    loadSym w331b.S1.mem 0 368 8 == .reg .r14 && loadSym w331b.S1.mem 0 360 8 == .lit 0 &&
    loadSym w331b.S1.mem 0 352 8 == .bin .add .W64 (.reg .r13) (.lit 1) && loadSym w331b.S1.mem 0 344 8 == .reg .rbx &&
    loadSym w331b.S1.mem 0 336 8 == .reg .r15 && loadSym w331b.S1.mem 0 408 8 == .load 0 656 8 &&
    writesWithin w331b.S1 [(0, 40, 48), (0, 336, 416)] && w331b.S1.regions == [5456]) = true := by
  decide +kernel


def S309b : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w309b := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 283, 288, 309, 331, 353, 380, 385, 479, 508,
    547, 582, 601, 621, 733, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 309 S309b

theorem w309b_ok : (keeps w309b.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w309b.S0.reg .rax == some (.load 0 328 8) && w309b.S0.reg .rbx == some (.reg .rax) &&
    w309b.S0.reg .rdx == some (.ptr 0 1296) &&
    w309b.S0.reg .rsi == some (.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectNtNtNtCs0YqWd25m9hN_10stable_pcs10stack_open5basis11ClaimBlocksNCNvB1x_13initial_bas\
        iss_0E0E0EB1B_"
      )) && w309b.S0.reg .rdi == some (.bin .add .W64 (.load 0 128 8) (.lit 1)) &&
    w309b.S0.reg .rsp == some (.ptr 0 24) && w309b.S0.reg .r12 == some (.ptr 0 656) &&
    w309b.S0.reg .r13 == some (.load 0 128 8) && w309b.S0.reg .r15 == some (.reg .r12) &&
    loadSym w309b.S0.mem 0 24 8 == .retAddr && loadSym w309b.S0.mem 0 1328 8 == .reg .rax &&
    loadSym w309b.S0.mem 0 1320 8 == .ptr 0 656 && loadSym w309b.S0.mem 0 1312 8 == .reg .r12 &&
    loadSym w309b.S0.mem 0 1304 8 == .load 0 328 8 && loadSym w309b.S0.mem 0 1296 8 == .ptr 0 71 &&
    writesWithin w309b.S0 [(0, 24, 32), (0, 1296, 1336)] && w309b.S0.regions == [5456] &&
    keeps w309b.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w309b.S1.reg .rbx == some (.reg .rax) && w309b.S1.reg .rsp == some (.ptr 0 32) &&
    w309b.S1.reg .r15 == some (.reg .r12) && w309b.S1.mem == [] && w309b.S1.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksB
