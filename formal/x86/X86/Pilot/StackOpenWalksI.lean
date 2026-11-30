module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks of directives 47 to 142 with their own regions

Cut 62 (the collect done) added to the cuts. One walk per case where the generated walks' regions may be past an
array's end: the collect turn (`wC`), the ring's assertions with or without points (`wRp`, `wRe`), the points' loop at
its first point (`wPz`), a later point (`wPs`) and its exit (`wPx`), the claims' loop at a point claim (`wQc`), at the
OOD claim on the stack (`wQo`) and its exit with the grind (`wQx`).
-/

namespace X86.Pilot.StackOpenWalksI

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state keeps. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def SA47 : SState := (init [5456] [(.r12, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0 4
def SA56 : SState := ((init [5456, 8] [(.r12, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8))) 1 0
def SA62p : SState := ((((init [5456, 8, 32, 24, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8))) 1 0).withAlias (.reg .rbx) 2 0 |>.withAlias
  (.load 2 8 8) 3 0).withAlias (.load 0 184 8) 4 0
def SA62e : SState := (((init [5456, 8, 32, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8))) 1 0).withAlias (.reg .rbx) 2 0 |>.withAlias
  (.load 0 184 8) 3 0
def SA95z : SState := (((init [5456, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rcx) 1 0).withAlias
  (.load 0 176 8) 1 0
def SA95s : SState := (((init [5456, 24, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rcx) 1 0).withAlias
  (.load 0 176 8) 2 0
def SA95x : SState := (init [5456] [(.rsp, .ptr 0 32), (.rsi, .lit 0)]).withAlign 0 4
def SA118c : SState := (((init [5456, 8, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rax)
    (.reg .rsi)) 1 0).withAlias (.load 1 0 8) 2 0
def SA118o : SState := (((init [5456, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rax)
    (.reg .rsi)) 1 0).withAlias (.load 1 0 8) 0 1088
def SA118x : SState := (init [5456] [(.rsp, .ptr 0 32), (.rsi, .reg .rdx)]).withAlign 0 4

sym_walk wA := run code jumps [56, 62, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 47 SA47
sym_walk wC := run code jumps [56, 62, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 56 SA56
sym_walk wRp := run code jumps [56, 62, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 62 SA62p
sym_walk wRe := run code jumps [56, 62, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 62 SA62e
sym_walk wPz := run code jumps [56, 62, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 95 SA95z
sym_walk wPs := run code jumps [56, 62, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 95 SA95s
sym_walk wPx := run code jumps [56, 62, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 95 SA95x
sym_walk wQc := run code jumps [56, 62, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 118 SA118c
sym_walk wQo := run code jumps [56, 62, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 118 SA118o
sym_walk wQx := run code jumps [56, 62, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 118 SA118x

theorem wA_ok : (keeps wA.S1 [.rax, .rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    wA.S1.reg .rcx == some (.bin .add .W64 (.reg .r14) (.lit 1)) && wA.S1.reg .rdi == some (.lit 0) &&
    wA.S1.reg .rsp == some (.ptr 0 32) && wA.S1.reg .r12 == some (.ptr 0 1296) &&
    loadSym wA.S1.mem 0 1312 8 == .lit 0 && loadSym wA.S1.mem 0 1304 8 == .reg .rax &&
    loadSym wA.S1.mem 0 1296 8 == .bin .add .W64 (.reg .r14) (.lit 1) && writesWithin wA.S1 [(0, 1296, 1320)] &&
    wA.S1.regions == [5456]) = true := by
  decide +kernel

theorem wC_ok : (keeps wC.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    wC.S0.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && wC.S0.reg .rsp == some (.ptr 0 32) &&
    wC.S0.reg .r12 == some (.ptr 0 1296) && wC.S0.reg .r15 == some (.bin .add .W64 (.lit 32) (.reg .r15)) &&
    loadSym wC.S0.mem 1 0 8 == .reg .r15 && writesWithin wC.S0 [(1, 0, 8)] && wC.S0.regions == [5456, 8]) = true := by
  decide +kernel

theorem wRp_ok : (keeps wRp.S5 [.rax, .rbx, .rbp, .rdi, .r8, .r9, .r13] &&
    wRp.S5.reg .rcx == some (.load 2 8 8) && wRp.S5.reg .rdx == some (.load 2 8 8) &&
    wRp.S5.reg .rsi == some (.bin .add .W64 (.bin .mul .W64 (.load 2 16 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 2 16 8) (.lit 8)) (.lit 2))) && wRp.S5.reg .rsp == some (.ptr 0 32) &&
    wRp.S5.reg .r10 == some (.load 0 1296 8) && wRp.S5.reg .r11 == some (.load 4 16 8) &&
    wRp.S5.reg .r12 == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && wRp.S5.reg .r14 == some (.load 0 136 8) &&
    wRp.S5.reg .r15 == some (.load 2 16 8) && loadSym wRp.S5.mem 0 176 8 == .load 2 8 8 &&
    loadSym wRp.S5.mem 0 128 8 == .reg .rdi && loadSym wRp.S5.mem 0 152 8 == .load 2 24 8 &&
    loadSym wRp.S5.mem 1 0 8 == .ptr 0 1088 &&
    writesWithin wRp.S5 [(0, 128, 136), (0, 152, 160), (0, 176, 184), (1, 0, 8)] &&
    wRp.S5.regions == [5456, 8, 32, 24, 24]) = true := by
  decide +kernel

theorem wRe_ok : (keeps wRe.S2 [.rax, .rbx, .rbp, .rdi, .r8, .r9, .r13] &&
    wRe.S2.reg .rcx == some (.load 2 8 8) && wRe.S2.reg .rdx == some (.load 2 8 8) &&
    wRe.S2.reg .rsi == some (.bin .add .W64 (.bin .mul .W64 (.load 2 16 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.load 2 16 8) (.lit 8)) (.lit 2))) && wRe.S2.reg .rsp == some (.ptr 0 32) &&
    wRe.S2.reg .r10 == some (.load 0 1296 8) && wRe.S2.reg .r11 == some (.load 3 16 8) &&
    wRe.S2.reg .r12 == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && wRe.S2.reg .r14 == some (.load 0 136 8) &&
    wRe.S2.reg .r15 == some (.load 2 16 8) && loadSym wRe.S2.mem 0 176 8 == .load 2 8 8 &&
    loadSym wRe.S2.mem 0 128 8 == .reg .rdi && loadSym wRe.S2.mem 0 152 8 == .load 2 24 8 &&
    loadSym wRe.S2.mem 1 0 8 == .ptr 0 1088 &&
    writesWithin wRe.S2 [(0, 128, 136), (0, 152, 160), (0, 176, 184), (1, 0, 8)] &&
    wRe.S2.regions == [5456, 8, 32, 24]) = true := by
  decide +kernel

theorem wPz_ok : (keeps wPz.S2 [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wPz.S2.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 24)) && wPz.S2.reg .rdx == some (.load 1 16 8) &&
    wPz.S2.reg .rsi == some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rsi)) &&
    wPz.S2.reg .rsp == some (.ptr 0 32) && wPz.S2.mem == [] && wPz.S2.regions == [5456, 24]) = true := by
  decide +kernel

theorem wPs_ok : (keeps wPs.S2 [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wPs.S2.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 24)) && wPs.S2.reg .rdx == some (.load 2 16 8) &&
    wPs.S2.reg .rsi == some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rsi)) &&
    wPs.S2.reg .rsp == some (.ptr 0 32) && wPs.S2.mem == [] && wPs.S2.regions == [5456, 24, 24]) = true := by
  decide +kernel

theorem wPx_ok : (keeps wPx.S0 [.rax, .rbx, .rdi, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wPx.S0.reg .rcx == some (.bin .shl .W64 (.lit 1) (.load 0 120 8)) &&
    wPx.S0.reg .rdx == some (.bin .add .W64 (.bin .mul .W64 (.load 0 128 8) (.lit 8)) (.lit 8)) &&
    wPx.S0.reg .rsi == some (.lit 0) && wPx.S0.reg .rsp == some (.ptr 0 32) && wPx.S0.reg .r9 == some (.lit 1) &&
    wPx.S0.mem == [] && wPx.S0.regions == [5456]) = true := by
  decide +kernel

theorem wQc_ok : (keeps wQc.S2 [.rax, .rbx, .rcx, .rdx, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wQc.S2.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && wQc.S2.reg .rsp == some (.ptr 0 32) &&
    wQc.S2.mem == [] && wQc.S2.regions == [5456, 8, 32]) = true := by
  decide +kernel

theorem wQo_ok : (keeps wQo.S2 [.rax, .rbx, .rcx, .rdx, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wQo.S2.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && wQo.S2.reg .rsp == some (.ptr 0 32) &&
    wQo.S2.mem == [] && wQo.S2.regions == [5456, 8]) = true := by
  decide +kernel

theorem wQx_ok : (keeps wQx.S1 [.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wQx.S1.reg .rax == some (.bin .add .W64 (.reg .r12) (.reg .r15)) && wQx.S1.reg .rsi == some (.lit 13) &&
    wQx.S1.reg .rdi == some (.reg .r14) && wQx.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym wQx.S1.mem 0 24 8 == .retAddr && loadSym wQx.S1.mem 0 192 8 == .reg .r11 &&
    loadSym wQx.S1.mem 0 144 8 == .reg .r15 && loadSym wQx.S1.mem 0 200 8 == .reg .r12 &&
    loadSym wQx.S1.mem 0 96 8 == .bin .add .W64 (.reg .r12) (.reg .r15) &&
    loadSym wQx.S1.mem 0 328 8 == .reg .rax && loadSym wQx.S1.mem 0 968 8 == .reg .r10 &&
    writesWithin wQx.S1 [(0, 24, 32), (0, 96, 104), (0, 144, 152), (0, 192, 208), (0, 328, 336), (0, 968, 976)] &&
    wQx.S1.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksI
