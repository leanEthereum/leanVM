module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open_f2283302
public meta import X86.Code.F.Stack_open_open_f2283302
public meta import X86.Sym

/-!
# `stack_open::open`: the walks of directives 47 to 142 with their own regions

Cut 62 (the collect done) added to the cuts. One walk per case where the generated walks' regions may be past an
array's end: the collect turn (`wC`), the ring's assertions with or without points (`wRp`, `wRe`), the points' loop at
its first point (`wPz`), a later point (`wPs`) and its exit (`wPx`), the claims' loop at a point claim (`wQc`), at the
OOD claim on the stack (`wQo`) and its exit with the grind (`wQx`).
-/

namespace X86.Pilot.StackOpenWalksI

open X86.Sym X86.Code.F.Stack_open_open_f2283302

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

end

end X86.Pilot.StackOpenWalksI
