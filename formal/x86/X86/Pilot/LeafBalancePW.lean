module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Code.F.Leaf_prove_balance
public import X86.Code.F.New_call_13
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym
public meta import X86.Sym.Div
public meta import X86.Code.F.New_call_13

/-!
# `prove_balance`: walks of the pass's setup (952 to the pass's `dispatch`)

Cuts: the standard ones, 979 (`r`'s splat written, both branches joined) and the `div` at 1023; the literal loops
`.L124`, `.L126` (but its `div`) and `.L129` unrolled. `wV` (952 to 979: the chunk, `r`'s tag and splat); `wX0` (979
to the first `div`), `wX1`, `wX2` (from each `div` to the next), `wX3` (from the last: the views, their counts' max,
the blocks, and the call of `__rust_alloc` or, with no task, of `dispatch`); `wY` (1071, back from `__rust_alloc`: the
closure and the call of `dispatch`). Region 0 is the frame from `B - 32`.
-/

namespace X86.Pilot.LeafBalancePW

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The start. -/
def S0 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5

/-- The chunk from R12 (the groups), as the walk computes it. -/
def chS : Sym := .ite (.not (.cmp .ult .W64 (.reg .r12) (.lit 1024))) (.lit 128)
  (.bin .add .W64 (.reg .r12) (.ite (.cmp .ult .W64 (.reg .r12) (.lit 1)) (.lit 1) (.lit 0)))
/-- `r`'s splat: lane `k` of the 256-bit register. -/
def hV : VSym := .bin (.unpack 64 false) .W128 (.lanes4 (.load 0 136 8) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.load 0 96 8) (.lit 0) (.lit 0) (.lit 0))
def spV : VSym := .un .low .W256 (.bin (.insert128 1) .W256 hV hV)
/-- The tag byte with `r`. -/
def tagS : Sym := .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 (.bin .bzhi .W64 chS (.lit 58)) (.lit 1)))

/-- The splat's sixteen words. -/
def lanesOk (S : SState) : Bool := (List.range 16).all fun i => loadSym S.mem 0 (1472 + 8 * i) 8 == .vlane spV (i % 4)

/-- The width (R`AX` the chunk); tree `t`'s count of chunks; their max; the blocks. -/
def wdS : Sym := .bin .shl .W64 (.reg .rax) (.lit 6)
def lnS (t : Nat) : Sym := .load 0 (592 + 24 * t) 8
def cS (t : Nat) : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .udiv .W64 (lnS t) wdS) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.bin .umod .W64 (lnS t) wdS) (.lit 1)) (.lit 1) (.lit 0))
def mxA (a b : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))) a b
def m01 : Sym := mxA (cS 0) (cS 1)
def mxS : Sym := mxA m01 (cS 2)
def bkS : Sym := .ite (.cmp .ult .W64 mxS (.lit 128)) mxS (.lit 128)
def b64S : Sym := .bin .shl .W32 (.un .trunc .W32 bkS) (.lit 6)
def b192S : Sym := .bin .add .W64 b64S (.bin .mul .W64 b64S (.lit 2))

/-- The views' words: tree `t`'s spare buffer's pointer, the width, its length, its count. -/
def views (S : SState) : Bool :=
  (List.range 3).all fun t => loadSym S.mem 0 (1600 + 32 * t) 8 == .load 0 (584 + 24 * t) 8 &&
    loadSym S.mem 0 (1608 + 32 * t) 8 == wdS && loadSym S.mem 0 (1616 + 32 * t) 8 == lnS t &&
    loadSym S.mem 0 (1624 + 32 * t) 8 == cS t
/-- `Layer::pass`'s closure. -/
def passC (S : SState) : Bool :=
  loadSym S.mem 0 1720 8 == .ptr 0 432 && loadSym S.mem 0 1728 8 == .ptr 0 680 &&
    loadSym S.mem 0 1736 8 == .ptr 0 672 && loadSym S.mem 0 1744 8 == .ptr 0 1440 &&
    loadSym S.mem 0 1752 8 == .ptr 0 664
/-- `dispatch`'s closure and the fold's environment, the partials `p`. -/
def foldC (S : SState) (p : Sym) : Bool :=
  loadSym S.mem 0 704 8 == .ptr 0 111 && loadSym S.mem 0 712 8 == .ptr 0 688 &&
    loadSym S.mem 0 720 8 == .ptr 0 696 && loadSym S.mem 0 728 8 == .ptr 0 1120 && loadSym S.mem 0 736 8 == p &&
    loadSym S.mem 0 40 8 == p
def envC (S : SState) : Bool := loadSym S.mem 0 1120 8 == .ptr 0 1600 && loadSym S.mem 0 1128 8 == .ptr 0 1720

/-- The frame ranges the setup writes, from 979 to the call. -/
def limX : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 40, 48), (0, 72, 80), (0, 192, 240), (0, 688, 800),
  (0, 1120, 1136), (0, 1600, 1696), (0, 1720, 1760), (0, 1904, 1968)]
/-- `limX` without frame 8 and 40, which the path with tasks writes after `__rust_alloc`. -/
def limX1 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 192, 240), (0, 688, 800), (0, 1120, 1136), (0, 1600, 1696),
  (0, 1720, 1760), (0, 1904, 1968)]

sym_walk wV := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 952 S0
sym_walk wX0 := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 979 S0
def SX1 : SState := (divState .W64 .rdi (leafState (run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 979 S0) 1 S0)).getD S0
sym_walk wX1 := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1024 SX1
def SX2 : SState := (divState .W64 .rdi (leafState (run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1024 SX1) 1 S0)).getD S0
sym_walk wX2 := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1024 SX2
def SX3 : SState := (divState .W64 .rdi (leafState (run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1024 SX2) 1 S0)).getD S0
sym_walk wX3 := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1024 SX3
sym_walk wY := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1071 S0
sym_walk wZ := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1095 S0

theorem wV_S0 : (
    keeps wV.S0 [.rbx, .rbp, .r12, .r15] && wV.S0.reg .rax == some chS && wV.S0.reg .rsp == some (.ptr 0 32) &&
    wV.S0.reg .r13 == some (.ptr 0 896) && wV.S0.reg .r14 == some (.ptr 0 192) &&
    loadSym wV.S0.mem 0 680 8 == .bin .bzhi .W64 chS (.lit 58) && wV.S0.regions == [2400] &&
    loadSym wV.S0.mem 0 1440 1 == .lit 0 &&
    writesWithin wV.S0 [(0, 680, 688), (0, 1440, 1441), (0, 1472, 1600)]) = true := by
  decide +kernel

theorem wV_S1 : (
    keeps wV.S1 [.rbx, .rbp, .r12, .r15] && wV.S1.reg .rax == some chS && wV.S1.reg .rsp == some (.ptr 0 32) &&
    wV.S1.reg .r13 == some (.ptr 0 896) && wV.S1.reg .r14 == some (.ptr 0 192) &&
    loadSym wV.S1.mem 0 680 8 == .bin .bzhi .W64 chS (.lit 58) && wV.S1.regions == [2400] &&
    loadSym wV.S1.mem 0 1440 1 == tagS && lanesOk wV.S1 &&
    writesWithin wV.S1 [(0, 680, 688), (0, 1440, 1441), (0, 1472, 1600)]) = true := by
  decide +kernel

theorem wX0_ok : (
    wX0.S1.reg .rdx == some (.lit 0) && wX0.S1.reg .rdi == some wdS && wX0.S1.reg .rax == some (lnS 0)) = true := by
  decide +kernel

theorem wX1_ok : (
    wX1.S1.reg .rdx == some (.lit 0) && wX1.S1.reg .rdi == some wdS && wX1.S1.reg .rax == some (lnS 1)) = true := by
  decide +kernel

theorem wX2_ok : (
    wX2.S1.reg .rdx == some (.lit 0) && wX2.S1.reg .rdi == some wdS && wX2.S1.reg .rax == some (lnS 2)) = true := by
  decide +kernel

theorem wX3_S0 : (
    keeps wX3.S0 [.rbp, .r13, .r14] && views wX3.S0 && passC wX3.S0 && envC wX3.S0 &&
    loadSym wX3.S0.mem 0 688 8 == mxS && loadSym wX3.S0.mem 0 696 8 == bkS && wX3.S0.regions == [2400] &&
    wX3.S0.reg .r15 == some mxS && wX3.S0.reg .rbx == some b192S && writesWithin wX3.S0 limX &&
    wX3.S0.reg .rsp == some (.ptr 0 32) && foldC wX3.S0 (.lit 8) && loadSym wX3.S0.mem 0 72 8 == .lit 0 &&
    wX3.S0.reg .rdi == some bkS && wX3.S0.reg .rdx == some (.ptr 0 704) &&
    wX3.S0.reg .r12 == some (.ptr 0 704) &&
    wX3.S0.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_13.sym))) = true := by
  decide +kernel

theorem wX3_S1 : (
    keeps wX3.S1 [.rbp, .r13, .r14] && views wX3.S1 && passC wX3.S1 && envC wX3.S1 &&
    loadSym wX3.S1.mem 0 688 8 == mxS && loadSym wX3.S1.mem 0 696 8 == bkS && wX3.S1.regions == [2400] &&
    wX3.S1.reg .r15 == some mxS && wX3.S1.reg .rbx == some b192S && writesWithin wX3.S1 limX &&
    wX3.S1.reg .rsp == some (.ptr 0 24) && loadSym wX3.S1.mem 0 24 8 == .retAddr &&
    wX3.S1.reg .r12 == some bkS && wX3.S1.reg .rdi == some b192S && wX3.S1.reg .rsi == some (.lit 8) &&
    writesWithin wX3.S1 limX1) = true := by
  decide +kernel

theorem wY_ok : (
    keeps wY.S1 [.rbx, .rbp, .r13, .r14, .r15] && foldC wY.S1 (.reg .rax) &&
    loadSym wY.S1.mem 0 72 8 == .reg .r12 && wY.S1.reg .rdi == some (.reg .r12) &&
    wY.S1.reg .rdx == some (.ptr 0 704) && wY.S1.reg .r12 == some (.ptr 0 704) &&
    wY.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_13.sym)) &&
    wY.S1.reg .rsp == some (.ptr 0 32) && writesWithin wY.S1 [(0, 40, 48), (0, 72, 80), (0, 704, 744)] &&
    wY.S1.regions == [2400]) = true := by
  decide +kernel

theorem wZ_ok : (
    keeps wZ.S0 [.rbx, .rbp, .rdi, .rsi, .rdx, .r12, .r13, .r14, .r15] && wZ.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym wZ.S0.mem 0 24 8 == .retAddr && writesWithin wZ.S0 [(0, 24, 32)] && wZ.S0.regions == [2400]) = true := by
  decide +kernel

theorem wX0_d : (divState .W64 .rdi wX0.S1).isSome = true := by decide +kernel
theorem wX1_d : (divState .W64 .rdi wX1.S1).isSome = true := by decide +kernel
theorem wX2_d : (divState .W64 .rdi wX2.S1).isSome = true := by decide +kernel
theorem lX0 : leafState (run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 979 S0) 1 S0 = wX0.S1 := by rw [wX0]; rfl
theorem lX1 : leafState (run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1024 SX1) 1 S0 = wX1.S1 := by rw [wX1]; rfl
theorem lX2 : leafState (run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 952, 979,
    1023, 1095, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1024 SX2) 1 S0 = wX2.S1 := by rw [wX2]; rfl

end

end X86.Pilot.LeafBalancePW
