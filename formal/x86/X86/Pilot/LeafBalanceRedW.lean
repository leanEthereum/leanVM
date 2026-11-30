module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks of the partials' reduce (1096 to 1146)

Cuts: the standard ones without `.L136` (1119, the literal XOR loop, unrolled), with 1140 (`.L140`, after the partials'
`free`). `wA` (1096: the accumulator zeroed, to the reduce loop's head 1108 or with no task to 1140), `wB` (1108, to the
accumulator's copy), `wC` (1114, to the partial's copy), `wD` (1118: the XOR, to the copy back), `wE` (1132: the loop's
test, to 1108, 1140 or `free`), `wF` (1140, to the messages' copy to 1216). Region 0 is the frame from `B - 32`.
-/

namespace X86.Pilot.LeafBalanceRedW

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The start. -/
def S0 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5

/-- The accumulator (frame 160, region 0 at 192) zeroed. -/
def zeros (S : SState) : Bool := (List.range 24).all fun i => loadSym S.mem 0 (192 + 8 * i) 8 == .lit 0

/-- The partial's copy (frame 864) XORed into the accumulator's (frame 672). -/
def xorOk (S : SState) : Bool := (List.range 24).all fun i =>
  loadSym S.mem 0 (704 + 8 * i) 8 == .bin .xor .W64 (.load 0 (704 + 8 * i) 8) (.load 0 (896 + 8 * i) 8)

def allR : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def csR : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

sym_walk wA := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 987, 1015,
    1023, 1044, 1108, 1140, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1096 S0
sym_walk wB := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 987, 1015,
    1023, 1044, 1108, 1140, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1108 S0
sym_walk wC := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 987, 1015,
    1023, 1044, 1108, 1140, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1114 S0
sym_walk wD := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 987, 1015,
    1023, 1044, 1108, 1140, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1118 S0
sym_walk wE := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 987, 1015,
    1023, 1044, 1108, 1140, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1132 S0
sym_walk wF := run code jumps
    [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787, 806, 872, 911, 987, 1015,
    1023, 1044, 1108, 1140, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385, 1410, 1416, 1441, 1451, 1453,
    1476, 1488, 1695] 1140 S0

theorem wA_S0 : (
    keeps wA.S0 allR && wA.S0.reg .rsp == some (.ptr 0 32) && zeros wA.S0 &&
    writesWithin wA.S0 [(0, 192, 384)] && wA.S0.regions == [2400]) = true := by
  decide +kernel

theorem wA_S2 : (
    keeps wA.S2 [.rbp, .r13, .r14] && wA.S2.reg .rbx == some (.bin .add .W64 (.load 0 40 8) (.reg .rbx)) &&
    wA.S2.reg .r12 == some (.load 0 40 8) && wA.S2.reg .r15 == some (.reg .r12) &&
    wA.S2.reg .rsp == some (.ptr 0 32) && zeros wA.S2 && writesWithin wA.S2 [(0, 192, 384)] &&
    wA.S2.regions == [2400]) = true := by
  decide +kernel

theorem wB_ok : (
    keeps wB.S0 csR && wB.S0.reg .rdx == some (.lit 192) && wB.S0.reg .rsi == some (.reg .r14) &&
    wB.S0.reg .rdi == some (.reg .r15) && wB.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym wB.S0.mem 0 24 8 == .retAddr && writesWithin wB.S0 [(0, 24, 32)] && wB.S0.regions == [2400]) = true := by
  decide +kernel

theorem wC_ok : (
    keeps wC.S0 csR && wC.S0.reg .rdx == some (.lit 192) && wC.S0.reg .rsi == some (.reg .r12) &&
    wC.S0.reg .rdi == some (.reg .r13) && wC.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym wC.S0.mem 0 24 8 == .retAddr && writesWithin wC.S0 [(0, 24, 32)] && wC.S0.regions == [2400]) = true := by
  decide +kernel

theorem wD_ok : (
    keeps wD.S0 [.rbx, .rbp, .r13, .r14, .r15] && wD.S0.reg .rdx == some (.lit 192) &&
    wD.S0.reg .rsi == some (.reg .r15) && wD.S0.reg .rdi == some (.reg .r14) &&
    wD.S0.reg .rsp == some (.ptr 0 24) && loadSym wD.S0.mem 0 24 8 == .retAddr &&
    writesWithin wD.S0 [(0, 24, 32), (0, 704, 896)] && wD.S0.regions == [2400] &&
    wD.S0.reg .r12 == some (.bin .add .W64 (.lit 192) (.reg .r12)) && xorOk wD.S0) = true := by
  decide +kernel

theorem wE_ok : (
    keeps wE.S0 allR && wE.S0.reg .rsp == some (.ptr 0 32) && writesWithin wE.S0 [] &&
    wE.S0.regions == [2400] && keeps wE.S1 allR && wE.S1.reg .rsp == some (.ptr 0 32) &&
    writesWithin wE.S1 [] && wE.S1.regions == [2400] && keeps wE.S2 csR &&
    wE.S2.reg .rdi == some (.load 0 40 8) && wE.S2.reg .rsp == some (.ptr 0 24) &&
    loadSym wE.S2.mem 0 24 8 == .retAddr && writesWithin wE.S2 [(0, 24, 32)] && wE.S2.regions == [2400]) = true := by
  decide +kernel

theorem wF_ok : (
    keeps wF.S0 csR && wF.S0.reg .rdx == some (.lit 192) && wF.S0.reg .rsi == some (.reg .r14) &&
    wF.S0.reg .rdi == some (.ptr 0 1248) && wF.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym wF.S0.mem 0 24 8 == .retAddr && writesWithin wF.S0 [(0, 24, 32)] && wF.S0.regions == [2400]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceRedW
