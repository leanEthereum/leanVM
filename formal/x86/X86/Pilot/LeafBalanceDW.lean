module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks of the levels' drop with no layer left (`.L…_94`, 1410)

Walk `wD t` runs tree `t`'s turn of the drop loop from 1410 with R14 the literal `t` (its levels' header at frame
`1728 + 24 t`): an empty vector's elements are not visited (the turn to 1416 is refuted by its length, zero), its
block freed (`free`, back at 1429) or not, then the next turn or, after the third, the claims' empty vector at frame
1408 and the boundary's cut (1441). Walk `wE t` goes on from 1429. Region 0 is the frame from `B - 32`.
-/

namespace X86.Pilot.LeafBalanceDW

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The start: the frame, R14 the tree. -/
def SD (t : Nat) : SState := (init [2400] [(.rsp, .ptr 0 32), (.r14, .lit t)]).withAlign 0 5

sym_walk wD0 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1410 (SD 0)
sym_walk wD1 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1410 (SD 1)
sym_walk wD2 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1410 (SD 2)
sym_walk wE0 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1429 (SD 0)
sym_walk wE1 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1429 (SD 1)
sym_walk wE2 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1429 (SD 2)

theorem wD0_ok : (keeps wD0.S0 [.rbx, .rbp, .r13] && wD0.S0.reg .rsp == some (.ptr 0 32) &&
    wD0.S0.reg .r14 == some (.lit 1) && writesWithin wD0.S0 [] && wD0.S0.regions == [2400] &&
    keeps wD0.S1 [.rbx, .rbp, .r13] && wD0.S1.reg .rsp == some (.ptr 0 24) &&
    wD0.S1.reg .r14 == some (.lit 0) && wD0.S1.reg .rdi == some (.load 0 1768 8) &&
    loadSym wD0.S1.mem 0 24 8 == .retAddr && writesWithin wD0.S1 [(0, 24, 32)] && wD0.S1.regions == [2400]) = true := by
  decide +kernel

theorem wD1_ok : (keeps wD1.S0 [.rbx, .rbp, .r13] && wD1.S0.reg .rsp == some (.ptr 0 32) &&
    wD1.S0.reg .r14 == some (.lit 2) && writesWithin wD1.S0 [] && wD1.S0.regions == [2400] &&
    keeps wD1.S1 [.rbx, .rbp, .r13] && wD1.S1.reg .rsp == some (.ptr 0 24) &&
    wD1.S1.reg .r14 == some (.lit 1) && wD1.S1.reg .rdi == some (.load 0 1792 8) &&
    loadSym wD1.S1.mem 0 24 8 == .retAddr && writesWithin wD1.S1 [(0, 24, 32)] && wD1.S1.regions == [2400]) = true := by
  decide +kernel

theorem wD2_ok : (keeps wD2.S0 [.rbx, .rbp, .r13] && wD2.S0.reg .rsp == some (.ptr 0 32) &&
    wD2.S0.reg .rax == some (.lit 0) && wD2.S0.reg .rdx == some (.lit 0) && wD2.S0.reg .r12 == some (.lit 8) &&
    loadSym wD2.S0.mem 0 1440 8 == .lit 0 && loadSym wD2.S0.mem 0 1448 8 == .lit 8 &&
    loadSym wD2.S0.mem 0 1456 8 == .lit 0 && writesWithin wD2.S0 [(0, 1440, 1464)] && wD2.S0.regions == [2400] &&
    keeps wD2.S1 [.rbx, .rbp, .r13] && wD2.S1.reg .rsp == some (.ptr 0 24) &&
    wD2.S1.reg .r14 == some (.lit 2) && wD2.S1.reg .rdi == some (.load 0 1816 8) &&
    loadSym wD2.S1.mem 0 24 8 == .retAddr && writesWithin wD2.S1 [(0, 24, 32)] && wD2.S1.regions == [2400]) = true := by
  decide +kernel

theorem wE0_ok : (keeps wE0.S0 [.rbx, .rbp, .r13] && wE0.S0.reg .rsp == some (.ptr 0 32) &&
    wE0.S0.reg .r14 == some (.lit 1) && writesWithin wE0.S0 [] && wE0.S0.regions == [2400]) = true := by
  decide +kernel

theorem wE1_ok : (keeps wE1.S0 [.rbx, .rbp, .r13] && wE1.S0.reg .rsp == some (.ptr 0 32) &&
    wE1.S0.reg .r14 == some (.lit 2) && writesWithin wE1.S0 [] && wE1.S0.regions == [2400]) = true := by
  decide +kernel

theorem wE2_ok : (keeps wE2.S0 [.rbx, .rbp, .r13] && wE2.S0.reg .rsp == some (.ptr 0 32) &&
    wE2.S0.reg .rax == some (.lit 0) && wE2.S0.reg .rdx == some (.lit 0) && wE2.S0.reg .r12 == some (.lit 8) &&
    loadSym wE2.S0.mem 0 1440 8 == .lit 0 && loadSym wE2.S0.mem 0 1448 8 == .lit 8 &&
    loadSym wE2.S0.mem 0 1456 8 == .lit 0 && writesWithin wE2.S0 [(0, 1440, 1464)] &&
    wE2.S0.regions == [2400]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceDW
