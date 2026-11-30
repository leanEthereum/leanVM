module

public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0XCopy
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`'s layers' head (1482) at each layer

`w1482a`, `w1482b`: the walk from directive 1482 with RAX the layer (0, 1) and R13 the layers' array at frame 1247,
so the layer's entry is read in the frame (the generated `w1482` aliases it as two overlapping regions). Leaf 0 (the
array's end, a null signature pointer) at 1628; leaf 1 at 1496, the layer's digits copied to 2256.
-/

namespace X86.Pilot.NewCall0XW1482

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- The start at layer 0. -/
def S1482a : SState := (init [3392] [(.rax, .lit 0), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1482a := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 1482 S1482a

theorem w1482a_ok : (keeps w1482a.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w1482a.S1.reg .r13 == some (.ptr 0 1247) && w1482a.S1.reg .rbx == some (.ptr 0 192) &&
    w1482a.S1.reg .rsp == some (.ptr 0 16) && w1482a.S1.reg .r14 == some (.load 0 1248 8) &&
    w1482a.S1.reg .r15 == some (.lit 0) && loadSym w1482a.S1.mem 0 40 8 == .reg .rcx &&
    writesWithin w1482a.S1 [(0, 40, 48), (0, 2256, 2314)] && w1482a.S1.regions == [3392] &&
    NewCall0XCopy.copyX w1482a.S1.mem 0 2256 0 1256 58 && findWrite 0 40 w1482a.S1.mem == some (.reg .rcx, 0)) =
    true := by
  decide +kernel

/-- The start at layer 1. -/
def S1482b : SState := (init [3392] [(.rax, .lit 1), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1482b := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 1482 S1482b

theorem w1482b_ok : (keeps w1482b.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w1482b.S1.reg .r13 == some (.ptr 0 1247) && w1482b.S1.reg .rbx == some (.ptr 0 192) &&
    w1482b.S1.reg .rsp == some (.ptr 0 16) && w1482b.S1.reg .r14 == some (.load 0 1320 8) &&
    w1482b.S1.reg .r15 == some (.lit 0) && loadSym w1482b.S1.mem 0 40 8 == .reg .rcx &&
    writesWithin w1482b.S1 [(0, 40, 48), (0, 2256, 2314)] && w1482b.S1.regions == [3392] &&
    NewCall0XCopy.copyX w1482b.S1.mem 0 2256 0 1328 58 && findWrite 0 40 w1482b.S1.mem == some (.reg .rcx, 0)) =
    true := by
  decide +kernel

end

end X86.Pilot.NewCall0XW1482
