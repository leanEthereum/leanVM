module

public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0SCopy
public import X86.Pilot.NewCall0SLeaf
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`'s walks after `H_msg`'s calls, one per call

The generated walk from 565 aliases the output's slot `320 + 32 j` as a region of its own, inside the frame. These
start from a known call `j` instead (RBX `32 j`, R15 `32 j + 32`, RBP `j + 1`): `w565a` (the first call: its output
stored at 320, back to the loop), `w565b` (the second: its output at 352, the digest copied to 464, FORS's leaves
built at 1216 and the index at 248 and 576, then the leaves' copy to 584 by `memcpy`).
-/

namespace X86.Pilot.NewCall0SW565

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase X86.Pilot.NewCall0SCopy X86.Pilot.NewCall0SLeaf

@[expose] public section

/-- After the first call. -/
def S565a : SState := (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.rbx, .lit 0), (.r15, .lit 32),
    (.rbp, .lit 1), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w565a := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 565 S565a

theorem w565a_ok : (keeps w565a.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w565a.S0.reg .rbx == some (.lit 32) && w565a.S0.reg .r14 == some (.lit 1) &&
    w565a.S0.reg .r12 == some (.ptr 0 1232) && w565a.S0.reg .r13 == some (.ptr 0 912) &&
    w565a.S0.reg .rsp == some (.ptr 0 16) && writesWithin w565a.S0 [(0, 336, 368)] && w565a.S0.regions == [3392] &&
    copyY w565a.S0.mem 0 336 0 272 32) = true := by
  decide +kernel

/-- After the second call. -/
def S565b : SState := (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.rbx, .lit 32), (.r15, .lit 64),
    (.rbp, .lit 2), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w565b := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 565 S565b

theorem w565b_ok : (w565b.S0.reg .rbp == some (.load 0 72 8) && w565b.S0.reg .r12 == some (.ptr 0 1232) &&
    w565b.S0.reg .r13 == some (.ptr 0 912) && w565b.S0.reg .r15 == some (.ptr 0 272) &&
    w565b.S0.reg .rsp == some (.ptr 0 8) && w565b.S0.reg .rdi == some (.ptr 0 600) &&
    w565b.S0.reg .rsi == some (.ptr 0 1232) && w565b.S0.reg .rdx == some (.lit 192) &&
    loadSym w565b.S0.mem 0 8 8 == .retAddr &&
    writesWithin w565b.S0 [(0, 8, 16), (0, 48, 56), (0, 96, 104), (0, 264, 272), (0, 336, 400), (0, 480, 544),
      (0, 592, 600), (0, 1232, 1424)] && w565b.S0.regions == [3392] &&
    copyY w565b.S0.mem 0 480 0 336 32 && copyY w565b.S0.mem 0 512 0 272 32 &&
    loadSym w565b.S0.mem 0 96 8 == .bin .add .W64 (.load 0 72 8) (.lit 64) && loadSym w565b.S0.mem 0 48 8 == zb 1 272 &&
    loadSym w565b.S0.mem 0 264 8 == idxE && loadSym w565b.S0.mem 0 592 8 == idxE) = true := by
  decide +kernel

theorem w565b_lv : ∀ c < 24, horner (loadSym w565b.S0.mem 0 (1232 + 8 * c) 8) = some (lbits c) := by decide +kernel

end

end X86.Pilot.NewCall0SW565
