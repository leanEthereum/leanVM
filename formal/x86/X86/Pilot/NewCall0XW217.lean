module

public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0XCopy2
public import X86.Pilot.NewCall0XW1367
public meta import X86.Code.F.New_call
public meta import X86.Sym
public meta import X86.Pilot.NewCall0XW1367

/-!
# `New_call`'s bottom codeword's test (217)

`w217x` (1169 a cut): leaf 0 (the tag zero) at 1169, no writes. Leaf 1: the tag at 96, the digits at 272 and 912, the
tuple's fields at 80, 88, 104, 152, then `memcpy` of the chain values to 1232. `w1169`: the hints' streams dropped (back
at 1180).
-/

namespace X86.Pilot.NewCall0XW217

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase X86.Pilot.NewCall0XCopy2

@[expose] public section

def S217x : SState := (init [3392] [(.r12, .ptr 0 1232), (.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w217x := run code jumps (1169 :: NewCall0XW1367.cuts) 217 S217x

theorem w217x_ok0 : (w217x.S0.reg .r12 == some (.ptr 0 1232) && w217x.S0.reg .rsp == some (.ptr 0 16) &&
    w217x.S0.mem == [] && w217x.S0.regions == [3392]) = true := by
  decide +kernel

def S1169 : SState := (init [3392] [(.r12, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1169 := run code jumps NewCall0XW1367.cuts 1169 S1169

theorem w1169_ok : (w1169.S0.reg .rbx == some (.load 0 200 8) && w1169.S0.reg .rsi == some (.load 0 208 8) &&
    w1169.S0.reg .rdi == some (.load 0 200 8) && w1169.S0.reg .rbp == some (.lit 1) &&
    w1169.S0.reg .rsp == some (.ptr 0 8) && w1169.S0.reg .r12 == some (.ptr 0 1232) &&
    w1169.S0.reg .r13 == some (.ptr 0 1247) && loadSym w1169.S0.mem 0 8 8 == .retAddr &&
    writesWithin w1169.S0 [(0, 8, 16)] && w1169.S0.regions == [3392]) = true := by
  decide +kernel

theorem w217x_ok1 : (w217x.S1.reg .rbx == some (.ptr 0 192) && w217x.S1.reg .rdx == some (.lit 928) &&
    w217x.S1.reg .rsi == some (.bin .add .W64 (.reg .r14) (.lit 320)) && w217x.S1.reg .rdi == some (.ptr 0 1232) &&
    w217x.S1.reg .rsp == some (.ptr 0 8) && w217x.S1.reg .r12 == some (.ptr 0 1232) &&
    loadSym w217x.S1.mem 0 8 8 == .retAddr &&
    loadSym w217x.S1.mem 0 80 8 == .bin .add .W64 (.reg .r14) (.lit 1264) &&
    loadSym w217x.S1.mem 0 104 8 == .bin .add .W64 (.reg .r14) (.lit 64) &&
    loadSym w217x.S1.mem 0 88 8 == .reg .r15 && loadSym w217x.S1.mem 0 152 8 == .reg .r13 &&
    copyY w217x.S1.mem 0 272 0 1233 58 && copyY w217x.S1.mem 0 912 0 1233 58 && copyY w217x.S1.mem 0 96 0 1232 1 &&
    writesWithin w217x.S1 [(0, 8, 16), (0, 80, 112), (0, 152, 160), (0, 272, 330), (0, 912, 970)] &&
    w217x.S1.regions == [3392]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0XW217
