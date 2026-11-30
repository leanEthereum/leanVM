module

public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0XCopy2
public import X86.Pilot.NewCall0XW1367
public meta import X86.Code.F.New_call
public meta import X86.Sym
public meta import X86.Pilot.NewCall0XW1367

/-!
# `New_call`'s top codeword's test (1442)

The generated `w1442` aliases R13 (frame 1247) as its own region; `w1442x` starts from R13 a frame pointer. Leaf 0
(the tag zero): the hints' streams dropped (back at 1180). Leaf 1: the layers' array (the layer signatures' addresses
at 1248 and 1320, the bottom digits at 1256 from 800, RBX, 1024 and 976, the top digits at 1328 from 2257), RAX and
RCX zero, at 1482.
-/

namespace X86.Pilot.NewCall0XW1442

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase X86.Pilot.NewCall0XCopy2 X86.Pilot.NewCall0XW1367

@[expose] public section

def S1442 : SState := (init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1442x := run code jumps NewCall0XW1367.cuts 1442 S1442

theorem w1442x_ok0 : (keeps w1442x.S0 [.r12] && w1442x.S0.reg .rbx == some (.load 0 200 8) &&
    w1442x.S0.reg .rsi == some (.load 0 208 8) && w1442x.S0.reg .rdi == some (.load 0 200 8) &&
    w1442x.S0.reg .rsp == some (.ptr 0 8) && w1442x.S0.reg .rbp == some (.lit 1) &&
    w1442x.S0.reg .r13 == some (.ptr 0 1247) && loadSym w1442x.S0.mem 0 8 8 == .retAddr &&
    writesWithin w1442x.S0 [(0, 8, 16)] && w1442x.S0.regions == [3392]) = true := by
  decide +kernel

theorem w1442x_ok1 : (keeps w1442x.S1 [.r12] && w1442x.S1.reg .rax == some (.lit 0) &&
    w1442x.S1.reg .rcx == some (.lit 0) && w1442x.S1.reg .rsp == some (.ptr 0 16) &&
    w1442x.S1.reg .rbp == some (.lit 1) && w1442x.S1.reg .r13 == some (.ptr 0 1247) &&
    loadSym w1442x.S1.mem 0 1248 8 == .load 0 104 8 && loadSym w1442x.S1.mem 0 1320 8 == .load 0 80 8 &&
    copyY w1442x.S1.mem 0 1256 0 800 7 && wrN w1442x.S1 0 1263 8 (.reg .rbx) &&
    copyY w1442x.S1.mem 0 1271 0 1024 16 && copyY w1442x.S1.mem 0 1287 0 976 27 &&
    copyY w1442x.S1.mem 0 1328 0 2257 58 &&
    writesWithin w1442x.S1 [(0, 224, 251), (0, 336, 352), (0, 1248, 1314), (0, 1320, 1386)] &&
    w1442x.S1.regions == [3392]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0XW1442
