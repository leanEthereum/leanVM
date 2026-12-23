module

public import ProverAsm.Bus.X64.Balance.Shapes.Cuts
public import ProverAsm.Bus.X64.Balance.LeafChk
public import ProverAsm.Bus.X64.Balance.Groups.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Shapes.Cuts
public meta import ProverAsm.Bus.X64.Balance.LeafChk
public meta import ProverAsm.Bus.X64.Balance.Groups.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s shapes: the walks

The walk from each cut of the shapes to the cuts it reaches (`cutsB`), and what their leaves are (`walkB`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

sym_walk w1584 := run code jumpTargets cutsB c1584.i c1584.S
sym_walk w1587 := run code jumpTargets cutsB c1587.i c1587.S
sym_walk w1595 := run code jumpTargets cutsB c1595.i c1595.S
sym_walk w1596 := run code jumpTargets cutsB c1596.i c1596.S
sym_walk w1598 := run code jumpTargets cutsB c1598.i c1598.S
sym_walk w1605 := run code jumpTargets cutsB c1605.i c1605.S
sym_walk w1608 := run code jumpTargets cutsB c1608.i c1608.S
sym_walk w1620 := run code jumpTargets cutsB c1620.i c1620.S
sym_walk w1621 := run code jumpTargets cutsB c1621.i c1621.S
sym_walk w1625 := run code jumpTargets cutsB c1625.i c1625.S
sym_walk w1654 := run code jumpTargets cutsB c1654.i c1654.S
sym_walk w1659 := run code jumpTargets cutsB c1659.i c1659.S
sym_walk w1660 := run code jumpTargets cutsB c1660.i c1660.S
sym_walk w1707 := run code jumpTargets cutsB c1707.i c1707.S
sym_walk w1708 := run code jumpTargets cutsB c1708.i c1708.S
sym_walk w1714 := run code jumpTargets cutsB c1714.i c1714.S
sym_walk w1720 := run code jumpTargets cutsB c1720.i c1720.S
sym_walk w1732 := run code jumpTargets cutsB c1732.i c1732.S
sym_walk w1739 := run code jumpTargets cutsB c1739.i c1739.S
sym_walk w1776 := run code jumpTargets cutsB c1776.i c1776.S
sym_walk w1777 := run code jumpTargets cutsB c1777.i c1777.S

theorem w1584_ok : (run code jumpTargets cutsB c1584.i c1584.S).all (walkB c1584
    [.edge c2280 7 (some [(31, .lit 8), (32, .lit 8), (33, .ptr 0 1400), (34, .ptr 0 1144), (1080, .lit 0), (1084,
      .lit 8), (1102, .lit 0), (1103, .lit 8), (1104, .lit 0), (1142, .lit 0), (1174, .lit 8), (1175, .lit 8),
      (1176, .lit 8), (1177, .lit 8), (1178, .lit 0), (1179, .lit 0), (1180, .lit 0)]) (some [⟨0, 1544, 1, .lit 2⟩,
      ⟨0, 1496, 1, .lit 2⟩, ⟨0, 1448, 8, .lit 0⟩, ⟨0, 1440, 8, .lit 0⟩, ⟨0, 1432, 8, .lit 0⟩, ⟨0, 1424, 8, .lit 8⟩,
      ⟨0, 1416, 8, .lit 8⟩, ⟨0, 1408, 8, .lit 8⟩, ⟨0, 1400, 8, .lit 8⟩, ⟨0, 840, 8, .lit 0⟩, ⟨0, 832, 8, .lit 8⟩,
      ⟨0, 824, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8, .lit 8⟩, ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩,
      ⟨0, 120, 8, .lit 0⟩, ⟨0, 192, 8, .lit 8⟩, ⟨0, 648, 8, .lit 0⟩, ⟨0, 680, 8, .lit 8⟩]),
    .edge c1587 7 (some [(100, .var 32), (32, .var 33)]) (some [])]) = true := by
  rw [w1584]; decide +kernel

theorem w1587_ok : (run code jumpTargets cutsB c1587.i c1587.S).all (walkB c1587
    [.edge c1584 7 (some [(31, .bin .add .W64 (.lit 18446744073709551528) (.var 31)), (32, .ptr 7 88), (33,
      .var 32)]) (some []),
    .edge c1595 7 (some [(31, .load 7 40 8), (32, .lit 64), (33, .ptr 7 88), (34, .var 32), (35,
      .load 7 48 8)]) (some [])]) = true := by
  rw [w1587]; decide +kernel

theorem w1595_ok : (run code jumpTargets cutsB c1595.i c1595.S).all (walkB c1595
    [.callTo
      { B := c1596, p := 7, res := [(.rax, 31)], σ := some [(32, .var 31)], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 32)] }]) = true := by
  rw [w1595]; decide +kernel

theorem w1596_ok : (run code jumpTargets cutsB c1596.i c1596.S).all (walkB c1596
    [.stop,
    .edge c1598 7 (some [(101, .var 31), (31, .var 32), (32, .var 33), (33, .var 34), (34, .var 35)]) (some [])]) = true := by
  rw [w1596]; decide +kernel

theorem w1598_ok : (run code jumpTargets cutsB c1598.i c1598.S).all (walkB c1598
    [.edge c1605 7 (some [(31, .ptr 7 0), (32, .lit 1), (33, .var 32), (34, .var 33), (35,
      .lit 18446744073709551615), (1034, .lit 4), (1035, .ptr 7 0)]) (some [⟨0, 296, 8, .lit 1⟩, ⟨0, 288, 8,
      .ptr 7 0⟩, ⟨0, 280, 8, .lit 4⟩, ⟨7, 8, 8, .var 34⟩, ⟨7, 0, 8, .var 31⟩])]) = true := by
  rw [w1598]; decide +kernel

theorem w1605_ok : (run code jumpTargets cutsB c1605.i c1605.S).all (walkB c1605
    [.edge c1776 7 (some [(31, .var 32), (33, .var 1035), (34, .var 35), (1080, .var 1034), (1084,
      .var 1035)]) (some [⟨0, 680, 8, .var 1035⟩, ⟨0, 648, 8, .var 1034⟩]),
    .edge c1707 7 (some [(31, .var 32), (33, .var 1035), (34, .var 35), (1080, .var 1034), (1084,
      .var 1035)]) (some [⟨0, 680, 8, .var 1035⟩, ⟨0, 648, 8, .var 1034⟩]),
    .edge c2280 7 (some [(31,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.bin .mul .W64 (.var 32) (.lit 2))) (.lit 8))),
      (32, .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 32) (.lit 4))), (33, .ptr 0 1400), (34, .ptr 0 1144),
      (1080, .var 1034), (1084, .var 1035), (1102, .lit 0), (1103, .lit 8), (1104, .var 32), (1142, .lit 0), (1174,
      .var 1035), (1175, .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 32) (.lit 4))), (1176, .lit 8), (1177,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.bin .mul .W64 (.var 32) (.lit 2))) (.lit 8))),
      (1178, .lit 0), (1179, .var 32), (1180, .lit 0)]) (some [⟨0, 1544, 1, .lit 2⟩, ⟨0, 1496, 1, .lit 2⟩, ⟨0,
      1448, 8, .lit 0⟩, ⟨0, 1440, 8, .var 32⟩, ⟨0, 1432, 8, .lit 0⟩, ⟨0, 1424, 8,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.bin .mul .W64 (.var 32) (.lit 2))) (.lit 8))⟩,
      ⟨0, 1416, 8, .lit 8⟩, ⟨0, 1408, 8, .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 32) (.lit 4))⟩, ⟨0, 1400,
      8, .var 1035⟩, ⟨0, 840, 8, .var 32⟩, ⟨0, 832, 8, .lit 8⟩, ⟨0, 824, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0,
      1152, 8, .lit 8⟩, ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 120, 8, .var 32⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 32) (.lit 4))⟩, ⟨0, 680, 8, .var 1035⟩, ⟨0, 648, 8,
      .var 1034⟩]),
    .edge c3965 7 (some [(31, .lit 88)]) (some [⟨0, 152, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8, .lit 8⟩,
      ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 120, 8, .var 32⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 32) (.lit 4))⟩, ⟨0, 680, 8, .var 1035⟩, ⟨0, 648, 8,
      .var 1034⟩]),
    .edge c1817 7 (some [(31, .var 1083), (41, .lit 0), (1084, .var 1035), (1006, .lit 8), (1014, .var 32), (1018,
      .lit 0), (1023, .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 32) (.lit 4))), (1080, .var 1034), (1084,
      .var 1035), (1142, .lit 0), (1143, .lit 8), (108, .bin .add .W64 (.var 1035) (.lit 0))]) (some [⟨0, 152, 8,
      .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8, .lit 8⟩, ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 120, 8,
      .var 32⟩, ⟨0, 192, 8, .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 32) (.lit 4))⟩, ⟨0, 680, 8,
      .var 1035⟩, ⟨0, 648, 8, .var 1034⟩]),
    .edge c1654 7 (some [(31,
      .bin .add .W64 (.bin .mul .W64 (.var 32) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 32) (.lit 8)) (.lit 2))),
      (1014, .var 32), (1023, .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 32) (.lit 4))), (1080, .var 1034),
      (1084, .var 1035)]) (some [⟨0, 120, 8, .var 32⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 32) (.lit 4))⟩, ⟨0, 680, 8, .var 1035⟩, ⟨0, 648, 8,
      .var 1034⟩]),
    .edge c1608 7 (some [(100, .var 33), (33, .var 34), (34, .var 35)]) (some [])]) = true := by
  rw [w1605]; decide +kernel

theorem w1608_ok : (run code jumpTargets cutsB c1608.i c1608.S).all (walkB c1608
    [.edge c1605 7 (some [(33, .ptr 7 88), (34, .var 33), (35, .var 34)]) (some []),
    .edge c1625 7 (some [(40, .var 31), (31, .var 32), (41, .bin .shl .W64 (.var 32) (.lit 4)), (32, .load 7 40 8),
      (33, .ptr 7 88), (34, .var 33), (35, .var 34), (36, .load 7 48 8), (102,
      .bin .add .W64 (.var 31) (.bin .shl .W64 (.var 32) (.lit 4)))]) (some []),
    .edge c1620 7 (some [(31, .var 32), (32, .lit 8), (33, .lit 1), (34, .var 32), (35, .ptr 0 280), (36,
      .load 7 40 8), (37, .lit 16), (38, .ptr 7 88), (39, .var 33), (40, .var 34), (41, .load 7 48 8)]) (some [])]) = true := by
  rw [w1608]; decide +kernel

theorem w1620_ok : (run code jumpTargets cutsB c1620.i c1620.S).all (walkB c1620
    [.callTo
      { B := c1621, p := 7, res := [], resM := [(0, 280, 1034), (0, 288, 1035)], clim := [(0, 280, 296)],
        σ := some [(32, .var 36), (33, .var 38), (34, .var 39), (35, .var 40), (36, .var 41)],
        ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 35), (.rsi, .var 34), (.rdx, .var 33),
        (.rcx, .var 32), (.r8, .var 37)] }]) = true := by
  rw [w1620]; decide +kernel

theorem w1621_ok : (run code jumpTargets cutsB c1621.i c1621.S).all (walkB c1621
    [.edge c1625 7 (some [(40, .var 1035), (41, .bin .shl .W64 (.var 31) (.lit 4)), (102,
      .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 31) (.lit 4)))]) (some [])]) = true := by
  rw [w1621]; decide +kernel

theorem w1625_ok : (run code jumpTargets cutsB c1625.i c1625.S).all (walkB c1625
    [.edge c1605 7 (some [(31, .var 40), (32, .bin .add .W64 (.var 31) (.lit 1)), (35,
      .bin .add .W64 (.var 35) (.lit 1))]) (some [⟨0, 296, 8, .bin .add .W64 (.var 31) (.lit 1)⟩, ⟨7, 8, 8,
      .var 36⟩, ⟨7, 0, 8, .var 32⟩])]) = true := by
  rw [w1625]; decide +kernel

theorem w1654_ok : (run code jumpTargets cutsB c1654.i c1654.S).all (walkB c1654
    [.edge c1659 7 (some [(31, .lit 8), (32, .lit 8), (33, .var 31), (34, .var 31)]) (some [])]) = true := by
  rw [w1654]; decide +kernel

theorem w1659_ok : (run code jumpTargets cutsB c1659.i c1659.S).all (walkB c1659
    [.callTo
      { B := c1660, p := 7, res := [(.rax, 31)], σ := some [(32, .var 31), (33, .var 34)], ws := some [⟨0, 0, 8,
        .retAddr⟩], args := [(.rdi, .var 33), (.rsi, .var 32)] }]) = true := by
  rw [w1659]; decide +kernel

theorem w1660_ok : (run code jumpTargets cutsB c1660.i c1660.S).all (walkB c1660
    [.edge c2280 7 (some [(31,
      .bin .add .W64 (.var 31) (.bin .mul .W64 (.bin .add .W64 (.var 1014) (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))),
      (32, .var 1023), (33, .ptr 0 1400), (34, .ptr 0 1144), (1102, .var 1014), (1103, .var 31), (1104, .var 1014),
      (1142, .var 1014), (1174, .var 1084), (1175, .var 1023), (1176, .var 31), (1177,
      .bin .add .W64 (.var 31) (.bin .mul .W64 (.bin .add .W64 (.var 1014) (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))),
      (1178, .lit 0), (1179, .var 1014), (1180, .lit 0)]) (some [⟨0, 1544, 1, .lit 2⟩, ⟨0, 1496, 1, .lit 2⟩, ⟨0,
      1448, 8, .lit 0⟩, ⟨0, 1440, 8, .var 1014⟩, ⟨0, 1432, 8, .lit 0⟩, ⟨0, 1424, 8,
      .bin .add .W64 (.var 31) (.bin .mul .W64 (.bin .add .W64 (.var 1014) (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))⟩,
      ⟨0, 1416, 8, .var 31⟩, ⟨0, 1408, 8, .var 1023⟩, ⟨0, 1400, 8, .var 1084⟩, ⟨0, 840, 8, .var 1014⟩, ⟨0, 832, 8,
      .var 31⟩, ⟨0, 824, 8, .var 1014⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8, .var 31⟩, ⟨0, 1144, 8, .var 1014⟩, ⟨0,
      56, 8, .var 31⟩]),
    .edge c3965 7 (some [(31, .lit 88)]) (some [⟨0, 152, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8, .var 31⟩,
      ⟨0, 1144, 8, .var 1014⟩, ⟨0, 56, 8, .var 31⟩]),
    .edge c1817 7 (some [(31, .var 1083), (41, .lit 0), (1006, .var 31), (1018, .lit 0), (1142, .var 1014), (1143,
      .var 31), (108, .bin .add .W64 (.var 1084) (.lit 0))]) (some [⟨0, 152, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0,
      1152, 8, .var 31⟩, ⟨0, 1144, 8, .var 1014⟩, ⟨0, 56, 8, .var 31⟩]),
    .stop]) = true := by
  rw [w1660]; decide +kernel

theorem w1707_ok : (run code jumpTargets cutsB c1707.i c1707.S).all (walkB c1707
    [.callTo
      { B := c1708, p := 7, res := [], σ := some [(32, .var 34)], ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi,
        .var 33), (.rsi, .var 32)] }]) = true := by
  rw [w1707]; decide +kernel

theorem w1708_ok : (run code jumpTargets cutsB c1708.i c1708.S).all (walkB c1708
    [.edge c1720 7 (some [(103, .bin .sub .W64 (.bin .add .W64 (.lit 32) (.var 1084)) (.lit 32)), (1014,
      .lit 1)]) (some [⟨0, 120, 8, .lit 1⟩])]) = true := by
  rw [w1708]; decide +kernel

theorem w1714_ok : (run code jumpTargets cutsB c1714.i c1714.S).all (walkB c1714
    [.edge c1654 7 (some [(31,
      .bin .add .W64 (.bin .mul .W64 (.var 32) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 32) (.lit 8)) (.lit 2))),
      (1014, .var 32), (1023, .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 32) (.lit 4)))]) (some [⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 32) (.lit 4))⟩, ⟨0, 120, 8, .var 32⟩]),
    .edge c2280 7 (some [(31,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.bin .mul .W64 (.var 32) (.lit 2))) (.lit 8))),
      (32, .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 32) (.lit 4))), (33, .ptr 0 1400), (34, .ptr 0 1144),
      (1102, .lit 0), (1103, .lit 8), (1104, .var 32), (1142, .lit 0), (1174, .var 1084), (1175,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 32) (.lit 4))), (1176, .lit 8), (1177,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.bin .mul .W64 (.var 32) (.lit 2))) (.lit 8))),
      (1178, .lit 0), (1179, .var 32), (1180, .lit 0)]) (some [⟨0, 1544, 1, .lit 2⟩, ⟨0, 1496, 1, .lit 2⟩, ⟨0,
      1448, 8, .lit 0⟩, ⟨0, 1440, 8, .var 32⟩, ⟨0, 1432, 8, .lit 0⟩, ⟨0, 1424, 8,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.bin .mul .W64 (.var 32) (.lit 2))) (.lit 8))⟩,
      ⟨0, 1416, 8, .lit 8⟩, ⟨0, 1408, 8, .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 32) (.lit 4))⟩, ⟨0, 1400,
      8, .var 1084⟩, ⟨0, 840, 8, .var 32⟩, ⟨0, 832, 8, .lit 8⟩, ⟨0, 824, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0,
      1152, 8, .lit 8⟩, ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 32) (.lit 4))⟩, ⟨0, 120, 8, .var 32⟩]),
    .edge c3965 7 (some [(31, .lit 88)]) (some [⟨0, 152, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8, .lit 8⟩,
      ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 32) (.lit 4))⟩, ⟨0, 120, 8, .var 32⟩]),
    .edge c1817 7 (some [(31, .var 1083), (41, .lit 0), (1006, .lit 8), (1014, .var 32), (1018, .lit 0), (1023,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 32) (.lit 4))), (1142, .lit 0), (1143, .lit 8), (108,
      .bin .add .W64 (.var 1084) (.lit 0))]) (some [⟨0, 152, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8,
      .lit 8⟩, ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 32) (.lit 4))⟩, ⟨0, 120, 8, .var 32⟩]),
    .stop,
    .edge c1720 7 (some [(103, .bin .sub .W64 (.bin .add .W64 (.lit 16) (.var 31)) (.lit 32)), (31, .var 32), (32,
      .bin .add .W64 (.lit 18446744073709551615) (.var 34)), (1014, .var 33)]) (some [⟨0, 120, 8, .var 33⟩])]) = true := by
  rw [w1714]; decide +kernel

theorem w1720_ok : (run code jumpTargets cutsB c1720.i c1720.S).all (walkB c1720
    [.edge c1714 7 (some [(31, .ptr 7 32), (32, .var 31), (33, .bin .add .W64 (.var 1014) (.lit 1)), (34,
      .var 32)]) (some []),
    .edge c1714 7 (some [(31, .ptr 7 32), (32, .var 31), (33, .bin .add .W64 (.var 1014) (.lit 1)), (34,
      .var 32)]) (some []),
    .edge c1654 7 (some [(31,
      .bin .add .W64 (.bin .mul .W64 (.var 1014) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 1014) (.lit 8)) (.lit 2))),
      (1023, .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4)))]) (some [⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))⟩]),
    .edge c2280 7 (some [(31,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 1014) (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))),
      (32, .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))), (33, .ptr 0 1400), (34, .ptr 0 1144),
      (1102, .lit 0), (1103, .lit 8), (1104, .var 1014), (1142, .lit 0), (1174, .var 1084), (1175,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))), (1176, .lit 8), (1177,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 1014) (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))),
      (1178, .lit 0), (1179, .var 1014), (1180, .lit 0)]) (some [⟨0, 1544, 1, .lit 2⟩, ⟨0, 1496, 1, .lit 2⟩, ⟨0,
      1448, 8, .lit 0⟩, ⟨0, 1440, 8, .var 1014⟩, ⟨0, 1432, 8, .lit 0⟩, ⟨0, 1424, 8,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 1014) (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))⟩,
      ⟨0, 1416, 8, .lit 8⟩, ⟨0, 1408, 8, .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))⟩, ⟨0,
      1400, 8, .var 1084⟩, ⟨0, 840, 8, .var 1014⟩, ⟨0, 832, 8, .lit 8⟩, ⟨0, 824, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩,
      ⟨0, 1152, 8, .lit 8⟩, ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))⟩]),
    .edge c3965 7 (some [(31, .lit 88)]) (some [⟨0, 152, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8, .lit 8⟩,
      ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))⟩]),
    .edge c1817 7 (some [(31, .var 1083), (41, .lit 0), (1006, .lit 8), (1018, .lit 0), (1023,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))), (1142, .lit 0), (1143, .lit 8), (108,
      .bin .add .W64 (.var 1084) (.lit 0))]) (some [⟨0, 152, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8,
      .lit 8⟩, ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))⟩]),
    .stop,
    .edge c1739 7 (some [(104, .ptr 7 32), (41, .bin .shl .W64 (.var 1014) (.lit 4)), (31, .var 32), (105,
      .bin .sub .W64 (.bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))) (.lit 16)), (105,
      .bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.var 1014) (.lit 4)) (.var 1084)) (.lit 16)), (105,
      .bin .sub .W64 (.bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))) (.lit 16))]) (some [])]) = true := by
  rw [w1720]; decide +kernel

theorem w1732_ok : (run code jumpTargets cutsB c1732.i c1732.S).all (walkB c1732
    [.edge c1654 7 (some [(31,
      .bin .add .W64 (.bin .mul .W64 (.var 1014) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 1014) (.lit 8)) (.lit 2))),
      (1023, .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4)))]) (some [⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))⟩]),
    .edge c2280 7 (some [(31,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 1014) (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))),
      (32, .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))), (33, .ptr 0 1400), (34, .ptr 0 1144),
      (1102, .lit 0), (1103, .lit 8), (1104, .var 1014), (1142, .lit 0), (1174, .var 1084), (1175,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))), (1176, .lit 8), (1177,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 1014) (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))),
      (1178, .lit 0), (1179, .var 1014), (1180, .lit 0)]) (some [⟨0, 1544, 1, .lit 2⟩, ⟨0, 1496, 1, .lit 2⟩, ⟨0,
      1448, 8, .lit 0⟩, ⟨0, 1440, 8, .var 1014⟩, ⟨0, 1432, 8, .lit 0⟩, ⟨0, 1424, 8,
      .bin .add .W64 (.lit 8) (.bin .mul .W64 (.bin .add .W64 (.var 1014) (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))⟩,
      ⟨0, 1416, 8, .lit 8⟩, ⟨0, 1408, 8, .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))⟩, ⟨0,
      1400, 8, .var 1084⟩, ⟨0, 840, 8, .var 1014⟩, ⟨0, 832, 8, .lit 8⟩, ⟨0, 824, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩,
      ⟨0, 1152, 8, .lit 8⟩, ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))⟩]),
    .edge c3965 7 (some [(31, .lit 88)]) (some [⟨0, 152, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8, .lit 8⟩,
      ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))⟩]),
    .edge c1817 7 (some [(31, .var 1083), (41, .lit 0), (1006, .lit 8), (1018, .lit 0), (1023,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))), (1142, .lit 0), (1143, .lit 8), (108,
      .bin .add .W64 (.var 1084) (.lit 0))]) (some [⟨0, 152, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8,
      .lit 8⟩, ⟨0, 1144, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 192, 8,
      .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))⟩]),
    .stop,
    .edge c1739 7 (some [(104, .bin .add .W64 (.lit 16) (.var 31)), (41, .bin .shl .W64 (.var 1014) (.lit 4)), (31,
      .bin .sub .W64 (.var 32) (.lit 1)), (105,
      .bin .sub .W64 (.bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))) (.lit 16)), (105,
      .bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.var 1014) (.lit 4)) (.var 1084)) (.lit 16)), (105,
      .bin .sub .W64 (.bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))) (.lit 16))]) (some [])]) = true := by
  rw [w1732]; decide +kernel

theorem w1739_ok : (run code jumpTargets cutsB c1739.i c1739.S).all (walkB c1739
    [.edge c1732 7 (some [(31, .ptr 7 0), (32, .var 31)]) (some []),
    .edge c1732 7 (some [(31, .ptr 7 0), (32, .var 31), (1014, .bin .add .W64 (.var 1014) (.lit 1))]) (some [⟨0,
      120, 8, .bin .add .W64 (.var 1014) (.lit 1)⟩, ⟨8, 24, 8, .load 7 8 8⟩, ⟨8, 16, 8, .load 7 0 8⟩])]) = true := by
  rw [w1739]; decide +kernel

theorem w1776_ok : (run code jumpTargets cutsB c1776.i c1776.S).all (walkB c1776
    [.callTo
      { B := c1777, p := 7, res := [], σ := some [(32, .var 34)], ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi,
        .var 33), (.rsi, .var 32)] }]) = true := by
  rw [w1776]; decide +kernel

theorem w1777_ok : (run code jumpTargets cutsB c1777.i c1777.S).all (walkB c1777
    [.edge c1708 7 (some []) (some [])]) = true := by
  rw [w1777]; decide +kernel

end

end ProverAsm.Bus.X64.Balance
