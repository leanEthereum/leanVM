module

public import ProverAsm.Bus.X64.Balance.Shapes.Cuts
public import ProverAsm.Bus.X64.Balance.LeafChk
public import ProverAsm.Heavy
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
    [.edge c2280 7, .edge c1587 7]) = true := by
  rw [w1584]; heavy_decide

theorem w1587_ok : (run code jumpTargets cutsB c1587.i c1587.S).all (walkB c1587
    [.edge c1584 7, .edge c1595 7]) = true := by
  rw [w1587]; heavy_decide

theorem w1595_ok : (run code jumpTargets cutsB c1595.i c1595.S).all (walkB c1595
    [.callTo { B := c1596, p := 7, res := [(.rax, 31)] }]) = true := by
  rw [w1595]; heavy_decide

theorem w1596_ok : (run code jumpTargets cutsB c1596.i c1596.S).all (walkB c1596
    [.stop, .edge c1598 7]) = true := by
  rw [w1596]; heavy_decide

theorem w1598_ok : (run code jumpTargets cutsB c1598.i c1598.S).all (walkB c1598
    [.edge c1605 7]) = true := by
  rw [w1598]; heavy_decide

theorem w1605_ok : (run code jumpTargets cutsB c1605.i c1605.S).all (walkB c1605
    [.edge c1776 7, .edge c1707 7, .edge c2280 7,
    .edge c3965 7, .edge c1817 7, .edge c1654 7,
    .edge c1608 7]) = true := by
  rw [w1605]; heavy_decide

theorem w1608_ok : (run code jumpTargets cutsB c1608.i c1608.S).all (walkB c1608
    [.edge c1605 7, .edge c1625 7, .edge c1620 7]) = true := by
  rw [w1608]; heavy_decide

theorem w1620_ok : (run code jumpTargets cutsB c1620.i c1620.S).all (walkB c1620
    [.callTo { B := c1621, p := 7, res := [] }]) = true := by
  rw [w1620]; heavy_decide

theorem w1621_ok : (run code jumpTargets cutsB c1621.i c1621.S).all (walkB c1621
    [.edge c1625 7]) = true := by
  rw [w1621]; heavy_decide

theorem w1625_ok : (run code jumpTargets cutsB c1625.i c1625.S).all (walkB c1625
    [.edge c1605 7]) = true := by
  rw [w1625]; heavy_decide

theorem w1654_ok : (run code jumpTargets cutsB c1654.i c1654.S).all (walkB c1654
    [.edge c1659 7]) = true := by
  rw [w1654]; heavy_decide

theorem w1659_ok : (run code jumpTargets cutsB c1659.i c1659.S).all (walkB c1659
    [.callTo { B := c1660, p := 7, res := [(.rax, 31)] }]) = true := by
  rw [w1659]; heavy_decide

theorem w1660_ok : (run code jumpTargets cutsB c1660.i c1660.S).all (walkB c1660
    [.edge c2280 7, .edge c3965 7, .edge c1817 7,
    .stop]) = true := by
  rw [w1660]; heavy_decide

theorem w1707_ok : (run code jumpTargets cutsB c1707.i c1707.S).all (walkB c1707
    [.callTo { B := c1708, p := 7, res := [] }]) = true := by
  rw [w1707]; heavy_decide

theorem w1708_ok : (run code jumpTargets cutsB c1708.i c1708.S).all (walkB c1708
    [.edge c1720 7]) = true := by
  rw [w1708]; heavy_decide

theorem w1714_ok : (run code jumpTargets cutsB c1714.i c1714.S).all (walkB c1714
    [.edge c1654 7, .edge c2280 7, .edge c3965 7,
    .edge c1817 7, .stop, .edge c1720 7]) = true := by
  rw [w1714]; heavy_decide

theorem w1720_ok : (run code jumpTargets cutsB c1720.i c1720.S).all (walkB c1720
    [.edge c1714 7, .edge c1714 7, .edge c1654 7,
    .edge c2280 7, .edge c3965 7, .edge c1817 7,
    .stop, .edge c1739 7]) = true := by
  rw [w1720]; heavy_decide

theorem w1732_ok : (run code jumpTargets cutsB c1732.i c1732.S).all (walkB c1732
    [.edge c1654 7, .edge c2280 7, .edge c3965 7,
    .edge c1817 7, .stop, .edge c1739 7]) = true := by
  rw [w1732]; heavy_decide

theorem w1739_ok : (run code jumpTargets cutsB c1739.i c1739.S).all (walkB c1739
    [.edge c1732 7, .edge c1732 7]) = true := by
  rw [w1739]; heavy_decide

theorem w1776_ok : (run code jumpTargets cutsB c1776.i c1776.S).all (walkB c1776
    [.callTo { B := c1777, p := 7, res := [] }]) = true := by
  rw [w1776]; heavy_decide

theorem w1777_ok : (run code jumpTargets cutsB c1777.i c1777.S).all (walkB c1777
    [.edge c1708 7]) = true := by
  rw [w1777]; heavy_decide

end

end ProverAsm.Bus.X64.Balance
