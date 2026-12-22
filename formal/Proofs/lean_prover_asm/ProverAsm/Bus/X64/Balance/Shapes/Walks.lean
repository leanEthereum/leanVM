module

public import ProverAsm.Bus.X64.Balance.Shapes.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Shapes.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s shapes: the walks

The walk from each cut of the shapes to the cuts it reaches (`cutsB`).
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

end

end ProverAsm.Bus.X64.Balance
