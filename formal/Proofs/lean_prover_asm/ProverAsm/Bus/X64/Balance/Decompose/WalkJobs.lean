module

public import ProverAsm.Bus.X64.Balance.Decompose.Block
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Decompose.Block
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `decompose_prove`'s jobs loop: the walks

The walks from the jobs loop's cuts and the side's end (`Decompose.Block`), one per side.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk w_cJb0 := run code jumpTargets cutsB (cJb 0).i (cJb 0).S

sym_walk w_cJb1 := run code jumpTargets cutsB (cJb 1).i (cJb 1).S

sym_walk w_cJb2 := run code jumpTargets cutsB (cJb 2).i (cJb 2).S

sym_walk w_cJc0 := run code jumpTargets cutsB (cJc 0).i (cJc 0).S

sym_walk w_cJc1 := run code jumpTargets cutsB (cJc 1).i (cJc 1).S

sym_walk w_cJc2 := run code jumpTargets cutsB (cJc 2).i (cJc 2).S

sym_walk w_cJm0 := run code jumpTargets cutsB (cJm 0).i (cJm 0).S

sym_walk w_cJm1 := run code jumpTargets cutsB (cJm 1).i (cJm 1).S

sym_walk w_cJm2 := run code jumpTargets cutsB (cJm 2).i (cJm 2).S

sym_walk w_cJo0 := run code jumpTargets cutsB (cJo 0).i (cJo 0).S

sym_walk w_cJo1 := run code jumpTargets cutsB (cJo 1).i (cJo 1).S

sym_walk w_cJo2 := run code jumpTargets cutsB (cJo 2).i (cJo 2).S

sym_walk w_cJs0 := run code jumpTargets cutsB (cJs 0).i (cJs 0).S

sym_walk w_cJs1 := run code jumpTargets cutsB (cJs 1).i (cJs 1).S

sym_walk w_cJs2 := run code jumpTargets cutsB (cJs 2).i (cJs 2).S

sym_walk w_cJa0 := run code jumpTargets cutsB (cJa 0).i (cJa 0).S

sym_walk w_cJa1 := run code jumpTargets cutsB (cJa 1).i (cJa 1).S

sym_walk w_cJa2 := run code jumpTargets cutsB (cJa 2).i (cJa 2).S

sym_walk w_cJp0 := run code jumpTargets cutsB (cJp 0).i (cJp 0).S

sym_walk w_cJp1 := run code jumpTargets cutsB (cJp 1).i (cJp 1).S

sym_walk w_cJp2 := run code jumpTargets cutsB (cJp 2).i (cJp 2).S

sym_walk w_cJg0 := run code jumpTargets cutsB (cJg 0).i (cJg 0).S

sym_walk w_cJg1 := run code jumpTargets cutsB (cJg 1).i (cJg 1).S

sym_walk w_cJg2 := run code jumpTargets cutsB (cJg 2).i (cJg 2).S

sym_walk w_cJw0 := run code jumpTargets cutsB (cJw 0).i (cJw 0).S

sym_walk w_cJw1 := run code jumpTargets cutsB (cJw 1).i (cJw 1).S

sym_walk w_cJw2 := run code jumpTargets cutsB (cJw 2).i (cJw 2).S

sym_walk w_cS0 := run code jumpTargets cutsB (cS 0).i (cS 0).S

sym_walk w_cS1 := run code jumpTargets cutsB (cS 1).i (cS 1).S

sym_walk w_cS2 := run code jumpTargets cutsB (cS 2).i (cS 2).S

end

end ProverAsm.Bus.X64.Balance
