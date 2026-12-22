module

public import ProverAsm.Bus.X64.Balance.Decompose.Share
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Decompose.Share
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_bytecode_share` and the return: the walks

The walks from this part's cuts (`Decompose.Share`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk w_zB := run code jumpTargets cutsZ (zB).i (zB).S

sym_walk w_zKh := run code jumpTargets cutsZ (zKh).i (zKh).S

sym_walk w_zK := run code jumpTargets cutsZ (zK).i (zK).S

sym_walk w_zM := run code jumpTargets cutsZ (zM).i (zM).S

sym_walk w_zSh := run code jumpTargets cutsZ (zSh).i (zSh).S

sym_walk w_zSk := run code jumpTargets cutsZ (zSk).i (zSk).S

sym_walk w_zSp := run code jumpTargets cutsZ (zSp).i (zSp).S

sym_walk w_zSm := run code jumpTargets cutsZ (zSm).i (zSm).S

sym_walk w_zSs := run code jumpTargets cutsZ (zSs).i (zSs).S

sym_walk w_zW := run code jumpTargets cutsZ (zW).i (zW).S

sym_walk w_zWc := run code jumpTargets cutsZ (zWc).i (zWc).S

sym_walk w_zT := run code jumpTargets cutsZ (zT).i (zT).S

sym_walk w_zO := run code jumpTargets cutsZ (zO).i (zO).S

sym_walk w_zSd := run code jumpTargets cutsZ (zSd).i (zSd).S

sym_walk w_zR := run code jumpTargets cutsZ (zR).i (zR).S

sym_walk w_zP0 := run code jumpTargets cutsZ (zP0).i (zP0).S

sym_walk w_zP1 := run code jumpTargets cutsZ (zP1).i (zP1).S

sym_walk w_zP2 := run code jumpTargets cutsZ (zP2).i (zP2).S

sym_walk w_zA0 := run code jumpTargets cutsZ (zA0).i (zA0).S

sym_walk w_zA1 := run code jumpTargets cutsZ (zA1).i (zA1).S

sym_walk w_zX := run code jumpTargets cutsZ (zX).i (zX).S

sym_walk w_zF0 := run code jumpTargets cutsZ (zF0).i (zF0).S

sym_walk w_zF1 := run code jumpTargets cutsZ (zF1).i (zF1).S

sym_walk w_zD0 := run code jumpTargets cutsZ (zD0).i (zD0).S

sym_walk w_zD1 := run code jumpTargets cutsZ (zD1).i (zD1).S

sym_walk w_zL := run code jumpTargets cutsZ (zL).i (zL).S

sym_walk w_zLo := run code jumpTargets cutsZ (zLo).i (zLo).S

sym_walk w_zLs := run code jumpTargets cutsZ (zLs).i (zLs).S

sym_walk w_zL0 := run code jumpTargets cutsZ (zL0).i (zL0).S

sym_walk w_zL1 := run code jumpTargets cutsZ (zL1).i (zL1).S

sym_walk w_zE0 := run code jumpTargets cutsZ (zE0).i (zE0).S

sym_walk w_zE1 := run code jumpTargets cutsZ (zE1).i (zE1).S

sym_walk w_zE2_5960 := run code jumpTargets cutsZ (zE2 5960).i (zE2 5960).S

sym_walk w_zE2_5965 := run code jumpTargets cutsZ (zE2 5965).i (zE2 5965).S

sym_walk w_zE2_5970 := run code jumpTargets cutsZ (zE2 5970).i (zE2 5970).S

sym_walk w_zE3 := run code jumpTargets cutsZ (zE3).i (zE3).S

end

end ProverAsm.Bus.X64.Balance
