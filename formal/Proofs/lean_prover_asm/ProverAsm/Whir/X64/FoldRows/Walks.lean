module

public import ProverAsm.Whir.X64.FoldRows.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.FoldRows.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesFoldRows

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

sym_walk wIb := run code (jumpTable code) cuts ib.i ib.S

sym_walk wL1 := run code (jumpTable code) cuts l1.i l1.S

sym_walk wL2 := run code (jumpTable code) cuts l2.i l2.S

end

end ProverAsm.Whir.X64.FoldRows
