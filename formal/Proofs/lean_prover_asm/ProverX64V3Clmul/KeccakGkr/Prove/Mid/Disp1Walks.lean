module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks to the `BitFold`s' buffer (x86-64)

The walks of `Disp1Cuts` from the groups built (`c702`) and `malloc`'s return (`c724`) to the
buffer (`c731`), with the checks of their leaves against the cuts they reach.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w702 := run code jt (731 :: stopSites) c702.i c702.S
sym_walk w724 := run code jt (731 :: stopSites) c724.i c724.S

end


end ProverX64V3Clmul.KeccakGkr.Prove
