module

public import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks (x86-64): the point and the weights' clone

The walks of `ProverX64V3Clmul.KeccakGkr.Prove.Cuts` from the point's buffer (directive `104`)
through the point's two copies, the weights' clone and the third division, to the `mu` table's
`malloc` (directive `199`). One module per stretch keeps a build's memory under its cap.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w104 := run code jt ([125] ++ stopSites) c104.i c104.S
sym_walk w124 := run code jt ([125] ++ stopSites) c124.i c124.S
sym_walk w125 := run code jt ([144] ++ stopSites) c125.i c125.S
sym_walk w143 := run code jt ([144] ++ stopSites) c143.i c143.S
sym_walk w144 := run code jt ([170] ++ stopSites) c144.i c144.S
sym_walk w156 := run code jt ([170] ++ stopSites) c156.i c156.S
sym_walk w163 := run code jt ([170] ++ stopSites) c163.i c163.S
sym_walk w170 := run code jt ([181] ++ stopSites) c170.i c170.S
sym_walk w182 := run code jt stopSites c182.i c182.S

end

end ProverX64V3Clmul.KeccakGkr.Prove
