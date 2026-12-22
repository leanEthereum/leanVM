module

public import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks (x86-64): the shape, the segment, the point's buffer

The walks of `ProverX64V3Clmul.KeccakGkr.Prove.Cuts` from the entry through the shape's checks, the
first two divisions, `sample_vec` and the point's `malloc`, to the point's buffer (directive `104`). One module per stretch keeps a build's memory under its cap.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk wEntry := run code jt ([32, 54] ++ stopSites) entryC.i entryC.S
sym_walk w33 := run code jt ([54] ++ stopSites) c33.i c33.S
sym_walk w55 := run code jt stopSites c55.i c55.S
sym_walk w64 := run code jt ([104] ++ stopSites) c64.i c64.S
sym_walk w94 := run code jt ([104] ++ stopSites) c94.i c94.S

end

end ProverX64V3Clmul.KeccakGkr.Prove
