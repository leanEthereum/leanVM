module

public import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks (x86-64): the first claim

The walks of `ProverX64V3Clmul.KeccakGkr.Prove.Cuts` from the `mu` table (directive `199`) through
`fill_eq_doubling`, the first claim's copies, `eq_table` and the fourth division, to
`slot_weights`' return (directive `267`). One module per stretch keeps a build's memory under its cap.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w199 := run code jt stopSites c199.i c199.S
sym_walk w207 := run code jt stopSites c207.i c207.S
sym_walk w218 := run code jt stopSites c218.i c218.S
sym_walk w220 := run code jt stopSites c220.i c220.S
sym_walk w227 := run code jt stopSites c227.i c227.S
sym_walk w244 := run code jt ([252] ++ stopSites) c244.i c244.S
sym_walk w253 := run code jt stopSites c253.i c253.S

end

end ProverX64V3Clmul.KeccakGkr.Prove
