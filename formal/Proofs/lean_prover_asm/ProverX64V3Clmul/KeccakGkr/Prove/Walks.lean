module

public import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks (x86-64)

The walks between the cuts of `ProverX64V3Clmul.KeccakGkr.Prove.Cuts`, checked by the kernel.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk wEntry := run code (jumpTable code) ([32, 54] ++ stopSites) entryC.i entryC.S
sym_walk w33 := run code (jumpTable code) ([54] ++ stopSites) c33.i c33.S
sym_walk w55 := run code (jumpTable code) stopSites c55.i c55.S
sym_walk w64 := run code (jumpTable code) ([104] ++ stopSites) c64.i c64.S
sym_walk w94 := run code (jumpTable code) ([104] ++ stopSites) c94.i c94.S
sym_walk w104 := run code (jumpTable code) ([125] ++ stopSites) c104.i c104.S
sym_walk w124 := run code (jumpTable code) ([125] ++ stopSites) c124.i c124.S
sym_walk w125 := run code (jumpTable code) ([144] ++ stopSites) c125.i c125.S
sym_walk w143 := run code (jumpTable code) ([144] ++ stopSites) c143.i c143.S
sym_walk w144 := run code (jumpTable code) ([170] ++ stopSites) c144.i c144.S
sym_walk w156 := run code (jumpTable code) ([170] ++ stopSites) c156.i c156.S
sym_walk w163 := run code (jumpTable code) ([170] ++ stopSites) c163.i c163.S
sym_walk w170 := run code (jumpTable code) ([181] ++ stopSites) c170.i c170.S
sym_walk w182 := run code (jumpTable code) stopSites c182.i c182.S
sym_walk w199 := run code (jumpTable code) stopSites c199.i c199.S
sym_walk w207 := run code (jumpTable code) stopSites c207.i c207.S
sym_walk w218 := run code (jumpTable code) stopSites c218.i c218.S
sym_walk w220 := run code (jumpTable code) stopSites c220.i c220.S
sym_walk w227 := run code (jumpTable code) stopSites c227.i c227.S
sym_walk w244 := run code (jumpTable code) ([252] ++ stopSites) c244.i c244.S
sym_walk w253 := run code (jumpTable code) stopSites c253.i c253.S


end

end ProverX64V3Clmul.KeccakGkr.Prove
